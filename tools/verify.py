"""Run quick checks, a clean build and replays, or one half of the export check."""
import argparse
import os
from pathlib import Path
from subprocess import run, check_output
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from checks import ROOT, digest, manifest, quick, require, snapshot
from build import prepare


def toolchain():
    os.chdir(ROOT/'lean')
    version = check_output(['lean','--version'],text=True).strip()
    print(version, flush=True)
    require('version 4.37.0,' in version and '8ace68f13a4e75a6379035dc8cb6366221ca8c1d' in version,
            'use official Lean 4.37.0 for x86_64 Linux')
    prefix = Path(check_output(['lean','--print-prefix'],text=True).strip())
    for exe, key in [('leanchecker', '437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0'),
                     ('con-ron', 'ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de'),
                     ('leanexport','4f5226680a15811444273975284fcb78cf7f8e6af7afa6312ab41a5b945b8542')]:
        require(digest(prefix/'bin'/exe) == key, 'changed binary ' + exe)
    os.environ['PATH'] = str(prefix/'bin') + os.pathsep + os.environ['PATH']
    return prefix


def check_export(dest, kernel):
    os.chdir(ROOT/'lean')
    keys = manifest(dest, 'export.sha256')
    for name in ('Solution.jsonl','Challenge.jsonl','source.sha256'):
        print(name, keys[name], flush=True)
    require((dest/'source.sha256').read_text() == digest(ROOT/'SHA256SUMS')+'\n',
            'export from a different release')
    sol = dest/'Solution.jsonl'
    if kernel == 'lean':
        run(['lean','-j1','-s65536','-DwarningAsError=true','--run',ROOT/'tools/Compare.lean',
             dest/'Challenge.jsonl',sol], check=True)
        run(['leanchecker','--from-export',sol], check=True)
    elif kernel == 'con-ron':
        jobs = int(os.environ.get('CON_RON_JOBS','4'))
        require(1 <= jobs <= 16, 'invalid CON_RON_JOBS')
        run(['con-ron', '--verified', '--jobs='+str(jobs), '--progress=60s',sol], check=True)
    else:
        raise ValueError(kernel)
    require(digest(sol) == keys['Solution.jsonl'], 'solution changed during check')
    print('PASS', kernel, 'checked', keys['Solution.jsonl'],flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--quick', action='store_true', help='offline preflight, no kernel runs')
    mode.add_argument('--source', action='store_true', help='all stages including both kernels (default)')
    mode.add_argument('--export',type=Path,metavar='DIR',
                      help='source build, both empty-environment replays and export into a new directory')
    mode.add_argument('--kernel',nargs=2,metavar=('NAME','DIR'),
                      help='run lean or con-ron on a completed export')
    opt = parser.parse_args()
    dest = opt.export.resolve() if opt.export else None
    old = Path(opt.kernel[1]).resolve(strict=True) if opt.kernel else None
    for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LAKE_HOME',
                'PYTHONPATH','PYTHONOPTIMIZE','PYTHONHOME','CI'):
        os.environ.pop(key, None)
    os.environ.update(LEAN_NUM_THREADS='2', MATHLIB_NO_CACHE_ON_UPDATE='1',
                      GIT_TERMINAL_PROMPT='0', PYTHONNOUSERSITE='1', LEAN_ABORT_ON_PANIC='1')
    files = snapshot()
    if opt.kernel:
        toolchain()
        check_export(old, opt.kernel[0])
        return
    quick()
    if opt.quick:
        return
    if dest is not None:
        require(not dest.exists() and dest.parent.is_dir(), 'export directory must be new under an existing directory')
    require(os.environ.setdefault('SHARP_JOBS', '2') in ('1','2'), 'choose one or two Sharp workers')
    toolchain()
    with TemporaryDirectory(prefix='halving32-') as tmp:
        temp = Path(tmp)
        out = dest or temp/'export'
        try:
            prepare(temp/'project',out,files)
        finally:
            os.chdir(ROOT)
        if dest is None:
            for kernel in ('lean','con-ron'):
                check_export(out,kernel)
            print('PASS full reproduction and both checking kernels')


if __name__ == '__main__':
    main()

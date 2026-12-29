# H32 comparison candidate

This branch prepares a mechanical comparison. No verification or registry
decision is claimed. The project path is `palomar` and the configuration
is `palomar/comparator.json`. The Challenge states exactly the type of
`H32.halving_lines_32_exact`. The Solution applies that theorem directly.
See [attribution](NOTICE.md) and the [integer witness](../lower/Q77.txt).

The H30 comparison project supplies 38 dictionaries. A separate Actions
job regenerates only the extra H32 certificate data using the original
generators. It compares all 70 generated Lean files and all 67 streams
with [the release records](../audit/h32/generated.txt). Each digest includes
the eight-byte little-endian length before each byte string in source order.
Repeated blocks are shared within each dictionary. PageReader reconstructs
terms using natural literals, addition and shifts. All mathematical bounds
remain proof obligations. The generator is outside the Lake build.

After generation, check the packed hashes and source sizes from repository
root with `python3 -B palomar/tools/size.py` and independently decode all
H32 dictionaries with `python3 -B palomar/tools/pages.py`. The sealed
inventory is palomar/pages.json. Missing dictionaries mean an incomplete
candidate. The original verification procedure and its two kernels remain
separate from Palomar's verifier.

## Storage and verification

The first generation run [52412910767](https://github.com/jiangshengdev/halving-lines-32/actions/runs/52412910767)
verified all streams. Its 487,084,507 bytes of H32 dictionaries put the
checkout over the Palomar size limit. The packaging job reuses artifact
18100070546 from that run. It checks the packed bytes, reconstructs each
stream and compares its digest against the original records before encoding
each dictionary as a size-prefixed LZ4 block. The Python tools use the
system liblz4.so.1. The Lake build needs only the pure Lean decoder. The
reader test compiles just the reader modules and checks every decoded
dictionary against the digest recorded before block compression.

To reproduce without the temporary artifact, use a clean checkout of
9a024e1881e8d7b5cbaac44c51f5c0842595850a and run
`python3 -B -S palomar/tools/pack.py`. Pass that checkout's palomar directory
and the packaging commit to tools/repack.py from a checkout of the packaging
sources without generated H32 dictionaries. Check decoded hashes even if
a different liblz4 version emits different compressed bytes.

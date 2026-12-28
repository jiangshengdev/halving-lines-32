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

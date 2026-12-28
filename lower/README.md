# Checking the 32-point witness

Each line of [Q77.txt](Q77.txt) is one pair of integer coordinates, in the order used by [the Lean definition](lean/H32/Q77.lean). The file's SHA-256 is `564da523ca898f22f1a06c76453bfcc765bd6e7740ee5770f32f929feafd72bc`.

For each pair of points `i,j`, use the primitive integer equation `Ax + By + C = 0` with the sign chosen so the first nonzero coefficient of `(A,B)` is positive. The [catalogue](affine77.tsv) gives the 77 pairs that split the other 30 points equally. Bit `i−1` in the positive or negative mask denotes row `i`, counting from one. Both masks have 15 set bits. The two remaining indices are the supporting pair.

Run from the repository root.

```sh
python3 -B lower/check.py lower/Q77.txt 77
python3 -B lower/catalogue77.py
python3 -B lower/audit77.py
```

All 4,960 triples are noncollinear. The minimum absolute determinant is 7,599 at rows (16, 17, 31). For the 496 distinct lines, the histogram by the smaller open-side count, from 0 through 15, is
`[3, 6, 9, 12, 15, 18, 21, 24, 28, 32, 34, 40, 47, 53, 77, 77]`.
The additional [integer sweep](sweep77.cpp) applies the determinant-one shear `(x,y) ↦ (x−y,y)`, sorts directions by exact cross-products and checks 496 adjacent exchanges and final reversal. It runs as part of `./verify.sh --quick`.

## How the coordinates were found

A search combined ascent paths of resident groups of sizes 9, 10 and 10 with no free labels. Ordering the mixed crossings and inserting three exterior labels gave the [496-step reversal](../word/W77.txt). For each central exchange, the participating labels and the side of each of the other 30 labels gave 2,012 distinct orientation constraints in total.

With the exterior points at the corners of a right triangle, numerical optimization sought a positive signed-area margin. Scaling by 10,000 and rounding gave the integer configuration. Its proof uses exact arithmetic. The separate word and the points agree on central pairs and their side signs. No claim about realizing every event of that word in the same order is needed.

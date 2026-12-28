# Guide to the mathematical checks

The [index of 190 roots](h32/roots.tsv) gives a file, one-based line and SHA-256 for each requested theorem. The [single-root dependency traversal](h32/dependencies.txt) identifies which checks the real-plane theorem actually uses.

## Geometry and attainment

Roots 1–3 and 7–11 cover the [public statement](../upper/lean/H32/Exact77.lean#L28), the [affine-set identification](../upper32/H32/Affine.lean) and the [sweep](../upper32/H32/Geometry.lean). The determinant is required to be nonzero for every distinct triple. The two strict half-planes contain 15 points each, so exactly two points lie on the line. The quantified equivalence for membership in the finite set of lines counts all and only such affine zero sets. Check changes of normal, vertical lines and simultaneous crossings on disjoint pairs.

Roots 22–27 verify the [integer witness](../lower/README.md). The [Lean lower bound](../lower/lean/H32/Lower77.lean) proves the count after embedding those coordinates in the real plane. Roots 4–6 and 28–37 give related results on ordered pairs, abstract sweeps and lists. The geometric upper bound requires a sweep for every relevant point set. Its converse is unnecessary.

## Why 78 is excluded

Assume a sweep on 32 labels has at least 78 crossings at gate 16. In the first deletion, retain each of three extreme labels in turn and apply the [30-label word theorem](../lean/Sharp/AllPrices.lean#L19) to the resulting 30-label sweeps. Deleting all three gives a [29-label window](../upper/lean/H32/Frame.lean) with gate counts satisfying `g₁₅ ≥ 75` and `g₁₄ + g₁₅ + g₁₆ ≥ 147`. Write `q` for the number of events of layer at most 11. This window satisfies

```text
q + g₁₃ + g₁₄ + g₁₅ + g₁₆ = 406.
```

The [key estimate](../upper/lean/H32/Bound248.lean) is `q ≥ 248`. It is proved for the actual first window before sorting its resident groups.

1. **Second deletion.** Suppose `q ≤ 247`. A new choice of three extreme labels gives a sweep on 26 labels. The [deletion bounds](../upper/lean/H32/Layer26.lean) give `239 + g′₁₁ ≤ q` and `394 ≤ q + F` for the sum `F` of the four gate counts from 12 to 15. Thus `F ≥ 147`, and the free-label count plus the internal low counts is at most one.
2. **Coverage.** The [row estimate](../upper/lean/H32/QuadRows26.lean) accounts for the possible single free label. The [scalar potential](../upper/lean/H32/Rate26.lean) strengthens the bound on the eight-label group between sizes 7 and 11. [Enumeration](../upper/lean/H32/OneShape26.lean) includes empty groups and all sizes from 0 to 11. Only the two cyclic patterns (8,9,9) and (8,8,10) remain, with no free label.
3. **Shared arcs.** The [plan argument](../upper/lean/H32/Task248.lean) includes empty runs. Masks on both sides of each common arc record actual events. The [35 checked grids](../certificates/H32) bound scores and cover the relevant terminal masks. Compatibility is necessary on all three shared arcs at once. The separate [arithmetic check](../upper/check-bridge.py) tests 310,912 terminal combinations for (8,9,9) and 3,072 for (8,8,10), with none compatible. It does not establish the coverage of the grids. That obligation belongs to the Lean proofs.
4. **First window again.** With `q ≥ 248` the [resident budget](../upper/lean/H32/Thin248.lean) bounds the free-label count plus six directed low counts by one. [The size analysis](../upper/lean/H32/Select248.lean) includes zero sizes and both possible free counts. Of 114 tuples, 21 survive the necessary bounds. They have no free labels and ordered sizes (8,10,11), (9,9,11) or (9,10,10).
5. **Final exclusion.** For (8,10,11) the [bounds](../upper/lean/H32/Joint248.lean) give at most `24 + 33 + 41 = 98` against a required 99. The [balanced exclusions](../upper/lean/H32/Balanced78.lean) rule out the other two patterns. The [combined bound](../upper/lean/H32/Ceiling77.lean) is instantiated with both shared estimates in [Exact77](../upper/lean/H32/Exact77.lean).

For the first reduction see roots 12–21, for the second deletion and shape bounds 38–75, for the grids and common arcs 76–81 and 110–175, and for the first-window exclusions 82–109. Roots 176–190 include auxiliary results on abstract chains. The principal theorem has no open price or free-label assumptions. See the [list of required and excluded dependencies](h32/dependencies.txt).

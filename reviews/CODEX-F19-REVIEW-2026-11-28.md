VERDICT: **CLOSED for Theorem C’s frame argument**, conditional on the ported inputs in F19 §6. I found no use of the literal intermediate frame that breaks the proof.

STRONGEST OBJECTION: The `targetDim ≠ 0` claim is specific to Theorem C. In `MainInequality`, `filling_fits′` also enters through the chosen Poincaré map and `enough_forms′`, while `spansLattice_gradingY′` enters through the seesaw used for the short-form and index bounds. Those paths require F17b, F23 and F16. `MainInequality:91–101,121–134`, `ShortAndEnough:170–225,265–281,312–336`, `SeriesPeriod:733–751`.

CHANGES:

1. **Keep the frame audit scoped to Theorem C.** `Rows:244–270` exposes the choice through standardness, the Gram identity and the finite-frame factorization. The direct consumers of the factorization are `FillingAdmissible:58–102` and `LevelIdeles:125–132`. The apparent unfolding sites reduce `vacuumDatum` (`Rows:378`) or `gridSpace` (`ChainNorms:779–789`). `LastPath:539–547` uses standardness at \(Y_m\). [Pinned Rows](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean#L244)

2. **Keep the existing interfaces.** Theorem C’s path from `filling_fits` runs through `SpanningTheorem:307–308` and `GluingMaps:1084–1088`. On the filling side, port `latticeBasis` and the hard-coded basis in `toLatticeBasis` together (`Setup:329–334`). The `rfl` in `volume_targetLattice` identifies volume with the chain determinant of the **same** datum. `LongForms:219–242` uses that determinant directly, so it needs neither invariance under \(t\) nor \(|\det t|=1\). [Pinned LongForms](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean#L214)

UNSURE ABOUT: Elaboration-only dependencies in the assembled port. Theorem A and the other non-frame inputs remain conditions of this verdict.

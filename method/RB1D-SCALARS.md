# RB1D: scalars and admissible evaluation in the twisted frames (R-c, R-d)

Paper-level check, read-only, nothing compiled. Sources: lsernau/grh-lean (local copy
plus files fetched with `gh api`). Notation as in RB1-SEESAW.md: the different's
generator is replaced by ϖ′ = m√−d, c′ = −(jMϖ′)⁻¹ is the new `genericConst`, τ is
the finite idele with (ϖ′) = 𝔇·(τ), T_k = diag(τ^{−n_b}) is the string torus, and
the finite frame of Y_k is gradedLatticeBasis·T_k·γ_k.

## Verdict

**REDUCED (to R-a/R-b: the twisted `SpansLattice` restatement).** No class (iii)
use was found.

- **R-c.** There is exactly one statement that uses (ϖ) = 𝔇 as a valuation on the
  seesaw side, `v_gradingY_genericConst_eq_ideleA_mul_star` (LevelIdeles l.86).
  It becomes v(c′τ) = v(aā) and every consumer needs only that. Every use of
  `genericConst` as an element is either an identity generic in c ∈ E^×, c̄ = c,
  or the one global identity j·c′ = −(Mϖ′)⁻¹, which holds by definition.
- **Codex's "track the actual scalar c′τ".** On the seesaw (upper bound) side no
  additive-character value of the Bessel row or of the Heisenberg shift is ever
  identified in frame coordinates. The shift `stackedStringMapFin` is either
  annihilated (by Bᴴ) or absorbed in a phase that is only required to be zero or
  of finite order. So the concern does not bite there. The actual-scalar match
  lives only at the filling/seesaw interface, where it is the global identity
  above; its local form is c′τ = −(jMϖ_loc)⁻¹ with ϖ_loc = ϖ′/τ a local
  generator of 𝔇, exactly, as ideles.
- **R-d.** The three inputs hold in the twisted frames, but `SpansLattice` as
  literally stated is false at supp τ, so the hypotheses must be restated. That
  restatement is R-a/R-b and is what this item reduces to. The scalar stays
  uniform; the off-q integrality, denominator and conjugate-size bounds survive.

Not closed by me, and needed before "CLOSED": see "Open points" below.

## R-c: table of uses

Class (i) = valuation only, holds after switching to v(c′τ). Class (ii) =
element or character use, holds with the actual scalar. Class (iii) = breaks.

| # | File, line | Use | Class | Why |
|---|---|---|---|---|
| 1 | LevelIdeles l.86-114 `v_gradingY_genericConst_eq_ideleA_mul_star` | v(c) = v(aā), via `differentIdeal_eq_span_deltaE` (l.93-97) and `v_weilData_j_mul_alpha_mul_star` (v(jαᾱ) = −v(𝔇)) | (i), statement changes | v(ϖ′) = v(𝔇) + v(τ), so v(c′) = v(aā) − v(τ). Restate as v(c′_w τ_w) = v(aā). This is the only place (ϖ) = 𝔇 enters the seesaw as a valuation. |
| 2 | StandardLines l.148 `lineIdele_inv_mul_stringSum_mem_iff` (hyp. `hc`, used at h_val l.157-162) | v(c) = v(aā) to compare line ideals | (i) | Twisted: (lineIdele·τ^{−n_b})⁻¹·powerCoeff′_b = lineIdele⁻¹·[−N]·(c′τ)^{n_b}, n_b the same exponent in both. Only v(c′τ) enters. |
| 3 | StandardLines l.387, 408, 434, 445 (`hc` passed down; `map_stringMapFin_latticePlus`) | same hypothesis | (i) | Same algebra; needs both consecutive frames twisted with the same τ. |
| 4 | StandardLines l.433 `hconst_eq` | Y′.genericConst = Y.genericConst | (ii) holds | Same c′ for every k. |
| 5 | UnfoldingStages l.1053 `map_stringMapFin_latticePlus_gradingY` | consumes row 1 | (i) | Follows from rows 1-3. |
| 6 | UnfoldingStages l.1104 `hasLatticeBounds_of_unfoldStage_ne_zero` | row 5 plus `spansLattice_gradingY` | (i) given R-a | No c beyond row 5. |
| 7 | UnfoldingStages l.307-350, 356 (`formAdjoint_stackedStringMap_mul_stackedStringMap`, uses `c_eq`), 410, 457 | c inside `stackedStringMap` | (ii) holds verbatim | Adelic/rational identities, generic in the `Grading`. |
| 8 | EdgePairEvaluation l.751 `stackedStringMap` (the brief's "l.694" is `GradeZeroPart.splitting`), l.779 `c_eq`, l.808-810 `stackedStringMap_apply` (column = incl·Y′.genericConst), l.1077, 1123 | c as an element | (ii) holds verbatim | Proved by `simp` for arbitrary c. `zeroPart.incl` contains no c. |
| 9 | EdgePairEvaluation l.1151 `gradingY.genericConst := −(j·(M·deltaE))⁻¹` | uses the span lemma only for deltaE ≠ 0, and `star_deltaE` | (ii) holds | ϖ′ = m√−d ≠ 0 and its conjugation property are immediate; the non-vanishing proof must stop going through the span lemma. |
| 10 | StringPowers (whole file): `powerCoeff`, shift factor, `form_stringPower`, `stringMap` factor | c as an element | (ii) holds verbatim | Rational identities in c ∈ E^×, c̄ = c. |
| 11 | BesselIntegral l.273-275 `besselRow`, `besselRow_eq_of_ratCoordMatrix_eq_eichlerMap`, l.408, l.753-762 | row = c·(ratCoordMatrix − 1) entry | (ii) holds verbatim | Rational coordinates; uses only c ≠ 0, c̄ = c. `besselMeasure` is frame-free. |
| 12 | Grading l.109 and l.349-934; ConstantTerm l.887 `isEquivariant_unfoldStep` (hyp. Y′.c = Y.c) | c as an element | (ii) holds | Generic in c. Grep and skim only. |
| 13 | Equivariant l.220 `unipotentChar u = stdAddChar((j/2)·tr(shift·ratCoordMatrix u))` | global character in rational coordinates | (ii) holds | No frame, no 𝔇. |
| 14 | SeriesPeriod l.143 `besselChar_eq_unipotentChar`, l.699 `hj_genericConst : j·c = −(M·deltaE)⁻¹`; BesselFormula l.259 `besselChar` | filling/seesaw character match | (ii) holds | tr(shift·u) = c(σ − σ̄); with c̄ = c, j̄ = −j: ψ((j/2)c(σ − σ̄)) = ψ(½(jcσ + conj)) = ψ(−σ/(Mϖ′)). Both sides are global adelic characters of the same rational element. |
| 15 | AdmissibleEvaluation: `conjTranspose_latticeLift_mulVec_stackedStringMapFin`; phase ξ, ζ | Heisenberg shift in frame coordinates | (ii) holds, no value identified | Bᴴ kills the shift (it vanishes on X′⊕Unit columns; proof frame-independent). ξ is required only to be of finite order, ζ zero or of finite order. |
| 16 | FillingAdmissible l.749-762; FillingData; PrimeDecomposition; BesselLevelStructure and the other Spanning files mentioning `deltaE` | filling side | not classified | Outside R-c's scope (RP-ROUTE-B). Not read. |

Files with no `genericConst`/`deltaE` at all (grep): Rows, GoodDatum, Sandwich,
Frequency, Cut, SeesawIdentity, Neighbour*, IntegralAsCosetSum, GluedLevel.

## R-d: the three inputs of `isAdmissibleEval_finEval`

Twisted frame: xFin = L·T·k, L = gradedLatticeBasis, k ∈ GL(Ô).

- **`SpansLattice`.** In AdmissibleEvaluation `hL` is used only through
  `isIntMatrix_gradeZeroRows` (l.165): the rows of xFin at X′⊕Unit are rows of k.
  T = 1 and L = identity on those rows, so the conclusion holds. The hypothesis
  itself is false at supp τ and must be replaced by the twisted one.
- **`LiftsNeighbours`.** Via `inv_xFin_mulVec_mem_of_spansLattice` (l.60) the
  vector is L·y with y supported on X⊕Unit and the middle string vector. Then
  xFin⁻¹·vec = k⁻¹T⁻¹y = k⁻¹y, because T = 1 on X⊕Unit and on the middle (n = 0).
  Holds for `liftsNeighbours_middleDoubleLift` (both strings odd) and
  `liftsNeighbours_lastDoubleLift` (m = 1, n_0 = 0). `h_scale` involves only
  `latticeScale`, `flipScale`, `chosenRatio`: unchanged.
- **`MatchesDenominators`.** Only `zeroPart.incl`, β, κ: frame-independent,
  holds verbatim.
- **Uniformity.** The constant at l.616 is c·card(AwayLatticeQuotient), c from
  `exists_zeroTermFin_splitting_vacElem_eq_sum`; it depends on the spaces and
  frames only. In GoodDatum l.453-575 the quantifier order is ∃ C before ∀ ϑ y.
- **Bounds.** Off-q integrality is a hypothesis (y k ∈ localLevel … ϑ.normQ),
  supplied by Cut. Denominators `residueMatrixCount^4` come from the norm of
  piM and index cardinalities. Conjugate size ≤ 1 comes from roots of unity.
  None of these sees c or the frame beyond the three inputs.

GoodDatum l.167-196 feeds `D.spansLattice_gradingY` three times: that is the
R-a dependency.

## Open points (why not CLOSED)

1. R-a/R-b: the twisted `SpansLattice` and `exists_spaceY_xFin_eq` (Rows
   l.193-265) must be stated and proved; R-c and R-d assume them.
2. `pointDatumY` (Rows l.377) is defined in frame coordinates, so its rational
   meaning changes where ϑ.Q meets supp τ. The upper bound uses only
   lattice-coordinate properties, so I expect no harm, but I did not verify this
   in SeesawIdentity, Cut or Frequency (grep only). This is Codex's item 4.
3. The filling side of the character match (the lattice-coordinate statement
   consumed by `exists_integral_poincareSeries_eq_period`) was not re-read.

## What was read

Read in full: LevelIdeles, StringPowers, StandardLines, AdmissibleEvaluation;
GoodDatum l.40-575 (to the end); RP-ROUTE-B.md, RB1-SEESAW.md, Codex review.

Read in part: UnfoldingStages l.255-514, 985-1170; EdgePairEvaluation
l.660-840, 1020-1199; BesselIntegral l.225-440, 690-780; SeriesPeriod
l.100-305, 690-706; BesselFormula l.240-300.

Grep or skim only: Rows, Grading, ConstantTerm, Equivariant, FillingAdmissible,
Sandwich, Frequency, Cut, SeesawIdentity, Neighbour*, IntegralAsCosetSum,
GluedLevel.

Not read: FillingData, PrimeDecomposition, BesselLevelStructure, WeilData,
ChosenPlaces and the other Spanning files that mention `deltaE`.

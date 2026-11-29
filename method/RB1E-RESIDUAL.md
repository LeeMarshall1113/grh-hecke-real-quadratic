# RB1E: residual check of Route B (seesaw remainder, consumers, period interface)

Paper-level check, read-only, nothing compiled. Source: lsernau/grh-lean (local copy
plus files fetched with `gh api`). Notation as in RP-ROUTE-B.md and RB1-SEESAW.md:
ϖ′ = m√−d, a = τ the finite idele with (ϖ′) = 𝔇·(τ), ϖ_loc = ϖ′/τ, c′ the new
`genericConst`, T_k the string torus on Y_k, t = T_0 the filling torus, and
LB′ = `besselLatticeBasis`·t.

## Verdict

**REDUCED.** No step was found that breaks. What is left is three items, none of
them new mathematics:

1. **R-a/R-b (unchanged from RB1D).** The twisted `SpansLattice` and
   `exists_spaceY_xFin_eq` must be stated and proved. Everything in items 1-4 below
   holds given them.
2. **The filling side needs τ̄ = τ.** `charOnPlaces_add_star` (FillingLevel
   l.515-521, through `star_neg_inv_deltaE` l.502) uses that the scalar inside
   `selfDualChar` is skew. After the twist the scalar is −τ/ϖ′, which is skew if
   and only if τ̄ = τ on T. And T contains supp τ automatically (see §6.3). Route B
   §0 already stipulates ā = a with a_w̄ := conj(a_w), so this is available; it is
   a requirement, not an option. RB1C's "arbitrary τ" generality is not usable on
   the filling side.
3. **Lean-level restatements on the filling side** (§6.2): `selfDualChar` with
   ϖ_loc, `simpleRootSum_adelicToFin` with the factor τ⁻¹, `range_inclHFin` with a
   reworded proof, and `latticeBasis` and `toLatticeBasis` changed together.

Not checked, so not covered by this verdict: see "Not read" at the end.

## What was read

Read in full: RowChain (457 lines); SeesawIdentity (666); PoincareMap (259);
BesselLevelStructure l.60-949 (header l.1-59 not read); the context documents
RP-ROUTE-B, RB1-SEESAW, RB1C-FRAMES, RB1D-SCALARS, R4-WEILDATA,
RP-PRINCIPAL-DIFFERENT, and Codex review 2.

Read in part: AdmissibleEvaluation l.40-370; EdgePairEvaluation l.180-540; Setup
l.50-120, 170-250, 270-420, 730-745; FillingLevel l.385-420, 470-558 and l.108-132;
SeriesPeriod l.120-150, 690-755; PoincareSeries l.55-100, 185-206, 275-280,
889-904; FillingAdmissible l.50-101.

Grep only (for `xFin`, `gradedLatticeBasis`, `SpansLattice`, `deltaE`,
`latticeBasis`, `ideleA`, `exists_point_eq`, `Fits`, `det`): the rest of
SeriesPeriod and FillingLevel; FillingData; ShortAndEnough; ArchimedeanSize;
FirstPath; LastPath; PathData; SpanningForms; ChainNorms; NormOfChain; LongForms;
EqualMultiplicities; SpanningTheorem; IntegralTargetForms; LabelsAndIndexTypes;
ChainDatumExpansion; Columns; Cut; UnfoldingStages; GoodDatum; Frequency; Rows;
BesselIntegral.

## 1. RowChain (item 1): clean

No `xFin`, no frame, no `det xFin`, no `genericConst`, no `deltaE`. Everything is in
frame coordinates: `stdLevel`, `reduceFamily`, `liftResidue`, `inclMatrix`.
`chainTamePart` is evaluated at determinants of the *reductions* g, g′ (residue
matrices in frame coordinates), not at det xFin. `formRep_liftY` uses
`thetaKernelY_omega_pointDatumY_eq_smul` with reductions satisfying g·ι = ι·g′ in
frame coordinates. `lowerChain_mem_levelSpace`, `lowerChain_principalRep` and
`firstBlockLift` are frame-only. Twisted frames give identical statements.

## 2. SeesawIdentity (item 2): clean given R-a/R-b

- `exists_integral_eq_mul_inner_restrictToFormY` (l.90-149): the only frame use is
  `IsStd.point_eq_one` on Y_m (l.126). There the string is trivial, so T = 1. The
  constant is ∏ Φτ(star piN)^branchExponent; no ϖ.
- `twistedPairWeil_datumY_of_mem_levelY` (l.231), `integral_mul_liftY_poincareAt`
  (l.358): elements of `levelY`, reductions 1; generic.
- `exists_integral_mul_lowerChainUpTo_eq_cutSum` (l.413-485): generic. Its
  frame-specific inputs are `isStageCut_cutPoints`,
  `hasLatticeBounds_of_unfoldStage_ne_zero` (UnfoldingStages l.1104, using
  `spansLattice_gradingY` at l.1126 and l.1158) and
  `exists_integral_eq_sum_over_cut`. These are the R-a dependency.
- `seesaw_identity` (l.624): `∃ c : ℂˣ, ∀ ϑ, ∃ Ψ, IsChainDatum ϑ Ψ ∧ ∀ φ,
  lowerChain ϑ (poincareAt g t φ) = c • compositeLift ϑ Ψ φ`. No `xFin`, `det`,
  `deltaE` or `genericConst` anywhere in the file.

No `det.*xFin` occurs in any seesaw file. `det` appears only in BesselIntegral
l.109-112 (`IsUnit Z.det`) and Rows l.398-447 (reductions).

## 3. `zeroTermLattice_splitting_eq` (item 3): holds

AdmissibleEvaluation l.350-358. The proof is two steps.

- `latticeLift_eq_latticeUnitary_add_isotropic`: a formal identity, generic in the
  three xFin; it does not use `SpansLattice`.
- `isIntMatrix_latticeLift`: needs (i) `isIntMatrix_gradeZeroRows` for Y′, where
  the rows of xFin at X′⊕Unit are rows of k because L and T are the identity
  there; (ii) `LiftsNeighbours`, where the vectors are supported on X⊕Unit and the
  middle string vector, on which T has weight 1.
- `zeroTermLattice_eq_map_of_le` (EdgePairEvaluation l.521): generic self-duality
  for `selfDualAddChar E` from WeilData, not from the frame.

The target `neighbourLattice` is frame-free. So the statement is the same in the
twisted frames once hypothesis `hL` is restated (R-a). The coordinate argument of
RB1-SEESAW §3.4 is not needed. This agrees with Codex review 2, item 4.

## 4. Consumers of the seesaw output (item 4): same statement

- `seesaw_identity` is used only in Reduction/ShortAndEnough (l.170 `seesawConst`,
  l.224 `exists_lowerChain_poincare_eq`).
- `compositeLift`, `IsChainDatum`: ShortAndEnough, ChainDatumExpansion,
  LocalDivisibility, ValuationAtLevel, Columns, ArchimedeanSize. These are the
  upper chain on the X side, not the Y frames.
- `lowerChainAtLevel`: SpanningForms, ChainNorms, NormOfChain, IntegralTargetForms,
  ShortAndEnough, RowChain, ArchimedeanSize.
- The sixteen consumer files listed under "Grep only" have no hit for any frame or
  generator identifier.
- Lower bound and main term: SpanningTheorem uses `D.poincare =
  D.filling_fits.poincareMap ∘ₗ D.sourceFormCoords` (SeriesPeriod l.695-751) and
  `filling_fits.petersson_poincare`. The hypothesis `hj_genericConst : j·c =
  −(M·deltaE)⁻¹` (l.699) is a global identity, true for ϖ′ by definition.

So the two sides meet only through `filling_fits`, that is, through the single
field `Fits.exists_point_eq` (PoincareSeries l.82-84). The object is the same
`D.poincare` on the same `D.spaceY 0`.

## 5. Can τ̄ ≠ τ be forced? (item 5): no

The bad case would be a place w = w̄ of E in supp 𝔞 at which no element of E⁺_w
has the valuation of 𝔞.

- RP-ROUTE-B §0 states supp 𝔞 lies above q₀, where w̄ ≠ w. At such places put
  τ_w̄ := conj(τ_w); then τ̄ = τ with no condition. I took this support statement
  from RP-ROUTE-B §0 and RP-PRINCIPAL-DIFFERENT §5 and did not rederive it for the
  primes 2, 3 and those of δ.
- Independently, RP-PRINCIPAL-DIFFERENT Lemma 1 gives E/E⁺ unramified at every
  finite place. So even at a place w = w̄, every valuation is attained in E⁺_w.

Hence a star-invariant τ exists, conditional on Lemma 1's hypotheses. Correction to
RB1C: its phrase "ramified in E/K … no τ_w ∈ K_w" should read E/E⁺ and E⁺_w.

By §6.3 the star-invariant choice is required, so the torus weights are τ^{−n_b}
on both halves of each string.

## 6. Coordinator's extra item: the period proof with both frames changed

### 6.1 σ_lat = τ⁻¹·σ_std,f: confirmed

`simpleRootSum_adelicToFin` (BesselLevelStructure l.207-215) says conjugation by
the lattice basis does not change the entries just above the diagonal. With
LB′ = LB·t and t = diag(τ^{ϱ−i}) on e_i, 1 on X₀⊕Ez:

- entry (e_a, e_{a+1}) of t⁻¹yt is τ^{−(ϱ−a)}·τ^{ϱ−a−1}·y = τ⁻¹y;
- entry (e_{ϱ−1}, z) is τ⁻¹·1·y.

So σ_lat = τ⁻¹·σ_std,f exactly. Only first-half weights and z enter, so τ̄ does
not appear. With selfDualChar′(x) = ψ_f(−x/ϖ_loc) = ψ_f(−xτ/ϖ′):

unipotentChar′(u_f) = selfDualChar′(M⁻¹σ_lat) = ψ_f(−σ_std,f/(Mϖ′)).

So `h_fin` (l.269), `prod_wave_simpleRootSum_adelicToInf` (l.263-285) and
`prod_wave_simpleRootSum_ratToInf` (l.291-302) hold verbatim. The archimedean
factor (l.243, `coe_realM`, Setup l.284) uses only the global ϖ̄′ = −ϖ′.

### 6.2 Bessel subgroup and level-character lemmas

All are stated in lattice coordinates. The Gram matrix (LBt)ᴴG(LBt) = LBᴴGLB is
unchanged because t is unitary, so `GFin`, `latticeStabilizer`, `principalLevel`
and `reduction` are the same groups.

| Lemma (BesselLevelStructure) | Status with LB′ |
|---|---|
| `toLatticeBasis_mem_besselU` l.101 | holds; LB′ and its inverse are block triangular (t diagonal) |
| `ratToFin_mem_besselU_iff` | holds |
| `inclHFin_mem_besselH` l.129 | holds; `inclHFin` is unchanged, since t commutes with `toBesselH` |
| `range_inclHFin` l.136-144 | statement holds; **proof must be reworded**. It says LB and its inverse fix the basis vectors outside κ. t does not (it scales e_i, e*_i). Use t·x·t⁻¹ = x for x ∈ besselH instead |
| `classBasis_eq_latticeBasis_mul_classRep` l.161 | holds; t commutes with `classRep` |
| `termsOver.mul`, `.inv` l.187-198 | hold; generic |
| `simpleRootSum_adelicToFin` l.207 | **restate** with the factor τ⁻¹ (§6.1) |
| `forall_selfDualChar_mul_eq_one_iff` l.572, `selfDualChar_eq_one_of_mem` | hold; replace `S.span_deltaE` (l.585) by ϖ_loc·Ô = 𝔇·Ô |
| `unipotentChar_eq_of_mem_principalLevel` l.796 | holds; uses only the previous row |
| `exists_besselU_approx` l.745 | holds; strong approximation in rational coordinates, then `toLatticeBasis` is continuous |
| `translateByClassReps_mem_besselU`, `reduction_eq_one_iff`, `principalLevel_eq_unitaryLevel`, `mem_termsOver_reduction_iff`, `prod_wave_eq_star_unipotentChar`, `eq_and_mem_classUnipotent_of_besselS`, `exists_rat_approx_unipotentChar_eq`, `mem_reducedImage_besselU_iff_exists_termsOver`, `exists_besselS_mem_termsOver`, `eq_one_of_reduceAt_eq_one` | hold; lattice coordinates or generic |

No lemma uses a rational point at a twisted place except through conjugation into
lattice coordinates. No use of the generator in BesselLevelStructure beyond rows
1-2 of the RP-ROUTE-B table. FillingData by grep: `deltaE`, `star_deltaE`,
`span_deltaE` at l.465, 498, 499 only.

The period assembly in SeriesPeriod reaches the frame only through these lemmas
and the `Fits` lemmas:

- `Fits.exists_point_eq`: V.xFin = u·toBesselH(η)·S.latticeBasis·k.
  `filling_fits` (FillingAdmissible l.58-101) proves it from
  `exists_spaceY_xFin_eq 0` and `h_lat`. Twisted: xFin = gradedLB·T₀·γ and
  gradedLB·T₀ = u·toBesselH(η)·LB·t, since T₀ = t. Holds.
- `exists_coe_finiteEquiv_eq_conj` (PoincareSeries l.200-206) unfolds
  `toLatticeBasis` and `exists_point_eq` together by `simp`. It holds exactly when
  both use the same LB′. This is the "both must change" coupling; `toLatticeBasis`
  hard-codes `besselLatticeBasis` (Setup l.333), so it cannot be left alone.
- `besselChar_eq_unipotentChar` (SeriesPeriod l.143): global, uses
  `hj_genericConst` only.
- `adelicToFin_adelicEquiv_mem_besselU` (l.357), `exists_eq_unipotent_mul_inclX`
  (l.364-398, uses `unipotentChar_eq_of_mem_principalLevel` and
  `prod_wave_simpleRootSum_adelicToInf`), `exists_ratBessel_mul_mem_coset` (l.428):
  consume the table above.

I read these SeriesPeriod steps at the level of which lemmas they call (grep with
context), not line by line.

### 6.3 Does the filling proof need conj(ϖ_loc) = −ϖ_loc? Yes

FillingLevel l.500-521:

```lean
lemma star_neg_inv_deltaE :
    star ((-S.deltaE.val⁻¹ : E) : 𝔸f E) = -((-S.deltaE.val⁻¹ : E) : 𝔸f E)
lemma charOnPlaces_add_star (x : LocProd T) : S.charOnPlaces T (x + star x) = 1
```

It is consumed at l.552 (`exists_isFillingData`, the `IsLargeLatticeData` field).
After the twist the scalar is −1/ϖ_loc = −τ/ϖ′, and the lemma holds if and only if
τ̄ = τ at the places of T.

T cannot avoid supp τ: `exists_places_integralOff` (l.117-123) picks T with
`S.latticeBasis ∈ intGL (integralOff T)`, and LB′ = LB·t is integral off T only if
T ⊇ supp τ. So option R2(a) of RP-ROUTE-B is forced by the existing statement, and
RP-ROUTE-B row 8's "T lies above M, disjoint from supp 𝔞" does not describe this
T. With T ⊇ supp τ, star-invariant τ is needed, and by §5 it is available.

The other uses at T are fine: `forall_charOnPlaces_mul_eq_one_iff` (l.355) goes
through self-duality; `latticeMiddle` is the Gram of X₀⊕Ez, where t = 1;
`levelUnit_eq` uses `ideleM` only. The sieve-side local factors at supp τ
(GlobalSieve, SiegelTopBound, RP-ROUTE-B rows 7 and R2) were not read here.

BesselLevelStructure itself does not need the skewness of ϖ_loc.

### 6.4 RB1C §2.3 reversed exponent

RB1C l.138 gives the direct `stringMapFin` coefficient as
c′^{n_b^{(s)} − n_b^{(s−1)}}. The correct factor is
(ε_{s−1}/ε_s)·(c′)^{n_b^{(s−1)} − n_b^{(s)}}.

Nothing relies on the wrong form:

- The actual proof route is `stringMapFin_stringSum` plus the two stringSum
  criteria (RB1C §2.2), each absorbing its own τ by hc′. It does not use the
  direct formula.
- RB1C l.140-145: the ratio "−Δn_b(ord c′ + ord τ) + Δn_b(α+ᾱ) = 0" is zero for
  either sign of Δn_b, so the conclusion stands.
- RB1D rows 2-3 and RB1-SEESAW Lemma 0(iv) use n_b with the same exponent on both
  frames and never the difference.

Grep of RB1C, RB1D, RB1-SEESAW and RP-ROUTE-B found no other occurrence.

## Not read

- LocalDivisibility and ValuationAtLevel (consumers of `compositeLift`): not
  fetched, not grepped.
- FillingData beyond grep; BesselLevelStructure l.1-59; SeriesPeriod and
  FillingLevel outside the ranges listed.
- UnfoldingStages l.1100-1170 base case (k = 0, `hasBoundedOrbit_zero`): relied on
  RB1D's reading.
- The sieve side at supp τ (GlobalSieve, SiegelTopBound, GlobalToLocal).
- The claim supp 𝔞 ⊂ {w | q₀}, w̄ ≠ w, for the primes 2, 3 and those of δ: taken
  from RP-ROUTE-B §0, not rederived.

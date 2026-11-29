**Verdict: FIXABLE.** No failing line in F19's frame argument: claims 1-3 hold on independent check. The fixes are to F19's statement of its own conditions, which is mis-cited and understates what Theorem C' rests on: (F1) rewrite §6(iii) and §3 item 8; (F2) list the Theorem B' obligations behind targetDim' > 0 by name; (F3) complete the S4/S5 inventory; (F4) two small corrections. Details in §5.

# F19 review (hostile referee, Fable)

Written 2026-11-28 7:52 pm EST. Target: `grh/method/F19-INTEGRAL-FORMS-LONG.md`.
Source: read-only clone a local copy, HEAD
72fead102f663d5c7a407964a13dc0cf9d977207 [V, git log]. Paths below are relative
to `grh/src`. Nothing in the clone was run, built or imported.

Labels: [V] = read in the clone or in the named note, with file:line;
[R] = recalled or inferred, not read.

## 0. Method and its limits

- Import cones computed by my own parser (a local toy script (not included)), not F19's
  greps. LongForms cone: 754 modules, 270 under `New.` [V]. MainInequality cone:
  791 modules, 302 under `New.` [V].
- Dependents closure (`f19rev/clos.py`): a declaration depends on a name if the
  This over-approximates (name collisions add edges, never remove them). One
  collision had to be blocked by hand: `Filling.IsAdmissible` vs
  `Period.IsAdmissible` [V].
- Limits. No compile, so I cannot see elaboration-time unfolding, typeclass
  resolution paths, or `simp` sets beyond what is written. Mitigation: I checked
  that no declaration in the frame closure carries `@[simp]`/`@[grind]`/
  `@[reducible]`, and that the only anonymous instance in it stays inside
  `New.Spanning` [V]. That the source builds, and is sorry/axiom-free beyond my
  grep, is [R].

## 1. Claim 1: the frame of `spaceY` reaches the source only through `exists_spaceY_xFin_eq`. HOLDS

- `spaceY j := (exists_space_isStd_of_le_and_gram_eq_of_lt j).choose`
  [V, New/UpperBound/Objects/Rows.lean:244-245]. The existential's name occurs
  only at Rows.lean:182, 245, 249, 256, 267 and in docstrings [V, grep of New and
  Lib].
- The three `choose_spec` projections are `isStd_spaceY_of_le` (Rows:248-249),
  `spaceY_gram_eq` (Rows:254-256), `exists_spaceY_xFin_eq` (Rows:261-267) [V].
  Only the third mentions `xFin`. `isStd_spaceY_last` is an instance at Rows:270
  [V].
- Direct users of `exists_spaceY_xFin_eq`: `filling_fits`
  (New/Spanning/.../FillingAdmissible.lean:58-66) and `spansLattice_gradingY`
  (New/UpperBound/Seesaw/LevelIdeles.lean:125-131). No others [V].
- No literal read of `(spaceY _).xFin`, `.J`, `.x` or `.gram_point` in the
  LongForms cone outside Rows, FillingAdmissible:63 and LevelIdeles:129 [V].
- No `unfold spaceY`, `simp [spaceY`, `delta spaceY`, `show`/`change` exposing
  the `choose`, or `rfl` proof about `spaceY` anywhere in New or Lib [V, grep].
  `pointDatumY` (Rows:377-379) is `delta% vacuumDatum`, which unfolds
  `vacuumDatum`, not `spaceY` [V]. The `erw` at ChainNorms:780 unfolds
  `gridSpace`, not `spaceY` [V].
- `gridSpace` is a pattern-matching def that returns `spaceY j` on the
  `(0, false, 0, j)` cells and `(spaceY 0).sum (signedSpace 1)` reindexed on
  `(0, true, 0, 0)` [V, New/UpperBound/.../PathData.lean:152-158]. The only
  `IsStd` statement on a grid cell is for the last column, via
  `isStd_spaceY_last` [V, LastPath.lean:539-545]. So the grid sees the space
  through the same three projections.
- `latticeBasis`: no determinant of `xFin` or of a `latticeBasis` is taken in
  New (the only hits are SiegelLemma:184 on `sublatticeBasis` and Lib number-field
  lattice bases) [V, grep]. In the Theorem C files (Determinant, OneLift,
  Congruences, Reduction/Lattices, IntegralTargetForms, UpperBound/Size,
  RowChain) the identifiers `xFin`, `latticeBasis`, `gradedLatticeBasis`,
  `SpansLattice`, `ideleA`, `latticeScale` do not occur at all [V, grep; the only
  `ideleA*` hits are `ideleAbs` in Determinant/Exchange/ConeImage.lean].

## 2. Claim 2: `filling_fits` reaches Theorem C only through targetDim ≠ 0. HOLDS

- Closure from `exists_spaceY_xFin_eq`, blocked at
  `finrank_targetForms_ne_zero`: 35 declarations in 6 modules (SpanningTheorem,
  FillingAdmissible, PoincareSeries, SeriesPeriod, Rows, LevelIdeles) [V]. None
  is in LongForms's proof path.
- Wider closure from `filling, filling_fits, spansLattice_gradingY, gradingY,
  spaceY_gram_eq, lastGrading`, blocked at `finrank_targetForms_ne_zero` and
  `IsAdmissible`: 104 declarations in 18 modules, all in `New.Spanning.*`,
  PoincareMap, Rows, EdgePairEvaluation, LevelIdeles. It never reaches LongForms
  [V].
- Unblocked, the single path is
  `finrank_targetForms_ne_zero` (SpanningTheorem.lean:307-308)
  → `twistFactor_ne_zero` (GluingMaps.lean:1084-1088)
  → LiftVolumeHeight.lean:207, 217, 554, 729
  → LongForms.lean:139 → `integral_forms_long` (LongForms.lean:214-217) [V].
- `D.filling` is named only in FillingData, FrameMass, FillingAdmissible,
  SeriesPeriod, SpanningTheorem [V, grep].

## 3. Claim 3: t-invariance and |det t| = 1 are not needed. HOLDS

- Body of `integral_forms_long` (LongForms.lean:214-250) uses
  `exists_hasSmallRatios_heightLe_liftDeterminant_div`,
  `exists_span_isAuxiliaryForm_eq_top`, `volume_targetLattice`,
  `TwistedLattice.covolume_add_index_nonneg`, `injective_lift_targetLattice`,
  `le_of_hasLogBound` [V]. Every one is a statement about a single `D`.
- The twisted lattice lives on `Y_m`: `Space`, `lattice`, `Coord`, `gramMatrix`
  of `targetLattice` are level forms and value metrics on `D.Y D.m`, `lift :=
  D.Θ`, and `volume_targetLattice` is `rfl` to `D.chainDeterminant`
  [V, New/Reduction/IntegralTargetForms.lean:64-83, 108-109]. IndexLe and
  CovolumeLe are stated on this object [V]. No frame of `Y_0` enters.
- There is no lemma comparing an object of `D` with the same object of a second
  datum, so no invariance under `t` and no `det t` can be consumed [V: no such
  statement in the closure; [R] that none hides behind typeclass search].
- `EqualMultiplicities` is generic in its two spaces and needs `HasGap`
  instances only [V, EqualMultiplicities.lean:144, 270-275, 335-342, 406-409].

## 4. Claim 4: statement unchanged; conditions (i)-(iii) not new. PARTLY

Hypotheses are those of `Data P` plus `HasLogBound`; nothing added [V].

Conditions are not new, but F19 describes two of them wrongly.

**(i) twisted existential.** Fine. `exists_orthonormal_Ô` needs only
`[IsCMField E] [HasPrimitiveRoot5040 E]` [V, Lib/Adelic/Witt/WittTheorem.lean:
343-353]; E' = H̃·K(ζ_{q₁}) has both [R, from RB1C-FRAMES.md]. Listed in
RB1C §3.1 and F17 item (b) [V].

**(iii) "non-frame inputs ... instance-level inputs to generic lemmas, ported in
F7, R3, R4, R5 and RP-ROUTE-B".** This is the weak point.

- The proof path of Theorem C contains a non-generic use of the base field:
  `integral_forms_long` ← `exists_hasSmallRatios_heightLe_liftDeterminant_div`
  (LongForms.lean:139) ← `exists_isRegularFamily` (FitTwistsExist.lean:517)
  ← `exists_mFoldTwist_hasDenominatorsLe` (FitTwistsExist.lean:475) ← ... ←
  `oddClassBound := (exists_length_shaOdd_le D.cyclotomicConductor D.t D.E
  D.algebraMap_mem_cycloField).choose` (TraceRelations.lean:74-75) [V].
  `D.algebraMap_mem_cycloField` says E lies in a cyclotomic field. That is false
  for E' [V, MISREADING-AUDIT.md row "Odd Ш: BREAKS; replaced on paper at ℓ = 2
  only"]. It is used again at DenominatorBound.lean:80 and :359 [V].
- So this input is a replaced theorem, not an instance. The replacement is in
  L9-ATTACK-2.md (ℓ = 2; conditional on Dasgupta-Kakde-Silliman-Wang Thm 2.4, a
  preprint, and Deligne-Ribet) and L9-ODD-ELL.md (odd ℓ; conditional on
  Gambheera-Popescu Thm 7.16) [V]. Both L9 reviews say CORRECT, conditional [V].
  None of F7, R3, R4, RP-ROUTE-B carries it [V, grep for `oddClassBound`,
  `shaOdd`, `mem_cycloField`]. R5-UNLISTED-USES.md lists C1-C6 with C2 and C3
  needing new inputs, and says at l.123-124 that the Step-9 gap is "not
  re-analysed" [V].
- `deltaE` consumers: `infinitePlace_apply_deltaE` and
  `prod_deltaE_eq_rootDiscr_pow` reach Theorem C by routes that do not pass
  through targetDim [V, closure]. They are treated in F21-DELTAE-CONSUMERS.md
  and R8-PRIME-DECOMPOSITION.md [V]. F19 cites neither. (`hasLogBound_deltaE`
  and `v_gradingY_genericConst_eq_ideleA_mul_star` do not reach C [V].)

Consequence: Theorem C' is conditional on unformalised published/preprint
theorems, not only on porting. F19's "CLOSED, conditionally" is defensible only
if (iii) says this.

**(ii) `filling_fits'` and the near-isometry of Theorem B'.**

- `finrank_targetForms_ne_zero :=
  (D.isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos
  D.lt_of_hasLogBound).ne'` [V, SpanningTheorem.lean:307-308]. The near-isometry
  (SpanningTheorem.lean:257-264) uses `bad_types_rare` (l.244) and
  `hasAmplitudeBlocks_scaledPoincare.isNearIsometry_piTensorElem_comp`
  (Moments.lean:1230), which rests on `hilbertSchmidtNorm_sub_one_sq_le`
  (Moments.lean:480) and `hilbertSchmidtNorm_one_sub_piTensorElem_comp_sq_le`
  (Moments.lean:1187) under `[S.IsAdmissible]` [V].
- None of those five names occurs in any method note other than F19
  [V, grep of grh/method]. F10-CHAIN-STATEMENTS.md l.196-262 names the chain
  through SpanningTheorem l.270 and Moments l.567 only [V].
- By the closure these are frame-free once `filling.IsAdmissible'` holds, so I
  expect no obstruction [R]. But they are obligations of Theorem B' that no note
  lists, and F19 leans on them.

## 5. Fixes

- **F1.** §6(iii) and §3 item 8: drop "instance-level". Cite L9-ATTACK-2,
  L9-ODD-ELL, R5 C1-C6, F21, R8 in place of F7/R3/R4/RP-ROUTE-B for the
  cyclotomic and deltaE inputs. State that Theorem C' is conditional on DKSW
  Thm 2.4 (preprint), Deligne-Ribet, Gambheera-Popescu Thm 7.16 and on R5 C2/C3,
  and that R5 leaves Step 9 un-reanalysed.
- **F2.** §4 and §6(ii): name SpanningTheorem.lean:244 and :257 and
  Moments.lean:480, :1187, :1230 as Theorem B' obligations, and say that F10 does
  not list them.
- **F3.** S5's list of `spaceY` occurrences is scoped to Determinant, OneLift,
  Congruences, Reduction. Add the in-cone occurrences it omits:
  UpperBound/Objects/{Rows, RowChain, PoincareMap},
  UpperBound/Size/ArchimedeanSize.lean:471-527,
  Seesaw/EdgePairEvaluation.lean:1144-1159, Seesaw/LevelIdeles,
  EqualMultiplicities.lean:408, and the `gridSpace` definition at
  PathData.lean:152-158 [V, all harmless by §1-2]. S4's table should add
  PoincareMap (`besselPeriod` l.155, `poincareAt` l.188; consumed only by
  SeriesPeriod) and `gradingY` itself: it reads `spaceY_gram_eq` and
  `genericConst := -(j * (D.M * P.deltaE D.towerExp))⁻¹`
  [V, EdgePairEvaluation.lean:1144-1153], so its constant changes to c' under
  Route B, and it reaches C only via targetDim.
- **F4.** Cone size is 270 `New.` modules, not 269 [V]. The header's "nothing
  else of the frames changes" should name the two things that do: the `gradingY`
  constant and the Filling lattice basis.

## 6. What I did not check

- Compilation of the source at this commit [R].
- The mathematics of L9-ATTACK-2 / L9-ODD-ELL and of R5 C2/C3; I only checked
  that Theorem C depends on them.
- Lemma T and the Codex fixes in F17/RB1C beyond reading them; the twisted
  existential's proof is taken from those notes [R].
- Typeclass-only dependencies on the frame (none found by attribute and instance
  grep; not excluded by elaboration).

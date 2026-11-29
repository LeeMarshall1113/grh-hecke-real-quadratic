# F19: `integral_forms_long′` (Theorem C, ported to Route B)

Source: lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207. I read the local clone
(`git rev-parse HEAD` matches) and executed nothing from it. My own grep scripts ran with `python -I`
locally.
Labels: [V] = read in the clone this session; [R] = recalled or derived, not read.
Written 2026-11-28 (Sat), 7:37 pm EST.

Notation: as in F17. t = T₀, T_j = string torus on Y_j, L = gradedLatticeBasis, and xFin′_j = L·T_j·k.
The port changes `spaceY j` for j < m and nothing else of the frames.

---------------------------------------------------------------------------------------------

## Verdict up front

**CLOSED, conditionally.** There is no failing line. The conditions are listed in §6. The proof does
not use the two "weakest links" of F17, and I withdraw both (§5).

The closing argument is structural (§2), not a body-by-body comparison. The source exposes the frame
of `spaceY j` only through one lemma, `exists_spaceY_xFin_eq`. In the import cone of `LongForms`,
the only route from that lemma to Theorem C is one statement: `finrank_targetForms_ne_zero`
(targetDim ≠ 0). That statement is the first conjunct of Theorem B (`enough_forms`), which
`star_inequality` needs anyway. Everything else in Theorem C is literally frame-blind. It holds for
the twisted spaces with the same proof.

---------------------------------------------------------------------------------------------

## 1. The exact source statement [V] (LongForms.lean l.208-217)

```
theorem integral_forms_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 3 * (D.f * D.a * D.logB ^ 4)) ≤ c + 2 * δ
```

The variables are `{P : Parameters} {D : Data P}` (l.35). There are no other hypotheses. Consumer
[V] (MainInequality, file l.132-134):
`h_long : D.targetDim * (D.mainAmount - 3 * loss) ≤ n * logNormSq + 2 * (D.targetDim * indexPerDim)
:= integral_forms_long h_indep h_many h_index h_cov`. Here h_index comes from
`indexLe_normalizedPoincare` (A(b)) and h_cov from `covolumeLe_of_normSqAt_le` with
`normSqAt_targetLattice`.

The objects, as defined in the source:
- `targetForms` = `goodForms (spaceY 0)` (Rows l.296) [V].
- `targetDim` = its finrank (Rows l.300) [V].
- `targetLattice` (IntegralTargetForms l.64-83) [V]:
  - Space ϑ: LevelForm on **Y_m** for `lastResidueLevel ϑ`;
  - lift: `D.Θ` = `lowerChainAtLevel ϑ ∘ subtype` (NormOfChain l.95-98) [V];
  - IsAllowed l ϑ: `l.Coprime ϑ.normQ`;
  - lattice: `integralForms ι.place` **on Y_m**;
  - Coord and gramMatrix: `valueCoord` and `valueMetric` **on Y_m**.
- `volume_targetLattice`: `volume ϑ = chainDeterminant ϑ`, by rfl (l.108) [V].
- `chainDeterminant ϑ = ((D.Θ ϑ).normDet)^2` (NormOfChain l.103) [V].
- `liftDeterminant ϑ j = ((goodLift (ϑ.pow j) j).normDet)^2` (l.73). Here `goodLift` = singleLift on
  `goodForms (spaceW j)`, going W_j → V_j (FitTwists l.108-110) [V].

### Ported statement

It is the same text with D replaced by the Route-B data D′. `spaceY′ j` is the `choose` of the
twisted existential (§2). E = H̃·K(ζ_{q₁}), and `filling′` has lattice basis besselLatticeBasis·t.
No hypothesis changes, and none is added.

---------------------------------------------------------------------------------------------

## 2. The structural argument (the actual proof of closure)

**(S1)** [V] Rows l.244-267: `spaceY j := (exists_space_isStd_of_le_and_gram_eq_of_lt j).choose`.
Only three lemmas read its `choose_spec`, and grep finds no other `choose_spec`, unfold or delta of
`spaceY` anywhere in `grh/src`:
- `isStd_spaceY_of_le` (l.248), for j ≥ m;
- `spaceY_gram_eq` (l.254), J = gradedGram;
- `exists_spaceY_xFin_eq` (l.261), xFin = L·k.

`delta%` at Rows l.378 is the elaborator notation for `vacuumDatum`; it does not unfold `spaceY`. Any
other fact about `spaceY j` is either a theorem about an arbitrary `Space`, or it is derived from
these three lemmas.

**(S2)** [R, from RB1C §3.1 and F17 (b)] In the port the existential keeps its first two conjuncts
verbatim:
- j ≥ m: T_j = 1 and `signedSpace`;
- J: Lemma T(3), (LT)ᴴJ(LT) = LᴴJL.

The third conjunct becomes xFin′ = L·T_j·k, with the same l and k′. So `isStd_spaceY_of_le′` and
`spaceY_gram_eq′` are unchanged statements, and only `exists_spaceY_xFin_eq` changes.

**(S3)** [V, grep over all of `grh/src`] The direct users of `exists_spaceY_xFin_eq` are:
- `filling_fits` (FillingAdmissible l.58-102);
- `spansLattice_gradingY` (LevelIdeles l.125-134).

There are no others. `spansLattice_gradingY` is used only by Cut l.192, GoodDatum l.177-194 and
UnfoldingStages l.578/1051/1126/1158. None of these files is in the import cone of `LongForms`.

**(S4)** [V, script over the 269-file import cone of `New.Determinant.Twist.LongForms`] I checked
every declaration of FillingAdmissible, SeriesPeriod, SpanningTheorem, LevelIdeles, FrameMass and
FillingData. These are the files that consume `filling_fits` or `spansLattice_gradingY`, or sit
upstream of FillingAdmissible. Their uses in the cone outside the Spanning subtree are exactly:

| declaration | used in | frame-dependent? |
|---|---|---|
| `finrank_targetForms_ne_zero` (SpanningTheorem l.307-308) | GluingMaps l.1087 (`twistFactor_ne_zero`) → LiftVolumeHeight l.212, 219, 556, 561, 570 | **yes**: `isNearIsometry_e₀_comp_scaledPoincare` (l.257) → `scaledPoincare` → SeriesPeriod `poincare` → `filling_fits` |
| `decreasingPosition_paramW` (SpanningTheorem l.61-64) | RowsFromEigensystems | no: a parameter count (body [V]) |
| `goodProjTranslate` (FillingAdmissible l.132-136) | LongForms l.92-101, ArchimedeanSize | no: `|𝖦|·e₀∘(s·)`, a definition with no frame (body [V]) |
| `chosenLevel_inf_trivialOn_le` (LevelIdeles l.140-153) | GridFirstColumns | no: generic in `n`, uses only `mem_levelOf` (body [V]) |

Notes on the check:
- The script also flagged `N_le_pow`, `pow_sub_one_pos` and `scaledSiegelConst_le`. Those hits are name
  collisions inside Spanning files. FrameMass and FillingData are imported only by FillingAdmissible
  in this cone [V].
- `D.filling` is mentioned only in FillingData, FrameMass, FillingAdmissible, SeriesPeriod and
  SpanningTheorem [V grep]. So the anonymous `instance : D.filling.IsAdmissible` (FillingAdmissible
  l.743) is not reachable from a Determinant, OneLift, Congruences or Reduction file except through
  these.
- No @[simp], @[grind] or @[aesop] attribute sits on any of the frame lemmas [V].

**(S5)** [V grep] Within Determinant/*, OneLift/*, Congruences/FitTwistsExist, Reduction/Lattices/*
and IntegralTargetForms, none of these identifiers occurs:
- `xFin`, `latticeBasis`, `gradedLatticeBasis`, `SpansLattice` / `spansLattice*`;
- `exists_spaceY_xFin_eq`, `ideleA`, `piNIdele`, `latticeScale`;
- `inclXFin*`, `ratCoordMatrix*`.

`spaceY` occurs only as an abstract `Space`, in DeepLevelVanishing, FirstPath, PathData, SpanningForms,
ChainNorms, NormOfChain and LongForms. LastPath l.545 uses `isStd_spaceY_last`, which is unchanged.

**(S6)** [V grep] `grh/src` has no `sorry` (the `admit` hits are docstrings) and no `axiom` declaration.
[R] I did not compile the clone. That the source builds is recalled, not checked.

**Conclusion of §2.** Refactor the source by changing the third conjunct of
`exists_space_isStd_of_le_and_gram_eq_of_lt`. Within the cone of Theorem C, the proofs that stop
compiling are exactly:
- `filling_fits`, which needs F17 (b) B.4;
- `spansLattice_gradingY`, which is outside the cone;
- `finrank_targetForms_ne_zero`, but only through the near-isometry, which is Theorem B′.

Every other body, including all of those F17 listed as unread, is proved for an arbitrary `Space` at
these positions. It therefore carries with no change, provided its non-frame inputs (E, WeilData,
Selmer) hold for D′, which §6(iii) assigns elsewhere.

---------------------------------------------------------------------------------------------

## 3. The bodies F17 listed as unread, one by one

For each body: what it reads, and whether it touches the lattice at supp τ. "Ported statement" means
what changes besides D ↦ D′.

1. **`exists_span_short_lifts_eq_top`** (SpanningForms l.765-794) [V].
   - Inputs: `exists_lowerChain_integral_and_weylNormSq_le` (body l.700-731 [V]) and
     `span_isShort_eq_top_gridLevelForms` (l.737-757 [V]).
   - Integrality is read on Y_m, at the primes l ∤ ϑ.normQ, through `integralForms` and
     `weylGauge_le_one_of_integralAbove`.
   - Spanning goes through the restriction r from `gridLevelForms` on Ỹ^m_0. That is a `signedSpace`
     (PathData l.154-158 [V]), so its frame is standard.
   - Y₀ enters as the abstract Space in `IsFlatRestriction` (FirstPath l.327-333 [V]), via
     Ỹ^0_0 = `(spaceY 0).sum (signedSpace 1)` (PathData l.154), with a generic sum frame.
   - `exists_eq_zero_of_orthogonal_gridLevelForms` (DeepLevelVanishing l.694-768 [V]) applies the
     generic `Exchange.exists_forall_eq_zero_of_petersson_restrict_eq_zero`. Its hypotheses are
     signs, gaps and sizes only.
   - Touches supp τ: **no**. Ported statement: **unchanged**.
2. **`heightLe_liftDeterminant_ratio`** (LiftVolumeHeight l.721-779) [V].
   - The first step rewrites `targetDim` as `finrank (goodForms (spaceW j))` (l.737).
   - After that, every object lives on W_j, V_j and V°: comparisonOp, liftCompression,
     heckeValueProd, the denominators β.
   - `twistFactor_ne_zero` (GluingMaps l.1084-1088 [V]) is the one frame-sensitive leaf, through
     `finrank_targetForms_ne_zero`.
   - Touches supp τ: **only through targetDim ≠ 0** (§4). Ported statement: **unchanged**.
3. **`exists_adjoint_singleLift_comp_eq`** (AdjointThetaLift l.1015-1022) [V].
   - The statement concerns `singleLift ϑ j` on `principalForms (spaceW j)` and `rallisOperator ϑ j
     (spaceW j)`.
   - The file never mentions `spaceY` [V grep]; `card (D.Y 1)` is an index cardinality.
   - Touches supp τ: **no**. Ported statement: **unchanged**, and literally the same lemma.
4. **Rallis inner product formula.** The pieces:
   - `rallisOperator` and `hasSum_inner_rallisOperator` (AdjointThetaLift l.816-833 [V]) are stated
     for an arbitrary `V : Space D.E D.RowIndex s`.
   - `det_rallisOnGood_eq` (EqualMultiplicities l.335-342 [V]) holds for arbitrary V, V′ (section
     variables at l.144 [V]), through `exists_hecke_eq_rallisOperator` (l.300-315) and
     `det_heckeOnGood_eq`.
   - `targetDim_eq_finrank_goodForms_spaceW` (l.406-409 [V]) is `trace_heckeOnGood_eq (spaceY 0)
     (spaceW j) 1`, for arbitrary Spaces (l.270-275 [V]).
   - Touches supp τ: **no**. Ported statement: **unchanged**.
   - Bonus [V/R]: spaceW j does not depend on spaceY, so **targetDim′ = finrank goodForms(W_j)** is
     literally the same number as before the twist.
5. **`exists_isTriangle`, TriangleLifts, `weightedChain`.** The pieces:
   - `exists_isTriangle` (ChainNorms l.590-700 [V]) builds the triangle from generic edge lemmas:
     `exists_isLeftPair`, `IsEdgeFamily.exists_inner_modLift_eq_inner_modTransposedLift`,
     `exists_triangleLift_triangleTransposedLift_comm` and `exists_hasSum_inner_triangleFirstLift`.
   - These act on `gridSpace i z 0 n`, which for i = 0, z = false is `spaceY n`.
   - TriangleLifts mentions only `gridSpace`. It has no IsStd, gram or spaceY [V grep l.1-658;
     declarations listed].
   - The datum `pointDatum (triangleModulus z ϑ).ResidueRing` is in frame coordinates. As in RB1C
     §3b, its rational meaning moves at Q ∩ supp τ, but nothing reads that meaning.
   - `weightedChain` (TriangleNorms l.184) is an abbrev on abstract F.
   - `inner_lowerChainAtLevel` (ChainNorms l.771-791 [V]) uses `isHCParam_paramY` and
     `inner_eq_petersson` on spaceY m.
   - `exists_stdLevelIndex_lastLevel_eq` (l.720-768 [V]) counts finite groups of residue rings.
   - Touches supp τ: **no**. Ported statement: **unchanged**.
6. **`goodProjTranslate`** (FillingAdmissible l.132-136 [V]). Its lemmas are
   `goodProjTranslate_mem_integralForms` and `normSqAt_goodProjTranslate_le` (ArchimedeanSize
   l.497-563 [V]). They work on Y_m through `lowerChain_principalRep` and `firstBlockLift`. Level
   classes are counted by `card_stdClasses_le_exp` for `principalLevel_le_levelOf`.
   - Touches supp τ: **no**. Ported statement: **unchanged**.
7. **TwistedLattice.** `structure TwistedLattice` (l.109-137), `integralVectors` and `IndexLe`
   (l.144-166), `CovolumeLe` (l.275-276), and the signature of `covolume_add_index_nonneg`
   (l.477-488) [V]. All are abstract in (V, T). Index and covolume are measured in the
   `lattice`/`gramMatrix` of `targetLattice`, which live on Y_m.
   - Touches supp τ: **no**. Ported statement: **unchanged**.
8. **FitTwists / HasSmallRatios / IsRegularFamily** (FitTwists l.199-233 [V]) are about L-value
   ratios, `normQ` and denominators of `goodLift` on W_j. `exists_isRegularFamily`
   (FitTwistsExist) has no `spaceY` [V grep]; it uses `IsAuxTwist (badPlaces D ℓ) ϑ.Q` (l.384 [V]).
   - Touches supp τ: **no**.
   - This item is E-dependent: Selmer, the twisting theorem and badPlaces for the new E. It is ported
     elsewhere and **not audited here**.

**levelY, lastLevel, twistModulus, lastResidueLevel.** None of these mentions a Space:
- `levelY` (Rows l.359) = `levelOf (levelPlaces ϑ).placeAt ⊥` on `Gf D.E (D.Y j)`;
- `twistModulus` (Rows l.109) is an ideal of 𝒪_E;
- `lastResidueLevel` and `lastLevel` (RowChain l.128-168) are subgroups of GL over residue fields
  and of `Gf D.E (D.Y m)`.

[V] They are frame-coordinate objects. Their adelic meaning moves with the frame at supp τ, and no
body in the cone reads that meaning. This answers the open point in F17 A.4. No body uses that Q is
coprime to supp τ. The coprimality conditions in the cone concern the chosen places and M·N only:
`levelPlaces.apart` and `normQ_mem_and_notMem_of_mem_Q` (Rows l.75-105 [V]).

---------------------------------------------------------------------------------------------

## 4. The one frame-sensitive input: targetDim′ > 0

- [V] `twistFactor_ne_zero` (GluingMaps l.1087) uses `finrank_targetForms_ne_zero`.
- That lemma is `isNearIsometry_e₀_comp_scaledPoincare.finrank_range_pos` (SpanningTheorem l.308).
- That theorem rests on `scaledPoincare`, SeriesPeriod `poincare` and `D.filling_fits`.
- [V] It is the same fact as `targetDim_pos` (ShortAndEnough l.403), which is the first conjunct of
  `enough_forms` (l.448-453), consumed at MainInequality l.92.

So the port of Theorem C adds no obligation beyond Theorem B′. It needs:
- `filling_fits′` (F17 (b) B.4, CLOSED there);
- the twisted `IsAdmissible` fields (RB1C §3.2);
- the near-isometry of the twisted Poincaré map.

That near-isometry is Theorem B′ and is not proved here.

Hostile note: there is a cheaper route, but it does not escape B′. By §3 item 4,
targetDim′ = finrank goodForms(W_j), which is independent of the twist. But the source proves
goodForms(W_j) ≠ 0 only through targetDim ≠ 0, i.e. through a fitting Y₀. In Route B the untwisted
filling does not fit, which is why the twist exists, so B′ is needed either way.

---------------------------------------------------------------------------------------------

## 5. The two weakest links of F17

**(1) "targetLattice and the chain determinants are t-invariant"**

The claim is partly true, and the part that is false is never used:
- **True and literal** [V], by IntegralTargetForms l.64-83 with Y_m standard (Rows l.270): Space ϑ,
  lattice, IsAllowed, Coord and gramMatrix of `targetLattice` are unchanged.
- **True and literal** [V]: `liftDeterminant` (NormOfChain l.73, W_j → V_j) is unchanged.
- **True**: `targetDim` is unchanged (§3 item 4).
- **Not shown, and not needed**: `lift = Θ′` and `chainDeterminant′ = det(Θ′*Θ′)` (l.103). The proof
  never compares Θ′ with Θ.
  - It uses only the factorisation `exists_chainDeterminant_one_div_eq` (LongForms l.162-172 [V]).
    That comes from `exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` (NormOfChain l.243-278
    [V]), which is generic.
  - The integer e it produces may differ between D and D′. This is harmless:
    `heightLe_inv_rpow_mul_prod_quotientRatio` and `_turnRatio` (LongForms l.108-115) hold for
    every e.

F17 A.3(2) derived the invariance from "the Gram of the twisted lattice equals the untwisted one".
That derivation was wrong: chainDeterminant is not a function of the Gram of 𝖬_0. **Withdrawn**,
and replaced by §2.

**(2) "|det t| has norm 1"**

- [R] It is true. Use n_{s−1−b} = −n_b (I rechecked this for both parities of s) and n = 0 at the
  middle. Then det T_j = (τ̄/τ)^e with e = Σ_{2b<s} n_b, and |τ̄| = |τ|. Under τ̄ = τ, det T_j = 1.
- **Not used.** [V grep over all of `grh/src`] Neither `det … xFin` nor `det … latticeBasis` occurs.
  The only hit, SiegelLemma l.184, is a generic `sublatticeBasis`.
- `IndexLe` and `CovolumeLe` are measured on Y_m (§3 item 7). No index of 𝖬′_0 against 𝖬_0 enters
  Theorem C.
- F17 A.3(3) said the index of the twisted lattice is unchanged. It concerned an object that the
  statement never mentions. **Withdrawn as a dependency.**

Side remark, harmless: RB1C §0 says the odd-s middle index lies in the second half. With s = 2r+1
and b = r, we have 2b = 2r < s, so it lies in the first half. The weight is τ^0 = 1 either way.

---------------------------------------------------------------------------------------------

## 6. Conditions of CLOSED (none is new to this file)

- (i) The twisted existential `exists_space_isStd_of_le_and_gram_eq_of_lt′`: RB1C §3.1, F17 (b).
  [R here]
- (ii) `filling_fits′` and the near-isometry of Theorem B′, for targetDim′ > 0 (§4). This is the
  same fact `enough_forms′` must supply to `star_inequality`.
- (iii) The non-frame inputs for E = H̃·K(ζ_{q₁}) and the Route-B field data. These are:
  - `exists_isRegularFamily`, i.e. Selmer and the twisting theorem;
  - the WeilData instance, and the `deltaE` uses in Derivatives/Field/{WeilData, PrimeDecomposition,
    ChosenPlaces} and Derivatives/Vacuum/ShortVectors, which grep finds in the cone;
  - `HasLogBound` scalars.

  All are instance-level inputs to generic lemmas, ported in F7, R3, R4 and R5 and RP-ROUTE-B, and
  **not audited here**.

Outside Theorem C, and not affected by this verdict: the hypothesis h_index that MainInequality
feeds in is A(b) `indexLe_normalizedPoincare′`. F12 §2.3 records it as an open GAP at l | N𝔞.
CLOSED here means that Theorem C′ proves its conclusion from whatever h_index and h_cov it is given.

## 7. Hostile list: how this could still be wrong

- **No compile.** §2 is a refactoring claim checked by grep, not by `lake build`. A use that my
  regexes miss would break it. Such a use could come through notation, a macro, or a tactic that
  finds `exists_spaceY_xFin_eq` without naming it; no such attribute exists [V]. The cheapest decisive
  test is to edit the third conjunct in a trusted copy and build. That was not run, because the
  brief forbids executing the clone.
- **Cone = import cone.** I traced the imports of LongForms (269 files), not the elaborated proof
  term. That over-approximates the dependencies, which is the safe direction for "no other use".
- **Not read line by line** (they were covered by grep and §2, not read):
  - the TriangleLifts body l.327-658;
  - Exchange/*, GridPaths, GridFirstColumns, LastPath, Turns, DiagonalTurns and Moduli
    (`quotientRatio`, `turnRatio`);
  - GluingMaps, except l.1084-1088;
  - the body of `covolume_add_index_nonneg` (signature read);
  - the body of FitTwistsExist;
  - SeriesPeriod and the Spanning subtree under `isNearIsometry`.
- **Trust in the source.** Generic lemmas over an arbitrary `Space` were taken as true because the
  source is sorry-free and axiom-free [V grep] and is assumed to compile [R]. If the source itself
  were wrong, every port inherits that.

## Summary

| item | verdict |
|---|---|
| statement of `integral_forms_long′` | verbatim for D′ (LongForms l.214-217) |
| bodies listed by F17 A.4 | all frame-blind; ported statements unchanged (§3) |
| frame-sensitive input | only targetDim′ > 0 = `enough_forms′`.1, through `filling_fits′` (§4) |
| F17 weak link (1), t-invariance | not needed; partly literally true (Y_m side, liftDeterminant, targetDim), and Θ′ is never compared with Θ |
| F17 weak link (2), \|det t\| = 1 | true but unused anywhere in `grh/src` |
| **Theorem C′** | **CLOSED**, conditional on §6 (i)-(iii); no failing line |

## Corrections after Fable review (F19-REVIEW-FABLE.md, 11-28)

The review independently re-checked Claims 1-3 with its own import-cone parser. They hold, and no line fails.
These corrections fix citations and scope only.

1. **(iii) is not "instance-level".** Theorem C's proof runs through `oddClassBound` (TraceRelations:74-75),
   `exists_length_shaOdd_le … D.algebraMap_mem_cycloField`, and DenominatorBound:80 and :359. These use
   E ⊂ a cyclotomic field, which is false for E′. Their replacement is Theorem A of the paper
   (L9-ATTACK-2, L9-ODD-ELL). That rests on DKSW Thm 2.4 (preprint), Deligne-Ribet and
   Gambheera-Popescu Thm 7.16, together with R5 changes C1-C6. C2 and C3 need new inputs: C3 is
   supplied by (PW-H̃) in (I)5, and C2 is the compositum change. Theorem C′ is therefore conditional on
   those cited results, as PAPER's (I) already states. The deltaE consumers that reach C are in F21 and R8.
   Read these citations in place of F7, R3, R4 and RP-ROUTE-B.
2. **(ii): targetDim′ > 0** also passes through SpanningTheorem.lean:244 and :257 and
   Moments.lean:480, :1187 and :1230. These lines do not depend on the frame (by the closure argument),
   so they fall under (I)7. F10 did not list them.
3. **Inventory.** These in-cone `spaceY` occurrences were missing, and all are harmless by §1-2:
   - UpperBound/Objects/{Rows, RowChain, PoincareMap};
   - ArchimedeanSize:471-527;
   - EdgePairEvaluation:1144-1159;
   - LevelIdeles;
   - EqualMultiplicities:408;
   - `gridSpace` (PathData:152-158).

   `gradingY` reads `genericConst` (EdgePairEvaluation:1144-1153), so under Route B its constant
   becomes c′; it reaches C only through targetDim.
4. **Header.** The cone has 270 `New.` modules, not 269. Two things about the frames do change: the
   `gradingY` constant and the Filling lattice basis.


## Corrections after Codex review (docs/peer/CODEX-F19-*-REVIEW-2026-11-28.md, triaged in F26)


**N-F19-1 (§6, last paragraph, replaced).** The closure argument of §2 covers Theorem C only.
- In `star_inequality` (MainInequality l.87-134), filling_fits′ also enters in two ways:
  - through enough_forms′: `targetDim_pos` (ShortAndEnough l.403) and `enough_forms`
    (l.448-453), consumed at MainInequality l.91-95;
  - through the Poincaré map: `poincare = filling_fits.poincareMap ∘ sourceFormCoords`
    (SeriesPeriod l.743-751), used by normalizedPoincare (ShortAndEnough l.170-185).
- spansLattice_gradingY′ enters through the seesaw identity, which span_short′ and indexLe′ use
  (ShortAndEnough l.217-225, 265-281, 312-336).
- Those paths are covered by F17 (b), F23 and F16 with its corrections.
- The h_index fed to Theorem C is indexLe_normalizedPoincare′, which is closed on paper in F16 + F23.
  F12 §2.3's GAP at l | N𝔞 is withdrawn (F16 §2.4, F23).
- (S3)'s "none of these files is in the import cone of LongForms" is a statement about Theorem C
  alone.

**N-F19-2 (the Filling lattice basis; adds to corr. 4).** Setup l.329-334 defines both objects
from the Bessel basis:
- `latticeBasis := besselLatticeBasis 𝔰 S.piN`;
- `toLatticeBasis := (U.conj (besselLatticeBasis 𝔰 S.piN) (gram_besselLatticeBasis …)).symm`.

The port must redefine both together, as besselLatticeBasis·t:
- toLatticeBasis uses `U.conj (besselLatticeBasis·t)`.
- The gram proof is gram_besselLatticeBasis composed with the unitarity of
  t = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}). Unitarity holds because conj(a^{ϱ−i})·ā^{−(ϱ−i)} = 1 on each
  pair (e_i, e*_i).
- Changing `latticeBasis` alone leaves toLatticeBasis, and with it `simpleRootSum_adelicToFin`
  (F24 §2), untwisted.

Other source sites name `besselLatticeBasis` directly in `simp` sets or `mulVec` statements. Each
must be checked for whether it means the twisted S.latticeBasis′:
- FiberMeasures l.145-220;
- StandardLevel l.61-97;
- GlobalToLocal l.94, 110, 159, 463;
- SiegelTopBound l.355-408;
- BorderedDeterminant l.197;
- BesselLevelStructure l.72.

F24 §3 P3 covers only the Packing site. None of these is in Theorem C's cone (F19 §2), so the
verdict of F19 is unaffected. They belong to the Spanning port (F24).

---------------------------------------------------------------------------------------------

# RB1c: twisted frames on the seesaw side (items R-a, R-b of RB1 §R.6)

2026-11-28. Paper level, read-only, nothing Lean-checked. Sources: lsernau/grh-lean, grh/src (local
copy plus `New/Spanning/Unfolding/Setup.lean` fetched with `gh api`).

## Verdict: CLOSED for R-a and R-b, with one correction to RB1 Lemma 0 and one input from R-c

- **R-a CLOSED.** The twisted `SpansLattice′` gives the same `powerIdele` membership criteria in
  𝔢′-coordinates as the old one. `map_stringMapFin_latticePlus` for consecutive twisted frames is the
  old proof verbatim. τ cancels **inside each Y_k separately**, against the global c′ in 𝔢′^b. It does
  not cancel between Y_k and Y_{k+1}. The odd-string glue and the last double lift are untouched.
- **R-b CLOSED.** `exists_space_isStd_of_le_and_gram_eq_of_lt` goes through with L·T_j. It uses the
  **same** orthonormalising l and the **same** chosen-place correction k. The twisted filling
  S′ (latticeBasis·t) satisfies `Fits.exists_point_eq` with the same γ. Every hypothesis can be met.
- **Correction (not a break).** RB1 Lemma 0 assumes τ̄ = τ. This is not needed, and it may not be
  realisable:
  - The problem case is a place w = w̄ of supp 𝔞 that is ramified in E/K with v_w(𝔞) odd. There no
    τ_w ∈ K_w has that valuation. I did not check whether such a w occurs; that belongs to RP-ROUTE-B §0.
  - Use the split weights of §1 instead. They are J-unitary for **any** τ with 𝔞 = 𝔞̄, and 𝔞 = 𝔞̄
    holds automatically because ϖ̄′ = −ϖ′.
  - The price is det T = (τ̄/τ)^e, a norm-one idele rather than 1. No consumer of det xFin exists
    (grep `det.*xFin`: no hits). RB1 §R withdrew both earlier uses of det T = 1 (§3.3, §3.6).
- **Input from R-c (not re-proved here):** hc′, which says that for every finite w,
  v(c′_w)·v(τ_w) = v((aā)_w), with c′ = −(jMϖ′)⁻¹.
  - This is LevelIdeles l.86-114 with `differentIdeal_eq_span_deltaE` replaced by
    (ϖ′) = 𝔇·𝔞 and τÔ = 𝔞Ô. The proof line is l.93-97, the only step that touches ϖ.
  - Note that v(τ̄_w) = v(τ_w) follows from 𝔞 = 𝔞̄.

Chosen places. R-a and R-b need **no** disjointness of supp τ from the chosen places. T always sits
outside the integral factor k, and k is the only factor that has to reduce to 1. This is weaker than
RB1 §1 claimed.

## 0. Notation

- Y = Y_k is a grading with a string of length s = 2ϱ+1−k. Here k ≤ 2ϱ+1 and D.m = 2ϱ+2
  (`m_eq_two_mul_varrho_add_two`). The space Y_{2ϱ+1} has s = 0, and Y_m is standard.
- **The exponent n_b.** It is n_b = b − ⌊s/2⌋ if 2b < s, and b − ⌊(s−1)/2⌋ otherwise. This is
  exactly the exponent of `powerCoeff` (StringPowers l.47): 𝔢^b = ε_b c^{n_b} e_b, with ε_b = 1 for
  2b < s and ε_b = −N otherwise. It is also the exponent in `lineIdele_divStar_pow` (StandardLines
  l.91).
- n_{s−1−b} = −n_b. For odd s, n = 0 exactly at the middle index.
- **The string torus.** T_s(τ) = diag(1 on X⊕Unit; w_b on string vector b), with
  **w_b = τ^{−n_b} if 2b < s and w_b = τ̄^{−n_b} otherwise.**
  - Under τ̄ = τ this is RB1's T_k.
  - For odd s the middle index has 2b+1 = s, so it lies in the second half and gets τ̄⁰ = 1.
- **Twisted hypothesis.** `SpansLattice′ Y a π u τ :⇔ ∃ k ∈ intGL ι Ô, V.xFin = gradedLatticeBasis e a π u · T_s(τ) · k`.
- **Twisted line idele.** `lineIdele′ a u τ b := lineIdele a u b · w_b`.

## 1. Lemma T: the facts about T used below

Write L = `gradedLatticeBasis e a π u` (AdmComb l.78) and J = `gradedGram e N`.

1. **T is J-unitary.**
   - The Gram matrix J is 1 on X⊕Unit, has 0 between X⊕Unit and the string, and pairs b with
     s−1−b by 1 (by −N at the middle).
   - The entry (b, s−1−b) of TᴴJT is star(w_b)·w_{s−1−b}. Put b′ = s−1−b with b in the first half.
     Then w_{b′} = τ̄^{−n_{b′}} = τ̄^{n_b} = star(τ^{−n_b})⁻¹ = star(w_b)⁻¹, so the product is 1.
   - At the middle the weight is 1. This holds for every idele τ.
2. **LT = TL.**
   - Even s: L is diagonal.
   - Odd s: the only off-diagonal entry of L is the glue, at (row = middle string vector,
     column = `.inr ()`). Both of those coordinates have weight 1.
   - Hence (TL)_{mid,inr} = 1·L_{mid,inr} = L_{mid,inr}·1 = (LT)_{mid,inr}.
   - So the glue, which joins two weight-zero coordinates, is the only thing to check, and it
     commutes.
3. **(LT)ᴴJ(LT) = LᴴJL.** Since (LT)ᴴ = (TL)ᴴ, the left side is LᴴTᴴJTL = LᴴJL by (1).
4. **T is graded.** It is diagonal in the graded basis and commutes with `stringProj` and with
   `gradeProj d`.
5. **T is 1 on the rows and columns indexed by X⊕Unit and at the middle index.**

## 2. R-a: restated SpansLattice and direct membership formulas

### 2.1 Lattice membership

Under `SpansLattice′` we have V.lattice 1 = LT·Ôⁿ = T·(L·Ôⁿ). By `exists_gradedLatticeBasis_mulVec_eq`,
the coordinates of y in LT are L⁻¹ applied to T⁻¹y. So `mem_lattice_iff` holds with
`lineIdele` replaced by `lineIdele′`:
- y_X ∈ Ô;
- (π̄ if s is odd, else 1)·y_{inr()} ∈ Ô;
- ∀b, (lineIdele′ b)⁻¹ y_b − [b = b.rev]·π⁻¹ y_{inr()} ∈ Ô.

The glue term is unchanged because lineIdele′(mid) = lineIdele(mid) = u.

The following lemmas carry over the same way:
- `isGraded`, by Lemma T(4);
- `mem_latticeMinus_iff`;
- `mem_latticePlus_iff`. Its proof builds z by updating `.inr ()` with π·η, where η is the middle
  coordinate divided by lineIdele′(mid) = u. This is unchanged.
- `mem_lattice_and_stringProj_eq_zero_iff`;
- `exists_pole_…`, `odd_of_…`, `exists_place_generates_…`, `odd_and_exists_place_…`.

None of these lemmas uses the value of `lineIdele`, only that it is a unit and equals u at the middle.

**Codex's point, made explicit.** In the e-basis, line b of Λ′ is lineIdele(b)·w_b·Ô. At a place
with v(τ) ≠ 0 and n_b ≠ 0 this differs from the old line by w_b, so the old `SpansLattice` is
false there. The fix is the restated hypothesis, not a comparison of lattices.

### 2.2 `powerIdele` formulas (replacing `lineIdele_divStar_pow` / `lineIdele_inv_mul_stringSum_mem_iff`)

Take u = divStar a^{⌊(s+2)/2⌋}. By `lineIdele_divStar_pow`,

  lineIdele′ b = powerIdele(a,s,b) · (aā)^{n_b} · w_b.

The coordinate of Y.stringSum t at b is ε_b c′^{n_b} t_b. Hence

  (lineIdele′ b)⁻¹ · ε_b c′^{n_b} t_b = powerIdele(a,s,b)⁻¹ · ε_b · (c′ τ_b / aā)^{n_b} · t_b,

where τ_b = τ if 2b < s and τ_b = τ̄ otherwise.

By hc′ and v(τ̄) = v(τ), the factor (c′τ_b/aā) has valuation 1 at **every** finite place. The proof
of `lineIdele_inv_mul_stringSum_mem_iff` (l.155-173) only compares valuations place by place
(`h_val`, `h_cancel`). It therefore goes through with the `h_val` line read as

  v(c′^{n}·w_b⁻¹) = v((aā)^{n}).

Locally, at a place w, write α = ord_w a, ᾱ = ord_w ā and ν = ord_w N. Then:
- **Λ′⁻ on line i:** ord t_i ≥ (s−i)α − (1+i)ᾱ − [2i ≥ s]·ν;
- **Λ′⁺ on line i:** ord t_i ≥ (s−i)α − (1+i)ᾱ − [2i+1 ≥ s]·ν.

ord_w τ does not appear. These are word for word `stringSum_mem_latticeMinus_iff` /
`stringSum_mem_latticePlus_iff`, with the hypothesis hc replaced by hc′.

### 2.3 `map_stringMapFin_latticePlus` for Y_k → Y_{k+1} (both twisted)

The proof (l.431-469) uses only the following:
- the two stringSum criteria of §2.2, one for Y with length s and one for Y′ with length s−1;
- `exists_stringSum_eq`;
- `stringMapFin_stringSum hconst_eq` (𝔢^i ↦ 𝔢^i, with the **same global** c′ on both sides; `gradingY` uses one constant);
- `powerIdele_eq_mul`, which says a·𝔩_i^{(s−1)} = 𝔩_i^{(s)}.

Each criterion has already absorbed its own τ, so the proof is verbatim. Directly:
- a·Λ′⁻_{k+1} on line i: ord ≥ α + (s−1−i)α − (1+i)ᾱ − [2i ≥ s−1]ν;
- Λ′⁺_k on line i: ord ≥ (s−i)α − (1+i)ᾱ − [2i+1 ≥ s]ν.

These agree, because [2i ≥ s−1] ⇔ [2i+1 ≥ s], for all i ≤ s−2. Line s−1 is killed by sh.

**Why both frames need T, and both need c′.** In e-coordinates sh multiplies line b by
c′^{n_b^{(s)} − n_b^{(s−1)}} (times the ratio of the ε's). The exponents n_b^{(s)} and n_b^{(s−1)}
differ by 0 or 1 depending on b. The τ-factors then compare as follows:
- The image ideal is c′^{Δn}·lineIdele_b·w_b^{(s)}.
- The target ideal is a·lineIdele′_b^{(s−1)}.
- At w their ratio has order −Δn_b·(ord c′ + ord τ) + Δn_b·(α+ᾱ) = 0, by hc′.

So the identity needs three things together: the T-twist on Y_k, the T-twist on Y_{k+1}, and the
global constant c′. With c instead of c′, or with only one side twisted, a factor τ^{±Δn_b} is left
over on half the lines.

### 2.4 Odd-string glue

- **Y_k with s = 2r+1 odd, Y_{k+1} with 2r even.**
  - The middle line r has [2r+1 ≥ s], which is true, so the N⁻¹ appears in Λ⁺.
  - In Y_{k+1}, line r has [2r ≥ 2r], also true. So the N factors match.
  - T has weight 1 at r in Y_k. In Y_{k+1}, line r is twisted by τ̄^{−1}, and that is absorbed by
    §2.2. The glue lives only in Y_k, between two weight-1 coordinates.
- **s = 2r even, s−1 odd.**
  - On line r−1, both [2r−1 ≥ 2r] and [2r−2 ≥ 2r−1] are false.
  - On lines i ≥ r, both conditions are true.
- **Sandwich (`hasLatticeBounds_or_latticeSplitsAt`).** It uses only `odd_and_exists_place_…`
  (middle line, weight 1) and the generic `latticeSplitsAt_of_generates`, so it is unchanged.
- **GluedLevel `exists_inclXFin_sub_one_eq`.**
  - The rows of xFin = LTk at X⊕Unit are rows(L)·T·k, and these equal D·rows(k) by Lemma T(5).
  - `gram_xFin`, which says xFin⁻¹ = xFinᴴJ, holds by construction (§3).

### 2.5 The last double lift Y_{2ϱ} → Y_{2ϱ+1} → Y_m

- Y_{2ϱ} has s = 1: n_0 = 0, so T = 1.
- Y_{2ϱ+1} has s = 0, so T = 1.
- Y_m is standard (`isStd_spaceY_last`).
- The step Y_{2ϱ} → Y_{2ϱ+1} of `map_stringMapFin_latticePlus_gradingY` is trivial, since Λ⁻ = 0.
- `liftsNeighbours_lastDoubleLift` and `matchesDenominators_lastDoubleLift` (AdmEval l.730-804),
  and h_one in GoodDatum l.186, are unchanged.
- **The last double lift is literally untouched.**

**Middle double lifts (i < ϱ), a side check for R-d.**
- `inv_xFin_mulVec_mem_of_spansLattice` (AdmEval l.60) twists as xFin⁻¹vec = k⁻¹T⁻¹(L⁻¹vec).
  L⁻¹vec is supported on X⊕Unit and the middle, so T⁻¹ acts on it as 1.
- So `liftsNeighbours_middleDoubleLift` survives, and `h_scale` is unchanged.
- `isIntMatrix_gradeZeroRows` holds by Lemma T(5).
- I did **not** check `zeroTermLattice_splitting_eq`; that is R-d.

## 3. R-b: re-choosing `spaceY` and the twisted filling

### 3.1 `exists_space_isStd_of_le_and_gram_eq_of_lt` (Rows l.182-239)

Put L′ := L·T_j with T_j = T_{2ϱ+1−j}(τ), and go through the proof step by step:

| Step | Needs | Twisted |
|---|---|---|
| (a) j ≥ m: `signedSpace` | nothing | unchanged |
| h_frame (infinite places) | J only | unchanged |
| `exists_orthonormal_Ô` | `isUnimodular` of L′ᴴJL′ | L′ᴴJL′ = LᴴJL (Lemma T(3)), so the **same l** works |
| hL_unit | from hl_orth | unchanged |
| k from `liftResidue` (chosen places) | the reduction of l | unchanged; T is not in the integral factor |
| `gram_point` | (L′lk′)ᴴJ(L′lk′) = 1 | = (Llk′)ᴴJ(Llk′) = 1 |
| (c) | xFin = L′·(lk′), with lk′ integral and ≡ 1 at the chosen places | holds |

The only new hypothesis is that τ ∈ (𝔸f E)ˣ. Nothing needs τ̄ = τ, integrality of τ, or
supp τ ∩ chosen places = ∅. For j ≥ 2ϱ+1 we have T_j = 1, so `exists_spaceY_xFin_eq′` and
`spansLattice_gradingY′` follow as before. The other consumers of these lemmas are covered below:
- `exists_spaceY_xFin_eq`, which `gh search` shows is used only by FillingAdmissible, Rows and
  LevelIdeles;
- `spansLattice_gradingY`, used by Cut l.192, GoodDatum l.177-194 and UnfoldingStages
  l.578/1051/1126/1158.

All of these go through the lemmas of §2.

### 3.2 Twisted filling S′ and `filling_fits` (FillingAdmissible l.58-102)

- **T₀ = t, index by index.** Use `besselIndexEquiv` (Rows l.44) with s = 2ϱ+1, so n_b = b − ϱ.
  - For b < ϱ, e_b gets τ^{ϱ−b}.
  - z gets 1.
  - For b > ϱ, e*_{2ϱ−b} = e*_i gets τ̄^{−(b−ϱ)} = τ̄^{−(ϱ−i)}.
  - κ gets 1.
  - This is RP-ROUTE-B's t = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}) with a = τ, **exactly, with no τ̄ = τ needed**.
- **S′.latticeBasis := besselLatticeBasis 𝔰 piN · t**, multiplying on the right.
  - Old h_lat: L = u•toBesselH(η)·S.latticeBasis.
  - Multiplying on the right by T₀ = t gives L·T₀ = u•toBesselH(η)·S′.latticeBasis.
  - So `exists_point_eq` holds with the **same γ**, the same `hγ_red` and the same u. No commutation
    is needed, because t is multiplied on the right.
- **Lean fact to note.** `latticeBasis` is an `abbrev` (Setup l.329), and `toLatticeBasis` (l.333)
  hard-codes `besselLatticeBasis`. So S′ needs a new `Filling` field τ, and both definitions must be
  changed together.
  - Their gram lemma is (LB·t)ᴴG(LB·t) = LBᴴG LB. This uses that t is G-unitary and commutes with LB.
  - So the lattice-basis group `GFin` and its form are unchanged.
- **The `IsAdmissible` fields are unchanged.**
  - The fields are `sourceLevel_eq`, `reduction_surjective` and `le_relIndex`.
  - The reason: t⁻¹(LB⁻¹ toBesselH(h) LB)t = LB⁻¹ toBesselH(h) LB. The middle factor acts on
    span(κ, z), where t = 1.
  - Hence `inclHFin` is unchanged.
- These field and definition changes are already budgeted in RP-ROUTE-B §5, row 1.

## 3b. Extra item (coordinator): `pointDatumY` where ϑ.Q meets supp τ

**Result: no gap.** The coordinator's premise is correct. The datum is defined in frame coordinates,
so at w ∈ Q ∩ supp τ its rational meaning changes:
- In rational coordinates it is the indicator of xFin′_{j+1}·ι·xFin′_j⁻¹ + 𝔪·(Hom-lattice), with
  ι = `inclMatrix` of `inclY`.
- The frames carry T_j and T_{j+1}, which do not commute with ι, so this set moves.

But no consumer reads the rational meaning at a place dividing q. Everything that touches the datum
is a frame-coordinate statement, a lemma that is generic in `Space`, or a statement that drops all
conditions at w | q.

### Where the datum is defined and used

`pointDatumY` (Rows l.377) is `vacuumDatum … (twistModulus ϑ 1) (Pi.single (inclMatrix …) 1)`:
the indicator of ι mod 𝔪 = ϖQ in frame coordinates, and the vacuum elsewhere. A repo-wide
`gh search` turns up these consumers:

| Consumer | What it needs | Twisted frames |
|---|---|---|
| `thetaKernelY_omega_pointDatumY_eq_smul` (Rows l.399) | integral k, k′ **in frame coordinates**, with reductions satisfying g′ι = ιg | frame-only. Its callers are SeesawIdentity l.239 (`twistedPairWeil_datumY_of_mem_levelY`) and UnfoldingStages l.864 (`liftWeilFin_pointDatumY`). Both pass elements of `levelY`, whose reductions are 1, so h_incl is `mul_one`. `levelY` is `levelOf` in frame coordinates. **Unchanged.** |
| `finHeisenbergOp_generator_smul_pointDatumY` (UnfoldingStages l.977) | invariance under 𝔪-generator × (frame-integral) Heisenberg translates | frame-only, proved from the Schrödinger expansion. **Unchanged.** |
| Frequency `exists_mapsTo_lattice_…`, `smul_map_stringMapFin_latticePlus_le` (l.229, l.307; read l.1-70, l.220-347) | only `hf` above, plus the rational `stringMap`. The point enters only through `V.xFin` and `homAtPoint` (`xFin_mulVec_finCoord_homAtPoint_sub`), generically | The conclusion is a relation between the **twisted** lattices `V.lattice (r x)`. UnfoldingStages l.1149-1151 compares it with the twisted `map_stringMapFin_latticePlus` of §2.3. The two sides are consistent because both are in the same twisted frames. **Unchanged.** |
| GoodDatum `isAdmissibleCombination_pointDatumY` and `…translatedPointDatumY`; EdgePair `finEval` (via `stackedStringMapFin` = frame coordinates of the rational stacked map) | admissible combinations in `translations … ϑ.normQ …`. `weightedTranslations` (AdmComb l.126) puts **no condition at places dividing q**. The size bound is asked only under `ϑ.Q = ∅` | At w ∈ Q ∩ supp τ the frame coordinates of `stackedStringMap` do pick up τ-powers, so the local translate changes. Nothing is demanded there. When Q = ∅ the set Q ∩ supp τ is empty. **Unchanged.** |
| Cut (`IsStageCut`, `exists_isStageCut`, l.41-120, read in part) | `localIntGL` off Q ∪ Q̄; `levelY` and `stdLevel` classes; conjugation at w ∈ Q (l.47-64), generic in x; `exists_finite_representatives` relative to `V.lattice 1` | All frame or generic statements. The only frame-specific input is l.192 `inclXFin_mem_stdLevel` + `spansLattice_gradingY`, covered by §2.4: T = 1 on the X⊕Unit rows and columns. **Unchanged.** |
| SeesawIdentity l.95-144 (final space) | `ratCoordMatrix_inclX` with `IsStd.point_eq_one` on Y_m | Y_m is standard and T = 1 there. **Unchanged.** |

### Where the rational structure meets the frames

There are only two such interfaces, and neither is evaluated at w | q against a fixed value:
- **inclX / inclXFin.** These are rational on X⊕Unit, where T = 1 (GluedLevel, §2.4).
- **The rational string maps sh and (T*, T′).** They enter through Frequency, which yields
  lattice relations in the twisted frames (matched by §2.3), and through `finEval`, which yields
  admissibility (no condition at w | q).

So `pointDatumY` in a twisted frame is a different, equally valid test vector at w ∈ Q ∩ supp τ.
All the properties the proof uses hold for it:
- level invariance;
- Heisenberg periodicity;
- admissibility off q;
- size when Q = ∅.

### Not covered

- I did not read SeesawIdentity beyond l.95-144 and l.220-250.
- I did not read the lower-bound or main-term consumers. They are outside the seesaw files, and
  might evaluate a local factor at Q explicitly.
- If such a consumer exists, it would need T to be 1 at Q. That could be arranged in two ways:
  - choose τ ≡ 1 at Q (impossible when Q ∩ supp 𝔞 ≠ ∅);
  - restrict the tame twists ϑ to Q ∩ supp 𝔞 = ∅, which is a uniformity question.
- The search for consumers of `pointDatumY` / `thetaKernelY_omega_pointDatumY_eq_smul` lists Rows,
  RowChain, SeesawIdentity, UnfoldingStages, EdgePair and GoodDatum. **RowChain.lean was not read.**

## 4. What remains outside R-a/R-b

- R-c: prove hc′ (the l.93-97 edit). It is the only input that §2.2 and §2.3 take on trust.
- R-d: `zeroTermLattice_splitting_eq` and the GoodDatum uniformity were not checked. The neighbour
  lifts were checked in §2.5.
- RP-ROUTE-B §0: decide whether supp 𝔞 can contain a ramified w = w̄ with odd v_w(𝔞).
  - If it can, τ̄ = τ fails. The seesaw is unaffected if the split weights are used.
  - RP-ROUTE-B row 3 (ϖ̄_loc = −ϖ_loc, which uses ā = a) is a filling-side statement and would then
    need its own check.

## 5. Read in full vs skimmed

Read in full:
- StandardLines.lean
- LevelIdeles.lean
- Rows.lean l.1-330
- AdmissibleCombinations.lean l.1-140
- AdmissibleEvaluation.lean l.50-180 and l.640-811
- UnfoldingStages.lean l.1020-1169
- Sandwich.lean l.195-267
- GluedLevel.lean l.50-94
- FillingAdmissible.lean l.1-110
- PoincareSeries.lean l.40-120
- Frequency.lean l.280-347
- Setup.lean (fetched) l.180-215, 320-370 and 495-530
- RP-ROUTE-B.md, RB1-SEESAW.md and CODEX-RB1-REVIEW-2026-11-29.md

Read only from grep excerpts:
- StringPowers: `powerCoeff`, `stringSum`, `stringSum_apply_inr`, `exists_stringSum_eq`,
  `stringMapFin_stringSum`
- GoodDatum l.140-200
- DeepLevelVanishing: references to `spaceY` only

Not read: Cut, NeighbourLattice, NeighbourVacuum, SeesawIdentity, IntegralAsCosetSum, EdgePair and
the rest of GoodDatum. Repo-wide `gh search code` for `lineIdele`, `SpansLattice` and `spaceY_xFin`
finds no consumers outside the files above (the grh-compact copy aside).

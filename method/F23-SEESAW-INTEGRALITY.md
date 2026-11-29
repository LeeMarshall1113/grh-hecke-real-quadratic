# F23: the integrality clause of seesaw′ under Route B (R-a, R-d, residue)

Written 2026-11-28, 7:50 pm EST. Paper level. Source: lsernau/grh-lean at 72fead102f66, local
clone, read and grep only, nothing built or run. Paths below are under `grh/src/`.
Labels: **[V]** = I read the cited lines in this session. **[R]** = taken from a sibling note,
not re-read.

## Verdict: CLOSED (paper level), with three named inputs that live outside this item

No failing source line found. Every use of `SpansLattice` reachable from the integrality clause was
read. Each one reads the frame only on X ⊕ Unit and the middle string vector, where T = 1, or reads
the string lines through `lineIdele` (which hc′ handles).

hc′ is **proved** here (§2.3). F18's "conjectural normalisation" was a garbled intermediate line,
not a missing fact. F18's stated conclusion v(c′τ) = v(aā) is correct.

The three inputs, none of which is a Route B seesaw obligation:
1. **WeilData instance on the ported E** (F13, W1-W5). hc′ uses only its field `self_dual`.
2. **Route B data.** ϖ′ ≠ 0, ϖ̄′ = ±ϖ′, and τ ∈ (𝔸f E)ˣ with τÔ = 𝔞_B Ô, where
   𝔞_B := (ϖ′)·𝔇_E⁻¹ (RB1C/F18 [R]). If 𝔞_B is *defined* this way, hc′ needs nothing about its
   factorisation. The identification 𝔞_B = (√−3)δ𝔇_{E/C′}⁻¹ is used only for supp 𝔞_B (F16 §2.4),
   not here.
3. **R-b** (the twisted `spaceY` exists, with xFin = L·T_j·γ_j). It is proved on paper in RB1C §3.1
   and F17 (b) [R]. Its one algebraic input is Lemma J below, which I re-derive.

## 0. Notation and the twisted hypothesis

- L = `gradedLatticeBasis e a π u` (AdmissibleCombinations l.78-84 [V]). Here a = `D.ideleA`
  = α/star(chosenIdele) (LevelIdeles l.13, l.65 [V]). **This is not the Route B ideal 𝔞_B**; I keep
  the two names apart.
- s = string length, b ∈ Fin s, b.rev = s−1−b. The middle index exists iff s is odd; it is the b with
  b = b.rev ⇔ 2b+1 = s (StandardLines l.109-111 [V]).
- n_b := b − (if 2b < s then s else s−1)/2 (integer division). This is literally the exponent of
  `powerCoeff` (`Lib/Weil/Periods/StringPowers.lean` l.47-49 [V]) and of `lineIdele_divStar_pow`
  (StandardLines l.93 [V]). n_{b.rev} = −n_b, and n_mid = 0.
- Torus: W = diag(w_b) with w_b = τ^{−n_b} if 2b < s, and w_b = τ̄^{−n_b} otherwise (RB1C §1 split
  weights). T := reindex e e (fromBlocks 1 0 0 W). The middle index has 2b = s−1 < s, so it is in the
  **first** half, and w_mid = τ⁰ = 1. RB1C §0 puts it in the second half; that is harmless, since the
  weight is 1 either way.
- **SpansLattice′ Y a π u τ :⇔ ∃ γ ∈ intGL ι Ô, V.xFin = L · T · γ.** In `D` this holds with
  γ ≡ 1 at the chosen places for j < m (twisted `exists_spaceY_xFin_eq`, Rows l.261-267 [V] for the
  untwisted form). For j ≥ m, Y_j is standard and T_j = 1 (`isStd_spaceY_of_le`, Rows l.248 [V]).
  Also T = 1 for s ≤ 1 (j = 2ϱ, 2ϱ+1), because n_0 = 0 when s = 1.

## 1. R-d

### 1.1 Lemma BT (block-triangular) [V: AdmComb l.78-84]

L = reindex e e (fromBlocks A 0 C D) with:
- A = 1 for even s, and diag(1 on X′; π̄⁻¹ at inr()) for odd s;
- C_{b,x} = [x = inr()]·[b = b.rev]·u(π̄π)⁻¹ (zero for even s);
- D = diag(d_b), units.

Put S := (X′ ⊕ Unit) ∪ {b : b = b.rev} ⊂ ι (via e). Then:

- (i) **LT = TL = reindex(fromBlocks A 0 C (DW)).** Compute LT = fromBlocks A 0 (C·1) (DW) and
  TL = fromBlocks A 0 (WC) (WD). WC = C, because the only nonzero row of C is the middle one, where
  w = 1. And WD = DW, since both are diagonal.
- (ii) If y is supported on S, then Ty = T⁻¹y = y. Hence, if xFin = LTγ, then
  xFin⁻¹(Ly) = γ⁻¹T⁻¹L⁻¹Ly = γ⁻¹y.
- (iii) L⁻¹ = fromBlocks A⁻¹ 0 (−D⁻¹CA⁻¹) D⁻¹. So L⁻¹ preserves "supported on S", and so does
  (LT)⁻¹ = T⁻¹L⁻¹.
- (iv) The row of LT at e(inl i) equals the row of L there, A_ii·e_{inl i}ᵀ, because the block B is 0
  and T is 1 on X′ ⊕ Unit. So rows_{X′⊕Unit}(LTγ) = A·rows_{X′⊕Unit}(γ).
- (v) (LT)ᴴ = TᴴLᴴ, and Lᴴ = fromBlocks Aᴴ Cᴴ 0 Dᴴ. For w supported on X′ ⊕ Unit,
  Lᴴw = (Aᴴw_X, 0), and Tᴴ fixes it.
- (vi) **Lemma J.** T is J-unitary for J = `gradedGram e N`, for every τ ∈ (𝔸f E)ˣ. J is 1 on
  X′ ⊕ Unit and J_{b,b′} = [b = b′.rev]·(−N if b = b′ else 1) (`Lib/Weil/Periods/Grading.lean`
  l.85-86 [V]).
  - The entry (b, b.rev) of TᴴJT is star(w_b)·w_{b.rev}.
  - For 2b < s with b ≠ b.rev, b.rev lies in the second half. So the entry is
    star(τ^{−n_b})·τ̄^{−n_{b.rev}} = τ̄^{−n_b}τ̄^{n_b} = 1.
  - For b in the second half, the entry is star(τ̄^{−n_b})·τ^{n_b} = 1, since star τ̄ = τ.
  - At the middle, 1·(−N)·1. On X′ ⊕ Unit, 1. Cross blocks, 0.
  - So TᴴJT = J. With (i): (LT)ᴴJ(LT) = LᴴTᴴJTL = LᴴJL. This is the identity R-b uses to keep the
    same orthonormaliser l (Rows l.218-234 [V]).

### 1.2 Every use of the frame hypothesis in AdmissibleEvaluation.lean [V, whole file, 811 lines]

hL appears as a hypothesis only in the lemmas marked ●. The review's list also contained lemmas
that do not take hL (marked ○). For those I show that they are frame-generic.

| Lines | Lemma | How the frame enters | Twisted (xFin = LTγ) |
|---|---|---|---|
| ● 60-102 | `inv_xFin_mulVec_mem_of_spansLattice` | l.71-72 destructures hL. l.75-77: y = (x on X′, π̄x_e at inr(), c at the middle, 0 elsewhere), so y is supported on S. l.82-97: vec = L·y. l.99-100: xFin⁻¹L = γ⁻¹ | BT(ii): xFin⁻¹vec = γ⁻¹T⁻¹y = γ⁻¹y. l.102 is unchanged. In Lean: rewrite h_basis as vec = (LT)·y using Ty = y, and h_inv as xFin⁻¹(LT) = γ⁻¹ |
| ● 165-176 | `isIntMatrix_gradeZeroRows` (even m′) | l.170-174: the row of xFin at inl l is the row of k, because the even L has identity rows on X′ ⊕ Unit | BT(iv) with A = 1: the row is that of γ |
| ○ 181-185 | `conjTranspose_gradeZeroRows` | no hL. Uses `gram_xFin` (a Space field) and `gram_eq` | holds for any Space. The twisted Space has gram_xFin by its construction (Lemma J + R-b) |
| ○ 248-260 | `conjTranspose_latticeLift_mulVec_stackedStringMapFin` | no hL. h_vanish (l.252-255) is rational: the stacked string map kills X′ ⊕ Unit. The rest is l.181-185 plus `finCoord_homAtPoint` | frame-free. τ-twisted string coordinates are never asked to be integral |
| ○ 279-322 | `latticeLift_eq_latticeUnitary_add_isotropic` | no hL. A formal identity in xFin(flipSum), zeroPart.incl, R = xFinᵀ·incl | generic in the Space |
| ● 329-337 | `isIntMatrix_latticeLift` | hL only at l.337, passed to `isIntMatrix_gradeZeroRows` (even middle, `D.even_length_middle`) | by row 165-176 |
| ● 350-358 | `zeroTermLattice_splitting_eq` | hL → l.357 `isIntMatrix_latticeLift` | by the previous row |
| ○ 371-438 | `evalAt_liftVector_eq_zero`, `evalAt_neighbourLift_eq_zero`, `conjTranspose_latticeLift_mulVec_mem` | no hL. Use h_match, h_int, and `inv_xFin_flipSum` (block diagonal, generic) | generic |
| ○ 453-478, 488-501 | `latticeUnitary_mulVec_conjTranspose_latticeLift_mulVec`, `conjTranspose_iFin_mulVec_mem` | no hL. Use h_int and h_match | generic |
| ○ 517-547 | `exists_finEval_finHeisenbergOp_vacElem` | no hL. Uses h_int and l.248-260 | generic |
| ● 565-576 | `exists_zeroTermFin_splitting_vacElem_eq_sum` | hL → l.573 | by row 350-358 |
| ● 596-636 | `isAdmissibleEval_finEval` | hL at l.608 (h_int) and l.615 | by the rows above. The other inputs are generic in Space by their signatures: `exists_finHeisenbergOp_vacElem_eq_of_coprime` (NeighbourVacuum l.166-171 [V signature]), and the neighbour-coset sum on the standard Z |
| ● 657-697 | `liftsNeighbours_middleDoubleLift` | hL, hL″ (odd m, m″) → l.685 and l.694 `inv_xFin_mulVec_mem_of_spansLattice`. The lift is supported on S in each block (l.674-682). h_scale involves u, u″, flipScale only | by row 60-102. u = `latticeScale` is unchanged by T, so h_scale (GoodDatum l.171-173 [V]) is unchanged |
| ○ 702-709 | `matchesDenominators_middleDoubleLift` | frame-free (incl, selfOrConj) | verbatim |
| ● 730-779 | `liftsNeighbours_lastDoubleLift` | hL for Y with m = 1 → l.761. V″ is standard (l.775) | s = 1 ⇒ T = 1. Also covered by row 60-102 |
| ○ 789-804 | `matchesDenominators_lastDoubleLift` | frame-free | verbatim |

**Conclusion R-d.** Replace hL by SpansLattice′ in the ● lemmas. The proofs change only at the two
destructuring sites, l.71-72 and l.167-168, and BT(ii)/(iv) is the one-line patch at each.
`LiftsNeighbours`, `MatchesDenominators` and h_scale are unchanged. The wiring at GoodDatum l.167-196
[V] feeds `spansLattice_gradingY` five times (l.177, 178 twice, 191, 194); each becomes
`spansLattice_gradingY′`.

### 1.3 From R-d to "Ψ′ is an IsChainDatum"

- `IsChainDatum` (Objects/Columns.lean l.950-964 [V]) is an X-side predicate:
  - support in `admissibleTranslations normQ ∩ supportedTranslations(M·normQ)`;
  - `integralAway normQ` with d = 1;
  - the size bound under Q = ∅;
  - invariance.
- No Y frame occurs in it. The coefficient integrality comes from `isAdmissibleEval_doubleLiftEvalY`
  (GoodDatum l.167-196 [V]) through the generic part GoodDatum l.200-575 (read in full by the
  review; [R] for me).
- So the integrality clause follows from §1.2 plus §2 (the lattice identities in which the cut sums
  are taken).

## 2. R-a

### 2.1 Membership criteria

V.lattice 1 = LT·Ôⁿ. The coordinates c of y satisfy y = (LT)c.
- `gradedLatticeBasis_mulVec_apply_inl` (l.178-184 [V]): unchanged, because T = 1 on X ⊕ Unit.
- `_apply_inr` (l.191-196 [V]): the glue term is unchanged (BT(i): the C block is the same). The
  diagonal term becomes lineIdele′_b := lineIdele_b·w_b.

So `mem_lattice_iff` (l.224-257 [V]) holds with lineIdele′. Its proof uses the value of lineIdele only
at l.247 (hu: lineIdele(mid) = u), and lineIdele′(mid) = u because w_mid = 1.

The following use lineIdele only as a unit, or only at the middle, so they carry over verbatim with
lineIdele′:
- `isGraded` (l.264-282);
- `mem_latticeMinus_iff` (l.288-293);
- `mem_latticePlus_iff` (l.301-347; η at l.326-331 divides by lineIdele′(mid) = u);
- `mem_lattice_and_stringProj_eq_zero_iff` (l.356-376);
- `exists_pole_…`, `odd_of_…`, `exists_place_generates_…` (l.478-547).

All of these are [V].

### 2.2 `lineIdele_inv_mul_stringSum_mem_iff`, l.147-173 [V], with hc′

- The coordinate of `Y.stringSum t` at b is powerCoeff′_b·t_b = ε_b c′^{n_b} t_b (StringPowers l.47-49,
  with c′ = the new `genericConst`).
- Then (lineIdele′_b)⁻¹·ε_b c′^{n_b} t_b = lineIdele_b⁻¹·ε_b·(c′τ_b)^{n_b}·t_b, where τ_b = τ for
  2b < s and τ_b = τ̄ otherwise. This uses w_b⁻¹ = τ_b^{n_b}, with the same n_b.
- The only valuation step is h_val (l.157-162). Its twisted form is
  v(powerCoeff′_b·w_b⁻¹) = v([N]·(aā)^{n_b}), and it holds iff v(c′_w·(τ_b)_w) = v((aā)_w) at every
  finite w.
- For τ_b = τ, that is hc′. For τ_b = τ̄: v((star τ)_w) = v(τ_{w̄}) = |·|^{ord_{w̄}𝔞_B}, and
  ord_{w̄}𝔞_B = ord_w 𝔞_B because 𝔞_B is conjugation-stable. The reason is that complex conjugation
  is an automorphism of the CM field E: it fixes 𝔇_E (intrinsic) and sends (ϖ′) to (ϖ̄′) = (ϖ′).
  The ϖ̄′ = ±ϖ′ part is [R], from RB1C l.20 and F18 F6.
- h_cancel (l.164-172) and the final simp (l.173) are unchanged.
- `stringSum_mem_latticeMinus/Plus_iff` (l.386-420 [V]) then hold with hc′, with the same exponents
  and no ord τ.

### 2.3 hc′ proved: the port of LevelIdeles l.86-114 [V]

Statement: for every finite w, **v(c′_w)·v(τ_w) = v((a·ā)_w)**, where c′ = −(j·M·ϖ′)⁻¹ and
a = `D.ideleA`. Valuations are multiplicative, as in the source.

The source proof has four steps; the port changes only the first. Write 𝔇 = `differentIdeal ℤ (𝓞 E)`.
1. **h_ϖ (replaces h_deltaE, l.93-97).** v(ϖ′) = exp(−mult_w 𝔇)·v(τ_w). Reason: (ϖ′) = 𝔇·𝔞_B by
   definition of 𝔞_B, and τ_w generates (𝔞_B)_w, so v(τ_w) = exp(−mult_w 𝔞_B). This is the only line
   that used `differentIdeal_eq_span_deltaE`.
2. **h_unit′ (l.98-101).** v(j·α·ᾱ)·v(ϖ′) = v(τ_w). This is `v_weilData_j_mul_alpha_mul_star`, which
   is `WeilData.self_dual` (`New/Derivatives/Field/WeilData.lean` l.447-450 [V];
   `Lib/Weil/Construction/WeilData.lean` l.82-85 [V]: v(jαᾱ) = exp(mult_w 𝔇)), times h_ϖ. The source
   has `= 1` here; the port has `= v(τ_w)`.
3. **h_genericConst′ (l.102-106).** v(c′) = (v(j)·(v(M)·v(ϖ′)))⁻¹. Verbatim, with deltaE → ϖ′.
4. **calc (l.107-114).** v(j)(v(M)v(ϖ′))·v(aā) = v(j)·v(αᾱ)·v(ϖ′) by
   `v_alpha_mul_star_eq_ideleA_norm_mul_M` (l.62-75 [V]). That lemma has no deltaE and is unchanged.
   By step 2 this equals v(τ_w).

So v(c′)⁻¹·v(aā) = v(τ_w), that is, v(c′)·v(τ_w) = v(aā). ∎

- **What F18 §4 got wrong.** Its intermediate line "v(genericConst′)·v(jαᾱ) = v(τ)" is false as
  written. That product is v(αᾱ)/(v(M)v(ϖ′)) = v(aā)/v(ϖ′) = v(aā)·exp(mult_w 𝔇)/v(τ_w), which is
  not v(τ_w) in general. It also has no counterpart
  in the source: the source line is v(jαᾱ)·v(δ_E) = 1. F18's final form, v(c′τ) = v(aā), is right.
- **Missing:** nothing beyond inputs 1-2 of the verdict.
- **Consumers.** `map_stringMapFin_latticePlus_gradingY` (UnfoldingStages l.1044-1053 [V]) passes
  hc′, and `rfl` for hconst_eq, since one c′ serves every k.

### 2.4 `map_stringMapFin_latticePlus`, l.431-469 [V]

The proof uses:
- h_line (l.439-444): pure `powerIdele` algebra, frame-free;
- the two criteria of §2.2, for Y (length s) and Y′ (length s−1);
- `exists_stringSum_eq`;
- `stringMapFin_stringSum hconst_eq`: a rational map in rational coordinates.

Each criterion has absorbed its own τ, so the proof is verbatim. It needs **both** Y_k and Y_{k+1}
twisted by the same τ, and the same c′ (RB1C §2.3 [R] gives the reason).

## 3. The residue the review left unread

| Item | Read | Frame use | Twisted |
|---|---|---|---|
| `exists_finite_representatives` | `Lib/Weil/Periods/LatticeBounds.lean` l.115-220, whole file to the end [V] | none. `finite_image_latticeMinus` (l.115-144) and `latticeMinus_componentOn` (l.154-184) are generic in Space/Grading, using compactness/openness of V.lattice and `idem` splitting. l.195-219 adds `exists_lattice_inclXFin_mul_eq` (no SpansLattice: repo grep) | generic. It is applied to the twisted V.lattice 1 itself |
| Frequency | l.54-70, 160-340 [V] | none: xFin only as a unit and through `gram_xFin` (l.63, l.213-220). No SpansLattice | generic. Its conclusion (l.314-315) is a relation of twisted lattices, matched against §2.4 at UnfoldingStages l.1149-1158 [R RB1C] |
| Sandwich l.195-267 | [V] | `hasLatticeBounds_or_latticeSplitsAt` (l.208-232) uses `odd_and_exists_place_of_notMem_latticeMinus` (middle line) and generic `latticeSplitsAt_of_generates`; `hasBoundedOrbit_zero` (l.253-261) uses only `hL.isGraded` | §2.1 (lineIdele′ at the middle = u; isGraded via T graded) |
| GluedLevel l.40-165 | [V] | `exists_inclXFin_sub_one_eq` l.61-81: h_rows says the X ⊕ Unit rows of xFin are D·rows(k); l.87 `gram_xFin`. `inclXFin_mem_stdLevel` / `_levelOf` (l.99-163) go through it | BT(iv): the rows of LTγ at X ⊕ Unit are A·rows(γ), so the same R (rows of γ) works. Callers: Cut l.192, UnfoldingStages l.578 [V grep] |
| `liftY` | RowChain l.118-123 [V]; `levelY` Rows l.359, `pointDatumY` l.377-379, `thetaKernelY` l.383-386 [V] | liftY = stdLevelIndex(levelY)·formLift(thetaKernelY, datumY). levelY = levelOf at the level places in frame coordinates; pointDatumY is a frame-coordinate vacuumDatum; thetaKernelY is generic | the index and the datum are frame-coordinate objects, so they are unchanged as numbers. RB1C §3b [R] checks their consumers |
| Rows l.175-267 | [V] | the construction of spaceY (l.200-235): gram_point needs (Llk′)ᴴJ(Llk′) = 1 via hl_orth | replace L by LT. Lemma J + BT(i) give (LT)ᴴJ(LT) = LᴴJL, so the same l, the same k′ from `liftResidue`, and γ = l·k′ ≡ 1 at the chosen places |
| J-unitarity of T_k (RB1 Lemma 0(i) / RB1C §1) | re-derived, §1.1(vi), from Grading l.85-86 [V] | — | holds for **any** τ with the split weights. RB1 Lemma 0(i) with τ̄ = τ is the special case |

Other callers of `spansLattice_gradingY`/`exists_spaceY_xFin_eq` (repo grep [V]):
- Cut l.192, GoodDatum l.177-194, UnfoldingStages l.578, 1051, 1126, 1158: all covered above.
- FillingAdmissible l.66 (`exists_spaceY_xFin_eq 0`): **filling side**, outside this item. It is
  covered by RB1C §3.2 / F17 (b) [R] with T₀ = t.

## 4. Remaining items, named, outside this one

- F13: a WeilData instance on the ported E (only `self_dual` is used here).
- Route B data: ϖ′ ≠ 0, ϖ̄′ = ±ϖ′, and the idele τ for 𝔞_B := (ϖ′)𝔇⁻¹.
  - The integrality of 𝔞_B and its factorisation (F18 §0) matter for F16 Claim 1, not for hc′.
- `EdgePair gradingY.genericConst := −(j(Mϖ′))⁻¹` (RB1D row 9 [R]). Its non-vanishing proof must
  stop going through the span lemma.
- Not re-read by me: GoodDatum l.200-575 and Cut (the review read both in full); UnfoldingStages
  l.1104-1168.

Nothing committed.

## Corrections after Fable review (F23-REVIEW-FABLE.md, 11-28)

The verdict is FIXABLE: there is no mathematical gap and no source line fails. The fixes below are adopted.

1. **ϖ̄′ = −ϖ′, not ±ϖ′.** `Grading.genericConst` requires star c = c (Grading.lean l.109, consumed at
   StringPowers l.134-135). With c′ = −(jMϖ′)⁻¹ and j̄ = −j, the + sign would make the grading ill-typed.
   ϖ′ = m√−d with m rational has the − sign.
2. **The τ hypothesis** is stated as v(ϖ′_w) = exp(−mult_w 𝔇)·v(τ_w). It does not presuppose that 𝔞_B is integral.
   - Integrality of 𝔞_B is used only in F16 Claim 1. There it follows from 𝔞_B = (√−3)·δ·𝔇_{E/C′}⁻¹,
     because δ ∈ 𝔇_{E/C′} (F13 §δ, F14).
3. **Other places `SpansLattice` is destructured:** StandardLines l.208-209 and GluedLevel l.61. Both are handled in substance as in §1-3.
4. **The patches.** Each patch is two lines plus a small lemma, not one line.
   - At l.71-72 the lemma is T·y = y.
   - At l.167-168 it is the row identity, because the simp at l.173-174 unfolds `gradedLatticeBasis`.

The reviewer also read UnfoldingStages l.1104-1168 and found no further use of the frame.

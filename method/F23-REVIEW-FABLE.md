# Verdict: FIXABLE (no mathematical gap found; four text fixes, listed in §0)

F23 review (Fable, hostile referee). Written 2026-11-28, 7:56 pm EST.
Target: `grh/method/F23-SEESAW-INTEGRALITY.md`. Source: lsernau/grh-lean at
72fead102f663d5c7a407964a13dc0cf9d977207 (local clone, HEAD checked, read and grep only, nothing
built, run or imported; no script was needed). Source paths are under `grh/src/`.

Labels: **[V]** = I read the cited lines in this session. **[R]** = taken from a sibling note or
not read; not to be relied on as verified.

## 0. Summary

I could not break the integrality clause. Every step of F23 that I re-derived against the source
holds. After the four fixes below the item is CLOSED at paper level, on F23's three named inputs.

Fixes (all in F23's text; none changes the argument):

1. **"ϖ̄′ = ±ϖ′" must read "ϖ̄′ = −ϖ′"** (verdict input 2, §2.2, §4). The + sign is not admissible:
   `Grading.genericConst` carries the proof `star genericConst = genericConst`
   (`Lib/Weil/Periods/Grading.lean` l.109 [V]), the source discharges it because "j and deltaE are
   both purely imaginary" (`EdgePairEvaluation.lean` l.1149-1153 [V]), and it is consumed at
   `StringPowers.lean` l.134-135 [V]. With c′ = −(jMϖ′)⁻¹ and j̄ = −j, c̄′ = c′ iff ϖ̄′ = −ϖ′. The
   Route B datum ϖ′ = m√−d with m rational has the − sign, so nothing breaks; but as stated, F23's
   hypothesis admits a case in which the twisted grading does not typecheck.
2. **State the τ hypothesis without `mult_w 𝔞_B`.** §2.3 step 1 writes v(τ_w) = exp(−mult_w 𝔞_B),
   which presupposes 𝔞_B integral, while input 2 says integrality is not needed. Both are true only
   if the hypothesis is stated as: for every finite w, v(ϖ′_w) = exp(−mult_w 𝔇)·v(τ_w). That form
   needs no integrality and is exactly what step 1 uses.
3. **List the two other destructuring sites of `SpansLattice`.** "hL is opened only at l.71-72 and
   l.167-168" is true for AdmissibleEvaluation.lean. Repo-wide there are two more:
   `StandardLines.lean` l.208-209 (`exists_gradedLatticeBasis_mulVec_eq`) and `GluedLevel.lean`
   l.61 [V]. F23 handles both in substance (§2.1, §3) but §2.1 never names l.205-215, which is the
   lemma every membership criterion goes through.
4. **"One-line patch" is two lines plus one new lemma each.** l.71-72 needs T *ᵥ y = y for y
   supported on S, then h_basis and h_inv with LT. l.167-168 needs "row of LT at e(inl l) = row of
   L", because the `simp` at l.173-174 unfolds `gradedLatticeBasis` literally. Valid, but say so.

## 1. Attack point 1: the block-triangular lemma

- [V] `AdmissibleCombinations.lean` l.78-84. L = reindex e e (fromBlocks A 0 C D) with
  A = diag(1; π̄⁻¹) for odd s and 1 otherwise; C_{b,x} = (0 ⊕ᵥ fun _ ↦ if b = b.rev then u(π̄π)⁻¹
  else 0); D = diag(u · (1 | a⁻¹ | ā)). So C is nonzero only in the row b = b.rev and the column
  inr(). F23's description is exact. For even s there is no b with b = b.rev
  (`ne_rev_of_not_odd`, l.184 [V]), so C = 0.
- LT = fromBlocks A 0 C (DW); TL = fromBlocks A 0 (WC) (WD). WC = C needs w_mid = 1. The middle has
  2b + 1 = s (`eq_rev_iff`, StandardLines l.109-111 [V]), so 2b < s and
  n_mid = b − s/2 = (s−1)/2 − (s−1)/2 = 0. WD = DW: both diagonal. **LT = TL holds.**
- n_b is the exponent of `powerCoeff` (`StringPowers.lean` l.47-49 [V]) and of
  `lineIdele_divStar_pow` (StandardLines l.91-93 [V]). Checked by hand for s = 4 (−2, −1, 1, 2) and
  s = 5 (−2, −1, 0, 1, 2): n_{b.rev} = −n_b.
- Lemma J. [V] `Grading.lean` l.85-86: J = gradedBlocks e e 1 (a = b.rev ? (a = b ? −N : 1) : 0).
  (TᴴJT)_{b,b′} = star(w_b)·J_{b,b′}·w_{b′}, nonzero only at b′ = b.rev. For 2b < s, b ≠ mid:
  b.rev is in the second half, and star(τ^{−n_b})·τ̄^{−n_{b.rev}} = τ̄^{−n_b}·τ̄^{n_b} = 1. Holds for
  every τ. Then (LT)ᴴJ(LT) = (TL)ᴴJ(TL) = LᴴJL; this step does need LT = TL, and F23 uses it.
- F23 is right that the middle index is in the first half; RB1C §0 misplaces it. Harmless.

Verdict: holds.

## 2. Attack point 2: where hL is opened

- [V] grep of `hL|SpansLattice|spansLattice` in AdmissibleEvaluation.lean: l.63, 72, 166, 168, 330,
  337, 352, 357, 567, 573, 601, 608, 615, 663, 685, 694, 736, 761. Lines 72 and 168 are the only
  `obtain … := hL`. Every other hit is a binder or a pass-through argument. No `hL.1`, `hL.2`,
  `rcases hL`, `simp [hL]` or `SpansLattice` in a simp set anywhere in the file.
- [V] l.60-102. y (l.75-77) is supported on X′, inr() and the index with 2b+1 = m. With
  xFin = LTk: vec = L·y = (LT)·y since Ty = y, and xFin⁻¹·(LT) = k⁻¹ by the same two rewrites as
  l.100. l.102 unchanged. **Patch valid.**
- [V] l.165-176. Even m′. (LTk)(e(inl l), j) = Σ_i L(e(inl l), i)·(Tk)(i, j) = (Tk)(e(inl l), j)
  = k(e(inl l), j), as L has identity rows there (even case, A = 1, block B = 0) and T is 1 on that
  row. **Patch valid.**
- [V] l.187-636, the ○ rows of F23's table. I confirm none takes hL:
  - `conjTranspose_latticeLift_mulVec_stackedStringMapFin` l.248-260: h_vanish is rational;
    `conjTranspose_gradeZeroRows` l.181-185 uses `gram_xFin` and `gram_eq` only.
  - `latticeLift_eq_latticeUnitary_add_isotropic` l.279-322: formal in xFin.
  - `evalAt_neighbourLift_eq_zero` l.399-422: only `inv_xFin_flipSum` (block diagonal).
  - `isAdmissibleEval_finEval` l.596-636: y ranges over `weightedTranslations` in frame
    coordinates of Hom(V′, V⁻ ⊕ V″); the output lives on the standard pair space.
  - `MatchesDenominators` l.210-212 mentions `zeroPart.incl`, `selfOrConj`, κ only.
- [V] l.657-697 and l.730-779. The lift is (flipScale·x on X ⊕ Unit; a value at 2b+1 = m; 0
  elsewhere) in each block (l.674-682, l.745-751). Last lift: m = 1, n_0 = 0, T = 1; V″ standard
  (l.775).
- [V] `GoodDatum.lean` l.167-196: five uses (l.177, 178 twice, 191, 194). h_scale (l.171-173)
  involves `latticeScale`, `flipScale`, `chosenRatio` only.

Verdict: holds, with fixes 3 and 4.

## 3. Attack point 3: R-a and hc′

- [V] `WeilData.self_dual`, `Lib/Weil/Construction/WeilData.lean` l.82-85:
  v(jαᾱ) = exp(+mult_w 𝔇). Valuations are multiplicative with exp(−1) at a uniformiser
  (AdmissibleCombinations l.60-61 [V]), so jαᾱ has order −ord 𝔇. Sign as F23 says.
- [V] `LevelIdeles.lean` l.86-114, line by line:
  - l.93-97 h_deltaE: v(δ_E) = exp(−mult 𝔇). The only use of `differentIdeal_eq_span_deltaE`.
    Port: v(ϖ′) = exp(−mult 𝔇)·v(τ_w).
  - l.98-101 h_unit: v(jαᾱ)·v(δ_E) = 1. Port: = v(τ_w).
  - l.102-106 h_genericConst: v(c) = (v(j)·(v(M)·v(δ_E)))⁻¹. Port verbatim with ϖ′.
  - l.107-114: v(j)(v(M)v(ϖ′))·v(aā) = v(j)·v(αᾱ)·v(ϖ′) by l.62-75 (v(αᾱ) = v(aā)·v(M), no
    deltaE [V]) = v(τ_w). Hence v(c′)⁻¹·v(aā) = v(τ_w), i.e. **v(c′)·v(τ) = v(aā).** Correct.
- F18 §4's intermediate line: v(c′)·v(jαᾱ) = v(αᾱ)/(v(M)v(ϖ′)) = v(aā)/v(ϖ′)
  = v(aā)·exp(mult 𝔇)/v(τ). Not v(τ) in general. F23's diagnosis is right, and F18's final form is
  right.
- [V] `StandardLines.lean` l.147-173. The coordinate is powerCoeff_b·t_b; twisted,
  (lineIdele′_b)⁻¹·powerCoeff′_b = lineIdele_b⁻¹·ε_b·(c′τ_b)^{n_b}. h_val (l.157-162) is the only
  valuation step. For the second half one needs v(τ̄_w) = v(τ_w), i.e. ord_{w̄} 𝔞_B = ord_w 𝔞_B.
  That holds: conjugation is an automorphism of E, fixes 𝔇_E and sends (ϖ′) to (ϖ̄′) = (ϖ′).
- Independent order count at a place (x = ord a, y = ord ā, γ = ord c′, θ = ord τ, γ + θ = x + y):
  ord lineIdele′_b = (s−b)x − (1+b)y + n_b·γ and ord powerCoeff′_b = n_b·γ + [2b ≥ s]·ord N, so
  the condition on t_b is (s−b)x − (1+b)y − [2b ≥ s]·ord N. θ is gone. Matches l.386-420.
- [V] l.205-257, 264-376, 478-563: every criterion goes through
  `exists_gradedLatticeBasis_mulVec_eq` (with LT in place of L) and the two `_apply` lemmas. The
  value of lineIdele is read only at l.247 (middle, = u). Carries over with lineIdele′.
- [V] l.431-469 and `UnfoldingStages.lean` l.1044-1053: one c′ for all k, hconst_eq is `rfl`.
- [V] UnfoldingStages l.1104-1168 (F23 left this unread). h_freq (l.1141-1147) is generic:
  `star b / α` from `Frequency.lean` l.307-340, rewritten by `ideleA`, `twistIdele` only. The
  sandwich at l.1149-1153 uses `map_stringMapFin_latticePlus_gradingY` with the same idele a.
  l.1126 uses `hasBoundedOrbit_zero`, l.1158 `hasLatticeBounds_or_latticeSplitsAt`. No extra use
  of the literal frame.

Verdict: hc′ is proved, given `self_dual` on the ported E and fix 2.

## 4. Attack point 4: hidden assumptions

- **Is τ with τÔ = 𝔞_B Ô achievable?** Yes, trivially: any fractional ideal has an idele
  generator, so τ exists for every ϖ′ ≠ 0. Conjugation-stability of 𝔞_B holds as in §3.
- **Is 𝔞_B integral?** 𝔞_B = (ϖ′)𝔇_E⁻¹ = m·𝔇_{E/K}⁻¹ (as 𝔇_K = (√−d) for d ≡ 3 mod 4), integral
  iff 𝔇_{E/K} divides (m), m = δq′/2. [R] F18 §0 asserts it; I did not verify it, and it needs the
  structure of the ported E. **It is not used anywhere in F23**: T has both positive and negative
  powers of τ, and hc′ in the form of fix 2 needs no integrality. It matters for F16 Claim 1 only.
- **ϖ̄′ = ±ϖ′ vs ϖ′ = m√−d.** Consistent only with the − sign, and the − sign is required (fix 1).
  j = −1/√−d in the source (`New/Derivatives/Field/WeilData.lean` l.423, 431-432 [V]), so
  c′ = 1/(Mm), rational, as F18 says, provided the ported WeilData keeps that j [R F13].
- **Non-vanishing of genericConst.** The source proves it through the span lemma (l.1152 [V]).
  F23 §4 names this. With ϖ′ = m√−d ≠ 0 it is immediate.
- **Not an assumption of this item, but it bounds it:** `exists_spaceY_xFin_eq 0` is consumed on
  the filling side (FillingAdmissible l.66 [R]). F23 excludes it; so do I.

## 5. Attack point 5: the residue (five of six spot-checked)

- **GluedLevel l.40-165 [V].** h_rows (l.79-81): rows of xFin at X ⊕ Unit = D·R, R = rows of k.
  Twisted: rows of LTk there = A·rows(k), same R. The rest is `gram_xFin` (l.87) and R integral.
  No other use of the frame.
- **Rows l.175-267 [V].** l.218-221 orthonormalises LᴴJL; l.230-234 builds x = L·(l·k′). With LT:
  (LT·lk′)ᴴJ(LT·lk′) = (lk′)ᴴLᴴJL(lk′) = 1 by Lemma J and LT = TL. Same l, same k′, k ≡ 1 at the
  chosen places (l.236-239). T sits outside the integral factor.
- **Sandwich l.195-267 [V].** l.208-232 uses `odd_and_exists_place_of_notMem_latticeMinus` and the
  generic `latticeSplitsAt_of_generates`; l.253-261 uses `hL.isGraded` only.
- **LatticeBounds [V l.105-220].** `finite_image_latticeMinus`, `latticeMinus_componentOn`,
  `exists_finite_representatives`: no `gradedLatticeBasis`, `SpansLattice` or `lineIdele` in the
  file (grep [V]); xFin enters only through `V.lattice`. Generic.
- **Frequency [V l.196-340; grep of the whole file].** xFin only as a unit and via `gram_xFin`
  (l.57-63, 213). No `gradedLatticeBasis`, `SpansLattice`, `ideleA`, `latticeScale`. Generic.
- **liftY.** Only the definition line (`RowChain.lean` l.120, grep [V]) and `levelY`,
  `pointDatumY`, `thetaKernelY` (Rows l.359-386 [V]): frame-coordinate objects. Body [R].

## 6. Not verified by me

- F13: the WeilData instance on the ported E. hc′ rests on its `self_dual` and on its j.
- Integrality of 𝔞_B and its factorisation (§4).
- `GoodDatum.lean` l.200-575, `Cut.lean`, `RowChain.lean` beyond l.120, `Frequency.lean`
  l.70-195, `LatticeBounds.lean` l.1-104: [R] (the previous review read the first two in full).
- R-b on the filling side (FillingAdmissible, T₀ = t).
- Nothing was compiled. All of this is paper level.

## 7. Verdict

**FIXABLE.** No failing source line. Apply fixes 1-4 of §0; fix 1 is the only one that changes a
stated hypothesis (− instead of ±), and the actual Route B datum already satisfies it. With them
the integrality clause of seesaw′ is CLOSED on paper, conditional on F23's own three inputs
(F13 WeilData; Route B data with ϖ̄′ = −ϖ′; R-b).

Only this file was written. Nothing committed.

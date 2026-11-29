**VERDICT: FIXABLE. No GAP found.** The mathematics of Part 1 (conjugation identity, its sign, the side of t, d_a, the exact cancellation, h_last) is correct against the source. Three claims are false as worded and need the fixes below: (X1) "two statements change" -- at least eight do; (X2) the Part 2 site table misses every site that says `S.latticeBasis` instead of `besselLatticeBasis`, and one "cosmetic" row needs a proof restructure; (X3) "Theorem C reaches these sites only through `finrank_targetForms_ne_zero`" is false -- six other declarations cross the boundary. None of the three opens a hole I could find; each is a bookkeeping error that would mislead whoever does the port.

# F27 review (hostile referee pass, Fable)

Target: `F27-TWISTED-HEADS.md`. Source: grh-lean at 72fead1, read-only, paths relative to `grh/src/New/Spanning/` unless stated. Nothing was built or run. Labels: **[V]** read at the cited file:line in this pass; **[D]** derived here on paper from [V] inputs; **[R]** taken from a project note without re-reading the source.

Notation: (ϖ') = 𝔇𝔞, A = N𝔞, ν^{2f} = A, a = finite idele of 𝔞 with supp 𝔞 ⊆ T, t = diag(a^{ϱ−i} on e_i; 1 on X₀ ⊕ Ez; ā^{−(ϱ−i)} on e*_i), LB' = besselLatticeBasis·t, w_a = ϱ−a.

## Part 1

### 1(b) Conjugation identity t⁻¹·weylElem ϱ p·t = weylElem ϱ (α·p), α_a = (aā)^{w_a} -- CORRECT

- `weylOn` (Lib/DiscreteSeries/Bruhat/FloorGroups.lean:135-162 [V]) sends e_a ↦ p_a e*_a and e*_a ↦ (p̄_a)⁻¹ e_a.
- Column e_a: t e_a = a^{w_a} e_a; w gives a^{w_a} p_a e*_a; t⁻¹ e*_a = ā^{w_a} e*_a. Result (aā)^{w_a} p_a e*_a. [D]
- Column e*_a: t e*_a = ā^{−w_a} e*_a; w gives ā^{−w_a}(p̄_a)⁻¹ e_a; t⁻¹ e_a = a^{−w_a} e_a. Result ((aā)^{w_a} p̄_a)⁻¹ e_a = (conj(α_a p_a))⁻¹ e_a, since aā is conj-fixed. So the result is again a `weylOn` with parameter α·p. [D]
- Sign: positive exponent. Three independent cross-checks agree: (i) local frame Gram entry Z'_aa = ā^{w} a^{w} p_a; (ii) the idele (ν^{2w_a})_∞ × (α_a)_T has norm 1, matching `frameScaleSq = realM^{2(ϱ−a)}/N` (MainTerm/Setup.lean:250 [V]); (iii) the same t gives u'_{a,a+1} = a⁻¹u, i.e. the character ψ_f(−u/(Mϖ')), consistent with realM' = ν·κ_gen. [D]
- Side of t: `translateByClassReps` = B_c⁻¹ γ B_c' with B_c = classBasis c = toBesselH(c.out)·latticeBasis (BesselLevelStructure.lean:158-166 [V]). With LB' = LB·t on the right, translate' = t⁻¹·translate·t, so translate'(w_p σ) = (t⁻¹ w_p t)·translate'(σ). t on the right of LB, t⁻¹ on the left of w: as F27 has it. [D]
- t is J-unitary (conj(a^{w})·ā^{−w} = 1), so it stays in G. With natural subtraction w_a = 0 for a ≥ ϱ, so α_a = 1 there without a case split. [D]

### weylElem commutes with classRep -- CORRECT, citation wrong

The substance is GlobalToLocal.lean:152-162 [V]: w_p acts on e, e* and classBasis is block diag(1, X, 1) there, because `besselLatticeBasis` is the identity on e, e* (Bessel/Basic.lean:640-658 [V]). classRep' = classRep as matrices, since t is trivial on X₀ ⊕ Ez. F27 cites BesselLevelStructure l.158 for classRep; that line is `classBasis`. `classRep` is Unfolding/Setup.lean:373 [V]. Fix the citation.

### 1(a) `cosetAmplitude_eq_kloostermanSum_smul` statement unchanged, proof changes only at l.867 -- CORRECT, misdescribed

Statement (GlobalToLocal.lean:845-906 [V]) has no head in it: unchanged. But l.867 (`obtain ⟨h_left, -⟩ := isIntegralOff_of_mem_termsOver hu hu' hσ hp h_over`) is textually verbatim too. The change is inside the proof of l.244-257, whose statement (rational p, rational hp) is also unchanged: after rewriting with the twisted l.152 it must feed `big_cell_factors_mem_intGL` (Bruhat/BigCell.lean:386-392 [V]) the head α·p, which needs (α_a p_a)⁻¹ integral off T. True since α is a unit off T. Say "the proof of l.244-257 changes", not "l.867".

### 1(c) "Two statements change" (l.152-162, l.468-480) -- FIXABLE (X1)

False as a count, and it contradicts F27's own §1.3 items 5 and 7. Statements that mention a head or the head density and therefore change:

1. GlobalToLocal.lean:152-162 `translateByClassReps_weylElem_mul` [V]
2. GlobalToLocal.lean:468-480 `toPlaces_translateByClassReps_weylElem_mul` [V]
3. GlobalToLocal.lean:922-940 `scaledOrbitalIntegral_smul_eq_cosetAmplitude`: the statement contains `let q := Units.map (ratToPlaces T) ∘ p` and `F.headDensity 𝔰.ϱ q 1` [V]. q becomes α_T·q.
4. SiegelTopBound.lean:551-615 `sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq` (h_weight and the conclusion's heads) [V]
5. SiegelTopBound.lean:637-698 [V]
6. SiegelTopBound.lean:846-966 (h_weight at l.867; ω at l.879) [V]
7. EnergyEstimate.lean:368-407 `gramScalar_mul_headDensity`: LHS head is α·y, RHS is `normalizingConst` = r_gen [V]
8. EnergyEstimate.lean:479-548 `mul_sum_norm_sum_cosetAmplitude_sq_le` (and the local `y` at l.592) [V]

Fix: replace the sentence by this list. Items 3 and 7 are the ones a porter would trip on, because their conclusions are equalities.

### 1(d) SiegelTopBound l.846-966 with ω' = α_T·ω -- CORRECT

The local lemmas are generic in ω; h_head stays a rational statement; r is a free variable of the lemma (l.846-867 [V]), so r_gen can be supplied. One addition: `x₀Part_mem_integralOff` (l.818-827 [V]) uses `inv_mem hT_basis` against the *untwisted* LB inside `vectorOfLastEntry`. After the port hT_basis speaks of LB', so integrality of LB is LB'·t⁻¹ with t ∈ intGL(integralOff T). That holds because a is a unit off T. `exists_places_integralOff` (FillingLevel.lean:117-136 [V]) works for any finite adelic matrix, so supp 𝔞 ⊆ T is obtained by choosing T for LB', not an extra hypothesis. One line; F27 should state it.

### α_ϱ = 1 keeps h_last alive -- CORRECT

z sits in the middle block, where t = 1. `frameProducts top top` is unchanged, column z of translate'(σ) is middle-supported (floor group plus unitarity), so `orbitPoint` and `vectorOfLastEntry` are verbatim. l.938 (`fun p ↦ by simp [ω, h_last]` [V]) needs ω' p ϱ = ω p ϱ, which is α_ϱ = 1.

### d_a = k − 1 + 2w_a -- CORRECT

`headDensity` exponent is `𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))` on modulus(p_a q_a)^{1/2} (Frames/Densities.lean:63-64 [V]; same at EnergyEstimate.lean:379 [V]). For a < ϱ this is k − 1 + 2w_a. `normalizingConst` carries `frameScaleSq v a ^ (k + 2 * a.rev)` at kPred (EnergyEstimate.lean:140-143 [V]), the same exponent. The a = ϱ term has w = 0 and contributes nothing.

### 1(e) Exact cancellation -- CORRECT, conditional

- modulus(α_a) = genIndex_T(α_a)^{-1}-type factor A^{−2w_a}, taken to the power d_a/2: headDensity(αy) = A^{−Σ w_a d_a}·headDensity(y). Needs supp 𝔞 ⊆ T and multiplicativity of modulus. [D]
- fs'_{v,a} = ν^{2w_a} fs_gen, product over f places, power d_a: r(fs') = ν^{2f Σ w_a d_a} r_gen = A^{+Σ w_a d_a} r_gen, using ν uniform in v. [D]
- The product is r_gen·√G with no remainder. The exponents on both sides are the same integer Σ w_a d_a, so nothing growing in k or A is left; an equality, not a bound. [D]
- Conditions, all outside F27: (i) F22 with the fixes of F22-REVIEW-FABLE (F1: Λ_gen in `IsAdmissible.scaledSiegelConst_le`, in w of `prod_poissonConst_eq`/`sieve_constant_le`, and in `h_covolume`; F2: BoundsDecay' displayed); (ii) F15's twisted sieve, whose body I did not re-derive [R]; (iii) `normalizingConst` redefined as r_gen. If (iii) is done but statement 7 above is left with the untwisted head, `gramScalar_mul_headDensity` is false by A^{Σ w_a d_a}, linear in k in the exponent. This is why X1 matters.

## Part 2

### "Verbatim" sites -- none found that needs the twist; table incomplete -- FIXABLE (X2)

Checked and agree with F27 that t does not enter [V for the source line, D for the argument]: Frames/FiberMeasures.lean:135-220; GlobalToLocal.lean:458-465; SiegelTopBound.lean:355-374 (X₀ coordinates of LB·t·e equal those of LB·e) and 382-409 (inclHFin' = inclHFin, sourceLevel unchanged); BesselLevelStructure.lean:129-130; Unfolding/Climbing.lean:359-372 (difference supported in middle rows); Unfolding/Terms.lean:430-462 (t is J-unitary for the lattice form).

Two defects:

1. **"BLS l.72 cosmetic" understates.** `range_inclHFin` (BesselLevelStructure.lean:136-144 [V]) is proved by `mul_mem (mul_mem _ hx.out) <;> aesop`, which needs LB ∈ agreeWithOneOn. LB' is not, since t ≠ 1 on e, e*. Fix: conjugate x by t first (diagonal t normalises the subgroup), then run the source argument on LB. Statement unchanged. `toLatticeBasis_mem_besselU` (l.101-111 [V]) needs LB', LB'⁻¹ block-triangular: one extra lemma that t is.
2. **The table was built from a grep of `besselLatticeBasis` and misses sites spelled `S.latticeBasis`** (`abbrev latticeBasis`, Unfolding/Setup.lean:329 [V]): BesselLevelStructure.lean:101-111, 136-144, 161-163; Unfolding/Setup.lean:555-558, 575-579; FillingLevel.lean:117-136; Unfolding/PoincareSeries.lean:82-84 (`Fits.exists_point_eq`); and the hypotheses at EnergyEstimate.lean:491, 572 and SiegelTopBound.lean:818, 847. I checked each: all close (verbatim or by the t-conjugation above). Add the rows.

Not checked by me: the 17 `classCoord_eq_fromBlocks` consumers and the CutoffIntegral consumers [R: F24, F26 not re-read in this pass].

### "Theorem C reaches these sites only through `finrank_targetForms_ne_zero`" -- FIXABLE (X3)

`targetDim_pos := D.finrank_targetForms_ne_zero.pos` (Reduction/ShortAndEnough.lean:403 [V]; SecondMoment/SpanningTheorem.lean:307-308 [V]) is correct. "Only" is not. A name cross-reference of the site files against UpperBound/, Determinant/, OneLift/, Congruences/, Reduction/ finds these further crossings [V by grep, bodies partly read]:

| Declaration (site file) | Consumer outside Spanning | Depends on LB'? |
|---|---|---|
| `isSpread_goodPoincare` (SpanningTheorem.lean:339) | ShortAndEnough.lean:421 | Yes: statement is about `goodPoincare` |
| `goodPoincare` = `goodProjTranslate s ∘ₗ D.poincare` (SpanningTheorem.lean:120) | ShortAndEnough.lean:181, 387, 420, 440 | Yes: `poincare` is built on latticeBasis |
| `poincareScale` = √(vol · `unipotentCovolume`)⁻¹ (SpanningTheorem.lean:143) | ShortAndEnough.lean (c_ss) | Yes: F22 moves unipotentCovolume to gen |
| `goodProjTranslate` (FillingAdmissible.lean:132) | UpperBound/Size/ArchimedeanSize.lean:480-538; Determinant/Twist/LongForms.lean:66-101; ShortAndEnough.lean:199-336 | Defined before the Poincaré map; appears basis-free, not fully traced |
| `sourceFormCoords` (FillingAdmissible.lean:125) | ShortAndEnough.lean:414 (`.nontrivial` only) | Indexed by (class, Bessel coord); used only for nontriviality |
| `isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt` (Climbing.lean:389) | UpperBound/Seesaw/GluedLevel.lean | No: generic in p, κ |
| `encard_le_of_isIntegral_norm_le` (RemainingTerms/Box.lean:77) | UpperBound/Size/ClassCount.lean | No: generic counting lemma |
| `decreasingPosition_paramW` (SpanningTheorem.lean) | Congruences/GaloisRepresentations/RowsFromEigensystems.lean | Parameter arithmetic; not traced |

Also `Determinant/Twist/LongForms.lean` imports `UpperBound.Size.ArchimedeanSize` directly, which imports `Unfolding.FillingAdmissible`.

So Theorem C consumes the *map* `goodPoincare` and the *scalar* `poincareScale`, not just a nonvanishing. I found no use that reads off a value the twist changes: ShortAndEnough uses the range of the map (l.387), spreadness (l.421), positivity of the scale, and nontriviality of the source. But F27 asserts this by a false cone statement rather than by checking. Fix: replace "only through" by the table above and add, for the first three rows, the one-line reason each consumer is insensitive (range and IsSpread are invariant under nonzero rescaling; `poincareScale_pos` holds for Λ_gen as for Λ; c_ss enters ShortAndEnough only as a positive constant -- the last point I read in the module docstring at l.19, not in the proof, so it needs a real check).

## Not covered

- F15 twisted GlobalSieve body and the SieveSystem axioms at primes of 𝔞 [R].
- F24 §2/§4, F26, RB2-SIEVE.md beyond what F22/F15/RB2E quote [R].
- `normalizedPoincare` in ShortAndEnough and how c_ss/poincareScale is spent downstream.
- ā = a at inert places: indices depend only on ideals, so the cancellation is unaffected [D]; the head algebra there was not re-read.

## Summary

| Claim | Verdict |
|---|---|
| Conjugation identity, sign, order, side of t | CORRECT |
| weylElem commutes with classRep | CORRECT (fix citation: Setup l.373 / GTL l.152) |
| 1(a) statement unchanged, proof at l.867 | CORRECT (the change is in the proof of l.244-257) |
| 1(c) two statements change | FIXABLE: eight change, list them (X1) |
| 1(d) SiegelTopBound with ω' | CORRECT (add the LB = LB'·t⁻¹ integrality line) |
| α_ϱ = 1, h_last | CORRECT |
| d_a = k−1+2w_a | CORRECT |
| 1(e) exact cancellation | CORRECT, conditional on F22 + its review fixes, F15, and X1 item 7 |
| Verbatim sites need no twist | CORRECT for those listed; table FIXABLE (X2) |
| Theorem C only via finrank_targetForms_ne_zero | FIXABLE: false as stated; enumerate crossings (X3) |

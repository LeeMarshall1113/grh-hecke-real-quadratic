**Verdict: FIXABLE.** No GAP found: every false or incomplete line below has a repair that I derived or that already exists in RB2-SIEVE. Fixes: (F-1) row P3 has the wrong exponent, it must be 𝔞^{b−a} / ν^{b−a}, not 𝔞^{−(ϱ−a)} / ν^{ϱ−a}; (F-2) row P1 is not "literal", `norm_Φ_frameProducts_sub_le` must keep the torus factor for its consumer Packing l.314-316; (F-3) §3 omits the one site where a k-th power of A really appears (SchurOrbit l.823-838 `hD_vol`, ColumnLattice l.245, IsLatticeTranslate l.223), so "no factor grows with k" is only true after RB2 §5.2 item A is applied and F24 must say so; (F-4) row B2 needs two further statement changes (ReducedPoints l.470 and l.308); (F-5) §3a's sentence about the other 477 `towerExp` hits is wrong as a classification, though the counts are right; (F-6) the windows m√d ≤ b and νκ_gen ≤ b^23 are derivable but only from one new `HasLogBound` instance for ϖ′, which rests on the F14 δ bound and on a bound for q′/towerDeg that I did not find stated; plus a new field 1 ≤ κ_gen and a direct proof of the rd window.

# Hostile review of F24-DELTAE-FIXES.md

Reviewer: Fable (referee subagent), 2026-11-28. Source: read-only clone a local copy, HEAD 72fead102f663d5c7a407964a13dc0cf9d977207 [V: `git rev-parse`]. Nothing was built or run from the clone. Paths below are relative to `grh/src/`.

Labels: [V] = I read the cited lines in this session. [R] = recalled from the method notes or from an earlier file without re-reading the line. Derivations marked "re-derived" were done by hand here, at paper level.

Notation as in F24: ϖ′ = m√−d, (ϖ′) = 𝔇·𝔞, A = N𝔞, τ a finite idele with τÔ = 𝔞Ô, ν = A^{1/2f}, |ϖ′|_v = m√d = ν·rd, κ_gen = M·rd/2π, |realM′| = ν·κ_gen, torus t = diag(τ^{ϱ−i} on e_i, 1 on X₀⊕Ez, τ̄^{−(ϱ−i)} on e*_i).

---

## 1. FrameMass l.206 and the rd-defined unitSphereMass: CLOSES

- [V] `New/Spanning/Unfolding/FrameMass.lean` l.113-114: `unitSphereMass` is a plain real number, (2π)^l / (v(ϖ)^(l−1/2)·(l−1)!). The phrase "measure 2/|ϖ|_v" exists only in the docstring l.109-112. No measure, no Haar normalisation and no Fourier transform is defined from it.
- [V] l.206-208: `h_different` uses `prod_deltaE_eq_rootDiscr_pow`. This is the identity that is false for ϖ′, as F24 says.
- [V] grep: `frameMass` / `unitSphereMass` occur in exactly two files (FrameMass.lean, FillingAdmissible.lean), 87 hits. Lemmas such as `card_mul_prod_frameMass_le` have no consumer outside FillingAdmissible.
- [V] `FillingAdmissible.lean` l.539-587: the only thing exported is the `IsAdmissible` field `scaledSiegelConst_le`. Its right side is `unipotentCovolume * frameScaleProd`, and `h_covolume` l.559-570 shows cov·Λ = C by definition (`Setup.lean` l.250-263: `unipotentCovolume := C / frameScaleProd`). The frame scale cancels.
- Conclusion: redefining `unitSphereMass` with rd in place of v(ϖ) changes only an internal constant. It is consistent with every consumer because the single consumer is ϖ-free. Nothing ties the normalisation to Fourier inversion or Plancherel at this site. F24's repair is sound.
- Side condition F24 should state: the per-place windows in FrameMass (l.88-89, l.133-134, l.150-151, all `D.le_of_hasLogBound` [V]) become statements about rd. `rootDisc_mem_Icc` (`Derivatives/Field/ChosenPlaces.lean` l.433-451 [V]) is itself proved through `prod_deltaE`, so it cannot be reused; the rd window needs a direct proof. See §6.

## 2. The three statement changes

### 2a. Box / ReducedPoints, entry-indexed M𝔞^e (row B2): CLOSES, two changes missing (F-4)

Re-derived. With latticeBasis′ = besselLatticeBasis·t and t diagonal:

- frameMatrix u a b for a < b lies in M·𝔞^{b−a}. So the index is e = b − a. F24 writes M𝔞^e without fixing e; it should name it.
- m ∈ 𝔞, hence M·m^e·𝓞 ⊆ M𝔞^e, and the covering-radius argument of `Box.lean` l.145-181 [V] gives a residue domain of norm ≤ b^26·m^e.
- The Gram–Schmidt side contributes (2π/(M√d))^e per entry [V: `Setup.lean` l.416-423 `ratTriangle = GS·scale(a)/scale(b)`, l.227-230 `basisScale`], so the product is b^26·(2πm/(M√d))^e ≤ b^26 once m ≤ M√d/2π, which is the window of §6. The exponent is e ≤ ϱ, not k. No growth with k.

Two statement changes F24 does not list:

1. [V] `ReducedPoints.lean` l.470-477 `existsUnique_mul_unitriangular_mem` takes a single `AddSubmonoid L` and a single domain `D` for all entries. With entry-dependent ideals it must take families L_ab, D_ab with L_ab·L_bc ⊆ L_ac (true: 𝔞^{b−a}·𝔞^{c−b} = 𝔞^{c−a}). The induction in the proof uses exactly that closure.
2. [V] `ReducedPoints.lean` l.308 `exists_classUnipotent_frameMatrix_eq`: for b < ϱ the form must have zero X₀ part. Otherwise the entry would need x ∈ 𝔞^{ϱ−a}, which is a different ideal from 𝔞^{b−a}. The statement has to split the Levi columns from the X₀ column.

### 2b. Packing l.216-224 (rows P1, P3): row P3 exponent is WRONG (F-1), P1 is not literal (F-2)

Re-derived from `Packing.lean` l.190-245 and l.286-345 [V].

- The true membership is γ(inl a, besselFrame b) ∈ 𝔞^{b−a}. This is what RB2-SIEVE §6.4 states [V]. F24 row P3 says 𝔞^{−(ϱ−a)} with repair factor ν^{ϱ−a} and cites RB2 §6.3. Both the exponent and the citation are wrong.
- With the correct exponent the new l.229 reads ν^{a−b} ≤ b^{23ϱ}·‖ratio‖ and the chain closes exactly: ε ≤ ν^{b−a}·κ_gen^{b−a}·b^{6n+2}·R·δ < ν^{b−a}, using 1 ≤ κ_gen and νκ_gen ≤ b^23. The exponent is b − a ≤ ϱ, not k.
- With F24's exponent as written, the comparison at l.229 is against ν^{ϱ−a} while the integrality gap is ν^{b−a}. For b < ϱ that leaves an unmatched ν^{ϱ−b}. It is a bounded power (no k), so this is a wrong line with a known repair, not a gap.
- Row P1 says `norm_Φ_frameProducts_sub_le` ports literally. Its consumer `h_gram` (l.314-316 [V]) combines it with `isIntegral_frameProducts` and `eq_zero_of_forall_norm_lt_one`. After the twist the frame products are in 𝔞^{2ϱ−a−b}-type ideals, not in 𝓞, so the bound must keep the factor ν^{−(2ϱ−a−b)} and `eq_zero_of_forall_norm_lt_one` must be the ideal version (x ∈ 𝔟 and ∏_v|x|_v < N𝔟 ⇒ x = 0). "Literal" loses the factor the consumer needs.

### 2c. SchurOrbit l.737 (row S3): local step exact, but the k-th power site is omitted (F-3)

Re-derived from `SchurOrbit.lean` l.663-776 [V].

- In `kernelBound_le` the Jacobian step l.702 cancels w^{2k} exactly for any real M. So the k-th power does not enter through l.737.
- Keeping w in the i-th power, `h_one_le` l.737 becomes ∏_v w²·P ≥ κ_gen^{2fΣ}·A^{Σ}·P ≥ 1 with Σ = w_j/2. Exact, and it needs 1 ≤ κ_gen again.
- However [V] `SchurOrbit.lean` l.823-824 obtains `exists_isAddFundamentalDomain_columnLattice` and l.838 uses `hD_vol : 1 ≤ volume D` via `le_mul_of_one_le_left'`. [V] `ColumnLattice.lean` l.245-273 proves `1 ≤ volume D`. After the twist the column lattice is ⊕_{a<i} 𝔞^{ϱ−a}Λ₀, of index A^{kΣ} in the old one (re-derived), so vol D′ ≥ A^{kΣ}. That factor is exactly what converts minorNorm^{−k/2} into minorNorm′^{−k/2}.
- If l.838 is ported "literally" with 1 ≤ vol D′, the leftover is A^{k·w_j/2}. That is a factor growing with k. F24 row S2 says "literal" and the headline says "No factor grows with k". Both are true only after RB2 §5.2 item A is applied (`hD_vol` becomes N𝔞^{kΣ} ≤ volume D, with matching changes to ColumnLattice l.245 and `IsLatticeTranslate` l.223-229, RB2 §4.3 [V]). RB2 §6.2 has the proof [V]. So the repair exists; F24 must add these three statement changes to §3 and cite item A next to the headline.

### 2d. Row O2

- [V] `Terms.lean` l.126: `termDiscNorm` = ∏_v‖Φ_v termDisc‖. With termDisc ∈ 𝔞^{−2ϱ(ϱ+1)}, ν^{−2efϱ(ϱ+1)} = A^{−eϱ(ϱ+1)} is an exact identity. Confirmed.

## 3. Single character convention (L): CLOSES

- [V] `Setup.lean` l.242-243 `selfDualChar`. F24's selfDualChar′ x = ψf(−τx/ϖ′) = ψf(−x/ϖ_loc) is the same object as F15's.
- [V] `Lib/Adelic/Adeles/StrongApproximation.lean` l.177-179 `forall_ψf_mul_eq_one_iff`: (∀u∈Ô, ψf(ux) = 1) ↔ ∀d∈𝔇, d·x ∈ Ô.
- BLS l.572 (`BesselLevelStructure.lean` l.572-589 [V]): the new place-by-place proof is correct. At each finite w, v_w(τ/ϖ′) = −mult_w(𝔇), and there is d ∈ 𝔇 of exact valuation mult_w(𝔇), so d·(τ/ϖ′)·x ∈ Ô for all d ∈ 𝔇 iff x ∈ Ô. The old proof's `span_deltaE` l.585 is no longer used. Sound.
- `FillingLevel.lean` l.451 (`self_dual := h_dual`) closes: the field is `(∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O` [V: `Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean` l.81], which is the statement above.
- BLS l.269-275 `h_fin` closes: χ′(M⁻¹τ⁻¹σ.2) = ψf(−(Mϖ′)⁻¹σ.2), which is what `prod_wave…` l.263-285 consumes [V].
- [V] `GlobalSieve.lean` l.242-263 `stdAddChar_div_deltaE` and l.270-295: F24's items 5 and 6 are correct. [V] `GlobalToLocal.lean` l.534-542 `psi_simpleRootSum_eq_unipotentChar` is in lattice coordinates and closes under (L).
- No second convention survives in the lines I read.

## 4. simpleRootSum τ⁻¹ correction: CLOSES

- [V] `Bessel/Basic.lean` l.638-658: `besselLatticeBasis` is the identity on e_a and e*_a; t commutes with it as F24 says.
- Re-derived: the (i, i+1) entry of t⁻¹ut is t_i⁻¹·t_{i+1}·u_{i,i+1} = τ⁻¹·u_{i,i+1}, uniformly, including the last simple root (ϱ−1, z) because t is 1 on Ez and τ on e_{ϱ−1}. So simpleRootSum_adelicToFin′ = τ⁻¹·(σu).2 is right.
- [V] `Climbing.lean` l.756 r = M·ϖ·(−t), l.765-768 `h_char`: with the corrected lemma and (L) it gives ψf(t·d) exactly.
- [V] `BesselFormula.lean` l.259-276, `hz_fin` l.273: the companion gives z.2 = 0.
- [V] grep: the lemma is used by name at exactly three places, BLS l.207, BesselFormula l.273, Climbing l.767. F24 says six callers; I could confirm only three by name.
- Caution F24 should record: the lemma is `@[local simp]` (BLS l.206-215 [V]). It can fire silently inside `simp` calls in BLS. I checked l.269-275 only. The other `simp` calls in that file are NOT VERIFIED.

## 5. towerExp: counts right, classification sentence wrong (F-5)

- [V] grep: 512 hits in 45 files; 35 hits in 7 files touch deltaE (4+1+1+2+16+4+7). F24's numbers are right.
- F24 says the other 477 "use it as an exponent of the level q₂". That is not what the grep shows [V]. The bulk are arguments to other P-objects: `P.partner` (52), `P.bigOmega` (39), `P.vacuumScale` (31), `P.jetScale` (27), `P.resolutionForms` (24), `P.E` (23), `towerDeg` (21), plus `P.periodFactor` (4), `P.sqrtNegDInE` (3), `P.relDifferentGen` (2), `P.dualVector` and others.
- [V] `PrimeDecomposition.lean` l.353-356: deltaE = differentGenPhase · relDifferentGen · sqrtNegDInE. So `relDifferentGen` and `sqrtNegDInE` are factors of the object being replaced. Their consumers (WeilData l.528-541, which uses `prod_deltaE`; ShortVectors l.699-701; TightFrames; JetConjugates [V grep lines only]) are not "pass-through". They are in F13 / R1-S-PRIME scope.
- NOT VERIFIED: whether the definitions of `bigOmega`, `vacuumScale`, `jetScale`, `periodFactor` depend on deltaE or relDifferentGen. I did not read them.
- Fix: replace the sentence with a per-object table and say which rows are owned by F13. This is a documentation error; I found no hit where the misclassification breaks a step of F24 itself.

## 6. The windows m√d ≤ b and νκ_gen ≤ b^23 (F-6)

How the source gets its windows [V]:

- `ChosenPlaces.lean` l.354-381: v(deltaE) = A₀·towerDeg·√d with A₀ = |P₀′(ξ)| and |log A₀| ≤ constantBound.
- l.421-430: instance `hasLogBound_deltaE`, exponents 10·logX and 12·logX, closed by `grind [D.scale_inequalities]`.
- `Magnitudes.lean` l.77-84 `scale_inequalities`: 1e12·constantBound ≤ log logB; 100·log logB ≤ logX; 1e6·logX ≤ logX₁; 1e6·logX₁ ≤ logB. l.503-504: levelPrime ∈ [b^10, b^11]. l.515: M ∈ [b^20, b^22].
- Every size window in FrameMass and FillingAdmissible is `D.le_of_hasLogBound` through that one instance.

Derivation for ϖ′:

- m√d = (δq′/2)·√d = A′·towerDeg·√d with A′ = δq′/(2·towerDeg).
- If |log A′| is at the constantBound scale, the same instance holds with the same exponents: x^10 ≤ m√d ≤ x^12.
- Then m√d ≤ x^12 ≤ b (x^36 ≤ b is already used at FrameMass l.181 [V]; it follows from 1e12·logX ≤ logB).
- And ν·κ_gen = M·m√d/2π ≤ b^22·x^12/2π ≤ b^23. Both windows follow.

What is missing:

1. A bound on δ. [V] F14-DELTA-SIZE.md §1 and its verdict (l.295-324): δ taken literally as absNorm 𝔇_{E₀/E₁} depends on s and d; F14 closes only conditionally, by choosing δ := |disc H̃(ζ_{q₀′})| (or any P-level uniform bound) and adding δ raw to constantBound (B1) with conjunct δ ≤ constantBound (B2). Under B1/B2, log δ ≤ log constantBound ≪ logX and the instance goes through. F24 must cite B1/B2 as a hypothesis of its windows. Without them the windows are not derivable.
2. A bound on q′/towerDeg. [R] RP-ROUTE-B §3 has q′ ≍ T ≍ x^11, consistent with towerDeg·(bounded), and the source proves `HasLogBound (towerDeg D.towerExp)` near Magnitudes l.473-488 with exponent 11·logX [V grep lines]. I did not find the line that states q′ = c·towerDeg with c bounded by constantBound. NOT VERIFIED; F24 should state it.
3. The lower bound 1 ≤ κ_gen is used in 2b and 2c. κ_gen = M·rd/2π and rd = m√d/ν with ν ≤ √3·δ [R], so κ_gen ≥ b^20·x^10/(2π√3·δ) ≥ 1 under B2. It should be a named field, as `one_le_abs_realM` is today (FillingAdmissible l.743-781 [V]).
4. The rd window needs its own instance `hasLogBound_rootDisc`, proved from rd = m√d/ν and the bound on ν, because the existing `rootDisc_mem_Icc` goes through the false product identity (§1).

None of these is a gap in the sense of the brief: no leftover k-growing factor and no false identity without repair. They are unstated hypotheses.

## 7. Not read / not verified

- The remaining `simp` calls in BesselLevelStructure.lean that may use the `@[local simp]` lemma (§4).
- Definitions of `bigOmega`, `vacuumScale`, `jetScale`, `periodFactor` (§5).
- The explicit relation between q′ and towerDeg, and ν ≤ √3·δ (§6 items 2, 3).
- F24 rows B1, F1, O1, S1, P2, T1 were read but not re-derived.
- Three of the six callers F24 lists for the simpleRootSum lemma (§4).
- F14 beyond §1 and the verdict; F22 and F23 were not re-read for this review.

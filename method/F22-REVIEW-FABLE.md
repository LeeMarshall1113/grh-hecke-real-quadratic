**VERDICT: FIXABLE.** No k-growing leftover survives in the port as F22 intends it, but F22 as written under-specifies it in two places where the literal reading does leave a k-growing factor. Fixes: (F1) condition (1) must also restate `frameScaleProd` as Λ_gen in the `IsAdmissible.scaledSiegelConst_le` field, in `w` of `prod_poissonConst_eq`/`sieve_constant_le`, and in FillingAdmissible `h_covolume`, and define `poissonConst'` with the genIndex(α) factor -- otherwise `h_const` loses A^{2E₁}; (F2) display `BoundsDecay'` and the two ported `h_scale` lines, so that trap T2 is avoided by a statement and not by a warning; (F3) condition 4 is derivable, drop its [R]; (F4) cite the second `logLevelMin` consumer; (F5) list the two restated CutoffIntegral lemmas.

# F22 review (hostile referee pass, Fable)

Target: `F22-ENERGY-KAPPA-GEN.md`. Source: lsernau/grh-lean, read-only clone, paths below relative to `grh/src/New/Spanning/` unless stated. Labels: **[V]** read at the cited file:line in this pass; **[D]** derived here on paper from [V] inputs; **[R]** recalled or taken from a project note without re-reading the source.

Notation: ϖ' = m√−d, (ϖ') = 𝔇𝔞, A = N𝔞, ν = m√d/rd, κ_gen = M·rd/2π, κ' = |realM'_v| = ν·κ_gen, w_a = ϱ−a, K = k−n⁷, f = number of infinite places.

## Point 1 -- condition 3 (head scale and character at T): agrees exactly

- t = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}) gives t⁻¹ w_p t : e_a ↦ p_a (aā)^{w_a} e*_a, so α_a = (aā)^{w_a}, positive exponent. [D] from RP-ROUTE-B.md:38 [V] and RB2-SIEVE.md:54-57, 496-502 [V].
- The sign is forced, not chosen: it is the same direction as frameScaleSq at ∞ (`realM^{2(ϱ−a)}/N`, MainTerm/Setup.lean:250 [V]). F22 states it as a condition on the consumer; it should say "forced by RP-ROUTE-B.md:38", as F15 Correction 2 already does [V].
- Character: ψ_f(−yz/ϖ') at T equals ψ_T(a⁻¹yz) with ψ_T self-dual, so `charOnPlaces` stays the source object (GlobalSieve.lean:73-74 [V]) and `hJ_T` is the source hypothesis verbatim (GlobalSieve.lean:1149-1151 [V]; FiniteSieveSystem.lean:280-296 [R via F15 Correction 1]).
- Exponent match, frequency side against scale side [D]:
  - Poisson frequencies (`densitySum_succ_le`, GlobalSieve.lean:620-644 [V]): F̃(x) = F(αx) has transform genIndex(α)·F̂(α⁻¹ξ), and the a⁻¹ of the character adds one, so the T-frequency is a^{−(2w_a+1)}y. At ∞, ‖c/fs'‖⁻¹ = ν^{2w_a+1}κ_gen^{2w_a+1}/(MN). e = 2w_a+1 on both sides.
  - Different last entries (`re_le_of_last_entries_ne`, GlobalSieve.lean:653-685 [V]): ξ' at T is α⁻¹·M⁻¹(t⁻¹−s⁻¹) = a^{−2w_a}y, and fs'/M carries ν^{2w_a}. e = 2w_a on both sides.
- Off T, a = 1, so `mem_ratIntegralOff_of_transform_ne_zero` (GlobalSieve.lean:270-295 [V]) ports unchanged.
- Agrees with F10-CHAIN-STATEMENTS.md:160-162 (flag ε, frequency a^{−(2w+ε)}) [V].

No mismatch; no A^{Δe·K/2}.

## Point 2 -- condition 4 (true twisted covolume): it is C/Λ_gen

F22 marks this [R]. It can be derived [D]:

- Per row a, the twisted free block has lattice index A^{w_a·#_a} with #_a = 2(w_a−1)+k+1 (columns e_b: a^{w_a−w_b}; e*_b: a^{w_a}ā^{w_b}; middle: a^{w_a}), and the skew diagonal has index exactly A^{w_a}, since (aā)^{w_a} lies in E⁺.
- The archimedean side contributes ∏_v κ'^{−2w} per root of weight w, i.e. ν-part A^{−w}. The two cancel root by root.
- Exponent count ∑_a 2w_a(k+2w_a) is that of Λ (Setup.lean:254-255, 260-263 [V]; CutoffIntegral.lean:409-422 [V]).
- Hence cov'_true is the Setup.lean:260 formula evaluated at κ_gen, and Λ(κ') = A^{E₁}Λ_gen with E₁ = ∑_{a<ϱ}(ϱ−a)(k+2(ϱ−a)).
- `lintegral_classCutoff_eq_unipotentCovolume` is an equality (CutoffIntegral.lean:728-745 [V]), so there is no slack to absorb a wrong choice: C/Λ(κ') would be false by A^{E₁}, not merely lossy.

Lemmas that must be restated, which F22 does not list (F5): `genIndex_det_freeBlock` (CutoffIntegral.lean:494-499 [V], = N^{−f} in source, picks up A^{∓w_a#_a}) and the `imSkewLattice` scale lemmas (CutoffIntegral.lean:595-633 [V], scale M/frameScaleSq, pick up (aā)^{w_a}).

Not checked: the downstream uses of `unipotentCovolume` in RemainingTerms (OrbitSize.lean:329-380, SchurOrbit.lean:800-810; grep hits only [V], bodies unread). They consume the true covolume, so they are consistent with C/Λ_gen in principle, but that is F15(b)/RB2 scope.

## Point 3 -- G1 cancellation: an identity

N(ϖ') = (m²d)^f and N𝔇 = rd^{2f}, so A = (m²d)^f/rd^{2f} and ν^{2f} = A exactly [D]. |Φ_v ϖ'| = m√d at every infinite place, so ν is uniform in v. Then ν^{feK}·A^{−eK/2} = 1 for every integer e, in particular e = 2w_a+1 and e = 2w_a.

Hypotheses this uses, which F22 should state next to the cancellation:
- supp 𝔞 ⊆ T, so that genIndex_T(a) = A. With a prime of 𝔞 outside T the identity degrades to an inequality in the wrong direction.
- denomIndex(a^{−e}y) ≥ denomIndex(y), used in the right direction in §3(c); the reverse inequality on `frequencyDecay` is the superseded RB2-SIEVE.md:70-73 [V] (trap T3).
- For the upper bound of `boundsDecay_prod` (GlobalSieve.lean:840-841 [V], B = (b^23)^{2ϱ+1}): e ≤ 2ϱ+1, ν ≥ 1, κ' ≤ b^23. The last is a window on ν that F22 assumes; not verified here [R].

## Point 4 -- gen/literal split

Verified consistent:
- (a) P'_i = P_gen,i; (b) r = r_gen: `headDensity` exponent d_a/2 on modulus(p_a q_a), d_a = k+1+2(ϱ−(a+1)) (Densities.lean:60-64, EnergyEstimate.lean:368-407 [V]) gives A^{−w_a d_a}, cancelling ν^{2w_a d_a f}; (c) decayConst' = decayConstGen·b^{2002n⁹f}.
- Weights are k-free: `globalWeight` exponents are n⁶ only (GlobalSieve.lean:889-1119 [V]).
- realM stays literal in Bessel frames, heads, and FillingAdmissible `h_kappa` (FillingAdmissible.lean:753-756 [V]); FillingLevel.lean:149-169 uses literal frameScaleSq in weylElem at ∞ [V]. Consistent. one_le_kappaGen holds (M ≥ b^19, rd ≥ 1).
- `prod_poissonConst_eq` is pure algebra (EnergyEstimate.lean:150-169 [V]) and ports for whichever Λ is fed to it.
- `logLevelMin`: defined with log(M·rootDiscr/2π) (UpperBound/.../AdmissibleData.lean:64-69 [V]); the period in ArchimedeanSize.lean:87-92 is ϖ-free [V]. So κ_gen is the scale required there, and b^19 ≤ κ_gen ≤ b^23 is the source window unchanged (AdmissibleData.lean:338-351, grep lines only).

**F1 (the one place a k-growing factor can enter).** F22 condition (1) names four definitional changes: decayConst, BoundsDecay', normalizingConst, unipotentCovolume. It omits that `frameScaleProd` must become Λ_gen in three further places:
1. the field `IsAdmissible.scaledSiegelConst_le`, stated with `(S.unipotentCovolume * S.frameScaleProd / card BesselCoord)^2` (Setup.lean:531-534 [V]);
2. `w` in `prod_poissonConst_eq` and `sieve_constant_le` (EnergyEstimate.lean:153, 291 [V]);
3. FillingAdmissible `h_covolume` (FillingAdmissible.lean:559-570 [V]), which cancels frameScaleProd against the definition.

If unipotentCovolume is moved to gen and any of these keeps the literal `S.frameScaleProd`, then `h_const` (EnergyEstimate.lean:294-301 [V], closed by `le_of_eq`) is off by (Λ(κ')/Λ_gen)² = A^{2E₁}, with E₁ linear in k. This is the mixing F10-CHAIN-STATEMENTS.md:264-267 warns about [V], and F22's table calls the product "invariant" without saying the field is restated. Call it trap T4. Also needed: `poissonConst' a := genIndex(α_a)·volÔ/∏_v fs'²` (source: GlobalSieve.lean:531-532 [V]), which is what makes P' = P_gen.

With F1 applied the cancellation in h_const is exact and nothing is left.

**F4.** F22 cites ArchimedeanSize as the consumer of logLevelMin. There is a second: `abs_log_mainSecondMoment_div_identitySecondMoment_sub_le` (FillingAdmissible.lean:628-687 [V]) spends logLevelTarget × (f·k) against mass ratios in D.rootDisc. The exponent grows with k, so this is where a wrong scale would hurt most. It is ϖ-free, so κ_gen is correct there too. Cite it.

## Point 5 -- traps

- **T1** (`frameScaleSq_le_realM_pow`, GlobalSieve.lean:773-777 [V], used at 838 and 1082): avoided in the written proof. §3(c) step 3 splits fs' = ν^{2w}·fsGen before bounding.
- **T3** (frequencyDecay monotonicity in the wrong direction): avoided. Steps 1 and 4 carry A^{−eK/2} explicitly.
- **T2** (`h_scale`, GlobalSieve.lean:638-639 and 668-669 [V]): only warned about. F22 never writes the statement of `BoundsDecay'` nor the two ported lines. **F2:** display
  - `BoundsDecay' T β ε` with flag ε ∈ {0,1}: hypothesis ‖c_v‖⁻¹ ≤ ν^ε·κ_gen/M at each v, T-frequency a^{−(2w_a+ε)}y (source shape: GlobalSieve.lean:514-517 [V]);
  - h_scale' for l.638-639: ‖2πi/(Φ_v ϖ')‖⁻¹ = ν·κ_gen/M, an equality, ε = 1;
  - h_scale' for l.668-669: 1/M ≤ κ_gen/M by one_le_kappaGen, ε = 0. The source uses one_le_abs_realM here; using it at κ' instead would insert ν with no matching a-power at T, i.e. a leftover A^{K/2}.

## Not covered by this pass

- Siegel step in GlobalToLocal with α-heads (RB2-SIEVE item 11) [R].
- `IsDualFamily.sum_le_of_fourier` body; FiniteSieveSystem inputs at primes of 𝔞 [R].
- RemainingTerms consumers of realM (Terms.lean:351-366, 551-557 seen by grep only; l.557 discards realM by one_le_abs_realM) -- F15(b)/RB2 scope.
- ā = a at inert places (F21 flag): indices depend only on ideals, so the cancellations above are unaffected [D], but the head algebra there was not re-read.
- Window κ' ≤ b^23, i.e. the admissible size of ν [R].

## Summary

Points 1-3 hold as identities. Point 4 holds once condition (1) is extended by F1; without F1 a literal reader gets A^{2E₁}. Point 5: T1 and T3 are avoided in the text, T2 needs the statement written (F2). No gap in the mathematics of the port was found.

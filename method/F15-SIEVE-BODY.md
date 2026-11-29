# F15 — Ported proofs: T-local sieve body (a) and leadingMinor / minorNorm' comparisons (b)

Source: lsernau/grh-lean @ 72fead10 (local clone, read only). Labels: [V] = read this session, [R] = recalled / not re-read.
Paths below are relative to `grh/src/New/Spanning/`. Clone was read, never executed.

## 0. Conventions (Route B)

- E = H~·K(zeta_q1). a = finite idele with a·Ohat = 𝔞·Ohat, a_w in O_w, abar = a. A = N𝔞. varpi' = m·sqrt(-d), (varpi') = 𝔇𝔞, varpi_loc = varpi'/a (local generator of 𝔇).
- nu = A^{1/2f} = m sqrt(d)/rd; kappa_gen = M·rd/2pi >= 1 (new IsAdmissible field); kappa' = nu·kappa_gen <= b^23.
- Weights w_i = rho - i, W_j = sum_{l<=j} w_l. Heads at T: alpha_i = (a abar)^{w_i}, genIndex(alpha_i) = A^{2 w_i}. Heads at infinity scaled by fs'_v(i) = (nu kappa_gen)^{2 w_i}/N = nu^{2 w_i}·fs_gen.
- charOnPlaces' = psi_f(-·/varpi') ∘ adeleOfLocal = psi_T(a^{-1}·) where psi_T is self-dual at varpi_loc. Needs supp 𝔞 ⊆ T (forced by hT_basis).
- Hypothesis supplied by consumers (NOT proved here): hJ_T, the T-local sieve system with alpha-twisted heads, exists_places_integralOff(T), the IsDualFamily Poisson input, SieveSystem axioms.

## 1. Item (a): GlobalSieve.lean (1206 lines, all [V])

### 1.1 Source statement (l.1145-1164 [V])
`sieve`: Re of sum over t in U, p, q of prod_v bandLimit n (x v p t)(x v q t) · J_T n (y p t)(y q t) is <= (prod_{i<n} poissonConst i)·((prod_v (1+b^{-1})^10/deg v)·mass_T + b^(2403 n^9 f)·decayConst). Assembly: Gamma = b^(400 n^9 f), eps = decayConst·b^(2002 n^9 f), plus len_le [V].

### 1.2 Ported statement
Same, with: charOnPlaces' / alpha-twisted heads / fs' at infinity / BoundsDecay' with flag eps in {0,1}; poissonConst replaced by P'_i := genIndex(alpha_i)·P_i(kappa'); decayConst := decayConst_gen (redefined at kappa_gen); output constant b^(2403 n^9 f)·decayConst_gen (unchanged exponent).

### 1.3 Line-by-line classification
| lines | content | status |
|---|---|---|
| 62-97 | selfDualChar_apply, charOnPlaces, charOnPlaces_evalPlaces, globalChar | CHANGED: use charOnPlaces' (D1: psi_f(-x/varpi') on adeleOfLocal = psi_T(a^{-1}x), needs supp 𝔞 ⊆ T) |
| 99-103 | frequencyDecay | verbatim |
| 107-197 | ratPoint, absNorm_denominator_le, frequency_term_le, sum_frequencies_le | verbatim |
| 199-222 | measurePreserving_scale_evalPlaces | verbatim |
| 225-263 | coe_stdAddChar_apply, wave_two_pi_I_mul verbatim; stdAddChar_div_deltaE | CHANGED (D1) |
| 265-295 | mem_ratIntegralOff_of_transform_ne_zero | CHANGED (D2): dual of Ohat^(T) wrt psi_f(·/varpi') is y in 𝔞 = O off T; so y in ratIntegralOff T still |
| 297-404 | extendToAdeles + lemmas verbatim; integral_stdAddChar_mul_extendToAdeles | via D1 |
| 408-481 | sum_ratPoint_le_mul_add_integral_of_fourier_le | CHANGED: alpha-twist, factor genIndex(alpha), frequencies a^{-e} y_T (e = 2w_i+1 Poisson, e = 2w_i different-last-entries); uses reindexing y -> y/varpi' and IsDualFamily.sum_le_of_fourier [R: not read] |
| 483-551 | BoundsDecay, scaledEntry, poissonConst | CHANGED (flag eps, e, fs', P') |
| 553-608 | formal lemmas | verbatim |
| 610-644 | densitySum_succ_le | CHANGED (e = 2w+1, genIndex(alpha)) |
| 653-724 | re_le_of_last_entries_ne, re_sum_sum_le_densitySum_add | CHANGED (e = 2w) |
| 726-762 | densitySum_succ_le_mul_densitySum_add, densitySum_le | verbatim with P' |
| 770-777 | frameScaleSq_le_realM_pow | CHANGED to kappa_gen form |
| 779-794 | prod_abs_realM | REPLACED: false for realM'; not used inside GlobalSieve itself; used in EnergyEstimate l.208 (see 1.6) |
| 800 | decayConst | redefined at kappa_gen |
| 818-857 | boundsDecay_prod | CHANGED (G1 repair, see 1.4) |
| 861-887 | headProduct* | verbatim |
| 889-903 | prod_max_inv_norm_mul_sqrt_genIndex_le | CHANGED (nu^{2W} in hypothesis and r) |
| 909-921 | inv_norm_prod_frameScaleSq_le | CHANGED (N^{j+1} nu^{-2W}) |
| 923-966 | globalWeight, globalWeight_scaledHead | CHANGED (twisted partial products a^{2W_j} delta_j) |
| 974-995 | isIntegral_headProduct_and_norm_le | CHANGED: delta_j in 𝔞^{-2W_j}, ||Phi delta|| <= b^(120 n^2) nu^{-2W} |
| 1006-1036 | globalWeight_scaledHead_le | CHANGED, same bound b^(120 n^8 f i) |
| 1043-1072 | sum_globalWeight_le | CHANGED count (nu-weighted packing), same bound b^(130 n^9 f) |
| 1076-1094 | one_le_pow_mul_prod_poissonConst | verbatim at gen |
| 1103-1119 | sq_sum_globalWeight_le | verbatim |
| 1145-1204 | sieve assembly | CHANGED constants only, same exponents |

### 1.4 Ported proofs of the changed lemmas

**(i) Poisson constant.** P'_i = genIndex(alpha_i)·P_i(kappa') = A^{2 w_i}·P_i(nu kappa_gen) = P_gen,i exactly, for each i, because the nu^{2 w_i} in fs' cancels A^{2w_i} (nu^{2f}=A). Hence prod P' = r_gen^2·w_gen. This is simpler than the aggregate A-power bookkeeping of F12 1.2 step 3 and agrees with it.

**(ii) BoundsDecay' and the G1 repair.** Decay at T is with frequencies a^{-e} y_T. The decay constant carries the flag eps and the bound ||c_v||^{-1} <= nu^eps kappa_gen/M. Product over v of the nu^{f e K} factors cancels against A^{-eK/2} exactly (nu^{2f} = A); do NOT discard the factor by monotonicity (that would lose nu^{feK}). denomIndex monotonicity is used only for the 1/denomIndex^3 factor. Result: decayConst_gen·b^(2002 n^9 f). Keeping decayConst at kappa' (RB2-SIEVE §1) is superseded by G1.

**(iii) Twisted product formula.** Source: sqrt_genIndex_le_prod_norm (Lib/Adelic/Adeles/SemilocalProducts.lean l.300-375 [V]) needs only y != 0 and y in ratIntegralOff S. Apply it to delta itself: sqrt genIndex(a^{2W} delta_T) <= prod_v nu^{2W} ||Phi_v delta||. (Target form of l.889-903.)

**(iv) Count and weights.** Source count (RemainingTerms/Box.lean encard_le_of_isIntegral_norm_le l.1-140 [V]): 1-separation from "algebraic integer with all conjugates < 1 is zero" plus packing (1+2r)^{|iota| f 2}. Port: x in 𝔞^{-m}, x != 0 implies max_v nu^m ||Phi_v x|| >= 1 (since N(x 𝔞^m) >= 1 gives prod >= A^{-m}... and nu^{2f m} = A^m). Same packing with radii rescaled by nu^m; the count and the b^(130 n^9 f) bound are unchanged.

**(v) Head weight bound.** globalWeight_scaledHead_le: partial product a^{2W_j} delta_j integral, ||Phi delta_j|| <= b^(120 n^2) nu^{-2W_j}; inverse norms times sqrt genIndex combine through (iii); the nu powers cancel in the product, leaving b^(120 n^8 f i).

**(vi) Assembly.** Gamma = b^(400 n^9 f), eps = decayConst_gen·b^(2002 n^9 f), output b^(2403 n^9 f) decayConst_gen: exponent budget 2403 unchanged [V arithmetic].

### 1.5 Hostile checks
1. alpha sign convention: fixed by consumer (RB2d item 11). If the consumer chooses alpha^{-1}, genIndex(alpha) flips and P' != P_gen. FLAG.
2. supp 𝔞 ⊆ T is essential for D1; hT_basis forces it. If T is chosen before 𝔞 this must be re-ordered.
3. e-shifted frequencies: Poisson uses e=2w_i+1, different-last-entries e=2w_i. If either off by one, the nu cancellation in (ii) fails by one factor of nu^{f}. Checked against l.610-724 [V].
4. prod_abs_realM false for realM'. EnergyEstimate l.208 (h_kappa) uses it; the consumer must supply the kappa_gen version (see 1.6).
5. The "monotonicity" trap in (ii): easy to discard nu^{feK}. Do not.

### 1.6 EnergyEstimate l.100-345 [V]
normalizingConst (l.140-143), prod_poissonConst_eq (l.150-169): ports with P' = P_gen (clean). scaledSiegelConst_mul_decayConst_le (l.183-259) uses prod_abs_realM at l.208: must be redone at kappa_gen (statement is the same with realM replaced by the gen version, since decayConst is at kappa_gen). sieve_constant_le (l.273-345): verbatim after that.

### 1.7 Verdict (a)
**CLOSED on paper**, conditional on the consumer-supplied items: hJ_T (alpha-twisted head sieve system), alpha sign convention, IsDualFamily.sum_le_of_fourier and SieveSystem axioms (not re-read; ported statement shape matches). No failing step found inside GlobalSieve itself.

## 2. Item (b): leadingMinor and minorNorm'

### 2.1 Source lemma: Unfolding/Terms.lean l.564-581 [V]
`IsNear.norm_map_leadingMinor_sq_le`: for near gamma, ||Phi_w leadingMinor_l(frameProducts gamma)||^2 <= b^(270 n^2). Proof [V]: IsNear.norm_frameProducts_le (l.541-562) bounds entries by b^(134 n) (after discarding the realM factor with `grw [← one_le_abs_realM, one_pow, one_mul, h_box, …]`); then `det_le`, `Nat.factorial_le_pow`, and exponent check (l+134 n l)·2 <= 270 n^2 [V].

### 2.2 Ported statement
Frames twisted by tau: entries Z_ij of frameProducts' satisfy ||Phi_w Z_ij|| <= b^(134 n) nu^{-(2 rho - i - j)} (nu-sharpening; the discarded one_le_abs_realM step is where nu enters: realM' = nu·realM_gen and one keeps the power instead of discarding it). Weighted det_le: ||A_ij|| <= B x_i y_j implies ||det A|| <= l! B^l prod x_i prod y_j (Leibniz expansion: each permutation term has the same weight prod x_i y_{sigma(i)} = prod x_i prod y_j). Hence
  ||Phi_w delta_l||^2 <= b^(270 n^2) nu^{-2 w_l}, w_l = 2 sum_{a<min(l,rho)} (rho - a)
(the permutation weight sum(2rho - i - sigma(i)) is constant [V by algebra]). Same b^(270 n^2) budget.

### 2.3 Step classification
- norm_frameProducts_le: CHANGED only by the nu^{-(2rho-i-j)} sharpening; box hypothesis unchanged.
- det_le: replaced by weighted det_le (new; [R] source det_le not read, but the weighted version is proved from Leibniz directly).
- factorial and exponent check: verbatim.

### 2.4 Size.lean comparisons (l.588-691 [V])
Definitions read: minorNorm j gamma = |Norm(leadingMinor (frameProducts gamma) j)| / N^(2 (j-rho) f) (BorderedDeterminant l.419 [V]); termDiscNorm = prod_v ||Phi_v termDisc|| (Terms l.126 [V]); termDisc = |D_{rho+1}|^2 - N^2|D_rho|^2 with ||Phi termDisc|| <= ||Phi D_{rho+1}||^2 (Terms norm_map_termDisc_le [V]).
- enorm_amplitudeSum_le_of_termDiscNorm_le (l.588): hypothesis h_disc_le : termDiscNorm <= N^f minorNorm j. Ported: minorNorm'_j = A^{w_j} minorNorm_j, termDiscNorm' = A^{rho(rho+1)} termDiscNorm. For j >= rho, w_j = 2 sum_{a<rho}(rho-a) = rho(rho+1): the weights MATCH, so h_disc_le' follows from h_disc_le by multiplying by A^{rho(rho+1)}. This is the check RB2-SIEVE §4.2 only recalled; now checked: CONFIRMED for j >= rho. For j < rho (K-set cases) see 2.5.
- enorm_amplitudeSum_le_orbitBound (l.654): K = {N^f minorNorm j < termDiscNorm}, K_stable via frameDisc_frameGram_inv_mul_mul_of_mem_besselU and leadingMinor_frameGram_besselU_mul. Twisting by tau commutes with besselU conjugation (tau is a scalar idele on the frame), so K'_stable ports verbatim. Formal.
- l.483 enorm_amplitudeSum_le_orbitBound_top: use of one_le_prod_norm_Phi (l.533-534) is the norm-of-nonzero-integer >= 1 fact; ports with 𝔞-integrality (delta in 𝔞^{-2W}, times a^{2W}): verbatim after the twist.
- l.746 enorm_amplitudeSum_le_tsum_termSize: formal.

### 2.5 Hostile checks (b)
1. maxGauge uses minorGauge (subframeMinor / isotropicRowsIndex, BorderedDeterminant l.438-447 [V]), NOT minorNorm. The weight match above is for minorNorm / termDiscNorm in Size l.588-691. Whether minorGauge' carries the same A-power was NOT checked: FLAG, belongs to the consumer in Data.lean levelGauge (l.74) / orbitBound (OrbitSize l.58 [V]).
2. For j < rho: w_j < rho(rho+1), so h_disc_le at j needs an extra A^{rho(rho+1)-w_j} >= 1, which goes the WRONG way if the source inequality is termDiscNorm <= N^f minorNorm j: multiplying termDiscNorm by A^{rho(rho+1)} but minorNorm by A^{w_j} < A^{rho(rho+1)} breaks it. In the source this branch is the set K (strict inequality N^f minorNorm j < termDiscNorm), used only to exclude, and the bound there is by orbitBound, not by comparison. So the j<rho case never needs h_disc_le [V from l.654 structure], but the claim must be rechecked by whoever ports orbitBound with the A-power (unread: tsum_amplitudeMajorant_orbit_le).
3. minorNorm denominator exponent 2(j-rho)f uses truncated subtraction for j<rho [V def]; only j = rho+1 gets a nonzero power; consistent with weights above.
4. Weighted det_le is not in the source; proof is short but new text: Leibniz, each term has identical weight. Fine.

### 2.6 Verdict (b)
**leadingMinor: CLOSED** (nu-sharpening plus weighted det_le).
**minorNorm' comparisons (Size l.588-691): CLOSED for the weight match at j >= rho** (A^{rho(rho+1)} on both sides, checked against definitions). **GAP (narrow)**: the j < rho branch and minorGauge' (used in maxGauge/levelGauge) were not verified; failing step is the A-power bookkeeping of minorGauge' (isotropicRowsIndex twisting) in Data.lean/OrbitSize, unread.

## 3. Unread items
SieveSystem axioms; IsDualFamily.sum_le_of_fourier; source det_le; tsum_amplitudeMajorant_orbit_le; Gain l.866-917, FrameParts l.650/686, GlobalToLocal l.199, OrbitSize l.82 callers; SiegelTopBound and GlobalToLocal head construction (source of hJ_T); RB1-SEESAW, RB1C, RB1E, RB1G, F2F3-SIEVE-MARGINS; minorGauge A-power.

## 4. Verdicts
- (a) T-local sieve body: CLOSED on paper (conditional on consumer-supplied hJ_T, alpha convention, unread SieveSystem / sum_le_of_fourier).
- (b) leadingMinor: CLOSED. minorNorm' comparisons: CLOSED for j >= rho; narrow GAP on minorGauge' / j < rho A-power bookkeeping.

## Corrections after Fable review (F15F20-REVIEW-FABLE.md, 11-28)

1. **charOnPlaces (statement fix; the body was already right).** l.25 is wrong. The port keeps
   charOnPlaces := ψ_f(−·/ϖ_loc) ∘ adeleOfLocal, which is self-dual, so hJ_T is the source hypothesis
   verbatim (supplied by FiniteSieveSystem.lean:280-296). The twist goes into the Poisson frequency:
   f′ y = ratPoint(2πi/(Φ_v ϖ′)/r_v ; a^{-1} y). Stating hJ_T for ψ_T(a^{-1}·) would force e = 2w_i
   against ε = 1 and lose A^{(k−n^7)/2}, so it must not be used. §1.4(ii) already computes with the
   correct object.
2. **α sign.** It is forced by t e_a = a^{ϱ−a} e_a (RP-ROUTE-B.md:38) and lattice integrality; it is not a choice.
3. **§2.5 item 2 (K split).** It was backwards. By Size.lean:669-692, K = termDisc ≠ 0 forces j = top.
   Replace it with F20 §2.2.
4. **Notation.** In §1, `w` means ϱ−i. In §2 and in F20 it means w_j = 2Σ_{a<min(j,ϱ)}(ϱ−a). Read §2's w as w_j.
5. **The vol D lemma** is proved on paper at RB2-SIEVE.md:514-547 (§6.2), not merely stated. The reviewer
   re-derived it from SchurOrbit.lean:223-229, 354-403 and ColumnLattice.lean:245-273.
6. **F20's failing line.** It is h_one_le at SchurOrbit.lean:737 (prod_kernelBound_le), not hw at l.712-713.
   This is cosmetic; the loss is still ≤ A^{i w_j/2}, so no k-th power is lost.


## Corrections after Codex review (docs/peer/CODEX-F15-*-REVIEW-2026-11-28.md, triaged in F26)


**N-F15-1 (Codex F15 review, change 1).** Correction 1 also governs §0 l.11 and §1.2 l.20.
- Read l.11 as follows. charOnPlaces := ψ_f(−·/ϖ_loc) ∘ adeleOfLocal, with ϖ_loc = ϖ′/a. It is
  self-dual at every place of T. On the T-part, the global character ψ_f(−y/ϖ′) equals
  charOnPlaces(a_T⁻¹y_T). That identity is the Poisson frequency, not the sieve character (F24 §1).
  It needs supp 𝔞 ⊆ T (F24 §4).
- Read l.20's "charOnPlaces′" as the unchanged self-dual charOnPlaces. The twist is carried only by
  the Poisson frequency f′y = ratPoint(2πi/(Φ_vϖ′)/r_v ; a⁻¹y) and by the α-twisted heads.
- In SiegelTopBound l.67-77, `adelicFrequency` uses −ϖ_loc⁻¹ = −τϖ′⁻¹ and `localFrequency` uses
  −ϖ_loc = −ϖ′τ⁻¹ (F24 §1a, row 31).
- The rational Fourier reindexing y ↦ y/ϖ′ (GlobalSieve l.408-481) and the archimedean factor keep
  the global ϖ′ (F24 §2 item 5).

**N-F15-2 (Codex F15 review, change 1 and verdict).** The caller obligation of (a), stated at the
source lines.
- At EnergyEstimate l.590-593 the source defines the local heads as
  `y p t := Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t`.
- Under Route B they become y′ p t a := α_a · ratToPlaces T (padTuple … t a).
  - α_a = (aā)^{w_a} at T. The sign is forced (corr. 2).
  - α_ϱ = 1, so the last entry t is untouched.
  - The archimedean heads `x v p t` keep the rational p; frameScaleSq changes as in §0 l.10.
- `hG.exists_intermediateGroup_sieveSystem` (FiniteSieveSystem l.280-296) is used verbatim:
  - its character is the self-dual charOnPlaces (corr. 1);
  - `IsFillingData` comes from FillingLevel l.532-552.
- The bridge `h_siegel` (`mul_sum_norm_sum_cosetAmplitude_sq_le`, EnergyEstimate l.597-604) must be
  restated with y′.
  - Its paper statement is RB2-SIEVE.md §6.1 items 11-12 (l.496-512), via t⁻¹w_p t = w_{αp}.
  - That statement rests on `cosetAmplitude_eq_kloostermanSum_smul`, which nobody has read.
  - Until it is line-checked, verdict (a) is conditional on it, and so is PAPER.md l.32's "the
    sieve body is closed on paper". PAPER.md should say so.
- `IsDualFamily.sum_le_of_fourier` (Lib/Adelic/Adeles/StrongApproximation l.661-692) is stated for
  `stdAddChar E` and contains no ϖ, so it leaves the unread list of §3.

**N-F15-3 (Codex F15 review, change 3).** The citation in §2.4 l.96, "Terms norm_map_termDisc_le",
is wrong.
- The lemma is OrbitSize.lean l.67-74: ‖Φ_v termDisc‖ ≤ ‖Φ_v leadingMinor(frameProducts) ⊤‖².
- Its consumer is OrbitSize l.82.
- termDiscNorm itself is Terms l.126.

---------------------------------------------------------------------------------------------

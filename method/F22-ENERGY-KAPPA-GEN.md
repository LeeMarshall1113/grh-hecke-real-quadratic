# F22: EnergyEstimate l.208 (h_kappa) under the gen normalisation

Written 2026-11-28 19:45 EST. Paper level only. **Nothing here is Lean-checked.**
Source: lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207, local clone, read only. Nothing
from the clone was executed.
Labels: [V] = source lines read this session; [R] = taken from a project note or recalled, not re-read.
Paths are relative to `grh/src/New/`.

Question: F21 row 26 left a GAP at `EnergyEstimate.lean` l.208, conditional on F10's gen normalisation.
This note line-verifies that normalisation.

## 0. Data (Route B)

- ϖ′ = m√−d; (ϖ′) = 𝔇𝔞; τ is a finite idele with τÔ = 𝔞Ô and supp 𝔞 ⊆ T; A = N𝔞 [R F21 §0, F15 §0].
- ν := A^{1/2f} = m√d/rd, with ν ∈ [√3, √3δ] [R F21 §0].
- The literal value |realM′_v| = M·m√d/2π = ν·κ_gen, where **κ_gen := M·rd/2π** [V Setup l.223 def; R values].
- w_a := ϱ − a, K := k − n⁷, and f is the number of infinite places of E.
- A = ν^{2f} identically. Every cancellation below is this identity.

## 1. The source lemma and every place κ enters it [V EnergyEstimate l.173-259]

`scaledSiegelConst_mul_decayConst_le` (l.183-187):

  sSC · (volÔ^n (dim/Λ)² / c_G^f) · decayConst ≤ b^{n⁹f} · (dim · iSM · cov²),
  with Λ = frameScaleProd and cov = unipotentCovolume.

How the proof runs [V]:
- s := √rd (l.192-194), Q := M s²/2π (l.200), x := Q^{2ϱ+1}/(MN) (l.201).
- **l.208, h_kappa:** ∏_v |realM v| = Q^f, by `rw [prod_abs_realM, hs_sq]`.
- h_left (l.214-219): LHS = c·A_pl^f. It unfolds scaledSiegelConst, unipotentOrder, siegelConst and
  decayConst, and uses h_kappa. Here c = #reducedImage·#Classes·(dim/Λ)², and **Λ stays opaque.**
- h_right (l.220-228): dim·iSM·cov² = c·B^f. It unfolds unipotentCovolume only down to "…/frameScaleProd";
  **Λ stays opaque** and cancels against the Λ in c.
- hQ (l.230-232): 1 ≤ Q, from `one_le_abs_realM` through h_kappa.
- h_place (l.233-242): A_pl = B·(k-free factor)·x⁻¹^{n⁷}. This is an exact identity. Its k-dependent powers of s
  cancel only because Q carries exactly s² = rd:
  - A_pl has (2/s²)^k · x^K ∝ s^{−2k+2(2ϱ+1)K};
  - B has (s²/2)^{2ϱ(k+ϱ)};
  - with K = k − n⁷, both are s^{4ϱk} up to k-free powers.
- h_factor (l.245-257): the k-free factor is ≤ b^{n⁹}. It uses hQ, M_le_b_pow, N_le and ϱ ≥ 10⁵. Its slack is
  k-free.

There are four entry points for κ in this lemma, and no others [V, l.183-259 read in full]:
1. decayConst, through |realM v|^{(2ϱ+1)K} (GlobalSieve l.800-802 [V]);
2. Λ, inside w on the left and inside cov on the right. It is opaque, and it must be the same Λ on both sides;
3. h_kappa (l.208);
4. hQ (l.230-232).

scaledSiegelConst, siegelConst, identitySecondMoment and unipotentOrder are ϖ-free [V Setup l.268-271 and
l.470-492].

**The literal port fails, as F21 said.** With realM′, the left side of h_kappa is (νQ)^f. A_pl then gains
ν^{(2ϱ+1)K} at each place and B gains nothing. The leftover is ν^{f(2ϱ+1)K} = A^{(2ϱ+1)K/2}, a k-th power,
against a k-free budget of b^{n⁹} per place. I confirm F21 row 26.

## 2. The ported statement at l.208, and its proof

Gen objects. These are new definitions; realM itself is unchanged.

- kappaGen := M·rootDiscr E/(2π). New admissibility field: one_le_kappaGen : 1 ≤ kappaGen. It holds because
  M = p₀p₁ ≥ b^{20} [R RB2-SIEVE §6.3] and rd ≥ 1 [V EnergyEstimate l.193, `one_le_rootDiscr`].
- frameScaleSqGen a := kappaGen^{2(ϱ−a)}/N.
- frameScaleProdGen Λ_gen := ∏_v ∏_{a≤ϱ} frameScaleSqGen a^{k+2(ϱ−a)}.
- decayConstGen := ∏_v scaledVolumeRatio·(|kappaGen|^{2ϱ+1}/(MN))^{k−n⁷}.
- unipotentCovolume′ := (M^{2d+ϱ}/N^k)^f / volÔ^d · √√|disc E|^ϱ / Λ_gen. This is Setup l.260-263 with
  frameScaleProd replaced by Λ_gen, so unipotentCovolume′ = C/Λ_gen = ν′.

**Ported lemma (l.183′).**

  sSC · (volÔ^n (dim/Λ_gen)²/c_G^f) · decayConstGen ≤ b^{n⁹f} · (dim · iSM · unipotentCovolume′²).

**Ported hypothesis at l.208:**

  h_kappa′ : ∏_v |kappaGen| = Q^f,   with Q = M·s²/(2π) and s² = rd.

*Proof.*
1. kappaGen > 0, so |kappaGen| = kappaGen.
2. The product of a constant over the f places is kappaGen^f (`prod_const`, `card_univ`).
3. kappaGen = M·rd/2π = M·s²/2π = Q, by `hs_sq` (l.192-194). ∎

h_kappa′ is true by definition. It uses neither `prod_abs_realM` nor `span_deltaE`.

hQ′ is 1 ≤ Q, which is one_le_kappaGen. All other steps (h_left, h_right, h_place, h_factor and the final
`gcongr`) are l.209-259 verbatim with realM v replaced by kappaGen. They are valid because:
- (i) these steps see κ only through Q and hQ;
- (ii) Λ_gen is opaque and the same on both sides (Λ_gen in w_gen, Λ_gen in unipotentCovolume′);
- (iii) every other constant is ϖ-free.

Proof-engineering note: with a constant κ, `simp` may close h_left through `prod_const` before it reaches
h_kappa′. The identity is still a true identity of reals, so `ring`/`field_simp` closes it. The risk is
mechanical only.

## 3. Does the sieve deliver exactly the gen left side? (G1, line-checked)

The left side of l.183′ is what `sieve_constant_le` feeds in at l.312-323. It is sSC·w·decayConst, after
`prod_poissonConst_eq` (l.288) has split ∏P into r²·w. So three things must hold.

**(a) ∏_i P′_i = r_gen²·w_gen, exactly.**
- P′_i = genIndex(α_i)·volÔ/∏_v fs′_{v,i}², with fs′_i = (νκ_gen)^{2w_i}/N = ν^{2w_i}·fsGen_i.
- So P′_i = A^{2w_i}·ν^{−4w_i f}·P_gen,i = P_gen,i.
- `prod_poissonConst_eq` (l.150-169 [V]) is pure algebra in the positive scales, so it holds at gen.
- This assumes genIndex(α_i) = A^{2w_i}, with α_i = (aā)^{w_i} [R F15 §1.4(i), RB2-SIEVE §2].

**(b) The Siegel constant r is r_gen.**
- In gramScalar_mul_headDensity (l.368-407 [V]) and headDensity (Frames/Densities l.60-64 [V]), the exponent
  of entry a is d_a = k+1+2(ϱ−a−1) = k−1+2w_a.
- The infinite factor ∏_v ‖fs′_a Φp_a‖^{d_a} carries ν^{2w_a d_a f} = A^{w_a d_a}.
- The twisted head density modulus(α_a p_a)^{d_a/2} carries A^{−w_a d_a}.
- The product is exactly r_gen. Hence h_siegel′ has r_gen² on the left, and l.614 divides by the same r_gen²
  that (a) produces.

**(c) decayConst′ = decayConstGen·b^{2002n⁹f}, exactly.**

Source mechanism [V GlobalSieve l.135-172, 818-857]:
- In `frequency_term_le`, √genIndex(y_T)^K ≤ (∏_v‖Φ_v y‖)^K (`sqrt_genIndex_le_prod_norm`, l.169). This
  cancels the ‖Φ_v y‖^K inside dampedPower. What is left is ∏_v‖c_v‖⁻¹^K ≤ ∏_v|x_v|^K.

Route B frequencies:
- The Poisson character is ψ_f(−·/ϖ′). At T it equals ψ_T(a⁻¹·), where ψ_T is self-dual for ϖ_loc.
- Heads at T are α_a-twisted.
- So the T-frequency is a^{−e}·y_T. Here e = 2w_a + 1 for Poisson (`densitySum_succ_le`, l.632-643) and
  e = 2w_a for different last entries (`re_le_of_last_entries_ne`, l.660-671).

Ported bound:
1. genIndex(a^{−e}y) = A^{−e}·genIndex(y). The index is multiplicative on units of LocProd T, and conjugation
   preserves it, so this holds even without τ̄ = τ. Hence √genIndex(a^{−e}y)^K = **A^{−eK/2}**·√genIndex(y)^K.
2. denomIndex(a^{−e}y) ≥ denomIndex(y), because a^e ∈ O. This monotonicity is used only for the 1/denomIndex³
   factor.
3. Apply `frequency_term_le`/`sum_frequencies_le` (l.140-197) verbatim to y, with x_v := ν^e·x_gen and
   x_gen = κ_gen^{2ϱ+1}/(MN). The two hypotheses hold:
   - lower: ‖c_v/fs′_a‖⁻¹ = ‖c_v‖⁻¹·fs′_a ≤ (ν^ε κ_gen/M)·(ν^{2w_a}κ_gen^{2w_a}/N) ≤ ν^e x_gen, using
     κ_gen ≥ 1 for κ_gen^{2w_a} ≤ κ_gen^{2ϱ};
   - upper: ν^e x_gen ≤ (νκ_gen)^{2ϱ+1}/(MN) ≤ B = (b^{23})^{2ϱ+1}, using e ≤ 2ϱ+1, ν ≥ 1 and the window
     κ′ ≤ b^{23}.
4. The sum is ≤ A^{−eK/2}·∏_v (ν^e x_gen)^K (bB²)³ = A^{−eK/2}·ν^{feK}·∏_v x_gen^K (bB²)³ = ∏_v x_gen^K (bB²)³.
   Then l.854-857 gives decayConstGen·b^{2002n⁹f}. **The cancellation ν^{feK}·A^{−eK/2} = 1 holds for every
   a and both values of ε.**

Γ and the weights (l.927-1119 [V]):
- Every exponent there is k-free (n⁶, n⁸, n⁹). F15 §1.4(iv)-(v) says they port exactly [R].
- Even if a ν-leftover appeared there, it would be ν^{O(n⁸f)} ≤ b^{O(n⁸f)}. The h_exp slack of 140n⁹f at
  l.1110-1113 [V] absorbs that.
- So no k-growing factor can come from this part.

**Three traps.** Each one, if taken, leaves a k-growing factor:
- **T1 (l.773-777, `frameScaleSq_le_realM_pow`).** Applied to the literal fs′_a, it gives
  fs′_a ≤ (νκ_gen)^{2ϱ}/N. The ν-exponent at infinity is then 2ϱ+ε instead of e. Leftover: ν^{2a·fK}, for
  every entry a ≥ 1. Split fs′_a = ν^{2w_a}·fsGen_a first, and apply the monotonicity at κ_gen only.
- **T2 (l.668-669, h_scale for different last entries).** Using `one_le_abs_realM` for realM′ allows
  ‖M‖⁻¹ ≤ νκ_gen/M (ε = 1), against a T-twist a^{−2w} (e = 2w). Leftover: ν^{fK}. Use 1 ≤ κ_gen with ε = 0.
- **T3 (step 2 above).** Discarding A^{−eK/2} by monotonicity of frequencyDecay. Leftover: ν^{feK} (already
  flagged in F15 §1.5.5).

## 4. Consistency: what is literal and what is gen

"κ_gen only in the energy estimate" is not exact. In the consistent split:

| object | normalisation | why |
|---|---|---|
| realM, basisScale, ratToInf, Bessel frames, BLS l.241-252 `coe_realM` | **literal** realM′ | the character must be exactly M·Φϖ′/2πi (F21 row 29) |
| heads x v p a (fs′ in `prod_bandLimit_eq_gram`, gramScalar) | literal fs′ | they are the real frames; the ν-powers go to r_gen through the twisted headDensity (§3b) |
| poissonConst′_i | literal fs′ × genIndex(α_i) | equals P_gen,i (§3a) |
| BoundsDecay′ hypothesis, `boundsDecay_prod′`, decayConst (GlobalSieve l.800) | **gen** | §3c |
| normalizingConst r, prod_poissonConst_eq | gen | §3a-b |
| unipotentCovolume (Setup l.260) | **gen**: C/Λ_gen, used globally | it must equal the true covolume (RB2E item 1 [R]) |
| `IsAdmissible.scaledSiegelConst_le` | invariant | it sees only cov·Λ = C (FillingAdmissible h_covolume l.559-569 [V]), so it holds at gen |
| l.183′, h_kappa′, hQ′ | gen | §2 |
| `prod_abs_realM` (GlobalSieve l.779-794) | **deleted** | its only consumer is l.208 [V grep]. The literal statement is false |

With this split, every k-growing exponent in the main-term chain cancels exactly:
- the decay exponent (2ϱ+1)K;
- the frame exponents k+2w in Λ;
- the r exponents k−1+2w.

The remaining ν-dependence is k-free and absorbable.

## 5. Callers [V]

- **l.183** has one caller: `sieve_constant_le` l.323 [V grep]. In h_error (l.312-332), the literal symbol
  `S.decayConst` becomes decayConstGen, w becomes w_gen (l.291), and h_exp is unchanged.
- **`sieve_constant_le`** has one caller: `sum_norm_sum_cosetAmplitude_sq_le` l.615. There:
  - h_siegel (l.597-602) holds with r_gen (§3b);
  - h_sieve (l.603-609) holds with ∏P′ and decayConstGen (§3a, §3c);
  - `le_of_mul_le_mul_left … normalizingConst_sq_pos` (l.614) uses the same r_gen.
  - The conclusion has `S.unipotentCovolume` = C/Λ_gen.
- **`linkSecondMoment_isOpenElement_le`** (l.631-682) restates the same bound through `ofReal`. Its one caller
  is MomentBounds l.293 (`secondMoment_fixer_isOpenElement_le`). That caller feeds `h_links` of
  `sqrt_secondMoment_compl_besselS_le` (SquareExpansion l.559-564), whose hypothesis is
  ≤ ofReal(C·S.unipotentCovolume²). It is the same symbol, so it accepts the gen value, provided the
  secondMoment normalisation (Size l.70-74) also uses C/Λ_gen. That holds when unipotentCovolume is redefined
  globally and equals the true covolume (RB2E item 1 [R], `lintegral_classCutoff_eq_unipotentCovolume` not
  re-read).
- **MainInequality** (`star_inequality`, l.87-156, all read): it sees the energy estimate only through
  `D.enough_forms`. It has no realM, deltaE, frameScale or unipotentCovolume [V grep over Reduction/: 0 hits].
- **logLevelMin** (AdmissibleData l.64-69 [V]) is log N₋ = m·log κ̄ + (m−1)·**log(M·rd/2π)** − (15/2)·log b.
  So the level window is set against κ_gen literally.
  - Its consumer, `mul_jetSize_sub_mainPrimeSum_sub_le` (UpperBound/Size/ArchimedeanSize l.105-127 [V]),
    cancels it against the period: log(M/Ω) = 1 + c₁ + log(M·rd/2π) (l.84-90 [V]).
  - The period is ϖ-free.
  - `logLevelMin_mem_Icc` (l.338-358 [V]) uses log(M·rd/2π) ∈ [19L, 23L], that is, b^{19} ≤ κ_gen ≤ b^{23}.
  - **This accepts the gen version, and in fact requires κ_gen rather than κ′.** Under a literal κ′, the
    window and the energy estimate would differ by (m−1)·log ν. With the gen form they agree.
- **IsAdmissible instance** (FillingAdmissible l.743-785 [V]): one_le_abs_realM and abs_realM_le still hold for
  realM′, since νκ_gen ≥ 1 and κ′ ≤ b^{23} (window [R]). The new field one_le_kappaGen is needed. h_covolume
  (l.559-569) is an identity for any positive Λ.

Side result [V GlobalSieve l.265-295]. `mem_ratIntegralOff_of_transform_ne_zero` tests the character only
against a − adeleOfLocal T (evalPlaces T a), which vanishes at T. So only self-duality off T is used, and τ is
a unit there. This closes the hostile flag on F21 row 22.

## 6. Hostile review

- The proof of h_kappa′ is trivial by construction. The real content is §3: whether the sieve delivers exactly
  w_gen·decayConstGen. I checked that at the level of `frequency_term_le`/`boundsDecay_prod`. It rests on a
  consumer-supplied fact: **the T-frequency twist exponent equals the ν-exponent at infinity, entry by entry
  (e = 2w_a + ε).**
  - That holds if the T-heads are α_a = (aā)^{w_a} and the T-system character is the self-dual ψ_T.
  - If the convention were α⁻¹ (F15 §1.5.1), or the T-character were left untwisted while the heads are
    twisted, the exponents would not match.
  - The leftover would then be ν^{f·Δe·K} = A^{Δe·K/2}, where Δe is the per-entry mismatch, for example 4w_a
    if α is inverted. **GAP if that convention flips.**
- Covolume: I did not re-derive that the true covolume is C/Λ_gen. If it were C/Λ(κ′), then
  secondMoment (Size l.70-74) and the energy estimate would differ by A^{E₁}, which is k-growing. That is
  RB2E item 1 [R] and outside this note's reading.
- frameMass/unitSphereMass (FillingAdmissible `h_siegel` l.570-573) enters `scaledSiegelConst_le` and so
  h_const. It is not part of l.183. Its rd-redefinition is F21 row 18 [R].
- `logLevelMin_mem_Icc` uses rd(E) ≤ q₁d (`conductor_mem_differentIdeal`). If Route B enlarges E, this bound is
  a field-window question (F21 row 7, F14). It does not depend on κ, and I did not check it here.
- One alternative I did not pursue: absorbing the literal leftover ν^{f(2ϱ+1)K} into h_exp's slack, about
  b^{3kf}. That would need (2ϱ+1)·log(√3δ) ≲ 3·log b. ϱ is data-dependent (FillingData l.501), and I did not
  check it. The gen route makes this unnecessary.

## 7. Unread

- GlobalSieve l.300-404 (the extendToAdeles lemma bodies) and `IsDualFamily.sum_le_of_fourier`.
- The SieveSystem axioms.
- The T-local sieve system hJ_T in its α-twisted form (consumer).
- `lintegral_classCutoff_eq_unipotentCovolume` and CutoffIntegral.
- SpanningTheorem/Moments.
- The remaining-terms realM consumers: Box l.264, FrameCount l.269-272, OrbitSize l.173-175, SchurOrbit
  l.343 and 679, Packing l.199-240, Terms l.557 (RB2's scope).
- ShortAndEnough's `enough_forms` body.

## Verdict

**CLOSED** (paper level) for EnergyEstimate l.208 under the gen normalisation.
- The ported hypothesis h_kappa′ : ∏_v |κ_gen| = (M·rd/2π)^f holds by definition.
- l.183′ follows from l.188-259 verbatim.
- No ν^f factor is left at a power that grows with k: the decay ν^{feK} cancels A^{−eK/2} exactly (§3c), the
  Λ powers cancel in c, and r′ = r_gen.
- The callers accept it, including MainInequality and logLevelMin, which is already written in κ_gen.

Conditions:
- (1) the four definitional changes of §4: decayConst, BoundsDecay′, normalizingConst and unipotentCovolume at
  gen, with prod_abs_realM deleted;
- (2) avoid traps T1-T3;
- (3) the consumer conventions α_a = (aā)^{w_a} with a self-dual ψ_T (if these flip: GAP, leftover
  A^{Δe·K/2});
- (4) RB2E's true covolume is C/Λ_gen [R].

## Corrections after Fable review (F22-REVIEW-FABLE.md, 11-28)

The verdict is FIXABLE. No leftover that grows with k survives in the intended port. The fixes below make the written port say so explicitly.

1. **Condition (1) is extended.** `frameScaleProd` becomes Λ_gen in three more places:
   - the `IsAdmissible.scaledSiegelConst_le` field (Setup.lean:531-534);
   - `w` in `prod_poissonConst_eq` and `sieve_constant_le` (EnergyEstimate.lean:153, 291);
   - `FillingAdmissible` h_covolume (l.559-570).

   `poissonConst′` also carries the genIndex(α) factor. If any of these stays literal, h_const (EnergyEstimate.lean:294-301) is off by A^{2E₁}, with E₁ = Σ_{a<ϱ}(ϱ−a)(k+2(ϱ−a)). That is a break, so all of them are mandatory.
2. **Trap T2: the ported lines, displayed.**
   - BoundsDecay′ is stated at κ_gen.
   - h_scale at GlobalSieve.lean:638-639 is an equality with ε = 1.
   - h_scale at l.668-669 has ε = 0 and uses `one_le_kappaGen`. It must not use `one_le_abs_realM` at κ′, which would leave A^{K/2}.
3. **Conditions 3 and 4 are derived, not assumed.**
   - Condition 3: α_a = (aā)^{w_a} is forced by RP-ROUTE-B.md:38, in the same direction as frameScaleSq (Setup.lean:250).
   - Condition 4: the covolume C/Λ_gen is derived. The lattice index A^{w} per root cancels against the ν-part A^{−w}, and the source lemma is an equality (CutoffIntegral.lean:728-745).
   - ν^{2f} = A is an identity, and it needs supp 𝔞 ⊆ T.
4. **A second consumer of logLevelMin:** FillingAdmissible.lean:628-687. It does not involve π, so κ_gen is right there.
5. **Restated lemmas:** `genIndex_det_freeBlock` and the `imSkewLattice` lemmas (CutoffIntegral.lean:494-499, 595-633).

**Left [R] by the review:**
- the Siegel step in GlobalToLocal with α-heads;
- the body of `IsDualFamily.sum_le_of_fourier`;
- the FiniteSieveSystem inputs at primes of 𝔞;
- the RemainingTerms consumers of realM and unipotentCovolume (grep hits only);
- κ′ ≤ b^23 on ν.

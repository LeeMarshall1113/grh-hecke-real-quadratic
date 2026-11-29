# F2/F3: WeilData denominator, sieve normalisation, G1 split, parameter order and margins

Paper check against lsernau/grh-lean at commit 72fead102f66 (read-only), 2026-11-28.
Notation: ϖ′ = m√−d, m = δq′/2, (ϖ′) = 𝔇_E·𝔞, A = N𝔞, ν = A^{1/2f} = m√d/rd,
κ′ = M·m√d/2π = ν·κ_gen, κ_gen = M·rd/2π, w_i = ϱ−i, K = k−n⁷.

## Verdict: REDUCED

No break found. F2a, F2b, F2c close on paper as exact statements. F3: the parameter order has no
circular constant and every size margin holds with room. Nothing here is Lean-checked.

What it is reduced to:

1. **A strengthened prime-window theorem** (new analytic input, not in the source): primes
   p ≡ 1 mod (q₀d)^k that split completely in H̃, in log-windows [U, U+W], modulus up to a power
   of log p. Classical (Mitsui / Goldstein, Siegel–Walfisz over F), ineffective, not proved here.
2. **`conductor_mem_differentIdeal` must become δq₁d ∈ 𝔇_E.** It has 11 use sites; I checked the
   size cost at 3 (ProductsSpan l.151, AdmissibleData l.346, SpanningForms l.753 by context). The
   other 8 are unchecked (list in §1.3). δ is a constant, so I expect no failure, but I did not
   read them.
3. **The T-local sieve system with α-heads** is taken from RB2-SIEVE, not re-read.
4. **Frame constants m₀, h** (dependence on d only) are taken from R1 / Codex change 3.

## 0. One δ

Use δ := |disc L|, L = H̃(ζ_{q₀′}) (RB1G-DELTA-N). It is fixed before d and rad δ | q₀.

- Codex's δ_C = absolute norm of disc(E_fix/K), E_fix = L·K. When d ∤ disc L and L ∩ K = ℚ the
  discriminants are coprime, 𝔡_{E_fix/K} = disc(L)·𝒪_K, so δ_C = δ². Hence δ | δ_C, both are
  d-free, both lie in 𝔇_{E_fix/K}. Take δ (smaller). The two proposals are consistent.
- R1: δ ∈ 𝔇_{E_fix/K} ⊆ 𝔇_{E_fix/E₁}, so δ clears the inverse different there (with RB1G's CRT
  correction A ≡ 0 mod 6^e).
- WeilData: 𝔇_{E/K} = 𝔇_{E/E_fix}·𝔇_{E_fix/K}; 𝔇_{E/E_fix} ⊇ 𝔇_{K(ζ_{q₁})/K}𝒪_E ∋ P′(ζ_{q₁}), which
  divides q₁. So δq₁ ∈ 𝔇_{E/K}. Since v_w(α) = −v_w(𝔇_{E/K}) at w | β and α = 1 elsewhere,
  δq₁·α ∈ Ô. (Sharper: m·α ∈ Ô and m | δq₁.)
- Cost: log δ, n_H and log|disc H̃| enter `constantBound` (AdmissibleData). They depend on
  (H̃, q₀) only, so `1e12·constantBound ≤ log log b` is still a condition "x large".

## 1. F2a: `q₁_mul_alpha_mem` with denominator δq₁

The lemma is at WeilData l.326 in this commit (proof via `relDifferentGen_dvd_q₁`, which is what
fails for the new α). Restated: (δq₁)·α ∈ Ô. Five consumers.

### 1.1 Valuative consumers: no size cost
- Sharpness/Cases l.180 (`isIntegralAbove_resolutionVectors`, with `not_dvd_q₁_mul_M` at
  non-split p).
- Vacuum/Divisibility l.148 (p ∤ q₁ ⇒ α integral at p).
- Vacuum/TightFrames l.360 (`norm_iota_periodFactor_eq_one`, q₁ a unit in the span).

Each uses only "p ∤ q₁ ⇒ δq₁ is a unit at p" and that the primes involved split in K. Both hold
because rad δ | q₀ | q₁. `not_dvd_q₁_mul_M` needs p ∤ δ, which is the same statement.

### 1.2 Size consumers
- **SpanningForms l.123** (`generator_inv_mul_normQ_mul_star_mem`) →
  `norm_mul_det_flipScalar_zpow_le_one` → `exists_norm_mul_lastPathPairing_le_one`. The scalar
  becomes N_τ = (M^natB·δq₁)^{m|L_τ|}, with |L_τ| ≤ natB·r⁴ + ⌈20b⌉. Extra logarithm:
  Σ_τ m|L_τ|·log δ ≤ f·m·(natB·r⁴+20b+1)·log δ. Since log δ ≤ constantBound ≤ 10⁻¹² log log b
  < log M, the new total is below twice the old one, which is about x^{31.6}·b² against the
  stated bound x^{98}·b². Fits, slack about x^{66}.
- **ProductsSpan l.139** (c = q₁/π_M², `h_sep`). The separation needs
  b⁶·δq₁/M ≤ √(2π/√d)·b^{−13}/(6·δq₁d·(f t)²·t²). With M ≥ b^{20} this asks b to exceed a fixed
  polynomial in x times δ². b = exp(x^ε). Fits.

### 1.3 Second δ-site found: `conductor_mem_differentIdeal`
The source proves q₁d ∈ 𝔇_E (PrimeDecomposition l.278). For the new E this is false; the true
statement is δq₁d ∈ 𝔇_E. Sites:
- checked: ProductsSpan l.151 (`firstMinimum_mul_le_hom`), AdmissibleData l.346
  (`rootDiscr_mem_Icc`, giving rd ∈ [1, δq₁d]; needs δq₁d ≤ b via `q₁_mul_d_le_exp`, fine),
  SpanningForms l.753.
- **not checked**: PrimeDecomposition l.671, DeepLevelVanishing l.325, ExchangeData l.198,
  FirstFactors l.292 and l.409, Size/Estimates l.275 (`card_stdClasses_le`), ShortColumns l.994.
  These are short-basis and class-count bounds; each gains a factor polynomial in δ.

### 1.4 What stays
j and α as in R4; |α|² = N𝔇_{E/K} is δ-free and has no A factor (R4 §2), so `norm_gal_vacuumRoot`
is unchanged. f grows by a constant factor ≤ n_H.

## 2. F2b: one normalisation for both sides of `sieve_constant_le`

Source definitions (Setup.lean, EnergyEstimate.lean): fs(v,a) = realM_v^{2w_a}/N,
Λ = ∏_v∏_a fs^{k+2w_a}, poissonConst(a) = volÔ/∏_v fs(v,a)², r = normalizingConst,
cov·Λ is κ-free.

Put E₁ = Σ_i w_i(k+2w_i), L = Σ_i w_i(k−1+2w_i). Then E₁ = L + Σ w_i. With fs′ = ν^{2w_a}·fs_gen:

| quantity | value under Route B | in κ_gen |
|---|---|---|
| Λ(κ′) | A^{E₁}·Λ_gen | |
| r(κ′) | A^{L}·r_gen | |
| verbatim Poisson constant at κ′ | A^{−2w_i}·P_gen | |
| Route-B Poisson constant P′_i = genIndex(α_i)·volÔ/∏fs′² | A^{2w_i}·(verbatim) | = P_gen |
| headDensity(α) = ∏_a modulus(α_a)^{(k−1+2w_a)/2} | A^{−L} | |
| r′ = headDensity·r(κ′) | A^{−L}·r(κ′) | = r_gen |
| ∏P′/r′² | A^{2Σw_i+2L}·w(κ′) = A^{2E₁}·w(κ′) | = w_gen |
| cov′² | A^{2E₁}·cov_verbatim(κ′)² | = cov_gen² |

So `prod_poissonConst_eq` holds with r′ = A^{−L}r, the factor on the squared orbital sum is
A^{−2L}, and both sides of `sieve_constant_le` move by exactly A^{2E₁}. This is Codex's
statement and matches RB2E item 1. RB2-SIEVE §1's main-term paragraph applies the head density
once (it gives 2Σw + L, not 2E₁) and is wrong as written.

**Recommended form.** State the four constants (poissonConst′, r′, Λ inside cov′, decayConst)
with fs_gen := κ_gen^{2w}/N. Then `prod_poissonConst_eq`,
`scaledSiegelConst_mul_decayConst_le` (Q = κ_gen; `prod_abs_realM` becomes trivial) and
`sieve_constant_le` hold verbatim. The A-powers live in four bridge identities only:
Poisson measure (A^{2w_i} against ν^{4fw_i}), `gramScalar_mul_headDensity` (A^{−L} against
ν^{2fL}), covolume (A^{E₁}), decay (§3).

**Warning.** RP-ROUTE-B (I3) says the field `scaledSiegelConst_le` "holds a fortiori with
N𝔞^{2E₁}". Do not use it in that weakened form: a one-sided A^{2E₁} is a k-th-power loss
(E₁ ≈ kϱ²/2) and the slack in `sieve_constant_le` h_error is only about b^{3kf}. The field must
stay the exact κ-free statement in cov·Λ.

Mass term: `SieveSystem.norm_bot_le` is uniform in the heads, so α-heads cost nothing there
(structure read; the T-local system itself not re-read).

## 3. F2c: the two `BoundsDecay` callers

`BoundsDecay β ε` quantifies over c with ‖c_v‖⁻¹ ≤ |realM_v|/M. Its two callers:

| caller | c_v | inverse arch. scale | T-frequency |
|---|---|---|---|
| Poisson (`densitySum_succ_le`) | 2πi/Φ_vϖ′ | κ′^{2w_i+1}/(MN) | y·a^{−(2w_i+1)} |
| distinct last entries (`re_le_of_last_entries_ne`) | M | κ′^{2w_i}/(MN) | y·a^{−2w_i} |

(In the first, one a⁻¹ comes from the self-dual character via ϖ′/a, the rest from the α_i
substitution. In the second only α_i⁻¹ appears: M⁻¹α_i⁻¹(1/t−1/s).)

For e = 2w_i+1 resp. 2w_i: genIndex(y·a^{−e}) = genIndex(y)·A^{−e}, so the factor
√genIndex^K in `frequencyDecay` contributes ν^{−feK}. The archimedean damped power contributes
∏_v (ν^e)^K = ν^{+feK}. They cancel exactly, at each caller's own e. What remains is the
generic scale ≤ κ_gen^{2ϱ+1}/(MN), i.e. decayConst_gen·b^{2002n⁹f}.

Requirements for the restatement:
- BoundsDecay′ carries a flag ε ∈ {0,1}: hypothesis ‖c_v‖⁻¹ ≤ ν^ε·κ_gen/M, T-frequency twisted
  by a^{−(2w_a+ε)}.
- 1 ≤ κ_gen replaces `one_le_abs_realM` in both h_scale proofs and in
  `frameScaleSq_le_realM_pow`.
- `frequency_term_le` needs two bounds: x_gen for the K-th power, and the primed
  κ′^{2ϱ+1} ≤ B = (b^{23})^{2ϱ+1} for the min(1,r)⁶ factor (a 6th power, absorbed in b^{n⁹}).
- denomIndex(y·a^{−e}) ≥ denomIndex(y); y still ranges over T-integers since a = 1 off T.

**Why the split is forced.** With the broad hypothesis (‖c‖⁻¹ ≤ κ′/M) and the second caller's
a^{−2w}, a factor ν^{+fK} = A^{K/2} is left. It cannot be absorbed: K ≈ k, and already
ν^{2ϱ} = exp(√x·log ν) ≫ b³ = exp(3x^ε). After the split no power of ν remains.

## 4. F3: order of parameters

1. (χ, H̃).
2. q₀ = 18480q: cond χ·disc F | q₀; cond(M_ab) | q₀ (2·cond | q₀ if d ≡ −1 mod cond is used);
   detecting-points threshold q₀ ≥ C_H = 4n_H² + log₂ rd(H̃) (R5 C2), which depends on H̃ only.
3. δ = |disc H̃(ζ_{q₀′})|. Depends on q₀. No condition on q₀ depends on δ.
4. d prime, d ≡ q₀/2 − 1 mod q₀. No new condition from δ.
5. Constants depending on d: K, h_K, E_fix, frame data m₀ and h, `constantBound`.
6. x → ∞.

No circular constant found. Thresholds in x (including Siegel-type ineffective ones) depend on
(H̃, q₀, d) and are not uniform in d. The source has the same feature.

## 5. F3: margins

- m√d = δq′√d/2, q′ = O(x^{11} log x), log δ + log d ≤ 10⁻¹² log log b. So m√d ≤ b^{0.01}
  with very large room; ν ≤ √3·δ is in fact a constant.
- κ_gen = M·rd/2π ≥ b^{20}/2π ≥ 1; rd ≤ m√d, so κ_gen ≤ κ′ ≤ b^{22.01}/2π < b^{23}.
- A ≤ (3δ²)^f for any admissible δ (N𝔇_{E/K} ≥ (q′²/12)^f).
- `hasLogBound_deltaE` (x^{10} ≤ |vϖ′| ≤ x^{12}) holds eventually.
- The filling uses `b := D.b` (FillingData l.434); N's relations in FillingAdmissible
  l.641-727 use rootDisc, i.e. κ_gen, only. `logLevelMin` is already defined from M·rd/2π.

**k-th-power sites** (open cell `prod_pairingBoundSq_eq` / pairingBoundConst, Schur orbit, Gain,
unipotentCovolume, decayConst and `scaledSiegelConst_mul_decayConst_le`, `sieve_constant_le`
h_error, N-window): after §2 and §3 only κ_gen appears, inside the source's own window. So the
choice between b^{22.01} and b^{22.02} is irrelevant there, and ν has to cancel exactly, as
Codex says. No size margin is being spent at these sites.

**Non-k sites where κ′ survives** (GlobalSieve l.841 B⁶ and l.1083, FrameCount l.272, Packing
l.240, OrbitSize l.175): κ′ ≤ b^{23} is the source's own field bound and holds.

## 6. F3: the three primes together

Strengthen `h_window` (Existence l.858-877) once: for k > 1 and (q₀d)^k ≤ W^{n+7}, every
U ∈ [W, W^{n+7}] has a prime p ≡ 1 mod (q₀d)^k, split completely in H̃, with log p ∈ [U, U+W].
p₀, p₁ and N all come from this one statement.

- **Proof route.** H̃(μ_Q)/F is abelian, so the condition is a union of ray classes of F of
  conductor norm ≤ (log p)^A. Siegel–Walfisz for Hecke characters over the fixed field F
  (Mitsui 1968, Goldstein 1970) gives it; degree-1 primes dominate. Ineffective.
  Lagarias–Odlyzko alone does **not** suffice: the degree of H̃(μ_Q) grows like a power of
  log x.
- **Density.** The identity Frobenius class is always admissible; density
  1/[H̃(μ_{q₂²}):ℚ] > 0.
- **Order.** p₀, p₁ first: h_K+1 disjoint windows in [10L, 11L], pigeonhole in Cl(K) unchanged
  (needs (2h_K+2)W ≤ L; h_K is fixed with d). Then N, from the window at
  U = logLevelMin(M, rd, weights) ∈ [mL, 24mL], which depends on M = p₀p₁.
- **Compatibility.** N ≥ b^m ≫ b^{11}, so N ≠ p_i and N is prime to q₀δd. N = y·ȳ still follows
  from N ≡ 1 mod 4 and i ∈ E. Sizes are unchanged.

So the three can be chosen together at the required sizes, conditional on the window theorem.

## Read in full
- RP-ROUTE-B, RB2-SIEVE §1-§6, RB2E-COVOLUME, R4-WEILDATA, R5-UNLISTED-USES, RB1G-DELTA-N,
  CODEX-FINAL-REVIEW-2026-11-28 (all changes)
- WeilData l.240-330, l.395-545
- EnergyEstimate l.60-420, l.470-640
- GlobalSieve l.60-236, l.500-700, l.760-880, l.905-925, l.1060-1112
- SieveSystem l.59-86; Setup l.215-285, l.480-560; OrbitSize l.140-200; FrameCount l.255-280
- FillingAdmissible l.736-770; AdmissibleData l.30-362
- Existence l.270-350, l.440-560, l.820-925
- The five `q₁_mul_alpha_mem` call sites with their surrounding lemmas

## Skimmed only (grep or a few lines)
- R1-PROOF, R1-S-PRIME, RP-PRINCIPAL-DIFFERENT, R7-REDUCTION-DATA (D4, D5)
- FillingData l.425-552; FillingAdmissible l.641-727
- All uses of `abs_realM_le`, `one_le_abs_realM`, `prod_abs_realM`, `span_deltaE`
- Frames/Densities l.675 (`headDensity` recursion)
- `conductor_mem_differentIdeal` sites listed as "not checked" in §1.3
- Not read: the T-local sieve system body, `sum_ratPoint_le_mul_add_integral_of_fourier_le`,
  the `le_of_hasLogBound` instances beyond their statements, any Mitsui/Goldstein source

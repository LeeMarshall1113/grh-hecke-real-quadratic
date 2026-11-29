# RB1G: the δ stipulation, N splitting in E, and the factor d in ThetaLiftGauge

2026-11-28. Paper level, read-only, nothing compiled. Source: lsernau/grh-lean (`grh/src`), fetched
with `gh api`. Notation as in RB1F, R1-S-PRIME and R5. E = H̃·K(ζ_{q₁}), K = ℚ(√−d),
L := H̃(ζ_{q₀′}), E₀ = L·K, q₀′ = prime-to-6 part of q₀. (A0): every prime of cond χ·disc F divides q₀.

## Verdict: REDUCED

None of the three questions breaks. What is left:

1. **(δ) Fix δ := |disc L| = |disc H̃(ζ_{q₀′})|**, or any integer in 𝔇_{L/ℚ} ∩ ℤ supported on q₀.
   That choice depends on χ and q₀ only, never on d. It makes rad δ | q₀, and every prime of q₀
   divides (d+1)/4 because of the congruence d ≡ q₀/2 − 1 mod q₀, which is already in
   `New.Parameters`. So **the stipulation costs no new condition on d**. It is a choice of δ, not a
   restriction on d (§1).
2. **(δ′) R1-S-PRIME §2 has a CRT clash that the stipulation exposes.** g_s = A·g₀ + B·g₆ asks for
   "A ≡ 0 mod 6δ" and "A ≡ 1 mod every prime p ∤ 6 of (d+1)/4". Every admissible δ is divisible by 5,
   since 5 | q₀′ ramifies in E₀/E₁. Then rad δ | (d+1)/4, which R1 itself needs for "δ | (ββ̄)^{J₀}",
   asks for A ≡ 0 and A ≡ 1 mod 5. That is impossible as written. **Fix:** replace 6δ by the
   {2,3}-part (6δ·den₆ g₀)_{2,3}. Only units and valuations at w | 6 matter there, so the moduli become
   coprime. This is a one-line correction, and the local argument goes through (§1.4).
3. **(N) Already on record as R7 D4/D5. R5 missed it, and RB1F flagged it.** N is not a level prime,
   but it comes from the same window hypothesis `h_window` as p₀ and p₁ (Existence l.858-877). So the
   single change "the window primes also split completely in H̃" covers all three. It is a
   Chebotarev/Mitsui condition and is compatible with every other constraint. The size constraints
   come from `log_N_mem`, which does not change (§2).
4. **(ThetaLiftGauge) Confirmed.** The d at LocalDivisibility l.167 is the CM curve's d. It comes
   from √−d·g″(0) for the θ of the CM lattice of K. It comes neither from ȷ nor from a different. The
   l.167 path does not use E cyclotomic, and it does not use K being the only CM piece: it needs only
   the K-induced CM type, which exists for any CM E ⊇ K. **One cyclotomic use is in the same file:**
   `mem_raises_predictedDivisibility` (the non-split branch) uses `P.partner` = placeOfInt(−p^e)·τ.
   It is already tracked as ASSEMBLY-MEMO rows 15-18 and R7 D10, and it is not on the l.167 path (§3).

## What was read

**In full:** ThetaLiftGauge (562 lines); AdmissibleData (362); FieldsAndPlaces l.1-200;
Existence l.1-58, 270-370, 505-530, 820-924; OneSidedBound l.183-269 (`grh`);
Vacuum/Divisibility l.1-140; RB1F-FILLING, R1-S-PRIME, RP-ROUTE-B, R5-UNLISTED-USES,
R6-F-IN-CYCLOTOMIC.

**In part:** ValuationAtLevel l.1-140; LocalDivisibility l.140-200; PrimeDecomposition l.770-800;
WeilData l.1-100 (`q_eq_of_modEq_one`, `star_mem_iff_notMem`); Lib/Analytic/Primes (docstring and
statement of `exists_prime_modEq_one_log_mem`); Vacuum/Scale l.1-135; JetIntegrality l.1-60 and
l.170-205; LogTheta (header, `multiSeriesRing`); StandardDataProducts l.445-485;
FormalGroup/ThetaProducts l.95-110 (`partner`); R7-REDUCTION-DATA l.1-40 and 125-180;
R3-ZERO-DENSITY verdict.

**Grep only:** EXTENSION-STAGE1 (d choice, K unchanged); ASSEMBLY-MEMO (partner rows); TightFrames
(`periodFactor`, `jetScale`).

**Not read:** the body of `exists_jetSeries_map_eq_thetaProd_pow_mul`; IsogenyIntegrality (the
proof that √−d·g″(0) is integral); Criterion.lean; QuadraticTwist.lean.

## 1. δ

### 1.1 How q₀ and d are chosen in the source

- `New.Parameters` (FieldsAndPlaces l.64-74) has fields q₀ with 18480 | q₀, d prime, and
  q₀ | 2(d+1), q₀ ∤ d+1. That is, d ≡ q₀/2 − 1 mod q₀.
- `grh` (OneSidedBound l.239-267) sets q₀ = 18480·q, with q the modulus of χ. It proves the one-sided
  bound for **every** prime d ≡ q₀/2 − 1 mod q₀ (`h_bound` quantifies over all such d), and the
  criterion consumes the whole class.
- There is no other condition on d. In particular d is not chosen to avoid anything except through
  this class.
- `dvd_d_add_one_div_four_of_dvd_q₁` (FieldsAndPlaces l.119-133) gives **every prime of q₀ divides
  (d+1)/4**:
  - for odd ℓ | q₀, ℓ | q₀/2 | d+1;
  - for 2, v₂(d+1) = v₂(q₀) − 1 ≥ 3.
- In the extension (EXTENSION-STAGE1, R3), K = ℚ(√−d) stays auxiliary with the same congruence. q₀ is
  chosen after χ, subject to (A0), R6 (★) cond M | q₀, and R5 C2 q₀ ≥ C_H. d runs over the primes of
  the class minus R3's exceptional set, which is O(X^{1−δ_R3}). (R3's δ is unrelated to this δ.)

### 1.2 How δ is chosen, and a d-free choice

R1-S-PRIME defines δ only as a natural number with δ·𝔇_{E₀/E₁}⁻¹ ⊂ 𝓞_{E₀}, that is, δ ∈ 𝔇_{E₀/E₁}.
E₁ = E₀ ∩ K(ζ′) depends on d through K, so the minimal δ could a priori depend on d. The following
choice avoids that.

- K ⊂ E₁ ⊂ E₀, so 𝔇_{E₀/K} = 𝔇_{E₀/E₁}·𝔇_{E₁/K} ⊂ 𝔇_{E₀/E₁}.
- E₀ = L·K. For α ∈ 𝓞_L with L = ℚ(α), let g be the minimal polynomial of α over K. It divides the
  minimal polynomial f over ℚ, so f′(α) ∈ g′(α)𝓞 ⊂ 𝔇_{E₀/K}. The f′(α) generate 𝔇_{L/ℚ} (Neukirch
  III.2.5). Hence **𝔇_{L/ℚ}·𝓞_{E₀} ⊂ 𝔇_{E₀/K}**.
- disc L ∈ N(𝔇_{L/ℚ}) ⊂ 𝔇_{L/ℚ}. So **δ := |disc L| ∈ 𝔇_{E₀/E₁}**.

Properties of this δ:
- It is a function of χ (through H̃) and q₀ only, so it is fixed before d. **No circularity.**
- rad δ = the primes ramified in H̃(ζ_{q₀′}). By (A0) these divide cond χ·disc F·q₀′, which divides
  q₀. So **rad δ | q₀ | 8·rad((d+1)/4)**, and hence rad δ | (d+1)/4.
- d ∤ δ, since d is prime to q₀ (`coprime_q₁_d`).
- Every prime of δ splits in K (`chiK_eq_one_of_dvd`), so supp 𝔞 misses the non-split primes of
  LocalDivisibility, as RB1F required.
- J₀ = max_p v_p(δ) gives δ | (ββ̄)^{J₀}, as R1 §1 uses.
- Its size is a constant of (χ, q₀). It must be added to `constantBound` (AdmissibleData l.50),
  which today depends on q₀ and d only. log δ ≤ [L:ℚ]·log(cond·disc) is fixed, so
  `constantBound_le` absorbs it. This is the same kind of change as R5 C2's q₀ ≥ C_H.

A larger δ only enlarges 𝔞 and the constant 3δ² of RP-ROUTE-B §3, and the slack there (b^{0.98})
is not touched by a constant.

### 1.3 The coordinator's hint, checked

- "rad δ | (d+1)/4 is the congruence d ≡ −1 mod 4·rad δ." True, and for rad δ | q₀ it is **implied
  by** the existing class. 4·rad δ | q₀/2 because v₂(q₀/2) ≥ 3, and the odd primes of q₀ divide
  q₀/2. So there is no CRT clash at 2, at 3 or anywhere else, and the class mod q₀ is unchanged.
- Dirichlet density, primality, R3's O(X^{1−δ}) exceptional set: none of them is affected, because
  the stipulation adds no condition to the set of d that the source and R3 already use.
- If some future δ had a prime p ∤ q₀, the clean fix is to put p into q₀ (q₀ is chosen after χ),
  not to add a separate congruence on d. With δ = |disc L| this never happens.

### 1.4 Adversarial check: the CRT clash inside R1 §2

R1-S-PRIME §2 ("α and g") builds g_s = A·g₀ + B·g₆ with these conditions:
- A ≡ 0 mod 6δ, B ≡ 1 mod 6;
- A ≡ 1, B ≡ 0 mod every prime p ∤ 6 of (d+1)/4.

These are inconsistent whenever δ has a prime p ≥ 5, because such a p divides (d+1)/4. That is
always the case:
- 5 | 18480 | q₀, so ζ₅ ∈ E₀;
- 5 is ramified in K(ζ₅)/K but not in E₁ ⊂ K(ζ′);
- so 5 | 𝔇_{E₀/E₁} ∩ ℤ for every admissible δ.

What each place actually needs:
- *At w | p, with p ∤ 6 and p | (d+1)/4.* A should be a p-unit (A ≡ 1 mod p), and B·g₆ should lie in
  w·𝔇_{E/C′}⁻¹. B ≡ 0 mod p gives this, since g₆ ∈ 𝔇_{E/C′}⁻¹ (v_k ∈ 𝔇⁻¹, ε_w integral).
- *At w | 6.* B should be a unit, and A·g₀ should lie in w·𝔇_{E/C′}⁻¹. This holds if A ≡ 0 mod 6^e
  with e = 1 + max(v₂, v₃)(δ·den₆ g₀), a constant (δ ∈ 𝔇_{E/C′} bounds v_w(𝔇) by v_w(δ)).

The moduli 6^e and ∏_{p∤6} p are coprime, so A and B exist. **Replace "A ≡ 0 mod 6δ" by
"A ≡ 0 mod 6^e".** The rest of §2 is unchanged.

### 1.5 Is there another argument for w̄ ≠ w?

No, and none is needed. w̄ ≠ w holds exactly when the prime of K below w is not self-conjugate,
that is, when p splits in K. The β-argument (PrimeDecomposition l.776-794) is that fact in elementwise
form. Above a prime that is inert or ramified in K, c lies in a decomposition group as soon as c is a
power of the local Frobenius times inertia. CM-ness with c central does not exclude that. So
splitting in K is the only route, and the choice of δ in §1.2 provides it.

## 2. N splitting completely in E

- **Consumer.** ValuationAtLevel l.104-135 (`exists_mem_inducedPlace_one_le_norm`) needs
  #(𝓞_E/inducedPlace) = N. This comes from `q_eq_of_modEq_one D.N_modEq_one` (WeilData l.66-70,
  through `frobElem_eq_one`, which is cyclotomic). R8 lists further consumers that read the same
  lemma: Columns 603-626, SetupAtLevel 52-63 and ShortColumns 553.
- **Hidden second use, same lemma.** "On K all induced primes give the kernel of q" needs every
  Φ_τ to restrict to the same embedding of K. That is, the CM type must be the one induced from K.
  This holds for the new E (EXTENSION-STAGE1, `map_sqrtNegDInE_eq_cmSign_mul`). The factor d there,
  ‖ιₚ(δ̄′d)‖ ≥ 1, needs only N ∤ d.
- **N is not one of R5's level primes.** It is `D.N`, a separate field (AdmissibleData l.153-165).
  R5 C3 covers p₀ and p₁ only. R7 D4 already corrects this: N must split completely in H̃ too.
- **How N is produced.** `exists_prime_log_mem_Icc_mul_star_eq` (Existence l.513-529) takes a prime
  from the same window hypothesis as p₀ and p₁. That hypothesis is `h_window` at Existence l.858-877,
  fed by `exists_prime_modEq_one_log_mem` (Primes l.389).
  - The lower end of the window is log N₋ ∈ [m log b, 24 m log b] (`logLevelMin_mem_Icc`), inside
    [W, W^{n+7}].
  - Then π_N with π_N·π̄_N = N comes from Fermat, using i ∈ E. This still holds, since 4 | q₁.
- **Change.** Strengthen the window statement once:
  - for log p ∈ [U, U+W] with p ≡ 1 mod (q₀d)^k, also ask that p splits completely in H̃;
  - this is R7 D5 (Mitsui/Goldstein over F, with real characters of bounded conductor, so Newman's
    argument runs verbatim);
  - p₀, p₁ and N all inherit it with no further work.
- **Compatibility.** The condition is Frob_p = 1 in Gal(H̃(μ_{q₂²})/ℚ).
  - E ⊂ H̃(μ_{q₂²}), since √−d ∈ ℚ(μ_d) and q₁d | q₂.
  - The identity class is always admissible, so the density is 1/[H̃(μ_{q₂²}):ℚ] > 0.
  - It is compatible with N ≡ 1 mod q₂² and with every condition on d and δ, since those fix the
    field before N is chosen.
  - N ≫ b^{101} > every prime of q₀δd, so N stays out of supp 𝔞 (RB1F table).
- **Sizes.** The window and `log_N_mem` are unchanged, so every size consequence holds as before.
  - Examples: log N ≥ m log b ≥ 101 log b (m ≥ √x), N ≥ 5, and the upper bound
    log N ≤ 24 m log b + √log b.
  - I did not find the literal "N ≤ b^{60n}" in the files read. It is a consequence of `log_N_mem`
    wherever it sits.

## 3. ThetaLiftGauge and the factor d at LocalDivisibility l.167

- **The chain.** Start at LocalDivisibility l.161-181 (`gaugeLe_restrictedChain_one`). It calls
  `mem_raises_of_standardData` (ThetaLiftGauge l.293-325), whose bound is
  (‖c‖/‖δ̄·d‖)^L. That comes from `norm_jet_jetSeries_le_pow` (Vacuum/Divisibility l.100-113), which is
  a rescaling of `norm_jet_jetSeries_le_one` (l.57-90).
- **Where the d comes from.** In the last lemma the scale a = d·periodFactor turns u†z into d·ν with
  ν integral.
  - ν integral is `norm_periodFactor_mul_daggerForms_le_one`, via α⁻¹y integral (the Weil idele;
    this is where E's α enters).
  - The d is needed by `norm_jet_thetaProd_pow_mul_le_one` (JetIntegrality l.182-205): "the factor
    d of the linear form clears the denominator of g″". Here g = −log θ for the CM lattice of K
    (d ≡ 7 mod 8), with √−d·g″(0) integral (LogTheta header).
  - **So d is the CM curve's d. It does not come from ȷ = −1/√−d, nor from 𝔇_E.** At p ≠ d it is a
    unit, which is all that l.167-178 uses (the ratio is 1).
- **No cyclotomic use on this path.** It uses:
  - the K-induced CM type Φ_τ (exists for any CM E ⊇ K);
  - 𝓞_K acting on the CM curve (δ ∈ 𝓞_K);
  - `integralAbove`, `pairWeil_mem_standardData`, weak approximation;
  - [E:ℚ] = 2·#Φ (l.394-398, any CM field);
  - Fourier inversion mod 𝔪.

  "K is the only CM piece" is not used: only one CM type of E is used, the one induced from K. The
  inputs that do depend on E are α and `periodFactor`, which are already Route-B/R1 items, and the
  tight-frame expansion behind `exists_jetSeries_map_eq_thetaProd_pow_mul`, which is R1's frame and
  was not re-read here.
- **The one cyclotomic use in the file** is `mem_raises_predictedDivisibility` (the non-split lemma,
  after l.325), through `P.partner s p e τ = placeOfInt(−p^e)·τ` (ThetaProducts l.107). It is not on
  the l.167 path. Its port, partner = u(p^e)·τ, is ASSEMBLY-MEMO rows 15-18 and R7 D10.

## 4. Changes to other notes

- R1-S-PRIME §1: fix δ := |disc H̃(ζ_{q₀′})| (or any element of 𝔇_{L/ℚ} ∩ ℤ supported on q₀), and
  state rad δ | q₀.
- R1-S-PRIME §2: "A ≡ 0 mod 6δ" becomes "A ≡ 0 mod 6^e, e = 1 + max(v₂, v₃)(δ·den₆ g₀)".
- RB1F verdict item 1: closed by §1.2. It is a choice, and no restriction on d is needed.
- AdmissibleData `constantBound`: add log δ (an H̃-constant).
- R5 C3: add N, citing R7 D4.

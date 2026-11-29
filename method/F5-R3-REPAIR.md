# F5: repair of R3 (Codex final review, change 5)

2026-11-28. Hand check only, not machine-checked. Inputs: R3-ZERO-DENSITY.md, R3-REVIEW.md,
R3-LITERATURE.md, ZERO-DETECTION.md, CODEX-FINAL-REVIEW-2026-11-28.md change 5, and the Lean sources
`New/Reduction/PrimeSums.lean`, `New/Reduction/OneSidedBound.lean` and
`New/Reduction/Data/FieldsAndPlaces.lean` l.100-170 at commit `72fead1`, read with `gh api`.

## Verdict

**CLOSED, modulo one citation that I confirmed only at second hand.**

- **The gap.** The faulty sentence is R3 §4 step 2. The inequality R3 then *uses* is true, because
  Cauchy–Schwarz in `k` comes first and `1_{d∤k}` does not depend on the inner variable. The
  justification R3 gives for it is false. §1 below replaces it with an argument that never needs to
  drop `d ∤ k`. I give two independent proofs of the mean square `∑_d |θ_d(u)|² ≪ X^{1+O(η)}`,
  uniformly for `u ≥ 1/T`.
- **The count.** It survives unchanged: `#bad(X) ≪ X^{1−δ}` at `β = 1/2 + 9δ`, for every
  `δ ∈ (0, 1/18)`, and so for every `β > 1/2` that the criterion needs.
- **Heath-Brown's Corollary 3.** I could not read it. matwbn.icm.edu.pl returned HTTP 403, and no
  secondary source I found states it. **I do not use Corollary 3.** Both proofs use only Heath-Brown
  Thm 1 or Cor 2, in the forms restated by Z. Liu, arXiv 2505.09637, eqs. (10) and (2). I read
  those restatements, but not Heath-Brown's own text.
- **PrimeSums and OneSidedBound bookkeeping.** It is consistent with Codex's three points, provided
  one condition is added explicitly to the choice of parameters: `rad(disc H̃) | q₀`. Without it,
  "`χ_K(p) = 1` at every prime ramified in `L₀`" fails, and the identity between the prime sum and
  the Dedekind zeta function is no longer exact.

## 0. Heath-Brown, as used here (secondhand; primary not read)

Source: Liu, *Explicit quadratic large sieve inequality*, arXiv 2505.09637 (html version, read
2026-11-28). Liu attributes both statements to Heath-Brown, Acta Arith. 72 (1995). In Liu, `∑*`
denotes a sum over odd squarefree integers.

- **[HB, Thm 1]** (Liu eq. (10)):
  `∑*_{m≤M} |∑*_{n≤N} a_n (n/m)|² ≪_ε (MN)^ε (M+N) ∑|a_n|²`, for arbitrary complex `a_n`.
- **[HB, Cor 2]** (Liu eq. (2)): for `S(Q)` = "the set of all primitive quadratic characters with
  conductor ≤ Q" (Liu's words), and arbitrary complex `a_n`,
  `∑_{χ∈S(Q)} |∑_{n≤N} a_n χ(n)|² ≪_ε (QN)^ε (Q+N) ∑_{n₁,n₂≤N, n₁n₂=□} |a_{n₁}a_{n₂}|`.
- **[HB, Cor 3]**: **not seen.** One search summary guessed that it is the variant with `n`
  non-squarefree. That is an inference, not a reading, and nothing here depends on it. Codex's
  "apply Corollary 3 directly" is replaced by Cor 2 in Route A, which does the same job if Liu's
  restatement is accurate.

For a prime `d ≡ 3 mod 4`, `(·/d)` is a primitive real character of conductor `d`. So
`{(·/d) : d ≤ X prime}` is a subset of `S(X)`, and by positivity Cor 2 applies with `Q = X`.

**Before this goes into the paper,** check Thm 1 and Cor 2 against the Acta Arith. PDF. Also check
whether Heath-Brown's Cor 2 has `m` restricted to odd squarefree moduli rather than ranging over
`S(Q)`. Liu's wording is `S(Q)`. Either form covers the primes `d`.

## 1. The invalid step (task 1)

R3-ZERO-DENSITY.md §4 step 2 (lines 131-134) reads:

> Dropping the `d ∤ k` restriction is allowed: it only removes terms *inside* `|·|` for each `k`,
> so first apply Cauchy–Schwarz in `k`.

The stated reason is false. Removing terms inside an absolute square is not monotone: in general
`|∑_{A} c_n|² ≤ |∑_{B} c_n|²` fails for `A ⊂ B`. Read literally, the step replaces
`|∑_k 1_{d∤k} S_k(d)|²` by `|∑_k S_k(d)|²`, which is invalid. This is Codex's objection.

What rescues the *displayed* chain is a different fact. `1_{d∤k}` depends on `(d, k)` only, not on
`n″`. So, after Cauchy–Schwarz in `k`, each term carries the indicator as a scalar:
`|∑_k 1_{d∤k}S_k|² ≤ (∑_k 1/k)(∑_k k·1_{d∤k}|S_k|²) ≤ (∑_k 1/k)(∑_k k|S_k|²)`.
This is valid pointwise in `d`. R3-REVIEW endorsed the order, but not the reason.

**Which reading is right (Codex vs Fable): Fable's.** Two lines decide it:
- Line 134 states the operation actually performed, Cauchy–Schwarz first:
  `|∑_k S_k|² ≤ (∑ 1/k)(∑ k|S_k|²)`.
- Line 141's display applies Thm 1 *per k*, inside `∑_k k(X + N₀/k²)(N₀/k²)·u`. That is possible
  only after Cauchy–Schwarz.

So the indicator is dropped from the non-negative terms `k·1_{d∤k}|S_k(d)|²`, not inside the modulus.
Only line 133's reason ("it only removes terms *inside* |·|") is wrong.

**Corrected wording for lines 132-134:** "Since `d ≡ 7 mod 8`, `(2/d) = 1` and `(k²/d) = 1_{d∤k}`, so
`θ_d^≤(u) = ∑_k 1_{d∤k} S_k(d)`, where `S_k` does not involve the indicator. By Cauchy–Schwarz in
`k`, `|∑_k 1_{d∤k}S_k|² ≤ (∑_k 1/k)(∑_k k·1_{d∤k}|S_k|²)`. The right side is a sum of non-negative
terms, so `1_{d∤k} ≤ 1` may be dropped there."

Alternatively, use Route B (§2), which restricts to `d > X^{0.6}` so that the indicator is
identically 1.

Verdict on the step: **the justification is wrong and the inequality is right.** The paper should
not rest on that sentence, and Route B below removes the indicator altogether.

Two further slips in R3 §4, both already noted by R3-REVIEW, are fixed below:
- The `T^{4δ}` versus `T^{3δ}` exponent, and the missing `(MN)^ε` and `τ(k²)²` factors.
- The last line `≪ X^{1+2δ}log T` should read `X^{1+O(η)}`.

## 2. The mean square, rewritten (task 2)

Notation as in R3 §2-§3:
- `T = C_Θ X` with `C_Θ = (D_F max_θ N𝔣_θ)^{1/2}`, so `A_d ≤ T²` for every prime `d ≤ X`.
- `α ∈ {λ_θ, μ_θ}`, with `|α(n)| ≤ τ(n)`.
- `θ_d(u) = u^{1/2} ∑_{n≥1} α(n)(n/d) G(nu)`, where `G` is real, `|G(x)| ≪ e^{−x}` for `x ≥ 1`
  and `|G(x)| ≪ 1 + |log x|` for `x ≤ 1`.

Fix `η ∈ (0, 1/10)` and `ε > 0`.

**Claim.** Uniformly in `u ∈ [1/T, 1]`:
`∑_{d≤X prime} |θ_d(u)|² ≪_{η,ε,F,Θ} X^{1+3η+4ε}`.

**Truncation (both routes).** Put `N₀ = u^{−1}T^η`. Write `θ_d = θ_d^≤ + θ_d^>`, where `θ_d^≤`
keeps the terms with `n ≤ N₀`. Then `nu > T^η` on the tail, so
`|θ_d^>(u)| ≤ u^{1/2}∑_{n>N₀} τ(n)e^{−nu} ≪ u^{−3/2} e^{−T^η/2} ≪ T^2 e^{−T^η/2}`.
Summed over `d` and squared, this is `O(1)`. Since `|a+b|² ≤ 2|a|²+2|b|²`, only `θ_d^≤` matters.

The truncated coefficients, **including the factor `u^{1/2}`**, are
`a_n := u^{1/2} α(n) G(nu) 1_{n≤N₀}`. Since `nu ≥ u ≥ 1/T`, we have `|G(nu)| ≪ log T`, so
`|a_n|² ≪ u τ(n)² log²T`.

**The factor `u^{1/2}` is what makes the length harmless.** Every bound below has the shape
`u·N₀ = T^η` times `(X + N₀)` times `X^{O(ε)}`. And `N₀ ≤ T^{1+η} ≍ X^{1+η}`, because `u ≥ 1/T`.

### Route A: Cor 2 directly (no squarefree reduction)

Apply [HB, Cor 2] with `Q = X`, `N = N₀`:

`∑_d |θ_d^≤(u)|² ≪ (XN₀)^ε (X + N₀) ∑_{n₁n₂=□, n_i≤N₀} |a_{n₁}a_{n₂}|`.

Bound the diagonal-square sum as follows.
- Each pair with `n₁n₂ = □` can be written `n₁ = s r₁²`, `n₂ = s r₂²` with `s` squarefree.
- So `#{n₁,n₂ ≤ N₀ : n₁n₂ = □} ≤ ∑_{s≤N₀} (N₀/s) ≪ N₀ log N₀`.
- With `|a_{n₁}a_{n₂}| ≪ u N₀^{ε} log²T`, the sum is `≪ u N₀^{1+2ε} log³T = T^η N₀^{2ε} log³T`.

Total: `≪ X^{O(ε)} T^η (X + T^{1+η}) ≪ X^{1+2η+O(ε)}`.

### Route B: Thm 1 only, with the indicator removed outright

Bound the small `d` trivially. `#{d ≤ X^{0.6}} ≤ X^{0.6}`, and `0.6 < 1 − δ` for all `δ < 1/18`, so
these `d` may be counted as bad at no cost. For `d > X^{0.6}` and `X` large:
`k² ≤ N₀ ≤ T^{1+η} = (C_Θ X)^{1+η}`, so `k < X^{0.6} < d` and **`d ∤ k` for every `k` that
occurs.** The indicator is identically 1, and nothing has to be dropped.

Write each `n ≤ N₀` uniquely as `n = 2^e n″ k²`, with `e ∈ {0,1}` and `n″` odd squarefree. Since
`d ≡ 7 mod 8`, `(2/d) = 1`, and `(k²/d) = 1` because `d ∤ k`. Therefore, for `X^{0.6} < d ≤ X`:

`θ_d^≤(u) = ∑_{k ≤ N₀^{1/2}} S_k(d)`, where `S_k(d) = ∑*_{n″ ≤ N₀/k²} B_k(n″)(n″/d)` and
`B_k(n″) = ∑_{e∈{0,1}} a_{2^e n″ k²}`.

The identity is exact: no inequality is involved.

1. **Cauchy–Schwarz in `k`:**
   `|θ_d^≤|² ≤ (∑_{k≤N₀^{1/2}} 1/k)(∑_k k|S_k(d)|²) ≪ log N₀ · ∑_k k|S_k(d)|²`.
2. **Sum over `d`, then apply Thm 1** for each `k` with `M = X`, `N = N₀/k²`. The primes
   `d ∈ (X^{0.6}, X]` are odd squarefree, so positivity adds the remaining odd squarefree `m ≤ X`.
   `∑_d |S_k(d)|² ≪ (XN₀)^ε (X + N₀/k²) ∑_{n″}|B_k(n″)|²`.
3. **Bound the coefficients.**
   `∑_{n″}|B_k(n″)|² ≤ 2∑_{m≤N₀, k²|m} |a_m|² ≪ u N₀^{ε}log²T · N₀/k² = T^η N₀^ε log²T / k²`.
4. **Sum over `k`.**
   `∑_k k (X + N₀/k²)/k² = X∑1/k + N₀∑1/k³ ≪ X log N₀ + N₀`.

Total: `∑_{X^{0.6}<d≤X} |θ_d^≤|² ≪ X^{O(ε)} T^η (X + T^{1+η}) log⁴T ≪ X^{1+2η+O(ε)}`.

Both routes prove the Claim. Route B depends only on Thm 1, the more often restated of the two.

### Count

The steps are those of R3 §4-§5, with the exponents corrected.

1. **Cauchy–Schwarz over `d`.** It gives `∑_d |θ_d(u)| ≤ (X · X^{1+2η+O(ε)})^{1/2} = X^{1+η+O(ε)}`
   for `u ∈ [1/T,1]`, for both `α = λ_θ` and `α = μ_θ`.
2. **Large `u`.** For `u ≥ 1`, `|θ_d(u)| ≪ u^{1/2}e^{−u/2}`. The contribution is `O(1)` per `d`,
   so `O(X)` in total.
3. **Integrate.** `∑_d J_d(T) ≪ X^{1+η+O(ε)} log T`.
4. **Count.** By R3 §3, which I re-checked and which is unaffected, a bad `d > X^{0.6}` has
   `J_d(T) > T^{2δ} ≫ X^{2δ}` for some `θ ∈ Θ`. Hence
   `#bad(X) ≤ X^{0.6} + |Θ|·X^{1−2δ+η+O(ε)} log X`.
   With `η = δ/2` and `ε` small, **`#bad(X) ≪ X^{1−δ}`.**

**Every `β > 1/2`.** `β = 1/2 + 9δ` with `δ ∈ (0, 1/18)` arbitrary, and the saving is positive for
each `δ`. The constants depend on `F, Θ, δ, H` and on `ε, η`, which are functions of `δ`, and on
nothing that varies with `d`. This is the input that `exists_entireL_quadTwist_ne_zero` needs:
- The bad set is `O(X^{1−δ})`, so `∑_{bad} log d/d < ∞`.
- The sum over the class of `d` diverges.

The class may be any Dirichlet or Chebotarev class of positive density, including the one §3 now
requires.

## 3. PrimeSums / OneSidedBound bookkeeping (task 4)

### 3.1 What the Lean does (read in full)

`totalRemainder_eq` (PrimeSums l.177):
`rem = a·(#Φ_b (R_{q₀}(x) − R_{q₀}(x₁)) + #Φ_a R₁(x₁))`.

There are **two** cutoff remainders. The first is the class-restricted `R_{q₀}`, normalised by
`log z/φ(q₀)`. The second is the unrestricted `R₁ = primeRemainder d 1`, normalised by `log z`. It
comes from the weight `a/x₁` that every place carries (`sum_aPlaces_lambdaKResidueClass_mul_posPart`).

The main terms cancel exactly, in two steps:
- `card_aPlaces_mul_mainPrimeSum` uses `f = #Φ_a·φ(q₀)` and `∑ log κ = f(log a − log x₁) −
  #Φ_b(log x − log x₁)`.
- The resulting term `#Φ_b (log x − log x₁)/φ(q₀)` is matched by the `log z/φ(q₀)` inside
  `R_{q₀}`.
- The constants `c_{q₀}` cancel between `x` and `x₁`, and `c₁` (`logDerivMean d 1 1`) sits in
  `mainPrimeSum`.

`Data.primeRemainder_le` divides by `a#Φ_b` and uses `#Φ_a/#Φ_b ≤ log b`. That leaves
`|R_{q₀}(x₁)| + log b·|R₁(x₁)|`. Both terms are killed by the prime number theorem at `x₁`
(`eventually_abs_primeRemainder_exp_le` bounds *both*).

### 3.2 The extension: the substitutions are correct, with these provisos

Substitutions: `φ(q₀) → [L₀:ℚ]`, the class `n ≡ 1 (q₀)` → "`φ_n` trivial on `L₀`", and
`R_{q₀} → R_{L₀}`, where `R_{L₀}(z) = ∑_{n≤z} λ_{L₀}(n)(1/n−1/z) − log z/[L₀:ℚ] − c_{L₀}`.

1. **The normalisation `[L₀:ℚ]^{−1}` is forced, not chosen.** The places of `E = K·L₁` number
   `f = [L₁:ℚ] = #Φ_a·[L₀:ℚ]`, with `#Φ_a = |N₀| = [L₁:L₀]`. So `card_aPlaces_mul_mainPrimeSum`
   produces `#Φ_b(log x − log x₁)/[L₀:ℚ]`. Only `log z/[L₀:ℚ]` in `R_{L₀}` cancels it. This agrees
   with Chebotarev: the trivial class has density `1/[L₀:ℚ]`, and `1 − χ_K(p)` averages to 1
   because `K ⊄ L₀`.
2. **`R₁(x₁)` stays, unchanged, at level ℚ.** It is `∑ Λ(n)(1−χ_K(n))(1/n−1/z) − log z − c₁`. Its
   transform is `−ζ'/ζ + L'/L(s,χ_K)`, with no `L₀` in it, and `c₁` in `mainPrimeSum` stays the
   ℚ-constant.
   - **Trap:** a global replacement of `logDerivMean d 1 1` by an `L₀`-version breaks the
     cancellation in `card_aPlaces_mul_mainPrimeSum`.
   - It also must not be dropped as "the other classes". Dropping it loses the term
     `#Φ_a R₁(x₁)`, whose coefficient `#Φ_a/#Φ_b ≤ log b` after the division is exactly why
     `log b·|R₁(x₁)|` appears.
   - The prime number theorem for `ζ` and `L(s,χ_K)`, with `d` fixed before `x` grows (Codex
     change 3), bounds it by `x^{−2}`.
3. **`R_{L₀}(x₁)` needs a prime ideal theorem with log-power saving** for `ζ_{L₀}` and
   `ζ_{L₀K}`. These are fixed fields once `d` is fixed. This is Landau's theorem or effective
   Chebotarev, ZERO-DETECTION §2. Exceptional zeros are irrelevant, because the constants may
   depend on `d`.
4. **The identity at ramified primes (Codex's third point) is exact, given a parameter condition.**
   Write `c_M` for the coefficients of `−ζ'_M/ζ_M`, and put `λ_{L₀} = [L₀:ℚ]^{−1}(2c_{L₀} −
   c_{L₀K})`.
   - *`p` unramified in `L₀K`:* `λ_{L₀}(p^k) = log p (1−χ_K(p)^k) 1[φ_p^k = 1 on L₀]`.
     ZERO-DETECTION §2 has this right.
   - *`p = d`:* `d` is unramified in `L₀` and ramified in `K`. Every prime of `L₀` above `d` has
     exactly one prime of `L₀K` above it, with the same residue field. So `c_{L₀K}(d^k) =
     c_{L₀}(d^k)` and `λ_{L₀}(d^k) = log d·1[φ_d^k = 1 on L₀]`. This equals the Lean-form weight
     `Λ(d^k)(1−χ_K(d^k))·1[…]` with `χ_K(d) = 0`. In Hecke terms, each `θ_d` is ramified at `d`,
     so `ζ_{L₀K}/ζ_{L₀} = ∏ L(s,θ_d)` has **no Euler factor at `d`**. This is Codex's point and it
     checks out.
   - *`p ≠ d` ramified in `L₀`:* if `χ_K(p) = 1`, then `L₀K/L₀` is unramified above `p`. Each
     prime `𝔓 | p` of `L₀` has `χ_K(N𝔓) = χ_K(p)^{f} = 1` and splits. So `c_{L₀K}(p^k) =
     2c_{L₀}(p^k)` and `λ_{L₀}(p^k) = 0`. The Lean-form weight `Λ(1−χ_K)` is also `0`. Exact.
   - **The proviso.** `χ_K(p) = 1` is not automatic. The Lean obtains it from `d ≡ −1 mod 4p` for
     every `p | q₁` (`chiK_eq_one_of_dvd`, FieldsAndPlaces l.144). This uses two facts: every prime
     of `q₁ = q₀·3^c2^s` divides `q₀` (l.121), and `d ≡ q₀/2 − 1 mod q₀`. In the extension `L₁ =
     H̃(ζ_{q₁})` also ramifies at the primes of `disc H̃`. So **impose `rad(disc H̃) | q₀`**, which
     is compatible with Codex change 3's `cond(M_ab) | q₀`. The existing congruence then gives
     `χ_K(p) = 1` at every prime ramified in `L₁ ⊇ L₀`.
   - **Consequence.** The `placeOfInt` convention at ramified primes (ZERO-DETECTION risk 3) is
     moot, because `Λ_K` vanishes there. The class of `d` stays a positive-density Dirichlet class,
     so §2's count is unaffected.
5. **Lemmas stated for every `n`.** `card_filter_mem_bPlaces` and
   `sum_aPlaces_lambdaKResidueClass_mul_posPart` are stated for all `n`. In the extension they are
   needed only where `Λ_K(n) ≠ 0`, that is at prime powers `p^k` with `p ∤ q₀`, `p ≠ d`, or at
   `p = d`. There `placeOfInt(−p^k) = c_L φ_p^k`. At `d`, use Codex change 4's convention.
   Restating the lemma under the hypothesis `Λ_K(n) ≠ 0` is enough. The counting step is otherwise
   verbatim: `N₀` is normal, `Φ_b ⊂ c_L N₀`, and left translation preserves it.
6. **OneSidedBound.** `R_{L₀}(x) ≤ [L₀:ℚ] log⁶b/m + |R_{L₀}(x₁)| + log b·|R₁(x₁)|`. The rest is
   verbatim, with the constant `64[L₀:ℚ] + 3`. This requires `#Φ_a ≤ #Φ_b log b`
   (`towerDeg_le_card_bPlaces_mul`) to hold for the new `Φ_b ⊂ c_L N₀`. That is a geometric-side
   obligation, which I did not check.

## 4. Residual risks

1. Heath-Brown Thm 1 and Cor 2 are confirmed only through Liu's restatement. Cor 3 was not read.
   Check the primary source, including whether "primitive quadratic characters of conductor
   `≤ Q`" is Heath-Brown's own indexing in Cor 2. Route B needs only Thm 1.
2. `#Φ_a ≤ #Φ_b log b` for the non-abelian `Γ` is unchecked (§3.2 item 6).
3. R3 §3 (three lines) and the modular relation over `F` are as in R3 and R3-REVIEW. I re-derived
   the exponent `−2δ − 18δ²`, but not Hecke's functional equation.

## 5. What I read

- **In full:** R3-ZERO-DENSITY.md; R3-REVIEW.md; R3-LITERATURE.md; ZERO-DETECTION.md;
  CODEX-FINAL-REVIEW-2026-11-28.md; `PrimeSums.lean` (301 lines); `OneSidedBound.lean` (269 lines).
- **In part:** `FieldsAndPlaces.lean` l.100-170 (`towerDeg`, `chiK_eq_one_of_dvd`); a grep for
  `placeOfInt` and `numInfPlaces_E`.
- **Web:**
  - Liu arXiv 2505.09637, html, the first 100k of 106k characters, through WebFetch's model
    summary, not read verbatim by me. The definitions of `S(Q)` and `A(S,N,a)` and eqs. (2), (10)
    were extracted this way.
  - Heath-Brown's Acta Arith. PDF: HTTP 403, **not read.**
  - Two web searches: no statement of Cor 3 found.
- **Not read:** `Criterion.lean`, `PrimeError.lean`, `QuadraticTwist.lean`, `AdmissibleData.lean`.
  I relied on ZERO-DETECTION's and R3-REVIEW's readings of these.

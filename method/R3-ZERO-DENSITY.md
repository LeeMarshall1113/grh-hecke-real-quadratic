# R3: zero density for the twists θ·(χ_d∘N) over a real quadratic F

2026-11-28. Hand check only, not machine-checked. Sources: `grh/src/Lib/Analytic/QuadraticTwist.lean`
(l.135-297 three lines, l.528-620 mean value, l.675-836 counting and choice of `d`),
`New/Reduction/Zeros/Criterion.lean` l.31-60, ZERO-DETECTION.md §3, EXTENSION-STAGE1.md.

## Verdict

**CLOSED (proof given), modulo one citation.** The citation is Heath-Brown, *A mean value estimate
for real character sums*, Acta Arith. 72 (1995) 235-275, Theorem 1. For fixed `F`, a finite set `Θ`
of finite-order Hecke characters of `F`, and fixed `δ ∈ (0, 1/18)` and `H`:

> #{primes d ≤ X, d ≡ 7 mod 8, d ∤ D_F·N𝔣_θ (all θ ∈ Θ), and some L(s, θ·χ_d∘N) has a zero with
> re s ≥ 1/2 + 9δ, |im s| ≤ H} = O_{F,Θ,δ,H}(X^{1−δ}).

This is exactly the shape of `zero_density_quadTwist`, with the same `β = 1/2 + 9δ` and the same
saving in the exponent. So `exists_entireL_quadTwist_ne_zero` goes through unchanged: the count is
played against `∑ log d/d` over the class. The proof copies the Lean three-lines argument line for
line. Only the mean-value step changes, from Pólya–Vinogradov to Heath-Brown. **No case split** is
needed for Eisenstein `π_θ` (θ = θ^σ, or θ trivial). The proof works directly with the Hecke
L-function over `F` and never uses cuspidality.

**Route K′ = F(√−α) with prime relative discriminant: BROKEN.** See §1.

I found no published theorem in this exact form. The nearest results are:
- Kowalski–Michel (Duke 1999, level aspect; Pacific J. Math. 2002, near `re s = 1`).
- Sun–Wang–Yu, arXiv 2505.23573, a Selberg-type density for `f⊗χ` with χ running over all
  characters mod `q`.
- Arxiv 2109.15311, App. Prop. 7, on character twists.

None of them states the quadratic-twist family near `1/2`. Kowalski–Michel-type bounds
`≪ Q^{c(1−α)/(2α−1)}` blow up as `α → 1/2`, so they do not suffice.

## 1. The coordinator's route: K′ a CM quadratic extension of F

The idea is to twist by `ψ_{K′/F}` with `disc(K′/F) = 𝔡`, a degree-1 prime. That gives conductor
`≍ p`, degree 1 over `F`, and Huxley/Hinz would then apply. **It fails because the twisting field is
not free.** In the criterion the weight `λ(n) = Λ(n)(1 − χ_K(n))·…` and the identity
`ζ_{L₀K}/ζ_{L₀}` come from the places of `E` over `K`. Here `K` is the field of the CM side.
EXTENSION-STAGE1 §an internal decision(2) records that `K` must be `ℚ(√−d)`:
- `Lib/CM/*` (ChowlaSelberg, CurveTheta, FormalGroup, GoodReduction) is built on `QuadField d`,
  with CM lattices in ℂ. It supplies Chowla–Selberg, odd class number and `ζ_K = ζ·L(χ_d)`.
- `algHom_eq_of_mk_eq` and the place-torsor transport (FieldsAndPlaces l.253-275) need `K` to have
  exactly one complex place.
- `CMType (P.E s)` is the type induced from `K`.

`New.Parameters` (`d ≡ 7 mod 8`, `d` prime, and `d² ≡ 1`, `d ≢ −1 mod q₀` in `d_pow_ne_neg_one`)
is arithmetic of a rational `d`. So "K/ℚ quadratic" is used essentially, not just "K CM with a
choosable prime discriminant".

The stage-2 set-up keeps `K = ℚ(√−d)` and puts `K′ = FK = F(√−d)`. Its relative discriminant over
`F` is `dO_F`, of norm `d²`, not a degree-1 prime. The twisting character over `F` is therefore
forced to be `χ_{FK/F} = χ_d∘N_{F/ℚ}`. A `K′` with discriminant a split prime `𝔭 | p` is not of the
form `FK` for any `K/ℚ`: it would need `𝔭^σ` to ramify too. So that route needs a different CM
side, and that is a much larger change than R3.

**Thinness, checked explicitly.** Over `F` the family `{χ_d∘N : d ≤ X}` has `≍ X/log X` members of
conductor norm `d² ≤ X²`. The required Dirichlet polynomials have length `N𝔞 ≤ X^{1+ε}`.
- **Huxley's large sieve** over all ray characters of norm `≤ Q = X²` gives `(Q² + N)‖a‖² ≈ X⁴‖a‖²`.
  The target is `X^{1+ε}‖a‖²`, so it loses `X³`.
- **The quadratic large sieve over F** (Onodera; Goldmakher–Louvel 2013) has `≍ Q = X²` members
  and gives `(Q + N)^{1+ε}‖a‖² ≈ X²‖a‖²`. It still loses `X`. The family is `X` characters inside
  `X²`, and positivity cannot recover that.
- **Hinz and Thorner–Zaman** are in the same position. They are also log-free bounds near
  `re s = 1`, while we need density near `1/2`.

What works is to push the coefficients down to ℚ, where `{(·/d)}` is the *full* family of size
`X`.

## 2. Set-up

`F` real quadratic, disc `D_F`. `θ` is a primitive finite-order Hecke character, conductor `𝔣_θ`,
infinity type `sgn^{a₁} ⊗ sgn^{a₂}`. `d` is a prime, `d ≡ 7 mod 8`, `d ∤ D_F N𝔣_θ`. Put
`θ_d := θ·(χ_d∘N)` with `χ_d = (·/d)`.

- **Conductor.** `d` is unramified in `F`, and `N : O_{F_𝔭}^× → ℤ_d^×` is onto, so `χ_d∘N` has
  exponent 1 at each `𝔭 | d`. So `θ_d` is primitive of conductor `𝔣_θ·d` and is ramified at `d`,
  hence **never trivial**. Analytic conductor `A_d = D_F N𝔣_θ d²`.
- **Gamma factor.** `χ_d` is odd, so the type is `(1−a₁, 1−a₂)`. The gamma factor
  `γ(s) = Γ_ℝ(s+1−a₁)Γ_ℝ(s+1−a₂)` is **independent of d**.
- **Functional equation.** `Λ_d(s) = A_d^{s/2}γ(s)L(s,θ_d) = W_d Λ̄_d(1−s)`, `|W_d| = 1`,
  entire, bounded in vertical strips (Hecke). `L(s,θ_d) ≠ 0` on `re s ≥ 1`.
- **Coefficients.** `L(s,θ_d) = ∑ c_d(n) n^{−s}` with `c_d(n) = λ_θ(n)(n/d)`, where
  `λ_θ(n) = ∑_{N𝔞=n} θ(𝔞)`. This is exact at `d | n` and at `n` not prime to `N𝔣_θ`, since both
  sides vanish. Also `1/L = ∑ μ_θ(n)(n/d) n^{−s}` with `μ_θ(n) = ∑_{N𝔞=n} μ_F(𝔞)θ(𝔞)`, because
  `(·/d)∘N` is completely multiplicative. Both satisfy `|λ_θ(n)|, |μ_θ(n)| ≤ r_F(n) ≤ τ(n)`.
  (Ramanujan is trivial here.)
- **Weight.** `G := M^{−1}γ` is real-valued. It satisfies `|G(x)| ≪ e^{−x}` for `x ≥ 1` and
  `|G(x)| ≪ 1 + |log x|` for `x ≤ 1`. It replaces `gaussianMonomial j`: for degree 2 it is the
  multiplicative convolution of two of them.
- **Theta series.** `θ_c(u) := u^{1/2} ∑ c(n) G(nu)`. Then
  `∫_0^∞ θ_c(u) u^{z−1/2} du/u = γ(z) ∑ c(n) n^{−z}` for `re z > 1`. The functional equation plus
  Mellin inversion give the **modular relation** `θ_{c_d}(u) = W_d θ_{c̄_d}(1/(A_d u))`, and
  `θ_{c̄} = conj θ_c` since `G` is real.

## 3. Three lines (`three_lines_bound_of_LFunction_eq_zero`, verbatim)

Put `J_d(T) := ∫_{1/T}^∞ (|θ_{c_d}| + |θ_{μc_d}|) du/u` and `𝓜(z) := ∫_{1/T}^∞ θ_{μc_d}(u) u^{z−1/2} du/u`.

- **(i) Left line `re z = 1/2`.** Fold at `u₀ = A_d^{−1/2}` using the modular relation:
  `|γL| ≤ 2∫_{u₀}^∞ |θ_{c_d}| du/u ≤ 2J_d` when `A_d ≤ T²`. Also `|𝓜| ≤ J_d`. This is
  `norm_gaussianMellin_mul_LFunction_le` and `norm_mollifier_le`.
- **(ii) Right line `re z = 2`.**
  `γ/L − 𝓜 = ∫_0^{1/T} θ_{μc_d}(u) u^{3/2} du/u`. Since
  `|θ_{μc}(u)| ≤ u^{1/2} ∑ τ(n)|G(nu)| ≪ u^{−1/2} log²(1/u)`, this is `≪ T^{−1} log² T`. With
  `|γL| ≤ γ(2)ζ_F(2)` we get `|γL𝓜 − γ²| ≪ T^{−1}log²T ≤ C_δ T^{−1+δ}`. In the Lean this bound was
  `9/T`; the log² comes from `G(0⁺)` and is harmless.
- **(iii) Phragmén–Lindelöf.** Apply it to `Ψ = γL𝓜 − γ²` on `1/2 ≤ re z ≤ 2`. `Ψ` is bounded
  there because `∫_0^∞ |θ_{c_d}| du/u < ∞`. At a zero `s` of `L(s,θ_d)`, `re s ∈ [1/2+9δ, 1]`, put
  `w = (re s − 1/2)/(3/2) ≥ 6δ`. Then
  `|γ(s)|² ≤ C·T^{4δ(1−w) + (−1+δ)w} ≤ C·T^{−2δ}`.
  At `w = 6δ` the exponent is `−2δ − 18δ²`, and it decreases in `w`.
- **(iv) Lower bound on γ.** `γ` has no zeros, so `|γ| ≥ c > 0` on the box `[1/2,1] × [−H,H]`.

Hence, for `T ≥ T₀(δ, H, F, Θ)`:
**if `A_d ≤ T²` and `L(s,θ_d)` vanishes in the box, then `J_d(T) > T^{2δ}`.**

This is `eventually_rpow_lt_thetaTailIntegral` with `gaussianMellin` replaced by `γ`. Nothing in
(i)-(iv) depends on the degree.

## 4. Mean value via Heath-Brown (replaces `sum_sq_thetaSeries_jacobiSym_le`)

**Heath-Brown Thm 1.**
`∑*_{m≤M} |∑*_{n≤N} b_n (n/m)|² ≪_ε (MN)^ε (M+N) ∑*|b_n|²`, where `∑*` runs over odd squarefree
integers.

Fix `u ≥ 1/T` and `|α_n| ≤ τ(n)`, with `α` equal to `λ_θ` or `μ_θ`.

1. **Truncate.** Put `N₀ = u^{−1}T^{δ}`. The tail `n > N₀` contributes `≪ e^{−T^δ/2}`, which is
   negligible.
2. **Reduce to odd squarefree n.** For `n ≤ N₀` write `n = 2^e n″ k²` with `n″` odd squarefree.
   Since `d ≡ 7 mod 8`, `(2/d) = 1`, and `(k²/d) = 1_{d∤k}`. Dropping the `d ∤ k` restriction is
   allowed: it only removes terms *inside* `|·|` for each `k`, so first apply Cauchy–Schwarz in `k`,
   `|∑_k S_k|² ≤ (∑ 1/k)(∑ k|S_k|²)`.
3. **Apply Theorem 1** for each `k` with `M = X`, `N = N₀/k²`. The primes `d ≤ X` are odd
   squarefree, and positivity lets us drop the other `m`.
4. **Bound the coefficients.** `|α_n G(nu)|² u ≪ u T^{δ}`, since `nu ≥ 1/T` gives `|G| ≪ log T`.

Together:

`∑_{d≤X} |θ_{α(·/d)}(u)|² ≪ T^{2δ} log N₀ ∑_k k (X + N₀/k²)(N₀/k²)·u ≪ T^{3δ}(X + u^{−1}) ≪ T^{3δ} X`,

using `u^{−1} ≤ T ≍ X`. **This is the compatibility check:** the needed length is
`N₀ ≤ T^{1+δ} ≍ d^{1+δ}`, and the cost `(X + N₀)` is `X^{1+δ}`, with no `N₀²` term. Under
Pólya–Vinogradov the same sum costs `N₀² ≈ X²`.

Cauchy–Schwarz over `d` then gives, for `1/T ≤ u ≤ 1`,
`∑_d |θ_d(u)| ≤ (X·T^{3δ}X)^{1/2}`. For `u ≥ 1` the trivial bound `≪ X e^{−cu}` suffices. So

`∑_{d≤X prime, d≡7(8)} J_d(T) ≪_δ X^{1+2δ} log T`.

## 5. Count, uniformity, primality (tasks 2, 3)

Take `T = (D_F max_θ N𝔣_θ)^{1/2} X`, so `A_d ≤ T²` for every `d ≤ X` and every `θ ∈ Θ`. By §3,
each bad `d` has `J_d(T) > T^{2δ} ≫ X^{2δ}` for some `θ`. By §4 summed over the finite set `Θ`:

`#bad(X) ≤ ∑_θ ∑_d J_{θ,d}(T)/T^{2δ}`.

§4 was written with the truncation parameter equal to `δ`. Run it instead with any `ε` in place of
`δ`. The sum is then `≪ X^{1+2ε}log X`, so `#bad(X) ≪ |Θ|·X^{1−2δ+2ε}log X`. With `ε = δ/4`:

**#bad(X) = O(X^{1−δ}).**

**Which β the proof needs: every β > 1/2.** In `Criterion.lean` the same `β` is both the exponent
in `h_bound` (`R(x) ≤ x^{β−1}`) and the half-plane of the conclusion (`β < re ρ`). The box must be
zero-free at that same `β`. `OneSidedBound` supplies `R(x) ≤ x^{−1/2+ε}` for every `ε`, and GRH
needs `β → 1/2⁺`. A fixed `β < 1` is not enough.

That is why the family must not be treated as a subfamily of all quadratic characters of `F`. A
Kaneko-type exponent `3(1−σ)/(2−σ)` on the `≍ D²` characters of norm `≤ D²` beats the `D` members
only for `σ > 4/5`. Over ℚ, `{(·/d)}` is the full family, and the bound above saves `X^{−δ}` at
`σ = 1/2 + 9δ`, for every `δ > 0`.

- **Uniformity.** The constants depend only on `F`, `Θ` (finite and fixed, the primitive
  characters of `Gal(L₀/F)`), `δ` and `H`. No dependence on `d` enters: `γ` is fixed, `A_d ≤ T²` is
  arranged, and the `d` with `d | D_F N𝔣_θ` (finitely many) are excluded.
- **Class.** The bound counts *all* primes `≤ X` with `d ≡ 7 mod 8`. Any sub-class works, including
  `d ≡ d₀ mod q₀` or a Chebotarev class in `H̃` (ZERO-DETECTION risk 4).
- **Primality.** `X^{1−δ} = o(X/log X)` beats `π(X; class)`, and, as the Lean actually uses, it
  makes `∑_{bad} log d/d` converge while the class sum diverges (`not_summable_residueClass_prime_div`).

## 6. Lean impact

- `three_lines_bound_of_LFunction_eq_zero` and `eventually_rpow_lt_thetaTailIntegral`: same proof,
  with the theta series and Mellin facts of a Hecke L-function of `F`. Hecke's functional equation is
  not in Mathlib; that gap is already listed in ZERO-DETECTION §2.
- `sum_sq_thetaSeries_jacobiSym_le`: replaced by §4. It rests on Heath-Brown Thm 1 as an axiom or a
  citation. That theorem is the one new external input, and too long to formalise here.
- `exists_card_zero_quadTwist_le`, `zero_density_quadTwist`, `exists_entireL_quadTwist_ne_zero`:
  verbatim, with `δ` in place of `δ/2` as the saving and `quadTwist ξ d` replaced by `θ_d`. The
  `changeLevel` reduction to primitive characters disappears: the `θ ∈ Gal(L₀/F)^` are taken
  primitive from the start.

## 7. Residual risks

1. Heath-Brown's Thm 1 is used in the form `∑*_m ∑*_n` with `|b_n|²` on the right. I am confident
   of this form but quoted it from memory. Check it against the paper before relying on §4. The
   `n₁n₂ = □` corollary is not needed, since §4 step 2 reduces to the squarefree case.
2. The modular relation in §2 holds for every Hecke character with the stated `γ`. The Lean must
   prove it from Hecke's integral over `F`; it cannot be borrowed from the Dirichlet case.

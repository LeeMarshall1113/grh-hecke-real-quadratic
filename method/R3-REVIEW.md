# R3-REVIEW: hostile review of R3-ZERO-DENSITY.md

2026-11-28. Reviewer read the note, `grh/src/Lib/Analytic/QuadraticTwist.lean` (all 837 lines; the
brief's path `New/Zeros/QuadraticTwist.lean` does not exist) and `New/Reduction/Zeros/Criterion.lean`.
Hand check only.

## Verdict

**FIXABLE, and the fixes are cosmetic. The mathematics is correct.** I could not break §2-§5. The
one citation is quoted correctly. What is wrong is the claim "verbatim / line for line" at the Lean
level, plus two bookkeeping slips that do not change the result. The real cost is not in the note's
argument: it is that Heath-Brown's theorem and Hecke's functional equation over `F` both become
unformalised inputs.

## (1) Heath-Brown Theorem 1: quoted correctly, right tool

Checked against a secondary source that restates it: Z. Liu, *Explicit quadratic large sieve
inequality*, arXiv 2505.09637 (Acta Arith. 223 (2026)), eq. (10), citing [HB, Thm 1]:

`∑*_{m≤M} |∑*_{n≤N} a_n (n/m)|² ≪_ε (MN)^ε (M+N) ‖a‖²`, `∑*` over squarefree odd integers,
`a_n` arbitrary complex.

This matches the note's §4 statement and my own recollection of the paper. I did not open the
Acta Arith. PDF itself. Liu's paper also gives an explicit constant `exp₄(C/ε)`, a second
independent proof of the same shape.

Fit to the application:
- **Prime `d`.** Primes are odd squarefree; the left side is a sum of non-negative terms, so
  restricting `m` to primes `≡ 7 mod 8` is free. For prime `m = d` the symbol is the Legendre
  symbol. Correct.
- **Arbitrary coefficients.** `b_n = α_{2^e n k²} G(2^e n k² u)` is allowed; no multiplicativity or
  size condition is needed. Correct.
- **Squarefree reduction (§4 step 2).** `n = 2^e n″ k²` with `e ∈ {0,1}`, `n″` odd squarefree is
  unique; `(n/d) = (n″/d)·1_{d∤k}` uses `(2/d) = 1`. Cauchy–Schwarz in `k` before dropping
  `1_{d∤k}` is the right order. Correct.
- **It is necessary, not just sufficient.** Any mean value with cost `X^{1+c}`, `c > 0` fixed, gives
  density only for `σ > 1/2 + f(c)`. Elliott/Pólya–Vinogradov costs `M + N²` and loses a full `X`
  here. So the Lean's Pólya–Vinogradov route cannot be stretched to degree 2.

Slips (harmless):
- The display in §4 omits Heath-Brown's own `(MN)^ε` and a factor `τ(k²)²` in `∑*|b_n|²`. Both are
  `X^{o(1)}`; the `k`-sum is `X N₀ ∑_k τ(k²)²/k ≪ X N₀ log^C`.
- `T^{2δ}·(X + N₀)·N₀u` is `T^{3δ}X + T^{4δ}u^{−1}`, not `T^{3δ}(X + u^{−1})`. With `u^{−1} ≤ T ≍ X`
  the bound is `T^{4δ}X`, which is what the later line `X^{1+2δ}log T` actually uses.

## (2) Length and exponents: correct

- Analytic conductor `A_d = D_F N𝔣_θ d²`, fold point `u₀ = A_d^{−1/2} ≍ 1/d`, so `T ≍ X` and the
  sums have length `N₀ ≤ T^{1+ε} ≍ X^{1+ε}`. The family has `M = X` members. Heath-Brown is balanced:
  cost `(X + X^{1+ε})X^ε`, i.e. `∑_d |θ_d(u)|² ≪ X^{1+O(ε)}` uniformly in `u ≥ 1/T`. That is
  Lindelöf on average for each `θ_d(u)`, which is exactly what the argument consumes.
- Redone: `∑_d |θ_d(u)| ≤ (X · X^{1+4ε})^{1/2} = X^{1+2ε}`; integrating `du/u` over `[1/T,1]` costs
  `log T`; `u ≥ 1` is trivial. So `∑_d J_d ≪ X^{1+2ε}log X`. A bad `d` has `J_d > T^{2δ} ≫ X^{2δ}`.
  Hence `#bad ≪ X^{1−2δ+2ε}log X`, and `ε = δ/4` gives `X^{1−3δ/2}log X = O(X^{1−δ})`. Correct for
  every `δ > 0`, so the density exponent is below 1 for every `σ > 1/2`.
- Three-lines exponent: left `T^{4δ}`, right `T^{−1+δ}`, weight `w ≥ 6δ`:
  `4δ(1−w) + (−1+δ)w = −2δ − 18δ²` at `w = 6δ`, decreasing in `w`. Correct. (`δ < 1/18` only keeps
  `β < 1`.)
- The note's saving `X^{1−δ}` beats the Lean's `X^{1−δ/2}` because `T ≍ X` here against `T ≍ X^{1/2}`
  there. Not an error.

## (3) Does the three-lines argument carry over? Mathematically yes; "verbatim" no

I read l.55-298. The degree enters in exactly four places, all handled:
- **Fold (l.180-196).** Needs `conductor ≤ T²`, the modular relation, and `|θ_c| = |θ_{c̄}|`. With
  `A_d ≤ T²` and real `G` this holds. I rederived `θ_c(u) = W θ_{c̄}(1/(A u))` from the functional
  equation; it needs `Λ` entire, which holds as `θ_d` is never trivial.
- **Right line (l.141-175).** `9/T` becomes `≪ T^{−1}log T` (the note's `log²` is safe). Needs
  `1/L = ∑ μ_θ(n)(n/d)n^{−s}` and non-vanishing on `re z = 2`. Fine.
- **Boundedness in the strip (l.236-253).** `γ` bounded on `1/2 ≤ re z ≤ 2`, `γL` a convergent
  Mellin integral by the modular relation, `𝓜` a truncated one. Fine. No convexity bound, no zero
  count in a box, no Gamma asymptotics are used anywhere; the proof only uses `|γ| ≥ c` on a compact
  box (l.282-285), and `γ = Γ_ℝ(s+κ₁)Γ_ℝ(s+κ₂)` has no zeros.
- **Lindelöf on average.** This is the only place degree 2 could bite, and it is §4. See (1), (2).

Where "line for line" is false (Lean-level fixes):
1. `thetaTailIntegral`/`mollifier` build the second sequence as `c n * μ n`. For degree 2 the
   mollifier coefficients are `μ_θ(n)(n/d)`, not `c_d(n)μ(n)`, since `λ_θ` is not completely
   multiplicative. Both definitions need a second, independent sequence.
2. Every lemma carries `‖c n‖ ≤ 1` (`hc`); it becomes `≤ τ(n)`, and the constants `3`, `9` go.
3. `gaussianMonomial`, `gaussianMellin`, parity `j : Fin 2` become `G`, `γ`, and three infinity
   types. `G` is `4K₀(2πx)`, `4xK₀(2πx)` or `2e^{−2πx}`; the first has a log singularity at `0`.
4. `hasMellin_thetaSeries_char`, `integral_norm_thetaSeries_div` (Poisson) have no analogue in the
   repository or Mathlib: Hecke's functional equation for a ray class character of a real quadratic
   field. The note says so (§6, §7.2); it is the larger formalisation gap, larger than Heath-Brown
   being cited.
5. `sum_sq_thetaSeries_jacobiSym_le` sums over all `v ≤ T²` using reciprocity `(n/d) = (−d/n°)`.
   Heath-Brown is stated with `(n/m)` directly, so reciprocity and `legendreSym_eq_jacobiSym_ordCompl`
   are no longer needed; only `(2/d) = 1` is.

## (4) β and ramification at d: correct

- **Every β > 1/2 is needed.** `LFunction_ne_zero_of_primeRemainder_le` takes one `β > 1/2`, feeds it
  to `exists_entireL_quadTwist_ne_zero |ρ.im| hβ`, and concludes only for `re ρ > β`. GRH needs
  `β → 1/2⁺`, so the replacement must hold for every `β > 1/2` and every `H`. The note delivers
  that.
- **Conductor.** `d ∤ D_F`, so `d` is split or inert. Split: `F_𝔭 = ℚ_d` and `χ_d∘N = χ_d`, exponent
  1 at each of `𝔭, 𝔭′`. Inert: the norm on units is onto and `χ_d∘N` is trivial on `1+𝔭`, exponent 1.
  Either way the conductor of `χ_d∘N` is `dO_F`, norm `d²`. With `(𝔣_θ, d) = 1`, `θ_d` is primitive
  of conductor `𝔣_θ·d`. Correct.
- **Infinity type.** `d ≡ 3 mod 4`, so `χ_d` is odd and both real places flip. `γ` is independent of
  `d`. Correct. `W_d` varies with `d` but only `|W_d| = 1` is used.
- **Coefficients.** `c_d(n) = λ_θ(n)(n/d)` exactly, including `d | n`. Correct.

## Two remarks the note should add

- **Base-change `θ` needs no new input.** If `θ = θ^σ` then `θ = η∘N` for a Dirichlet `η` (F/ℚ
  cyclic), and `L(s,θ_d) = L(s,ηχ_d)L(s,ηχ_Fχ_d)`. Its zeros are covered by the existing
  `zero_density_quadTwist` with `N = lcm(8, cond η, D_F)`. Heath-Brown is needed only for the
  non-base-change `θ`, where `L(s,θ_d)` is a quadratic twist of a fixed weight-1 or Maass cusp form.
- **Sanity anchor.** For those `θ` the statement is the known shape "Lindelöf on average for `GL₂`
  quadratic twists via Heath-Brown" (his own fourth-moment and density theorems in the same paper
  are the degree-1 analogue at length `≍ d`). Nothing in the claim is stronger than the literature
  allows.

## Fix list

1. Replace "verbatim / line for line" by the five Lean-level changes in (3).
2. Correct the §4 display (`T^{4δ}`, `τ(k²)²`, explicit `(MN)^ε`).
3. State Heath-Brown as an explicit hypothesis of the new lemma, and decide whether an axiom is
   acceptable in the Lean target; cite Liu 2505.09637 as the explicit version.
4. Split `Θ` into base-change (existing lemma) and the rest.
5. §7.1 can be closed: the form of Theorem 1 is confirmed against Liu's restatement.

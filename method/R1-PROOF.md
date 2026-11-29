# R1: a tight frame of length prime to q₁ for E = H·K(ζ)

**Verdict: PROVED-MODULO one input about H: (S′) of §2b, H/ℚ unramified at 2 and 3 (or its
ramification there absorbed by a fixed cyclotomic level).** The sketch's rational Gram route is
unusable in E on size (no polynomial length bound) and is replaced by a product/dual-basis construction that stays close to the original
Lean.

Notation: C = K(ζ), ζ of order q₁, β = (1+√−d)/2, P'(ζ) = `relDifferentGen`, Γ = Gal(E/K),
Φ = embeddings of E over ι₀, H(x,y) = Σ_τ τ(x)·conj τ(y) = Tr_{E/K}(x·ȳ).

## 0. What was checked first

- **Every ℓ | q₀ splits in K, and ℓ | (d+1)/4.** Odd ℓ: ℓ | q₀/2, so −d ≡ 1 mod ℓ. ℓ = 2: 16 | q₀
  gives d ≡ 7 mod 8. Also (d+1)/4 ≡ q₀/8 mod q₀/4 and every prime of q₀ divides q₀/8. So
  ℓ = 𝔩𝔩̄ with 𝔩 | β, 𝔩̄ | β̄ (repo: `dvd_d_add_one_div_four_of_dvd_q₁`).
- **The repo's α** (`Field/WeilData.lean` l.255): α_w = 1/P'(ζ) at w | β, 1 elsewhere. So 𝔞₀ is
  𝔇_{E/K}⁻¹ at places over β and 𝓞_E elsewhere; 𝔞₀·conj 𝔞₀ = 𝔇_{E/K}⁻¹
  (`v_alpha_mul_star_mul_relDifferentGen`), i.e. (𝔞₀, H) is a unimodular Hermitian 𝓞_K-lattice.
- **The sketch's local condition holds** for any α of this shape: at 𝔩, 𝔞₀,𝔩 ⊗ conj 𝔞₀,𝔩̄ =
  𝔇⁻¹_𝔩 ⊗ 𝓞 ∋ e_Δ. It is not automatic for a general `WeilData E`: one needs ȷ ∈ K and every
  prime ramified in E/K to divide ββ̄. For the new E this is a choice of instance.
- **Size (task 3).** `le_b_of_eq_dualResolutionFactor` (ShortVectors l.726) needs h ≤ b = exp logB.
  In `Reduction/Data/AdmissibleData.lean`: 2^s ≈ x¹¹, logB ≥ 10¹² log x,
  10¹²·`constantBound` ≤ log logB. So h must be polynomial in q₁ (exponent ≲ 10¹⁰), times
  s-independent constants. The only bound I have for the LDLᵀ length is ∏Δ_k² ≈ exp(f² log f), f ≈ q₁ (not shown sharp).
  **The rational construction may be used only in a field that does not depend on s.**
  Downstream (`exists_isTightFrame` l.794) only h ≤ b is used: q₁h + ⌈6fb⌉(q₁+h) ≤ M, M ≥ b²⁰.

## 1. Input (S)

There are a CM (or totally real) field E₀ ⊂ E, independent of s, with E = E₀·C and E/K Galois,
elements y₁..y_n ∈ 𝓞_{E₀} forming a C-basis of E, and D ∈ ℕ, gcd(D, m₀q₁) = 1 (m₀ from Lemma A
below, a constant of E₀), with D·y_k* integral,
where y* is the Tr_{E/C}-dual basis; D and max|τ(y_k)|, max|τ(y_k*)| are bounded independently
of s. Also E/C is unramified at every finite place.

- By Cramer, D = |N(det Tr_{E/C}(y_k y_l))| works when that norm is prime to m₀q₁.
- (S) follows from "E_s = E_{s₀}·C_s and E_s/C_s unramified for all s ≥ s₀": take E₀ = E_{s₀};
  E₀/(E₀∩C) is unramified, so 𝓞_{E₀} is free and trace-self-dual over 𝓞_{E₀∩C} after localising
  at the primes over m₀q₁ (E/K is unramified outside q₁), and there are finitely many fields E₀∩C.
  This is the case if   disc F | q₀ (then F ⊂ C) and H/F is unramified. **I was not given the definition of H; this is
  the gap.**
- With E/C unramified, 𝔇_{E/K} = (P'(ζ)) and the repo's α, `self_dual` proof and
  `finiteImage_mem_iff` carry over verbatim; 𝔞₀ is Γ-stable.

## 2. Construction

**Lemma A (fixed field, rational).** Let M be CM or totally real and Y ⊂ 𝓞_M finite. There are
m₀ ≥ 1 and a finite family (u_k) in 𝓞_M containing Y with Σ_k ι(u_k)·conj ι'(u_k) = m₀·δ(ι,ι')
for all embeddings ι, ι' of M.
*Proof.* Let b be a ℤ-basis, B = (ι(b_k)), G = B*B = (Tr(b̄_k b_l)) ∈ M_n(ℤ), positive definite;
B G⁻¹ B* = I. For L₁ large, S = L₁·det G·G⁻¹ − Σ_{y∈Y} c_y c_yᵀ is integral positive definite.
By induction on n with the Schur complement, s₁₁·S = (s₁₁x₁ + v·x')² + x'ᵀ(s₁₁S' − vvᵀ)x', and
by four squares, M'·S = Σ a aᵀ with a ∈ ℤⁿ (no ℓ = 2
issue: m₀ is unconstrained). The family is the Σ_k a_k b_k together with M' copies of each y; m₀ = M' L₁ det G. ∎

Apply A to M = E₀, Y = {1}. Put **𝒰 = (u_k ζ^{−i})**, k ≤ N, i < q₁, in 𝓞_E; u₁ = 1.

**Step 1: 𝒰 is tight of length m₀q₁.** Σ_{k,i} σ(u_kζ^{−i})·conj τ(u_kζ^{−i}) =
[Σ_k σ(u_k) conj τ(u_k)]·[Σ_i (τζ/σζ)^i] = m₀·δ(σ|E₀, τ|E₀)·q₁·δ(σζ, τζ) = m₀q₁·δ(σ,τ), as
E = E₀(ζ).

**Step 2: orbit frames.** For y ∈ 𝔞₀ with ν = H(y,y) ∈ ℕ, the family (u·ρ(y)), u ∈ 𝒰, ρ ∈ Γ, is
tight of length m₀q₁ν, lies in 𝔞₀, and contains y. Proof as `isTightFrame_orbit` l.237, with
`isTightFrame_pow` replaced by Step 1; `phi_mul` and `Equiv.mulLeft` are unchanged.

**Step 3: dual vectors.** Let z_i* = coeff_i(`cyclotomicQuotient`)/P'(ζ), i < φ(q₁), be the dual
basis of (ζ^i) for C/K (l.294). Then (y_k* z_i*) is the Tr_{E/K}-dual basis of the K-basis
(y_k ζ^i) of E (transitivity of trace), so by the square-matrix swap of l.321
Σ_{k,i} σ(y_k* z_i*)·τ(y_k ζ^i) = δ(σ,τ) on Φ. Put J = `ceilLogQ₁`, c = D·β̄^J·γ with γ ∈ 𝓞_K
from Step 5, and

  a_{k,i} = ȳ_k ζ^{−i} ∈ Orb(ȳ_k) (member u = ζ^{−i}, ρ = 1),  e_{k,i} = c·y_k*·z_i*.

Then Σ σ(e_{k,i})·conj τ(a_{k,i}) = ι₀(c)·δ(σ,τ).
*e_{k,i} ∈ 𝔞₀:* D y_k* is integral, so e_{k,i} ∈ β̄^J·P'(ζ)⁻¹·𝓞_E. At w | β this is 𝔇⁻¹ = 𝔞₀,w.
Elsewhere P'(ζ) | q₁ | (ββ̄)^J and β is a unit off its own places: verbatim
`finiteImage_dualVector_mem` l.374.

**Step 4: pairing.** V = ⊔_k Orb(ȳ_k) ⊔ ⊔_{k,i} Orb(e_{k,i}) ⊔ Orb(g), with g = ζ·β̄^J/P'(ζ)
(the original ζ·e(f−1), now in C ⊂ E), is tight of length m₀q₁·X,
X = ν_g + Σ_k ν(ȳ_k) + Σ_{k,i} ν_{k,i}, by `join_family`. `replace_pairs` (l.93) on the nφ(q₁)
disjoint pairs (a_{k,i}, e_{k,i}) adds t = c + c̄ ∈ ℤ:

  **h = m₀q₁·X + Tr_{K/ℚ}(D·β̄^J·γ).**

Positivity is automatic (`replace_pairs` proves M + t ≥ 0); no signed combinations occur.

**Step 5: gcd(h, m₀q₁) = 1.** The coin problem (l.584) now runs with 𝒰 in place of the powers
of ζ, so h must be prime to m₀q₁, not only to q₁. h ≡ Tr(Dβ̄^Jγ). Choose γ by CRT: γ ≡ 1 mod q₁,
and for each prime p | m₀, p ∤ q₁, γ mod p with Tr(Dβ̄^Jγ) ≢ 0 mod p. This exists: Dβ̄^J ∉ p𝓞_K
(p ∤ D; β̄ has no rational prime factor) and the trace form of 𝓞_K/p is nondegenerate (p ≠ d),
or Dβ̄^J is a unit at √−d and Tr is onto (p = d). At ℓ | q₁: Tr(c) ≡ D·(β^J + β̄^J), prime to ℓ by
`isCoprime_of_pow_add_conj_pow_eq` l.403 (unchanged). |γ| ≤ d·m₀q₁.

**Step 6: `HasUnitLinearForm`** (l.549: |periodFactor·conj τ(y)|_p = 1 for all τ, i.e. α⁻¹y is a
unit at all places over one prime 𝔭 of K). If 𝔭 ∤ β take y = 1 = ζ⁰. If 𝔭 | β take y = g:
α⁻¹g = ζβ̄^J, a unit there. g is unpaired.

**Step 7: size.** |τ(e_{k,i})| ≤ D·Y*·d·m₀q₁·d^J·q₁2^{q₀} when |τP'(ζ)| ≥ 1 (l.660, l.697), so
h is at most the original bound times q₁² and constants of E₀ (m₀, n, D, Y, Y*) and d².
Since d^J ≤ b^{1/100}, the slack is about b^{0.97}; the constants must be put under `P.constantBound`.

Toy check (a local toy script (not included)): K = ℚ(√−7), ζ = i, E₀ = K(√5), y = (1, φ), D = 5,
𝒰₀ = (1, 1, φ, φ̄), m₀ = 5, γ = 1, y in 𝒰₀. All frame identities hold numerically; h = 2005 ≡ D·t_J =
−15 mod 20. Here gcd(D, m₀) = 5 = gcd(h, m₀q₁): this is why Step 5 needs D prime to m₀ and γ.

## 2b. Closing (S) (follow-up; supersedes the D and gcd(D, m₀q₁) requirements above)

**q₀ is free.** `Parameters` (`OneSidedBound.lean` l.203) has only `q₀`, `d`, `dvd_q₀ : 18480 ∣ q₀`,
`d_prime` and d ≡ q₀/2 − 1 mod q₀; `grh` (l.238) already takes q₀ = 18480·q after χ. So q₀ may
contain N(cond χ)·disc F. `constantBound` (`AdmissibleData.lean` l.50) depends on P only, so
constants of a field fixed by (q₀, d, F, χ) can be added to it.

**D cannot be absorbed into β̄^{J'} on the β side.** Tr(c) prime to ℓ forces c to be a unit at 𝔩
(c̄ ∈ 𝔩), so β̄^{J'} absorbs denominators only at 𝔩̄. The 𝔩-part must be absent: the paired family
must span 𝓞_E over 𝓞_K locally at 𝔩. **But D is not needed at all:**

Split q₁ = q₀'·q', q' the {2,3}-part (the only part that grows with s). Put C' = K(ζ'), ζ' of
order q', and **E₀ = H·K(ζ_{q₀'})**, fixed. Assume **(S′): H/ℚ is unramified at 2 and 3**, E₀ is
CM and E/K Galois. Then E₀/K and C'/K have coprime discriminants, E₀ ∩ C' = K (genus field of K
is K), 𝓞_E = 𝓞_{E₀} ⊗_{𝓞_K} 𝓞_{C'} and 𝔇_{E/K} = 𝔇_{E₀/K}·𝔇_{C'/K}, supported above q₀.

- *Dual frame, no denominators.* Let b₁..b_N generate 𝓞_{E₀} over 𝓞_K (a ℤ-basis). As 𝓞_{E₀} is
  projective, 𝓞_K^N → 𝓞_{E₀} has a section; by the trace duality 𝔇⁻¹ ≅ Hom(𝓞_{E₀}, 𝓞_K) it is
  x ↦ (Tr(y_k^♯ x))_k with y_k^♯ ∈ 𝔇_{E₀/K}⁻¹, so x = Σ_k Tr(y_k^♯ x)·b_k and, by independence of
  embeddings, Σ_k σ(y_k^♯)·τ(b_k) = δ(σ,τ) on Φ_{E₀}.
- *Pairs.* a_{k,i} = b̄_k ζ'^{−i} ∈ Orb(b̄_k), e_{k,i} = β̄^J γ·y_k^♯·z_i*, i < φ(q'), z* the
  cyclotomic dual basis for C'/K. Then Σ σ(e)·conj τ(a) = ι₀(β̄^Jγ)·δ(σ,τ), and
  e_{k,i} ∈ β̄^J·𝔇_{E/K}⁻¹ ⊂ 𝔞₀ once 𝔇_{E/K} | (ββ̄)^J: J = clog₂(Q₀q'), Q₀ a constant.
- *Base frame.* 𝒰 = (u_k ζ'^{−i}), i < q', length m₀q'; Steps 1, 2, 4 as before with q₁ → q'.
- *α and g.* Fix g₀ ∈ 𝔇_{E₀/K}⁻¹ generating it at every place over β and a unit at the other
  places over β; α = `diagonalAtPlaces` {w | β} (g₀/P'(ζ')), g = ζ'β̄^{J}g₀/P'(ζ').
- *gcd(h, m₀q₁) = 1 with no condition on m₀.* h ≡ Tr(β̄^Jγ). Take γ ≡ 1 mod rad(q₀); for p | m₀,
  p ∤ q₀, some γ mod p has Tr(β̄^Jγ) ≢ 0, since β̄^J ∉ p𝔇_K⁻¹ (β̄ has no rational prime factor and
  is a unit at √−d). So m₀ need not be a q₀-power or coprime to anything.

Toy check (`r1/toy4.py`): K = ℚ(√−79), ββ̄ = 20, E₀ = K(√5), ζ' = i, D = 1: all ν integral,
h = 7981, gcd(h, m₀q') = 1.

**What grows if (S′) fails.** If H·C'/C' stays ramified above ℓ ∈ {2,3} for all s, then (Tate,
cyclotomic tower) v(𝔇_{E_s/C_s}) at ℓ tends to 0 without vanishing, so 𝓞_{E_s} ≠ 𝓞_{E₀}[ζ'] at 𝔩
for every fixed E₀, with index growing in s. The paired family then needs s-dependent integers
and m₀, N, |y^♯| are no longer constants. Exception: if H·K(ζ_{2^a 3^b})/K(ζ_{2^a 3^b}) is
unramified above 6 from a fixed level (e.g. the only ramification at 2, 3 is that of F ⊂ ℚ(ζ)),
put that level into E₀ and run the same argument over E₁ = E₀ ∩ C' (generators of 𝓞_{E₀} over
𝓞_{E₁}, y^♯ ∈ 𝔇_{E₀/E₁}⁻¹; finitely many E₁).

## 3. Lean declarations (`Vacuum/ShortVectors.lean` unless noted)

| Original | Change |
|---|---|
| `isTightFrame_pow` (`TightFrames.lean` l.388) | add Step 1 (product with the E₀-frame); keep for C |
| `orbit`, `isTightFrame_orbit` l.230–258 | index 𝒰 × Γ; `h_split` uses Step 1 |
| `dualVector` l.272, `trace_coeff_…` l.294 | e_{k,i}; add trace transitivity |
| `sum_dualVector_mul_conj` l.321, l.349 | same swap proof, index Fin n × Fin φ(q₁) |
| `finiteImage_dualVector_mem` l.374 | plus "D·y_k* integral" |
| `dualResolutionFactor` l.441, `exists_isTightFrame_factor_eq_add` l.467, `exists_isTightFrame_coprime` l.508 | new h; add Orb(g) |
| `exists_hasUnitLinearForm` l.557 | y = 1 (in 𝒰) or y = g |
| `exists_isTightFrame_of_coprime` l.584 | (ζ^i) → 𝒰, q₁ → m₀q₁; threshold m₀q₁h + R(m₀q₁ + h) |
| `norm_phi_dualVector_le` l.660, `le_b_of_eq_dualResolutionFactor` l.726 | constants D, Y*, m₀, n |
| `exists_short_isTightFrame_coprime` l.754, `exists_isTightFrame` l.787 | statements unchanged up to 𝒰 |

New: Lemma A (about 200 lines, pure linear algebra plus `Nat.sum_four_squares`), the CRT choice
of γ (about 60 lines), and the (S) data as fields of the new `Parameters`.

**Lean cost.** About 250 lines changed in `ShortVectors.lean`, 200 for Lemma A, 150 for Step 1
and trace transitivity, plus the (S) data: 600–800 lines, excluding the `WeilData`,
`ChosenPlaces` and `periodFactor` ports for the new E.

## 4. Not read / not done

- The definition of H and of the new E; `ChosenPlaces.lean`; the rest of `TightFrames.lean`
  after l.345; `P.constantBound`; the `le_of_hasLogBound` automation.
- If E/C ramifies at a prime p ∤ q₁: p must divide (d+1)/4, α needs a local generator of
  𝔇_{E/C}, J grows by a constant, and g must be multiplied by a local generator of 𝔇_{E/C}⁻¹.
  Not worked out.
- Whether `le_of_hasLogBound` absorbs the extra factor q₁²·const (slack is about b^{0.97}).

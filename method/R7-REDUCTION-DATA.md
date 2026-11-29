# R7: `New/Reduction/Data` checked against E′ = H̃·K(ζ_{q₁}) (2026-11-28)

## Verdict: PORT WITH CHANGES. Nothing BREAKS.

The changes, all under (A0) of R5 (rad disc H̃ | q₀) and (★) of R6 (cond M | q₀):

- **D1.** IsSparse is restated on ratios of ζ-classes.
- **D2.** Two class maps replace `placeClass`: a ζ-class π and a Γ₀-class.
- **D3.** The b-places are built inside the coset c·N₀.
- **D4.** **N must split completely in H̃, as well as p₀ and p₁.** R5 missed this.
- **D5.** The prime windows need Hecke L-functions of F, uniform in the q-aspect.
- **D6.** A different element and a root-discriminant bound for E′.
- **D7.** `exists_zeta_pow_eq` gets a new proof.
- **D8.** Place counts and constants.
- **D9.** Fix one ι_p per prime. The Data-level sums are conjugation-invariant.
- **D10.** At p = d, u(d^e) = c·φ_d^e.

**Correction to R2 C3 and R5 C3.** `exists_prime_modEq_one_log_mem` is not ineffective
Siegel–Walfisz. It uses Newman's contour method, and it excludes exceptional zeros because a real
character mod M^k comes from the fixed modulus M². The port keeps this (§b).

Method: read-only `gh api` reads.

- Bodies read: all of `Reduction/Data` (LevelAndTwists, Magnitudes and Sizes by grep),
  `Lib/Analytic/Primes`, `Reduction/PrimeSums`, `NearPairs` l.56-170, `Basic` l.190-275 and
  `PrimeDecomposition` l.840-878.
- Definitions only: ShortColumns l.72-131 and JetExponent l.71.

Notation:

| Symbol | Meaning |
|---|---|
| Γ = Gal(E′/K) ≅ Φ | the place torsor, via the fixed `lift` |
| π : Γ → (ℤ/q₁)ˣ | action on ζ: a surjective homomorphism, not injective |
| π_m | π followed by reduction mod m |
| E₀ = H̃·K(ζ_{q₀}) | |
| Γ₀ = Gal(E₀/K) | |
| N₀ = Gal(E′/E₀) | normal in Γ |
| c := c_L | complex conjugation of L₁ = H̃(ζ_{q₁}) inside Γ ≅ Gal(L₁/ℚ); central, with π(c) = −1 |
| φ_p | Frobenius at ι_p in Gal(L₁/ℚ) ≅ Γ, for p ∤ q₀ (d included) |
| u(p^e) := c·φ_p^e | replaces `placeOfInt(−p^e)` |

## Declarations that use cyclotomic or abelian structure

FaP = FieldsAndPlaces, AD = AdmissibleData, Ex = Existence.

| Declaration | Fact used | Ports? | Replacement and cost |
|---|---|---|---|
| `E := CyclotomicField q₁ K`, `irreducible_cyclotomic` (FaP 193-232) | E = K(ζ) | no | E′. [K(ζ_{q₁}):K] = φ(q₁) still holds. Medium |
| `toCycloField`, `IsAbelianGalois ℚ E` (FaP 234-246) | E ⊂ ℚ(ζ_{q₁d}) | **false** | Delete. No use outside this file (repo grep). Trivial |
| `CommGroup (P.Φ s)` (FaP 264) | Gal(E/K) abelian | **false** | `Group`. Data's uses of `/` go through π (D1) or stay inside c·N₀, which is abelian (D3). Medium: audit the lemma names |
| `placeMulEquiv`, `placeClass` (FaP 282-293) | Φ ≅ (ℤ/q₁)ˣ | **false** | D2. Low |
| `placeOfInt` (FaP 287) | inverse of `placeMulEquiv` | not definable | A section s₀ on c·N₀ in Existence (D3); u(p^e) elsewhere (D9, D10). Medium |
| `numInfPlaces_E`, `card_placeClass_eq_one_eq_towerDeg` (FaP 353-369) | #Φ = towerDeg·φ(q₀), #ker = towerDeg | changes | #Φ = towerDeg·[E₀:K]. #N₀ = towerDeg exactly under (★). Low |
| `exists_zeta_pow_eq` (FaP 482-504) | E ⊂ ℚ(ζ_{q₁d}); degree 2φ(q₁) | true, proof fails | D7 |
| `IsSparse` (AD 58-62) | φ(τ/σ) | ambiguous | D1 |
| `placeClass_of_mem_bPlaces`, `aPlaces` (AD 127, 237) | class mod q₀ | too weak | D2 |
| `primeSum` (AD 251) | `placeOfInt(−ν)·σ` | changes | u(ν)·σ. The weight Λ(ν)(1 − χ_K(ν)) is 0 at every p ∣ q₀, which covers every prime ramified in H̃. So ZERO-DETECTION risk 3 does not arise |
| `levelPrime_modEq_one_q₂_sq`, `N_modEq_one_q₂_sq` (AD 144, 158) | p ≡ 1 mod q₁d ⇒ split completely in E | **false** | D4 |
| `logLevelMin_mem_Icc` (AD 338) via `conductor_mem_differentIdeal` | q₁d ∈ 𝔇_E | may fail | D6 |
| `exists_large_isSparse` and the lemmas leading to it (Ex 119-506) | b-places −g^e in (ℤ/q₁)ˣ | yes, via D3 | Low-medium |
| `exists_isAdmissibleData`, `eventually_exists_data` (Ex 820-923) | windows for p ≡ 1 mod (q₀d)^k | changes | D5 |

Unchanged:

- the torsor structure (`galOfPlace`, `phi_mul`);
- `exists_prime_pair_norm` and `exists_mul_star_eq_prime`, which only involve K and i;
- the integer facts, including `q₂`; (A0) keeps disc H̃ inside q₀.

`constantBound`, Magnitudes 487 and Sizes 121-136 are covered by D8.

## The changes

**D1. IsSparse.** Replace `φ(τ/σ)` by `π_ℓ(τ)·π_ℓ(σ)⁻¹`, where π_ℓ = π_{ordCompl_ℓ q₁}.

- The new form is well defined in Γ, because the target is abelian, so π(τσ⁻¹) = π(σ⁻¹τ).
- It equals C4's ζ-exponent k(σ, τ).

The consumers only *produce* relations of the form "ratio = ±ℓ^i", and they keep producing them:

- `Basic.placeClass_eq_cmSign_mul_pow` (l.196-243) compares the ζ-values of two embeddings. It is
  verbatim with π.
- `NearPairs.notMem_bPlaces_of_two_partners` (l.84-106) takes the partner u(p)^i·σ. Its ratio class
  is π(u(p))^i = (−p)^i, whatever ι_p is chosen.
- `IsNearPair.ne_d` uses the mod-q₀ class of two b-places; D2 supplies it.

**(a) Yes, and no fibrewise machinery is needed.** The statement lives on the abelian image π. The
guess "fibrewise over Gal(E₀/K)" is right, but degenerate:

- All b-places lie in **one** fibre, c·N₀.
- N₀ acts faithfully on ζ, since E′ = E₀(ζ_{q₁}). So π is injective on c·N₀.
- The τ/σ combinatorics of T is therefore literally the original one inside
  {u ≡ −1 mod q₀} ⊂ (ℤ/q₁)ˣ. Cost: low.

**D2. Two class maps.**

- (i) π, the ζ-class of C4. It serves IsSparse, LocalLoss and NearPairs.
- (ii) cls₀ : Γ → Γ₀, restriction to E₀. It is also a two-embedding definition: compare
  Φ_σ|_{E₀} with Φ_1|_{E₀}.

AdmissibleData changes as follows:

- The b-place field becomes **cls₀ σ = c|_{E₀}**.
- `aPlaces := ker cls₀ = N₀`, **not** {π_{q₀} = 1}.
- The preimage of −1 under π_{q₀} is too large by the factor [E₀:K(ζ_{q₀})] (R6 note 1). With that
  preimage, `PrimeSums.card_filter_mem_bPlaces` fails.

Cost: low (definitions) to medium (consumers).

**(c) Yes, C4 interacts with AdmissibleData.**

- C4's class is the right one for sparseness and for LocalLoss.
- The a/b split must use cls₀, which ζ-exponents do not see.
- C4's requirement "constant projection −1 mod q₀ on b-places" follows from cls₀ = c|_{E₀}. So one
  field serves both.
- Condition: π must take its base point from the same `lift` that defines Φ.

**D3. b-places.**

- Let s₀ be the inverse of π|_{N₀} : N₀ → ker(red_{q₀}). It is a bijection under (★).
- Put T′ := {c·s₀(g)^e : e ∈ S}, with g = 1 + 3l₀q₀ and S Behrend's set, exactly as in Ex 177-196.
- Every step of `exists_large_isSparse` then holds through π: `h_class` holds by construction;
  `h_inj` holds because π is injective on c·N₀; `h_order_g` and both ℓ-cases use only π-values.
- `towerDeg_le_card_bPlaces_mul` is unchanged.

The only new lemma is R6's E₀ ∩ K(ζ_{q₁}) = K(ζ_{q₀}).

**D4. p₀, p₁ and N all split completely in H̃.**

- **N needs it too.** The path runs through `PrimeDecomposition` (`frobElem_eq_one`,
  `smul_ne_star`, l.850-871).
- Those lemmas feed Columns 603-626, SetupAtLevel 52-54, ValuationAtLevel 110 and ShortColumns 553.
  These sites need every place above N to have norm N, #{w | π_N} = f, and no w with v·w = w̄.
- For E′ that is Frob_N = 1 in Γ.
- Fix: add "splits completely in H̃" to `levelPrime` and to `N`.

**D5. Windows (b).**

*What is needed* (Ex 820-867, Primes 389):

- For all large W, all k > 1 with (q₀d)^k ≤ W^{n+7}, and all U ∈ [W, W^{n+7}], there is a prime p
  with log p ∈ [U, U+W], p ≡ 1 mod (q₀d)^k, and p split completely in H̃.
- Here n > 594·q₀d/ε. So the modulus is Q ≤ (log p)^A, the polylog range.
- In actual use Q = q₂² ≤ x^{66q₀d}, while log p ≈ x^ε.

*Descent.* By (★), F ⊂ ℚ(ζ_{q₀}), so p ≡ 1 mod Q already splits in F.

- The condition is then that a degree-1 prime 𝔭 of F splits completely in H̃(μ_Q)/F.
- That extension is abelian, so this is a ray class condition mod 𝔣_H·Q.
- The characters are λ = θ·(ψ∘N_{F/ℚ}): θ runs over a fixed finite set in Gal(H̃/F)^, and ψ over
  characters mod Q.
- Degree-2 primes drop out like the `b n` term (Primes 397).

*Input.*

- A zero-free disc |s − 1| ≤ 1/X, with X = √W, for all L(s, λ) with N(cond λ) ≤ X^{2A}, and
  |L′/L| ≤ X on that disc.
- The classical region c_F / log(N𝔮(|t|+3)) gives this with plenty of room.

*Exceptional zeros cannot occur.*

- Suppose λ² = 1. Then ψ² is trivial on Gal(ℚ(μ_Q)/ℚ(μ_{q₀})).
- Since 4 | M = q₀d, units ≡ 1 mod M² are squares of units ≡ 1 mod M²/2. Since q₀ | M²/2, ψ is
  trivial on 1 + M²ℤ.
- This is `factorsThrough_sq_of_sq_eq_one` (Primes 87-110), generalised.
- So the real λ form a fixed finite set, each with its own fixed disc.

*Newman's argument* (Primes 389-451) then runs verbatim, with orthogonality over
[H̃(μ_Q):F] ≤ n_H·φ(Q) characters.

**Is the existing range still fine?** Yes, by the descent to F.

**Lagarias–Odlyzko is not usable.** Applied to H̃(μ_Q)/ℚ it needs log x ≫ n_L(log d_L)², with
n_L ≍ φ(Q). That is about (log x)^{3A}, which fails for A ≥ 1/3.

**Citations** (page numbers from memory; verify them):

- Goldstein, *A generalization of the Siegel–Walfisz theorem*, Trans. AMS 149 (1970) 417–429.
- Mitsui, *On the prime ideal theorem*, J. Math. Soc. Japan 20 (1968).
- Fogels, Acta Arith. 7 (1962), for the zero-free region.

Goldstein's constant is Siegel-ineffective. That is fine: Data enters only through `∀ᶠ x` and
`grh` is qualitative. With the M² argument the ineffectivity does not arise anyway.

**Cost.** Lean, beyond ZERO-DETECTION's Hecke `entireL`: q-aspect uniformity plus the M² lemma.
Medium-hard.

**D6.** For E′, q₁d ∈ 𝔇_{E′} can fail at primes p | q₀ where H̃ is wildly ramified.

- Replacement: q₁d·disc(H̃) ∈ 𝔇_{H̃}𝔇_{K(ζ)} ⊆ 𝔇_{E′}.
- Hence rd(E′) ≤ disc(H̃)·q₁d, and `h_conductor_le` (AD 341; Ex 516, 705) gains a constant.
- Lean: medium; it is the same lemma as R5 C2.

**D7.** By (A0) and (★), the maximal abelian subfield of E′ is K·M(ζ_{q₁}) ⊂ ℚ(ζ_{q₁d}). A
primitive d-th root of unity would force e_d(E′) ≥ d − 1 > 2. Hence μ(E′) = μ_{q₁}.

- This replaces the degree count at FaP 497-504.
- Consumers are outside Data. Cost: low-medium.

**D8.** f = towerDeg·[E₀:K] ≤ n_H·towerDeg·φ(q₀). Add log n_H and log disc H̃ to
`constantBound`. This is absorbed.

**D9. Dependence on ι_p (N1 item 2).** Another choice of ι_p replaces u(p^e) by h·u(p^e)·h⁻¹,
with the same h for every e.

*Key fact: N₀ is central in Γ.*

- Conjugation preserves π, and π is injective on N₀ (E′ = E₀(ζ)). So hgh⁻¹ = g for every g ∈ N₀.
- κ takes two values, and its b-value is on T ⊂ c·N₀.

*The Data-level sums are invariant.*

- **Sums over a-places of F(κ(gτ))**: `sum_aPlaces_primeSum`, `totalRemainder`, the first term of
  `gain`. They depend only on whether g's Γ₀-class is c₀. That class is central in Γ₀, so it is a
  conjugation invariant.
- **Sums over all σ of F(κ(σ), κ(gσ))**: `primeSum` inside `directionAmount`,
  `localPrimeSumTotal`, the second term of `gain`.
  - They are fixed by f, #T and n(g) := #{σ ∈ T : gσ ∈ T}.
  - n(g) ≠ 0 forces g ∈ N₀ (both σ and gσ lie in c·N₀). There g is unmoved by conjugation.
  - If g ∉ N₀, then hgh⁻¹ ∉ N₀ as well, and n = 0 on both sides.
- **`collisionSum`, for each fixed ev**: τ and gτ ∈ N₀ force g ∈ N₀, so the same argument applies.

*Statements about a single τ need the fixed ι_p.* These are `IsNearPair`, `IsCollision τ e` and
JetExponent's `partnerTerm`, which pairs the general functions `longRow` and `lowColumns` at τ and
gτ.

*Recommendation.*

- Fix one ι_p per prime in Data, e.g. by choice.
- Define u from it, and keep `o₀` and `IsExceptional` on π_{q₀}(u) = −p, which is choice-free.
- Prove the invariance lemma once. It lets the `∀ [PadicPlace p]` statements (ShortColumns
  l.156, 342) be compared.
- Existence uses only c (`placeOfInt(−1)`, l.184) and s₀(g) ∈ N₀. Both are canonical, so it needs no
  choice.

**D10. p = d (N1 item 3).**

- d is ramified in K but not in L₁. So φ_d is a genuine element of Gal(L₁/ℚ) ≅ Γ, equal to Frob_𝔡
  in Gal(E′/K).
- N1's φ₀^e·(ιc) is exactly c·φ_d^e, because ι·c restricted to Γ is c_L.
- So u(d^e) = c·φ_d^e is one fixed element φ_d times the central c, for **every** e. No inertia
  involution enters if one works in Gal(L₁/ℚ).
- For even e it is not (cφ_d)^e. The original is the same: `placeOfInt(−d^e)` is not
  `placeOfInt(−d)^e`. Only `IsNearPair.partner_eq` rewrites to a power, and it needs odd e (inert p).

So define the partner as u(p^e)·τ for all p, never as a power. At d, π_{q₀}(u(d^e)) = −d^e ≠ 1
(`d_pow_ne_neg_one`), so u(d^e) ∉ N₀ for all e. Consequences:

- there are no near pairs and no collisions at d;
- n(u(d^e)) = 0, so the d-sums are explicit and choice-free;
- the ℓ = d branch of LocalLoss uses only π.

Needs: d unramified in H̃, which (A0) gives. N1 item 1 ("every prime ramified in H̃ has χ_K = 1")
is also automatic under (A0), since χ_K(p) = 1 for every p | q₀ (`chiK_eq_one_of_dvd`).

## Open

- **`PrimeDecomposition.lean` (878 lines) is the main unported dependency of Data (D4, D6).** It
  is cyclotomic throughout: 𝓞_E = 𝓞_K[ζ], 𝔇 = (Φ′_{q₁}(ζ)), and the integer-named `frobElem`. It
  is for R8.
- JetExponent and MarkedPrimes bodies were not read.
- `primeSum`, LocalLoss and LocalDivisibility must use the same ι_p and the same base point.

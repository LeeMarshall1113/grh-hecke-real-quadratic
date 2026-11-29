# F6: R3 residual: #Φ_a ≤ #Φ_b·log b, the three Reduction files, and q₀

Paper check, 2026-11-28. Source: lsernau/grh-lean at `72fead1`, `grh/src`. Nothing was compiled.

## Verdict

**CLOSED, on the condition that the standing hypothesis on q₀ includes (★) cond(M) | q₀**
(M = maximal subfield of H̃ abelian over ℚ), not only F5's rad(disc H̃) | q₀.

- With (★): the inequality holds verbatim, `towerDeg s ≤ #Φ_b · log b` and #Φ_a = towerDeg s.
- With rad(disc H̃) | q₀ alone: **REDUCED** to a bounded-index repair of the Behrend generator
  (g ↦ g^j, j = [L₀ ∩ ℚ(ζ_{q₁}) : ℚ(ζ_{q₀})]). Not written out here. Take (★) instead; q is free.
- No BREAKS line was found in Criterion, PrimeError or QuadraticTwist.
- This item was not actually open. R7-REDUCTION-DATA.md D3 (l.118-126) already has the argument
  under (★), and FINAL-REVIEW-FABLE.md G-6 already asks for one merged q₀ hypothesis. F5 §3.2
  item 6 and §4 risk 2 ("unchecked") are stale. This note agrees with R7 D3 and adds the
  counterexample showing F5's stipulation is too weak by itself.

## 1. The inequality

### 1.1 Where it is

| Role | Place |
|---|---|
| Stated | `New/Reduction/Data/AdmissibleData.lean` l.130-132, field of `New.Data`: `towerDeg_le_card_bPlaces_mul : towerDeg towerExp ≤ bPlaces.card * logB` |
| Proved | `Data/Existence.lean`: `exists_three_term_free` (l.80), `exists_orderOf_placeClass_eq` (l.119), `exists_large_isSparse` (l.167-237), `exists_isSparse` (l.244-270: `towerDeg s ≤ #T * W ^ 6`), `IsAdmissibleData.towerDeg_le` (l.565), l.882 (W⁶ ≤ log b) |
| Used | `OneSidedBound.lean` l.44-49 (`h_ratio : #aPlaces/#bPlaces ≤ logB`), consumed l.61-67 in `Data.primeRemainder_le` |
| Companion | `PrimeSums.lean` l.79 `card_aPlaces : #aPlaces = towerDeg`; l.83 `f = #aPlaces * φ(q₀)`; l.272-273, l.289-292 |

So the source form is #Φ_a = towerDeg s ≤ #Φ_b·log b. It is a fact about the construction of
Φ_b, not about the group: Φ_b = {−g^e : e ∈ S}, g = 1 + 3l₀q₀, S Behrend's set, and the count
uses only s, n, W, l₀.

### 1.2 Extension, under (★)

Notation: L₀ = H̃(ζ_{q₀}), L₁ = H̃(ζ_{q₁}), Γ = Gal(E/K) ≅ Gal(L₁/ℚ), N₀ = Gal(L₁/L₀) = Φ_a,
Φ_b ⊂ c·N₀, π : Γ → (ℤ/q₁)ˣ restriction to ℚ(ζ_{q₁}).

1. Γ ≅ Gal(L₁/ℚ) needs K ∩ L₁ = ℚ. True: d ramifies in K, and d is unramified in L₁ because
   rad(disc H̃) | q₀ and d ∤ q₁.
2. π embeds N₀ in ker((ℤ/q₁)ˣ → (ℤ/q₀)ˣ), which has order towerDeg s. The index is
   j = [L₀ ∩ ℚ(ζ_{q₁}) : ℚ(ζ_{q₀})].
3. Under (★), j = 1. Gal(L₀/ℚ) = G ×_Q A with both maps onto Q surjective, so its commutator
   subgroup is [G,G] × 1 and the maximal abelian subfield of L₀ is M(ζ_{q₀}) = ℚ(ζ_{q₀}).
   Any subfield of L₀ ∩ ℚ(ζ_{q₁}) is abelian, hence inside ℚ(ζ_{q₀}). (R6's argument, redone.)
4. So #Φ_a = |N₀| = towerDeg s. `card_aPlaces` holds.
5. Let g̃ ∈ N₀ be the lift of g. Put T = {c·g̃^e : e ∈ S}. Then T ⊂ c·N₀, and π(c·g̃^e) = −g^e,
   the Lean element. e ↦ c·g̃^e is injective because its π-image is (Lean `h_inj`, via the class
   mod 2^(s+v)). #T = #S, the same Behrend count.
6. Hence towerDeg s ≤ #T·W⁶ ≤ #Φ_b·log b, unchanged. Non-commutativity of Γ is never used:
   every step is a statement about π-values in an abelian group.
7. Sparsity: a forbidden relation among elements of T in Γ projects by π to the same relation
   in (ℤ/q₁)ˣ, which the Lean proof excludes. I did not re-read the definition of `IsSparse`
   against a non-abelian restatement; that is ZERO-DETECTION risk 2 and R7 D3, not this item.

### 1.3 Adversarial: rad(disc H̃) | q₀ does not give (★)

rad controls primes, not exponents. Example: M ⊇ ℚ(ζ₉)⁺ (conductor 9), 3 ∤ q. Then
v₃(q₀) = v₃(18480) = 1 < 2, rad(disc) | q₀ can still hold, and ℚ(ζ₉)⁺ ⊂ L₀ ∩ ℚ(ζ_{q₁}) but
⊄ ℚ(ζ_{q₀}). So j = 3. Consequences:

- #Φ_a = towerDeg/j. The inequality's direction survives, but `card_aPlaces` and
  `f = towerDeg·φ(q₀)` are false as written.
- g = 1 + 3l₀q₀ need not be in π(N₀), so T can fall outside c·N₀. This is the real failure.
- Same at 2 if v₂(cond M) > v₂(q₀) (needs v₂(cond M) ≥ 5 with q odd).

Only 2 and 3 matter, since q₁/q₀ is a {2,3}-number. This is exactly R6's (★).
Fix: require cond(M) | q₀ (FINAL-REVIEW G-6).

### 1.4 Substitutions that remain, even under (★)

- `f_eq_card_aPlaces_mul`: f = #Φ_a·[L₀:ℚ], not #Φ_a·φ(q₀).
- `Sizes.f_mem_Icc` (l.125-132) uses φ(q₀) ≤ q₀ to get f ≤ q₁. Now f ≤ [H̃:ℚ]·q₁. Not read in
  full; found by grep. R7 says D8 covers Sizes 121-136.
- `Magnitudes` l.488 (HasLogBound for f): the constant [L₀:ℚ] goes into `constantBound`.
- `eventually_primeRemainder_natCast_le`: 64·φ(q₀)+3 becomes 64·[L₀:ℚ]+3.

## 2. Criterion, PrimeError, QuadraticTwist

Nothing breaks. Items the R3 and zero-detection notes do not state explicitly:

| File | Use | Status |
|---|---|---|
| Criterion | `h_class` supplies only gcd(d, q₀) = 1 | In the extension "d unramified in H̃" is needed; it comes from rad(disc H̃) | q₀. A second job of that hypothesis. |
| Criterion | sum over `DirichletCharacter ℂ q₀`, `entireL`, `entireL_ne_zero` at real x ≥ 1 | Covered (ZERO-DETECTION §2). |
| PrimeError | `lambdaKResidueClass_eq_ite`: λ(n) = 1[n ≡ 1]·Λ_K(n) for **all** n | Must hold with Dedekind coefficients at ramified p and at p = d. F5 §3.2 items 4-5 cover it, given the hypothesis. |
| PrimeError | `abs_primeRemainder_exp_le`, `norm_logDerivMean_le`: 1 ≤ φ(q) | Becomes 1 ≤ [L₀:ℚ]. Trivial. |
| PrimeError | `re_logDerivMean_one`, `chowlaSelbergConst` | Stay at level ℚ (q = 1). F5's trap; unchanged. |
| PrimeError | `lambdaKResidueClass_le_two_mul_vonMangoldt` | Used only for the q = 1 weight. Unchanged. |
| QuadraticTwist | coefficients ‖α n‖ ≤ 1; theta bound 3e^{−u}/u | R3 has τ(n) and a log² loss. Covered. |
| QuadraticTwist | `legendreSym_eq_jacobiSym_ordCompl` and the sum over all v ≤ T² | Replaced by Heath-Brown in R3. Covered. |
| QuadraticTwist | parity of the twist independent of d (`exists_card_zero_quadTwist_le`) | Covered by R3's gamma factor. |
| QuadraticTwist | `isPrimitive_quadTwist`, `changeLevel` | Disappears (primitive θ). |
| QuadraticTwist | `exists_entireL_quadTwist_ne_zero`: `IsUnit a`, `not_summable_residueClass_prime_div` | Needs d in a Dirichlet class mod q₀. True: the class is d₀ mod q₀. |
| QuadraticTwist | T² = N·X in `zero_density_quadTwist` | R3 has T = C_Θ·X. Bookkeeping; not rechecked numerically. |
| QuadraticTwist | `differentiable_LFunction hχ_ne` | Each L(s, θ_d) must be entire. θ_d ramifies at d. Covered. |
| all three | Θ = characters of Gal(L₀/F) | Finite, depends on q₀ only, fixed before d. Order matters (G-6). |

Seen in passing outside the three files, cyclotomic, and not in R3 or ZERO-DETECTION (other notes
may cover them; not checked here): `P.constantBound` (sum over primitive q₀-th roots),
`rootDiscr E ≤ q₁·d` via `conductor_mem_differentIdeal`, q₂ = (q₀d)^(s+6), `exists_zeta_pow_eq`,
`IsAbelianGalois ℚ E`, `CommGroup Φ`, the identity-place convention of `placeOfInt`, and
`IsSparse` stated in (ZMod (ordCompl[ℓ] q₁))ˣ.

## 3. q₀ and the class of d

Compatible, with two provisos.

- `grh` (OneSidedBound l.239-267) sets d₀ + 1 = 9240·q, q₀ = 18480·q and needs only 18480 | q₀.
  Here q is the modulus of the character and may be replaced by any multiple. Choose q with
  cond(M) | q and rad(disc H̃) | q. Criterion's 8 | q₀, d₀ ≡ 7 mod 8, gcd(d₀, q₀) = 1 are unchanged.
- d ≡ q₀/2 − 1 mod q₀ gives d + 1 = (q₀/2)·odd, and 16 | q₀. So every prime p | q₀ has
  4p | d + 1, hence χ_K(p) = 1 (`chiK_eq_one_of_dvd`, FieldsAndPlaces l.144). With
  rad(disc H̃) | q₀, every prime ramified in L₁ splits in K. F5's proviso holds.
- d ∤ q₀, so d is unramified in L₁, K ∩ L₁ = ℚ, and d ∤ D_F·N𝔣_θ.
- D_F | q₀/2 always (v₂(D_F) ≤ 3 < 4 ≤ v₂(q₀)), so d ≡ −1 mod D_F and d splits in F. This is
  forced, not chosen.
- `d_pow_ne_neg_one` analogue (Frob_d^n ≠ c on L₀): follows by projecting to (ℤ/q₀)ˣ.
- The `changeLevel` step at the end of `grh` disappears.

**Proviso 1.** q must be enlarged for both cond(M) and rad(disc H̃), before d is chosen.

**Proviso 2 (slip in R6 note 3).** "d ≡ −1 mod cond(M)" holds only if cond(M) | q₀/2. If
v₂(cond M) = v₂(q₀), then d ≡ −1 + q₀/2 mod cond(M) and Frob_d on M is not complex conjugation.
Harmless for R3 and the criterion (the class is still a full Dirichlet class mod q₀). If any
step wants Frob_d|_M = c, put one more factor 2 in q. Also: d² ≡ 1 mod q₀, but Frob_d can have
larger order on L₀; only the Dedekind identity at p = d (F5 §3.2 item 4) is affected.

## 4. What was read

**In full:** F5-R3-REPAIR.md, R3-ZERO-DENSITY.md, R6-F-IN-CYCLOTOMIC.md, ZERO-DETECTION.md.
Lean: `New/Reduction/Criterion.lean`, `PrimeError.lean`, `OneSidedBound.lean`, `PrimeSums.lean`,
`Data/AdmissibleData.lean`, `Data/FieldsAndPlaces.lean`, `Lib/Analytic/QuadraticTwist.lean`.

**In part:** `Data/Existence.lean` l.1-275, 395-515, 545-695, 815-925.
R7-REDUCTION-DATA.md l.100-131 and FINAL-REVIEW-FABLE.md l.68-79 (found late, by grep).

**Grep or outline only:** `Zeros/PrimeNumberTheorem.lean` (declaration list), `Data/Sizes.lean`,
`Data/Magnitudes.lean`, `MainInequality.lean`, `Data/LevelAndTwists.lean` (for towerDeg, totient, f).

**Not read:** `UpperBound/Objects/Parameters.lean`, `UpperBound/Size/ArchimedeanSize.lean`
(uses `card_aPlaces`, per code search), MarkedPrimes, LocalLoss, NearPairs, PrimeDecomposition
(the last four use `d_pow_ne_neg_one`), and the other method notes.

**Not done:** the j > 1 repair; the T² = N·X versus T = C_Θ·X bookkeeping; `IsSparse` restated
for non-abelian Γ.

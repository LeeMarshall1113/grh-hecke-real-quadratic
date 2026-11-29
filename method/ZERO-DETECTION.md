# Zero detection for Hecke characters of a real quadratic field

2026-11-28. Read in full: `Criterion.lean`, `PrimeError.lean`, `OneSidedBound.lean`,
`PrimeSums.lean`, `AdmissibleData.lean`; statements only of `QuadraticTwist.lean`, `Landau.lean`,
`PrimeNumberTheorem.lean`. Everything below is a hand check, not machine-checked.

## Verdict

- **Criterion layer + prime-sum identities: STRAIGHTFORWARD.** No Artin L-functions and no
  non-abelian orthogonality are needed. Only the *trivial* Frobenius class occurs, so the criterion
  sees exactly the zeros of a Dedekind zeta function `ζ_{L₀}`, with `L₀/F` abelian and `L₀ ⊇ H`.
  `L(s, χ)` is a factor of `ζ_{L₀}` with the right (positive) sign. A one-sided bound
  `R(x) ≤ x^(-1/2+ε)` still contradicts a zero of `L(s, χ)` in `re s > 1/2`.
- **R3 (choice of `d` with zero-free twists): NEEDS WORK.** The soft argument does not work. A
  zero-density estimate for quadratic twists of degree-2 L-functions over ℚ is required. The
  elementary Pólya–Vinogradov route of `QuadraticTwist.lean` fails at degree 2; Heath-Brown's
  quadratic large sieve is the classical input that replaces it. I could not name a published
  theorem in the exact form needed; it has to be written out.
- **Overall: NEEDS WORK**, the work being R3 only (plus what the geometric side demands of the
  non-abelian place torsor, outside this note).

## 1. What the original criterion uses

`New.LFunction_ne_zero_of_primeRemainder_le` (Criterion.lean l.37):

1. Weight `λ(n) = Λ(n)(1 − (n/d))·1[n ≡ 1 mod q₀]` (`lambdaKResidueClass`), nonnegative.
2. Arithmetic identity (`LSeries_lambdaKResidueClass_eq_add_logDerivMean`): for `re s > 1`,
   `∑ λ(n) n^(-s) = φ(q₀)^(-1) ∑_ψ ( L'/L(s, ψχ_K) − L'/L(s, ψ) )`, by orthogonality of the
   characters `ψ` mod `q₀` and the Euler product. Exact, prime powers included.
3. `isPolar_primeRemainder`: the Laplace transform of `R(e^v)` is meromorphic on ℂ, simple poles in
   `re s > 0`, residue `(n(s) − n'(s)) / (φ(q₀) s(1−s))`, `n` = sum of orders of the `entireL ψ`,
   `n'` = the same for the twists `ψχ_K`. Uses: analytic continuation of all `L(s, ψ)`,
   `L(s, ψχ_K)` to entire functions (pole of ζ removed), non-vanishing on `re s ≥ 1`, twists
   non-principal.
4. `exists_entireL_quadTwist_ne_zero`: a prime `d ≡ d₀ mod q₀` with `n'(s) = 0` on the box
   `re s ≥ β`, `|im s| ≤ |im ρ|`.
5. `IsPolar.landau`: residues `≥ 0` at real `x > β` (needs `n ≥ 0`, i.e. holomorphy, and
   `n' = 0`) plus `R(x) ≤ x^(β-1)` give `r(ρ) = 0`, hence `n(ρ) = 0`.

No zero counting and no explicit formula are used. The prime number theorem
(`eventually_abs_primeRemainder_le`) enters in `OneSidedBound.lean` only, at the cut-off `x₁`.

The place identities (`PrimeSums.lean`) use only: `Φ ≅ Γ := Gal(E/K)` is a group; `Φ_a` is the
kernel of `Γ → (ℤ/q₀)ˣ`; `Φ_b ⊂ (−1)·Φ_a`; an inert `ν` moves `τ` to `(−ν)τ`.

## 2. The replacement

**Fields.** `H̃` = Galois closure of `H` over ℚ (`= H·H^σ`; CM, since `χ` totally odd makes `H` CM).
`L₀ = H̃(ζ_{q₀})`, `L₁ = H̃(ζ_{q₁})`, `E = K·L₁`, `d` prime to `q₁·disc(H̃)`, so `K ∩ L₁ = ℚ`.
Complex conjugation `c` is central in `G = Gal(E/ℚ)`, so `G = Γ × ⟨c⟩` with
`Γ = Gal(E/K) ≅ Gal(L₁/ℚ)`, and `Φ = InfinitePlace E` is a `Γ`-torsor as before.

**Is `Γ` abelian?** No, unless `χ^σ = χ` (then `L(s, χ)` is a product of two Dirichlet
L-functions and the original theorem applies). Example: `Gal(H/ℚ)` dihedral. But `Γ` has the
abelian subgroup `A = Gal(E/FK) ≅ Gal(L₁/F)` of index 2. This is all that is needed.

**Frobenius on places.** Fix `ℚ̄ ↪ ℚ̄_p`. Writing places as `τ₀∘g`, `g ∈ Γ`, the prime induced by
`τ₀∘g` has Frobenius `g⁻¹φ_p g`, and `τ ↦ τ∘Frob` is `g ↦ φ_p g`: left multiplication by a fixed
`φ_p ∈ Gal(L₁/ℚ)`. So `D.placeOfInt (−ν)` becomes `c_L·φ_ν` (`c_L` = complex conjugation of `L₁`,
central; `φ_{p^k} = φ_p^k`), acting on the left. The prime sum stays a sum over **rational** `ν`
with weight `Λ(ν)(1 − χ_K(ν))`; it does not become a sum over prime ideals of `K` (an inert `p`
is a prime of `K` of norm `p²`, the wrong normalisation).

**Place counts.** `Φ_a := N₀ = ker(Γ → Γ₀)`, `Γ₀ = Gal(L₀/ℚ)`, normal. `Φ_b ⊂ c_L N₀`. For any
`g ∈ Γ`: `#{τ ∈ N₀ : c_L g τ ∈ Φ_b} = #Φ_b` if `g ∈ N₀`, else `0` (left translation; `N₀` normal
makes the condition class-invariant). So `card_filter_mem_bPlaces`, `sum_aPlaces_primeSum`,
`totalRemainder_eq` hold verbatim with
`(n : ZMod q₀) = 1` replaced by "`φ_n` trivial on `L₀`" and `φ(q₀)` replaced by `[L₀:ℚ]`;
`#Φ_a = [L₁:L₀]`, `f = #Φ_a·[L₀:ℚ]`. Only the trivial class of `Γ₀` appears.

**Weight.** `λ(n) := [L₀:ℚ]^(-1) × (n-th coefficient of −2ζ'_{L₀}/ζ_{L₀} + ζ'_{L₀K}/ζ_{L₀K})`.
For `p` unramified in `L₀K`: `λ(p^k) = log p·(1 − χ_K(p)^k)·1[φ_p^k = 1 on L₀]`. (Check: the
coefficient of `−ζ'_M/ζ_M` at `p^k` is `[M:ℚ] log p·1[Frob^k = 1]`; in `Γ₀ × ℤ/2` this gives
`2 − (1 + χ_K(p)^k)`.) At ramified `p` the coefficient is `log p·(1 − χ_K(p^k))·#{gI : φ^k ∈ I}/…
≥ 0`. So `λ ≥ 0` and the identity of step 2 is exact, as `IsPolar` requires.

**Criterion (replacement statement).** Let `F` be real quadratic, `L₀/ℚ` a CM Galois field with
`L₀/F` abelian, `β > 1/2`, and `𝒟` a set of primes `d ≡ 7 mod 8` unramified in `L₀`. Put
`R_d(x) = ∑_{n ≤ x} λ(n)(1/n − 1/x) − log x/[L₀:ℚ] − c_d`. Suppose (a) for every `d ∈ 𝒟`,
`R_d(x) ≤ x^(β−1)` for large `x`; (b) for every `H > 0` some `d ∈ 𝒟` has
`ζ_{L₀K}(s)/ζ_{L₀}(s) ≠ 0` on `re s ≥ β`, `|im s| ≤ H`. Then `ζ_{L₀}(ρ) ≠ 0` for `re ρ > β`,
`ρ ≠ 1`; hence `L(ρ, θ) ≠ 0` for every Hecke character `θ` of `F` trivial on the norm group of
`L₀`, in particular `θ = χ`.

**Proof sketch.** `L₀/F` abelian gives `ζ_{L₀} = ∏_θ L(s, θ)` over the primitive Hecke
characters `θ` of `Gal(L₀/F)`, and `ζ_{L₀K}/ζ_{L₀} = ∏_θ L(s, θ·(χ_K∘N_{F/ℚ}))`. All factors are
entire except `ζ_F` (simple pole at 1) by Hecke; none of the twists is trivial as `K ⊄ L₀`. So
the transform of `R_d(e^v)` is `(G(s)/s − c)/(s − 1)` with
`G = [L₀:ℚ]^(-1)(∑_θ (logDeriv E_{θε} − logDeriv E_θ) − 1)`, meromorphic on ℂ, residue
`(n(s) − n'(s))/([L₀:ℚ] s(1−s))`, `n = ord_s (s−1)ζ_{L₀} ≥ 0`, `n' = ord_s ζ_{L₀K}/ζ_{L₀}`.
With `d` from (b), `n' = 0` on the box, residues at real `x ∈ (β, 1)` are `≥ 0`, and `n(x) = 0`
for `x ≥ 1`. Landau (`IsPolar.landau`, unchanged) gives `n(ρ) = 0`. Each `L(s, θ)` is holomorphic
at `ρ`, so `ord_ρ L(s, χ) ≤ n(ρ) = 0`. ∎

`χ` is a character of `Gal(H/F)`, hence of `Gal(L₀/F)`: it sits on the **untwisted** side. This
needs `L₀ ⊇ H` itself (CM). If the classes were cut out by a totally real field such as `E⁺`,
`χ = θ·(χ_K∘N)` would land on the twisted side with the wrong sign; the construction must keep the
CM field `H̃(ζ)` as the complement of `K`, as the original keeps `ℚ(ζ_{q₁})`.

**Analytic inputs, all classical.**
- Continuation and functional equation of Hecke L-functions of `F`: Hecke 1917/1920; Tate's thesis.
- Factorisation of `ζ_{L₀}` over an abelian extension: class field theory (Artin, Hasse); with
  primitive characters it is exact, so the `changeLevel` step of `New.grh` disappears.
- Non-vanishing on `re s = 1` and a zero-free region giving `|R(y)| ≤ log^(-B) y` for the fixed
  fields `L₀`, `L₀K`: Landau 1918; Mitsui 1956; Lagarias–Odlyzko 1977 (effective Chebotarev);
  Iwaniec–Kowalski Thm 5.13/5.35. The field is fixed, so exceptional zeros do not matter.
- Mathlib has none of this for Hecke characters; citation for the paper, a large project in Lean.

## 3. R3: the prime `d` with zero-free twists

**What the Lean step needs.** `exists_entireL_quadTwist_ne_zero` (QuadraticTwist.lean l.796): one
prime `d` in a fixed class mod `q₀` such that the finitely many (`φ(q₀)`) twists `L(s, ξχ_d)` have
no zero in the box `re s ≥ β`, `|im s| ≤ H = |im ρ|`, for arbitrary `β > 1/2`. The proof of the
criterion really uses less: no zero of the twists on the real segment `(β, 1)` and none at `ρ`.
Neither version is soft.

**The soft argument fails.** Each `d` gives different L-functions, each with its own zeros.
Compactness bounds the zeros of *one* function in the box; it says nothing uniform in `d`, and
distinctness of the functions does not stop every one of them from having a zero there (that is
what failure of GRH for the family would look like). One needs "not every `d` of the class is
bad", and the only known way is a count: the Lean proves `#{bad d ≤ X} = O(X^(1−δ/2))` at
`β = 1/2 + 9δ` (`zero_density_quadTwist`) and plays it against the divergence of `∑ log d/d`.
A saving is needed for **every** `β > 1/2`, i.e. density-hypothesis strength near the half-line.

**What is needed over `F`.** The twists are `L(s, θ·(χ_d∘N_{F/ℚ}))`, `θ ∈ Gal(L₀/F)^`: finitely
many per `d`. If `θ = θ^σ` these are products of two Dirichlet twists and the existing lemma
applies. Otherwise `θ` gives a dihedral cusp form `f_θ` on GL₂/ℚ and the twist is `L(s, f_θ⊗χ_d)`,
degree 2, conductor `≍ d²`. Required statement: for fixed `F`, finite `Θ`, class `a mod N`,
`δ > 0`, `H`: the primes `d ≤ X`, `d ≡ a`, with some `L(s, f_θ⊗χ_d)` vanishing in
`re s ≥ 1/2 + δ`, `|im s| ≤ H`, number `O(X^(1−η))`, `η = η(δ) > 0`.

**Why the Lean proof does not transfer.** Its mean-square step sums over *all* integers
`v ≤ T²` and bounds off-diagonal terms by Pólya–Vinogradov: cost `(V + N²)‖a‖²` for sums of
length `N`. Degree 1 has `N ≈ √V`, balanced. Degree 2 has `N ≈ V`, and `N² = V²` is worse than
trivial. A large sieve over quadratic Hecke characters of `F` (Goldmakher–Louvel 2013) does not
help either: the twists from ℚ are `X` characters inside a family of size `X²`.

**What does work.** Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72
(1995), Thm 1 / Cor. 2: `∑♭_{d ≤ X} |∑_{n ≤ N} a_n (n/d)|² ≪ (XN)^ε (X + N) ∑_{n₁n₂=□}|a_{n₁}a_{n₂}|`.
With `N = X^(1+ε)` this is Lindelöf on average for `L(1/2+it, f_θ⊗χ_d)` and for a mollifier of
length `X`; the three-lines argument of `three_lines_bound_of_LFunction_eq_zero` then runs with
the theta series replaced by `f_θ⊗χ_d` on the imaginary axis (Hecke's integral). Second moments
of this kind are in Perelli–Pomykała, Acta Arith. 80 (1997). I did not find the zero-density
statement itself in print in this form; treat it as a lemma to prove (a few pages), not to cite.
In Lean it replaces an 837-line elementary file by one resting on Heath-Brown's theorem.

**R3 verdict: NEEDS WORK** — true zero-density input, classical tools, no published exact form
located; the soft argument is invalid.

## 4. Changed declarations

| path (grh/src) | declaration | change |
|---|---|---|
| `New/Reduction/Zeros/PrimeError.lean` | `lambdaKResidueClass`, `logDerivMean`, `primeRemainder` | class `n ≡ 1 mod q` → "`φ_n` trivial on `L₀`"; `φ(q)` → `[L₀:ℚ]`; sum over `θ ∈ Gal(L₀/F)^` |
| same | `LSeries_lambdaKResidueClass_eq_add_logDerivMean` | Dedekind-zeta identity of §2 |
| same | `isPolar_primeRemainder`, `tendsto_logDerivMean_residue` | same proof, Hecke `entireL` |
| `Lib/Analytic/EntireLFunction.lean` | `entireL`, `IsPolar` | `entireL` for Hecke characters of `F`; `IsPolar` unchanged |
| `Lib/Analytic/Landau.lean` | `IsPolar.landau` | unchanged |
| `New/Reduction/Zeros/Criterion.lean` | `LFunction_ne_zero_of_primeRemainder_le` | statement of §2 |
| `Lib/Analytic/QuadraticTwist.lean` | `exists_entireL_quadTwist_ne_zero`, `zero_density_quadTwist`, `sum_sq_thetaSeries_jacobiSym_le` | new proof via Heath-Brown (R3) |
| `New/Reduction/Zeros/PrimeNumberTheorem.lean` | `eventually_abs_primeRemainder_le` | zero-free region for Hecke L-functions |
| `New/Reduction/Data/AdmissibleData.lean` | `Data.Φ`, `aPlaces`, `bPlaces`, `placeOfInt`, `primeSum`, `IsSparse` | `Γ`-torsor, `N₀`, `c_L N₀`, `c_L φ_ν` on the left |
| `New/Reduction/Data/FieldsAndPlaces.lean` | `P.E`, `P.Φ`, `placeClass` | `E = K·H̃(ζ_{q₁})`, `placeClass : Γ → Γ₀` |
| `New/Reduction/PrimeSums.lean` | `card_filter_mem_bPlaces`, `mem_aPlaces_iff_of_mul_mem_bPlaces`, `sum_aPlaces_primeSum`, `totalRemainder_eq`, `card_aPlaces`, `f_eq_card_aPlaces_mul` | verbatim with the substitutions of §2 |
| `New/Reduction/OneSidedBound.lean` | `Data.primeRemainder_le`, `eventually_primeRemainder_le_rpow`, `grh` | `φ(q₀)` → `[L₀:ℚ]`; no `changeLevel` step |

## 5. Risks

1. **R3** as above; it is the one place where a new analytic lemma is needed.
2. **Left versus right.** The counting lemma is insensitive (`N₀` normal), but `IsSparse` and the
   marked-prime machinery use ratios `τ/σ ≡ ±ℓ^i` in an abelian group; with `Γ` non-abelian these
   need restating (Frobenius classes of `ℓ`, decomposition groups no longer normal). Not examined.
3. **`ν` ramified in `L₁`**: the original sets `placeOfInt` to the identity; the convention must
   match the exact Dedekind identity at ramified primes.
4. **Class of `d`.** If the geometry needs splitting conditions of `d` in `H̃`, the class must stay
   a Chebotarev class of positive density so that `∑ log d/d` diverges.
5. The hand check of the ramified-prime coefficient and of the `G = Γ × ⟨c⟩` bookkeeping should be
   repeated before it is relied on.

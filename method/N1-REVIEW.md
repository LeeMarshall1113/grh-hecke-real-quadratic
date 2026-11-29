# N1/N3 hostile review (2026-11-28)

Scope: read-only pass over lsernau/grh-lean `grh/src/New` (all 306 files downloaded and grepped;
proof bodies read in PrimeDecomposition l.404-878, ThetaProducts l.100-175, MarkOperator l.142-370,
MarkedPrimes l.146-265, WeilData l.44-165, SetupAtLevel l.40-66, ShortColumns l.60-131,
Estimates l.60-112, PrimeSums headers, NearPairs l.88-106). Nothing was built in Lean.

## Verdict: FIX NEEDS CHANGES (not fatal)

The base-prime Frobenius with left multiplication works. No consumer needs the congruence at all
primes above p simultaneously. Five changes are needed that the memo does not list.

## (1) Consumers

`natCast_dvd_pow_sub_galOfPlaceInt_star` has two real consumers (grep found no others).

- **ThetaProducts `norm_pow_sub_conj_partner_le` (l.138-174).** It calls the generator lemma
  `forall_map_galOfPlaceInt_eq_pow_iff` directly, not l.755. The statement is for every τ with
  partner g·τ. Since Φ(gτ) = Φ₁∘g∘τ, it reduces to y^(p^e) ≡ g(ȳ) mod 𝔓₁ at y = τα. One prime
  only. The current proof goes through Φτ∘g = Φ(τg) and `mul_comm τ` (l.172); that route would need
  every prime, so the proof must change as the memo says.
- **MarkOperator `dvd_letterEmbedding_sub_pow` (l.230-275).** With σ′ = gσ both branches (σ induces
  l, or l̄) reduce to the same 𝔓₁ congruence at y = σx or y = σx̄. One prime only. The memo's
  conjugated g′ = σ⁻¹gσ is not needed: state the lemma once at 𝔓₁ for all y ∈ 𝓞_E and apply it to
  σ-translates.

Stabiliser consumers:

| consumer | prime w | needs |
|---|---|---|
| MarkedPrimes `q_eq_pow_orderOf` l.177, MarkOperator l.290, ValuationAtNonSplitPrimes l.462 | arbitrary | degree only; ports |
| MarkedPrimes `star_ne` l.188-190 | arbitrary | "1 is an odd power of g"; conjugation-invariant; ports |
| MarkedPrimes `inducedPlace_neg_pow_mul_of_odd` l.222 | inducedPlace σ | rewrite to 𝔓₁ (checked below) |
| MarkedPrimes `inducedPlace_eq_or_star_iff` l.262 | inducedPlace τ | rewrite to 𝔓₁; conclusion σ = gⁱτ verbatim |
| WeilData l.60-120, SetupAtLevel l.52 | arbitrary, p ≡ 1 | trivial Frobenius; needs "splits completely in E" (R4) |

None is fatal. Every use at a non-base prime is either conjugation-invariant or moves to 𝔓₁.

## (2) Indexing, left versus right, counting

- `phi_mul` makes `galOfPlace` a homomorphism and Φσ = Φ₁∘σ, so inducedPlace σ = σ⁻¹(𝔓₁).
- The `SMul` on `FinPlace` is a pullback (l.436), hence a **right** action:
  a • (b • w) = (b·a) • w. `inducedPlace_mul` (σ·τ ↦ τ • inducedPlace σ) and WeilData l.118 already
  have this order. It must stay a bare `SMul`; a `MulAction` instance would be false.
- Stab(inducedPlace τ) = τ⁻¹⟨g_p⟩τ under this action, and inducedPlace σ ∈ {inducedPlace τ, its
  conjugate} iff στ⁻¹ ∈ ⟨g_p⟩. This matches N2/N3. Row 33 needs τ⁻¹σ, row 31 needs στ⁻¹; the memo
  has both right.
- Orbit sizes: ⟨g⟩ acts freely on Φ by left multiplication, so every orbit has size ord(g) in any
  group. `exists_orbit_of_mem_aPlaces` and `exists_frobeniusCycle` use one fixed g for every l, and
  that is correct with the base-prime g. The a-place count per induced prime is the same for all l.
- a-places are a kernel (normal), and gⁱτ ∈ aPlaces iff o₀ ∣ i uses only the projection.
- b-place counting uses only the projection: `notMem_bPlaces_of_two_partners` (ratio (gⁿσ)σ⁻¹) and
  PrimeSums `card_filter_mem_bPlaces` (`mulLeft` plus class mod q₀). No argument found assumes the
  Frobenius is the same element at all primes above p.

## (3) Centrality of c

True: E is a compositum of CM fields, so it is CM, and it is Galois, so c is central. The source
already encodes it as `map_star_complex` (Φσ(x̄) = conj Φσ(x) for every σ). c ∉ Gal(E/K), so
ord(g_p c) = lcm(ord g_p, 2).

Spot checks:
- Row 30: inducedPlace(gᵉσ) = σ • (gᵉ • 𝔓₁) by `inducedPlace_mul`; gᵉ • 𝔓₁ = c·Frob⁻ᵉ𝔓₁ = 𝔓̄₁ for
  odd e; σ • w̄ = conj(σ • w) by centrality. Statement verbatim. Works.
- Row 15: τ(ᾱ) = conj(τα) by centrality, then the 𝔓₁ congruence with gᵉ = Frobᵉ·c. Works.

## Required changes

1. **Missing hypothesis: non-split primes must be unramified in E.** Both consumers conclude a
   congruence mod p (inert) in the p-adic valuation ring. A mod-𝔓₁ congruence gives that only if
   e(𝔓₁/p) = 1. Today `not_dvd_q₁_mul_d_of_inert` gives this for free. In the new setting an inert
   prime ramified in H̃ breaks it. Add: every prime ramified in H̃ has χ_K = 1. The memo only asks
   that d and the primes of q₁ are unramified in H̃. This constrains disc(F) against d.
2. **g_p depends on ι_p.** `placeOfInt`, `o₀`, `IsExceptional`, `IsCollision`, `localPrimeSum`,
   `gain`, `collisionSum`, `primeSum` are defined with no `PadicPlace` (ShortColumns l.72-131,
   Estimates l.100). Another ι_p conjugates g_p. Sums over aPlaces of κ(gτ) do not change, but
   terms pairing κ(σ) with κ(g_pσ) (`localPrimeSumTotal`, `collisionSum`, `gain`) do, since κ is
   not a class function. Needed: one fixed ι_p per prime, threaded through these definitions, and a
   check of each `∀ [PadicPlace p]` statement (ShortColumns l.156, l.342). Define `o₀` and
   `IsExceptional` from the class of −p in (ℤ/q₀)ˣ so they stay instance-free.
3. **p = d.** placeOfInt(−dᵉ) is φ₀ᵉ·(ιc), with φ₀ the Frobenius lift in Gal(E/K) and ι the inertia
   involution at 𝔓₁. For even e this is not a power of placeOfInt(−d). The memo's definition
   "g_pᵉ for e odd" covers inert p only. It needs |I| = 2 (d unramified in H̃, already listed).
4. **Reduction layer is outside the memo's scan.** `Reduction/PrimeSums.lean` and
   `Reduction/Data/Existence.lean` (l.184 uses placeOfInt(−1)) treat u(ν) as a residue class for all
   prime powers ν. What I read uses only projections, but the files were not audited.
5. **State the lemma once at 𝔓₁ for all y**, not per prime with conjugated g′.

## Not verified

- No Lean build. Commutativity hidden in `grind`/`simp` (MarkedPrimes l.264, MarkOperator l.163 and
  l.168) is unchecked; the CommGroup → Group rebuild is still the decisive test.
- Existence of data (sparse b-places in the larger group) and zero detection were not examined.

# R6: F inside ℚ(ζ_{q₀}) and the place bookkeeping

2026-11-28. Hand check plus one numerical example. No Lean was re-read.

## Verdict: HARMLESS, with one normalisation to write down

The set-up in ZERO-DETECTION §2 and R1-PROOF §2b never uses
Γ ≅ Gal(H̃/ℚ) × (ℤ/q₁)ˣ. It uses Γ = Gal(E/K) as an abstract group, two projections out of it,
and the subgroup N₀ = Gal(L₁/L₀). All exist for the fibre product. F ⊂ ℚ(ζ_{q₀}) is the good
case: putting the abelian part of H̃ into q₀ makes the one degree count that matters,
#Φ_a = q₁/q₀, exact.

**Normalisation (★).** Let M be the maximal subfield of H̃ abelian over ℚ (M ⊇ F). Require
v₂(cond M) ≤ v₂(q₀) and v₃(cond M) ≤ v₃(q₀). Simplest: cond(M) | q₀, which `grh` can arrange
since q₀ is chosen after χ. Under (S′) of R1 (H̃ unramified at 2 and 3), (★) is automatic.

Under (★), with E₀ := H̃·K(ζ_{q₀}) and C = K(ζ_{q₁}):

- E₀ ∩ C = K(ζ_{q₀}), so **Γ = Gal(E₀/K) ×_{(ℤ/q₀)ˣ} (ℤ/q₁)ˣ**, the fibre product over the full
  group (ℤ/q₀)ˣ.
- N₀ = Gal(E/E₀) ≅ ker((ℤ/q₁)ˣ → (ℤ/q₀)ˣ), the same cyclotomic group as in the original, of
  order q₁/q₀ = 3^c·2^s.

Proof. The commutator subgroup of G ×_Q A with A abelian is [G,G] × 1, so the maximal abelian
subfield of L₀ = H̃(ζ_{q₀}) is M(ζ_{q₀}), of conductor
lcm(cond M, q₀). Hence L₀ ∩ ℚ(ζ_{q₁}) ⊂ ℚ(ζ_g) with g = gcd(lcm(cond M, q₀), q₁), and g = q₀ under
(★) because q₁/q₀ is a {2,3}-number.

So for question (2): **read "H̃" as E₀ = H̃·K(ζ_{q₀}) throughout.** ZERO-DETECTION already does
(L₀, Γ₀ = Gal(L₀/ℚ)). No obstruction.

## (1) Item by item

| Item | Uses a direct product? | Status |
|---|---|---|
| Φ is a Γ-torsor; G = Γ × ⟨c⟩ | No. Needs E/K Galois, one complex place of K, √−d ∉ L₁, c central | fine |
| a-places = N₀ = ker(Γ → Γ₀), b-places ⊂ c_L·N₀ | No. N₀ is normal; the counting lemma is left translation | fine, but see note 1 |
| #Φ_a = [L₁:L₀], f = #Φ_a·[L₀:ℚ] | Stated abstractly, so true. #Φ_a = 3^c·2^s needs (★) | fine under (★) |
| "φ(q₀) → [L₀:ℚ]" in the weight and in `primeRemainder` | [L₀:ℚ] = [H̃:ℚ]·φ(q₀)/[H̃ ∩ ℚ(ζ_{q₀}):ℚ], **not** [H̃:ℚ]·φ(q₀) | fine if nobody expands [L₀:ℚ] as a product |
| Trivial-Frobenius-on-L₀ criterion, ζ_{L₀} = ∏_θ L(s, θ) | No. L₀/F is abelian as a compositum of abelian extensions | fine |
| Behrend set / b-places −g^e | Lives in N₀, cyclotomic under (★). The audit's "index bookkeeping" does not arise | fine under (★) |
| MarkedPrimes: 2-adic LTE lower bound on the order of c_L·φ_p; odd o₀ gives `notMem_bPlaces` | Uses the projection Γ → (ℤ/q₁)ˣ as a homomorphism. The order in Γ is the lcm of the orders of the two projections, and a relation in Γ₀ projects to a relation mod q₀. Both hold in a fibre product | fine; Γ → (ℤ/q₁)ˣ is onto |
| R1 Step 1, product frame (u_k ζ′^{−i}) | Only E = E₀(ζ′): δ(σ\|E₀, τ\|E₀)·δ(σζ′, τζ′) = δ(σ, τ). No disjointness | fine |
| R1 dual pairs (y_k^♯ z_i^*, b_k ζ′^i) | Same: a product of two frame identities; it is a frame, not a basis | fine |
| R1 §2b: E₀ ∩ C′ = K, 𝓞_E = 𝓞_{E₀} ⊗ 𝓞_{C′}, 𝔇_{E/K} = 𝔇_{E₀/K}·𝔇_{C′/K} | **Yes, this is a direct product**, Gal(E/K) = Gal(E₀/K) × Gal(C′/K). But there E₀ = H̃·K(ζ_{q₀′}) with q₀′ prime to 6 and C′ the {2,3}-part. Disjointness follows from (S′) alone (coprime discriminants over K). F ⊂ ℚ(ζ_{q₀′}) sits inside E₀ and is invisible | fine whenever disc F is prime to 6 |
| Same, when 2 or 3 ramifies in F (√2, √3, √6, …) | (S′) fails, E₀ ∩ C′ ≠ K, 𝔇_{E/K} properly divides the product, so e_{k,i} ∈ 𝔞₀ can fail above 2, 3 | the "Exception" of R1 §2b. Not new, still not written out |

Notes.

1. **The class map must be Γ → Γ₀ = Gal(L₀/ℚ), not Γ → (ℤ/q₀)ˣ.** The preimage of −1 in
   (ℤ/q₀)ˣ is larger than c_L·N₀ by the factor [L₀:ℚ(ζ_{q₀})]. ZERO-DETECTION has this right. The audit's (a)
   A port that keeps `placeClass` valued in `ZMod q₀` is wrong, with or without F ⊂ ℚ(ζ).
2. **The audit's sentence** is half right. The product does break. I found nothing in the three
   notes that relies on it. The two places that mention disjointness (STAGE1 stage 2:
   "F ∩ ℚ(ζ_{2^∞}) = ℚ" and "generalises if F ∩ ℚ(ζ_{q₁}) = ℚ") are in the earlier set-up where Φ
   was a Gal(E/K′)-set with two orbits, since replaced by the Galois-closure one.
3. **Side effect on d.** With cond(M) | q₀ and d ≡ q₀/2 − 1 mod q₀, d ≡ −1 mod cond(M), so
   Frob_d restricted to M is complex conjugation. In particular d splits in F. This is forced,
   not chosen. The class of d is still a full residue class mod q₀, so R3 is unaffected. No
   step can ask for d inert in F; I know of none that does.
4. Not checked: the Lean files (`Existence`, `MarkedPrimes`, `LocalLoss`) for a hidden use of
   #Γ = φ(q₁). The an internal decision audit read them for group-law uses, not cardinality uses.

## (3) Example

F = ℚ(√5), ε = (1+√5)/2, narrow class number 1. A character mod 𝔭∞₁∞₂ is totally odd iff its
finite part χ_f on (𝓞/𝔭)ˣ has χ_f(−1) = 1 and χ_f(ε) = −1. Among split p < 200 the only one
admitting such a χ of order > 2 is **p = 89** (𝔭 with √5 ≡ 19, ε ≡ 10; χ of order n = 4). Since 𝔭 ≠ 𝔭^σ, χ is not Galois-stable.

By hand: H̃ = H·H^σ, Gal(H̃/F) = ⟨χ, χ^σ⟩^ ≅ (ℤ/4)², [H̃:ℚ] = 32, non-abelian. The σ-invariant
characters are (χχ^σ)^a, so [M:F] = 4, [M:ℚ] = 8, M ⊂ ℚ(ζ_{445}).

Numerically: Gal(L₁/F) computed as the set of Frobenius triples (χ(𝔩), χ^σ(𝔩), N𝔩 mod q₁) over
about 10⁵ primes 𝔩 of F, with small stand-ins for (q₀, q₁).

| (q₀, q₁) | H̃ ∩ ℚ(ζ_{q₁}) | [L₁:F] found | direct-product guess n²·φ(q₁) | [L₀:F] | [L₁:L₀] | φ(q₁)/φ(q₀) |
|---|---|---|---|---|---|---|
| (48, 288), 5 ∤ q | ℚ | 1536 | 1536 | 256 | 6 | 6 |
| (240, 1440), 5 \| q₀ | F | 3072 | 6144 | 512 | 6 | 6 |
| (1780, 3560), 5·89 \| q₀ | M | 2816 | 22528 | 1408 | 2 | 2 |

So [E:K] = [L₁:ℚ] is 2n²·φ(q₁) divided by 1, 2 and 8: the direct product fails by exactly
[H̃ ∩ ℚ(ζ_{q₁}):ℚ]. In every row [L₁:L₀] = φ(q₁)/φ(q₀): N₀ is unchanged.

## What to change in the notes

- ZERO-DETECTION §2: add (★), the fibre-product formula, and [L₀:ℚ] with the intersection index.
- R1-PROOF: nothing.
- MISREADING-AUDIT (a), last bullet: "fibre product over (ℤ/q₀)ˣ; harmless under (★), see R6".
- DRAFT hypotheses: cond(M) | q₀. The open restriction remains (S′), not F ⊂ ℚ(ζ).

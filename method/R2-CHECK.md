# R2 check: do small non-split / exceptional primes need a lower count? (2026-11-28)

## Verdict: PASSES

No step counts small primes from below. Every use of the primes p < x₁ is an upper bound, or it is
local at one p. The gains Σ gain(p) log p cancel exactly. A Chebotarev count at scale x₁ is not
needed. Two inputs outside R2 do need porting (items B3 and C2 below). Both are unconditional and
ineffective, at fixed or polylog conductor, so neither one has the exceptional-zero problem in a
form that matters for this proof.

Paths are under `grh/src/New/` unless they start with `Lib/`. Line numbers are from the raw files
fetched on 2026-11-28.

## (a) Splitting by a congruence condition

- **A1.** `smallNonsplitPrimes` = {p < x₁ prime, χ_K(p) ≠ 1}. Sources: UpperBound/Size/Estimates.lean
  49-51; ShortAndEnough.lean 87-98. K = ℚ(√−d) does not change, so this **survives verbatim**.
- **A2.** `IsExceptional`: χ_K(p) = −1, p ≢ ±1 mod m, and o₀ = order of the class of −p mod q₀ is
  odd and ≤ 𝔯. Sources: UpperBound/Size/ShortColumns.lean 113-119, and JetExponent.lean 126-128
  (`placeOfInt_mul_mem_aPlaces_iff`). Only the projection to Gal(K(ζ_{q₀})/K) is used. That
  projection is the same on every fibre, so the condition stays a congruence. **Survives.**
- **A3.** `m_dvd_orderOf`: 2-adic lifting of the exponent on the class of −p mod 2^{s+1}
  (MarkedPrimes.lean 150-170). In E = H·K(ζ_{q₁}) the order of Frob_𝔓·c is a multiple of the order
  of its cyclotomic projection, so m | order still holds. **Survives.**
- **A4.** `q_eq_pow_orderOf`, `star_ne`, `inducedPlace_neg_pow_mul_of_odd` and `exists_isFullMark`
  (MarkedPrimes.lean 174-192, 217-248). These use the fact that two places induce the same prime, or
  conjugate primes, iff they differ by a power of `placeOfInt(−p)`. That is the decomposition group
  of an abelian E/ℚ. In the extension the decomposition group is ⟨Frob_𝔓⟩, and it depends on 𝔓
  (fibre j). The statements become fibrewise, and the proofs go through with Frob_𝔓 in place of
  −p. This is structure at one p, not a count. It is the fibrewise rewrite already logged under
  (R2) in EXTENSION-STAGE1. **Survives, medium rewrite.**
- **A5.** `card_filter_mem_bPlaces` and `mem_aPlaces_iff_of_mul_mem_bPlaces` (Reduction/
  PrimeSums.lean 87-108), then `sum_aPlaces_primeSum` and `totalRemainder_eq` (135-148, 177-182).
  - The sum over a-places of (a/n − κ(−nτ))⁺ collapses exactly to "n ≡ 1 mod q₀". The proof uses
    `Equiv.mulLeft` on the place torsor.
  - In the extension, the classes of a-places and b-places must be read through a **fixed**
    quotient Gal(H·K(ζ_{q₀})/K). The bijection then still holds, because a torsor is enough.
  - The condition turns into "Frob lies in a fixed class of a fixed finite extension". This is
    still an exact identity, with no counting. It is where the Hecke characters of F replace the
    Dirichlet characters mod q₀.
  - **Survives, if Φ_a and Φ_b are defined through the fixed quotient.** This is a design
    constraint for the extension.

## (b) Lower bounds on numbers of primes of a given splitting type

- **None.** Every use bounds from above:
  - `sum_log_smallNonsplitPrimes_union_le` uses #smallNonsplit ≤ ⌈x₁⌉ (ShortAndEnough.lean
    109-122).
  - `sum_allowedLoss_mul_log_le` uses a harmonic sum, where each c ≤ x₁ serves at most four primes
    (Estimates.lean 316-319, 338-390).
  - `log_invGainFactor_le` (ShortAndEnough.lean 125-149) keeps the gain sum symbolic, and it
    **cancels** in Theorem A: "the gains cancel" (ShortAndEnough.lean 269-286; MainInequality.lean
    44-45).
- **Four-case split at each p.** The cases are: split or p ≥ x₁; small and not exceptional; small
  and exceptional; p = N (LocalDivisibility.lean 415-463). An exceptional p only needs a full mark
  at that p, and `exists_isFullMark` builds it from the primes of E above p (MarkedPrimes.lean
  230-248). Nothing requires that exceptional primes exist.
- **HeckeEdges.lean.** It works at one marked prime l. The theorem is
  `isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle` (header 1-45; `exists_edgeStep_eq`
  251; `HeckeEdges` structure 290). A grep finds no `∃ p` and no card over primes. Its only `card`
  hits are dimensions (597-602, 676, 797, 861).
- **LocalDivisibility.lean.** A grep finds no `∃ p` and no prime count. Its only `card` uses are
  `card_range` in sums, and `card_le` of the mark (215, 283, 319).
- **R2's original fear: none of the four cases needs a lower count.** The fear was a Chebotarev
  count for "p split in F" at scale x₁. It is moot, because nothing counts these primes.

## (c) Chebotarev and Dirichlet, explicit or implicit

| # | Where | What | For E = H·K(ζ_{q₁}) |
|---|---|---|---|
| C1 | Reduction/OneSidedBound.lean 33-67; Reduction/Zeros/PrimeNumberTheorem.lean header | Needs \|R_{q₀}(x₁)\| and \|R₁(x₁)\| small. This is the PNT in progressions for a **fixed** modulus q₀, with error (log y)^{−B}. | Becomes the prime ideal theorem for Hecke characters of fixed conductor. That is unconditional. log x₁ ≥ x^{ε/12}, so even the de la Vallée Poussin region, or a fixed Siegel zero, beats x^{−1/2}. **No effective Chebotarev needed.** |
| C2 | Reduction/Zeros/Criterion.lean 37-55; Lib/Analytic/QuadraticTwist.lean header (steps 1-5) | Chooses a prime d ≡ d₀ mod q₀ whose quadratic twists have no zero in a box. Uses zero density for twists (Pólya–Vinogradov plus theta series), then divergence of Σ_{p ≡ a} log p / p, which is Dirichlet. | Needs zero density for the twists ψ·(N(·)/d) of Hecke L-functions over F, as d varies. This is **new analytic work, plausible, not R2.** Only qualitative Dirichlet is used. |
| C3 | Reduction/Data/Existence.lean 288-343, 423-428, 511-527, 569-581 | The level primes p₀, p₁, N are ≡ 1 mod q₂², in windows log p ∈ [U, U+W]. The modulus satisfies q₂² ≤ W^n, which is the polylog range. This is Siegel–Walfisz (`exists_prime_modEq_one_log_mem`). | If the level primes must split completely in H as well, this needs Siegel–Walfisz for Hecke characters of a **fixed** field twisted by characters mod Q ≤ (log x)^A. That is known unconditionally (Goldstein 1970's generalisation; citation to check) and is ineffective, but the proof only needs "for large x". Another option is to keep a pure congruence if splitting in H is not needed at the levels. **Survives.** |
| C4 | Lib/ClassField/Global/Chebotarev.lean 1-40; Congruences/Selmer/AuxiliaryPrimes.lean 310-362; Congruences/FirstOrder/TrianglePrimes.lean 453 | Chebotarev in existence form only (density of Frobenii), for auxiliary primes. | Holds for any number field. **Survives.** |

On the main risk: effective Chebotarev with conductor growing like q₁ ~ poly(x) never appears.
- The growing modulus q₁ enters only through exact group identities (A5).
- The only growing modulus in a prime count is q₂², in C3, and it is in the polylog range.
- So Lagarias–Odlyzko, Stark zeros and Thorner–Zaman are not needed.

## Not read

- **Not read in full:** HeckeEdges.lean (868 lines; header and grep only) and
  ValuationAtNonSplitPrimes.lean (grep only).
- **Bodies not read:** Existence.lean (header, grep and statements only), QuadraticTwist.lean,
  PrimeError.lean, AuxiliaryPrimes.lean and TrianglePrimes.lean.
- **Fetch problem:** `Lib/Analytic/Primes.lean` returned nothing to grep, so the exact statement of
  `exists_prime_modEq_one_log_mem` is taken from the Existence.lean docstring.
- **Not checked:**
  - whether the extension's level primes need to split in H;
  - whether the analogue of `exists_entireL_quadTwist_ne_zero` (C2) holds for Hecke L-functions
    over F. This is the analytic risk this check turned up. Suggested name: (R3).

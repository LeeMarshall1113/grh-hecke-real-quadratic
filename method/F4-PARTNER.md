# F4-PARTNER: one partner definition, checked against every consumer (2026-11-28)

## Verdict: CLOSED (paper level; no Lean build)

Codex's change 4 is correct and sufficient. R8 P5 as written is false; the
replacement below is true, and every consumer of P5 and of the partner works
with it, including non-abelian Gal(E'/K) with one fixed embedding per prime.
Nothing needs a single partner to be independent of the embedding.

The verdict rests on hypotheses the argument already carries, and on nothing new:

- (A0): p not dividing q1*d is unramified in E'; d is unramified in H~.
- E' = E0(zeta_{q1}), so pi is injective on N0 = Gal(E'/E0), hence N0 is central in Gamma.
- bPlaces is contained in c_L*N0 (R7 D3).
- o0 is the order of cls0(u(p)) in Gamma0 (R8 P8, O0-SWEEP C1).

The port has one obligation that R8 did not list (section 4): the partner
becomes embedding-indexed, and one invariance lemma is needed for three
aggregates.

Source snapshot: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207.

## 1. The statement that replaces P5

Notation as in R7. Gal(E'/Q) = Gamma x <kappa>, kappa the generator of
Gal(E'/L1) (K and L1 are linearly disjoint because d is unramified in L1).
Complex conjugation on E' is c = c_L*kappa. P1 is the prime of E' under
iota_p composed with Phi_1. phi_p in Gamma is the lift (trivial on K) of the
Frobenius of L1/Q at P1 ∩ L1.

**Definition.** u(p^e) := c_L * phi_p^e in Gamma.

**P5'.** Let (p inert in K, p not dividing q1, e odd) or (p = d, any e >= 0).
Then for every y in O_{E'}:

    y^(p^e) - u(p^e)(conj y)  lies in P1.

u(p^e) is the only element of Gamma with this property.

Proof. The claim is that u*c lies in the decomposition group of P1 and acts
on the residue field as Frob^e. Here u*c = kappa * phi_p^e.

- Inert p: Frob_{P1} = kappa * phi_p, since it is nontrivial on K and
  restricts to phi_p on L1. So Frob^e = kappa^e * phi_p^e, which equals
  kappa * phi_p^e exactly when e is odd.
- p = d: inertia at P1 is <kappa> (order 2, d unramified in L1). The
  decomposition group is (D ∩ Gamma) x <kappa>, and kappa * phi_d^e acts on
  the residue field as Frob^e for every e, including e = 0. E'/K is
  unramified at d, so P1 is generated locally by sqrt(-d): the congruence is
  modulo sqrt(-d), as the source does it.
- Uniqueness: two such elements differ by an element of Gamma in the inertia
  group, which is trivial in Gamma in both cases.

**Why R8 P5 is false.** For inert p and even e, u*c = kappa*phi^e acts on
sqrt(-d) as -1, while Frob^e fixes it. So the congruence fails at
y = sqrt(-d), on the residue field of K, as Codex says. Also g_w^e with
g_w = c_L*phi_p is phi_p^e for even e, not c_L*phi_p^e. For odd e the two
agree because c_L is central of order 2, so u(p^e) = u(p)^e there.
At d, u(d^e) is never a power of u(d) for even e (R7 D10); the source has the
same feature (-d^e is not (-d)^e).

Two corrections to the record:

- The odd-exponent restriction in the source is at PrimeDecomposition l.755
  (`natCast_dvd_pow_sub_galOfPlaceInt_star`, hypothesis `hn : Odd n`), not
  l.679 (which is `intValuation_natCast_eq_exp_neg_one`).
- The source states P5 as divisibility by p, at all primes above p at once.
  That is true only when Gamma is abelian. In general it holds at P1 and at
  h*P1 for h commuting with u. P5' is stated at P1 only. Both consumers need
  only that (section 2).

**No commutation is needed to move the congruence.** With the source
convention Phi_{u*tau}(a) = Phi_1(u(tau a)), putting y = tau(a) in P5' gives

    iota_p(Phi_tau a)^(p^e) ≡ iota_p(conj(Phi_{u*tau} a))

for every tau, with the same u. The partner is left multiplication by u:
partner(tau) = u(p^e)*tau. The source's `mul_comm` calls (ThetaProducts
l.172, MarkOperator l.257, MarkedPrimes l.219) exist because it writes the
partner on the other side; they disappear, they are not needed.

## 2. Consumers

### 2a. Of the congruence (two, by grep over all of grh/src)

| Site | Use | With P5' |
|---|---|---|
| ThetaProducts l.138 `norm_pow_sub_conj_partner_le` (via `forall_map_galOfPlaceInt_eq_pow_iff`, l.166; p = d by sqrt(-d) -> 0) | one embedding iota_p, all tau | y = tau(a). Holds as stated, for e in partnerExponents |
| MarkOperator l.230 `dvd_letterEmbedding_sub_pow` (only caller of the P5 lemma, l.247) | inert p, odd e, one prime | y = sigma(x) or c*sigma(x) in its two branches |

`exists_mk_galOfPlaceInt_eq_pow_of_smul_eq` and
`map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` have no caller outside
PrimeDecomposition.

Even exponents at an inert prime are never requested. Every use is guarded by
`partnerExponents d p = {e | p = d or (chi_K(p) = -1 and Odd e)}`
(PrimeNotation l.163), by Lambda_K(nu) = Lambda(nu)(1 - chi_K(nu)), or by an
explicit `Odd e`. `placeOfInt_pow` has four uses (JetExponent l.128,
MarkedPrimes l.223, MarkOperator l.163, NearPairs l.149), all with odd
exponent. For split p the set is empty and nothing is claimed.

### 2b. Of the partner, derivative side

| Site | What it needs | Verdict |
|---|---|---|
| ThetaProducts l.182, 214, 244, 450-471 | the congruence, then `HasNormalForm (partnerExponents) (partner)` | one iota_p throughout; fine |
| NormalForm, Count, NullFrames, Couplings, Vacuum/Divisibility | generic in `pr : N -> Phi -> Phi`; `partner_bijective` | left multiplication is a bijection. Exponents are separated by monomial degree, not by injectivity of e -> u(p^e) |
| NearPairs l.56-200 | tau and partner both in bPlaces; `partner_eq` (odd e); cancellation and `pow_add` | no commutativity used. A near pair forces u in N0 |
| Cases l.440 `isCouplingFamily_of_isNearPair` | from near pairs | fine |
| ThetaLiftGauge l.344, BoundAttained l.372 | `predictedDivisibility` with the partner, inside one local proof | embedding-dependent, used at one embedding |

### 2c. Of the partner, counting side

| Site | What it needs | Verdict |
|---|---|---|
| MarkedPrimes l.219 `inducedPlace_neg_pow_mul_of_odd` | inducedPlace(u*sigma) = conj(inducedPlace sigma), odd e | u^{-1}P1 = conj(P1) since u*c fixes P1; c is central in Gal(E'/Q) |
| MarkedPrimes l.255 `inducedPlace_eq_or_star_iff` | places inducing w or conj(w) are the u-orbit | stabiliser in Gamma of {P1, conj P1} is <u(p)>; statement with left multiplication |
| MarkedPrimes l.350 `notMem_bPlaces` | cls0(u)^i = c0 is impossible | raise to the odd power o0: c0 = 1, contradiction |
| MarkedPrimes l.380 `sum_inducedPlace_eq_sum_star` | reindex by mulLeft u | bijection |
| JetExponent l.126 `placeOfInt_mul_mem_aPlaces_iff` | u^e*tau in N0 iff o0 divides e (tau in N0, e odd) | exactly the Gamma0-order (O0-SWEEP C2) |
| JetExponent longRow / partnerTerm / collisions | termwise arithmetic, partner opaque | fine |
| MarkOperator l.147 `exists_orbit_of_mem_aPlaces`, l.301 `exists_frobeniusCycle` | u(p^{o0}) = u(p)^{o0}, o0 odd | fine |
| ValuationAtNonSplitPrimes l.141 | inducedPlace(partner) = star | from l.219 |
| ShortColumns `localPrimeSum`, `gain`, `loss`, `IsCollision`, `collisionSum`; Estimates; AdmissibleData `primeSum`; PrimeSums | sums over sigma or over aPlaces | section 3 |

## 3. Embedding-independence

Changing iota_p replaces P1 by h^{-1}P1 and u(p^e) by h*u(p^e)*h^{-1}, with
the same h for every e. A single partner u*tau does move. What crosses an
"all embeddings of p" quantifier or enters a global sum is only this:

| Crossing | Quantity | Why invariant |
|---|---|---|
| BoundAttained l.372 -> TwistedValueHeights l.700, l.889-932 (h_test at iota and at iota∘conj, then HeightLe over all iota) | `localPrimeSumTotal p` | below |
| LocalDivisibility l.494-509 -> ShortAndEnough (`gainExponent`) | `gain p` | below |
| ArchimedeanSize l.147, PrimeSums, `directionAmount` | sums of `primeSum` over all sigma or over aPlaces | below |

Invariance. Every element of N0 and of c_L*N0 is central. So the weight
(b on bPlaces inside c_L*N0, a/x1 elsewhere) is a class function, and aPlaces
is fixed pointwise by conjugation. Substituting sigma = h*sigma'*h^{-1}:

- a sum over all sigma of F(weight(sigma), weight(u*sigma)) is unchanged;
- a sum over aPlaces is unchanged term by term, since for sigma in N0 the
  element h*u*h^{-1}*sigma is conjugate to u*sigma.

`IsCollision` and `IsNearPair` each force u(p^e) into N0, which is central,
so when they hold u does not depend on the embedding at all; `collisionSum`
is invariant. o0, `IsExceptional`, `loss` and the order of u(p) are
conjugation-invariant. For the pair iota, iota∘conj at TwistedValueHeights
the partner is literally the same element, because c is central.

Embedding-dependent, and each used inside one local proof at one embedding:
`localPrimeSum p y sigma` at a non-central sigma, `partnerTerm`,
`predictedDivisibility`, `inducedPlace`, `placesInducing`.

This corrects N1-REVIEW, which says the weight is not a class function. With
R7 D3 and central N0 it is one. Codex's sentence "neither gives embedding
independence for a single partner" is right, and none is needed.

## 4. What the port must do

1. Replace P5 by P5' (one prime P1, odd e at inert p, all e at d modulo
   sqrt(-d)). Drop "for each w".
2. Define the partner as left multiplication by u(p^e) = c_L*phi_p^e, with
   phi_p read at the `PadicPlace p` instance of the local proof. `partner`,
   `localPrimeSum`, `gain`, `collisionSum`, `IsCollision`, `IsNearPair` take
   that instance (or a chosen representative); in the source none does.
3. Prove once: `localPrimeSumTotal`, `gain` and the primeSum totals do not
   depend on the instance (section 3). This is what lets the statements
   quantified over all `[PadicPlace p]` keep their present form.
4. o0 as in O0-SWEEP C1.

## 5. Not verified

- No Lean build. All of the above is paper-level.
- Hidden commutativity inside `grind`/`simp` calls (MarkedPrimes l.264,
  MarkOperator l.163, l.168, JetExponent l.128, l.135) is only found by the
  CommGroup -> Group rebuild.
- PrimeSums' detection condition changes from "n ≡ 1 mod q0" to "Frob^e
  trivial on L0". That belongs to zero detection (Codex change 5) and was not
  re-derived here.
- The MarkOperator row in 2a rests on my reading of l.230-260 and on
  N1-REVIEW's reduction to one prime; I did not rewrite that proof line by line.

## 6. Read in full versus skimmed

Read in full: R8-PRIME-DECOMPOSITION.md, ASSEMBLY-MEMO.md, N1-REVIEW.md,
O0-SWEEP.md, CODEX-FINAL-REVIEW-2026-11-28.md, R7-REDUCTION-DATA.md.
Source: PrimeDecomposition l.404-878; ThetaProducts l.60-320;
MarkOperator l.140-345; NearPairs l.56-200; PrimeSums l.84-130.

Read in part (the cited line ranges): MarkedPrimes l.204-266, 322-395,
484-505, 536-548; JetExponent l.60-140, 285-312, 425-490; ShortColumns
l.60-165, 325-350; Estimates l.55-72, 100-142; AdmissibleData l.244-264;
BoundAttained l.372-395; TwistedValueHeights l.696-712, 862-935;
LocalDivisibility l.488-512; NormalForm l.296-312, 391-408;
ValuationAtNonSplitPrimes l.137-152; Cases l.440-456.

Grep or declaration list only: Count, NullFrames, Couplings, Cases (rest),
Vacuum/Divisibility, ThetaLiftGauge, ArchimedeanSize, ShortAndEnough,
NearPairs l.200-330, Reduction/Data/Existence, Congruences/LocalLoss/Basic.
The Lib tree was not read beyond PrimeNotation l.160-171 and the `PadicPlace`
class; other "partner" hits in Lib (PartnerAlgebra, LocalCorrespondence,
LineTerms) and RemovingPlanes are unrelated notions.

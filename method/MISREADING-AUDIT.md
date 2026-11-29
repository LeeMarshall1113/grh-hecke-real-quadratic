# Misreading audit: Hecke characters of real quadratic F via Alpöge's chain

2026-11-28, independent auditor. Read-only; nothing committed. Lean source: lsernau/grh-lean `grh/src` at HEAD (paths below are under `grh/src/`, line numbers from the raw files). DKSW: arXiv 2310.16399v1, text extracted from the PDF with `pdftotext -enc UTF-8 -layout`. Team write-ups were read after the Lean source.

## Verdict block

- **(a) Theorem.** If every open item closed, the chain would give RH for ζ_{L₀}, L₀ = H̃(ζ_{q₀}) a CM field Galois over ℚ and abelian over F. That covers all totally odd AND totally even finite-order Hecke characters of F (imprimitive included, ζ_F included). Mixed-signature characters are excluded. DRAFT §1 claims only totally odd, so it is narrower than the chain, and it is not yet proved.
- **(b) Silent uses of ℚ.** The zero-detection replacement is written (ZERO-DETECTION.md §2) and is correct, but its hypothesis (b), a prime d with zero-free twists (R3), is unproved. I found uses of E ⊂ ℚ(μ_{q₁d}) that no team note lists: `DenominatorBound.lean` 74-80 and 352-359, `TrianglePrimes.lean` 645, `LocalLoss/Basic.lean` 148-163 and 279-288.
- **(c) Step 9.** The e ≥ 1 requirement is intrinsic to the method for any CM E. The gap is real. The extension was not easy all along, and Alpöge's remark does not say it is.
- **(d) DKSW.** L9-ATTACK-2 uses Thm 2.4 correctly, including at p = 2 with 2 ramified in every layer. The PDF is an arXiv v1 (25 Oct 2023) and gives no journal reference.

**Overall: NO MISREADING FOUND in the pieces that are written; but the claim "extended" is not supported.** The team has a port plan with one new lemma proved on paper (L9 at ℓ = 2, conditional on a preprint and on Deligne–Ribet quoted from memory). R3, odd-ℓ L9, R1 for general conductor, the local-loss cases at primes ramified in H, and the assembly memo are open. The draft theorem should be labelled a programme, not a result.

Not verified by me: Deligne–Ribet's statements at p = 2; Gambheera–Popescu Thm 7.16; DKSW's proofs; the proofs inside `New/Derivatives`, `New/Spanning`, `New/UpperBound`, `New/Determinant` (not opened); R1-PROOF beyond its verdict.

## (a) What the chain proves

**The original mechanism for all Dirichlet characters.** Three steps do it.

1. `Reduction/PrimeSums.lean` 13-25, 73, 101, 177: the prime sum runs over rational n with weight Λ(n)(1 − (n/d)), and the total remainder isolates n ≡ 1 mod q₀. The a-places are the kernel of Φ → (ℤ/q₀)ˣ and the b-places lie in the class −1.
2. `Reduction/Zeros/Criterion.lean` 37-91: the transform of the remainder has residue n(s)/(φ(q₀)·s(1−s)), where n(s) (line 57) is the sum over ALL characters mod q₀ of the orders of the entire L-functions. The twisted orders are removed by picking a prime d ≡ d₀ mod q₀ whose twists have no zero in a box (lines 52-55, from `Lib/Analytic/QuadraticTwist.lean` 796). Landau's lemma then forces n(ρ) = 0 (line 78). Each order is ≥ 0, so every character mod q₀ is zero-free, even or odd, principal included.
3. `Reduction/OneSidedBound.lean` 239-267 (`New.grh`): an arbitrary χ mod q is induced to modulus 18480·q; the Euler factors are discarded.

Even characters appear because the places of E = K(ζ_{q₁}) are a torsor under Gal(E/K) ≅ (ℤ/q₁)ˣ, the full group and not the quotient by ±1 (`Reduction/Data/FieldsAndPlaces.lean` 211-293). The condition "n ≡ 1 mod q₀" is "Frobenius trivial on ℚ(ζ_{q₀})", so the criterion sees ζ_{ℚ(ζ_{q₀})}.

**Does it transfer?** Yes, in this form. Take H̃ the Galois closure over ℚ of the field cut out by χ, L₀ = H̃(ζ_{q₀}), L₁ = H̃(ζ_{q₁}), E = L₁·K. Places of E are a torsor under Γ = Gal(E/K) ≅ Gal(L₁/ℚ). With a-places the kernel of Γ → Gal(L₀/ℚ), only primes with trivial Frobenius on L₀ are detected; primes inert in F never land on a b-place. The criterion then sees ζ_{L₀} = ∏ L(s, θ) over all characters θ of Gal(L₀/F). ZERO-DETECTION.md, read afterwards, says the same.

**Which characters.**
- E must be CM (`Lib/Adelic/Unitary/Defs.lean`, `Lib/Weil/DualPair/Defs.lean` carry `[IsCMField E]`; definiteness is used). H̃(ζ)K is CM exactly when H̃ is CM or totally real. So χ must be totally odd or totally even.
- Totally even χ is covered: H̃ is totally real, L₀ = H̃(ζ_{q₀}) is still CM, and χ is a character of Gal(L₀/F). ζ_F is the trivial character. Imprimitive characters follow by dropping Euler factors as in `New.grh`.
- Mixed signature: the field cut out is neither CM nor totally real. Not covered.
- "All F": not established. R1 is proved only when H is unramified at 2 and 3. F inside ℚ(ζ_{q₀}) (for example ℚ(√5), since 5 | 18480) breaks the direct product Γ ≅ Gal(H̃/ℚ) × (ℤ/q₁)ˣ that the place bookkeeping relies on.

**Is that DRAFT §1?** No. DRAFT §1 states the result for totally odd χ and lists even characters, imprimitive characters and ζ_F as questions. The chain gives all three or none. And DRAFT's own status table has R3 and zero detection OPEN, so §1 is a target.

## (b) Silent uses of ℚ and of cyclotomic structure

| Item | Where | Status | Reason |
|---|---|---|---|
| Landau criterion over Dirichlet characters mod q₀ | `Reduction/Zeros/Criterion.lean` 37-91 | NEEDS WORK | Replacement statement and proof sketch exist (ZERO-DETECTION.md §2): ζ_{L₀}, trivial Frobenius class, χ on the untwisted side. Correct as far as I can check. It is a hand sketch. |
| Prime d with zero-free twists | `Lib/Analytic/QuadraticTwist.lean` 1-45, 796; Criterion 52-55 | NEEDS WORK (unproved) | The Lean proof uses the degree-1 theta functional equation, quadratic reciprocity over ℚ and Pólya–Vinogradov. The port needs zero density for ζ_{L₀K}/ζ_{L₀} = ∏ L(s, θ·χ_d∘N), a family of degree-2 twists. No proof is written. Without it the criterion detects nothing. |
| Bound must hold for every prime d in the class | Criterion 39-40; OneSidedBound 200 | NEEDS WORK | Each such d must also be admissible for the new E (K disjoint from L₁, primes of cond(H) split in K). Not checked by the team. |
| Definition of the prime sums | `Reduction/PrimeSums.lean` 13-25, 101, 177 | PORTED on paper | Sums stay over rational n; counts use a normal subgroup and left translation. φ(q₀) becomes [L₀:ℚ]. |
| PNT for the fixed modulus | OneSidedBound 95-117; `Zeros/PrimeNumberTheorem.lean` | NEEDS WORK | Becomes the prime ideal theorem with (log y)^{−B} error for the fixed field L₀K. Classical; not in the Lean library. |
| Final step `New.grh` | OneSidedBound 239-267 | NEEDS WORK | `changeLevel` and d₀ = 9240q − 1 are Dirichlet-specific. Replacement: θ imprimitive, drop Euler factors; q₀ a multiple of 18480 and of cond(H). Straightforward. |
| E abelian over ℚ; Φ a commutative group ≅ (ℤ/q₁)ˣ | FieldsAndPlaces 236-246, 264, 278-293 | NEEDS WORK | `CommGroup (P.Φ s)` comes from `IsAbelianGalois ℚ E`. Γ is non-abelian when χ is not Galois-stable. The team's an internal decision audit classifies the uses; only the tight-frame orbit needs the group law (R1). |
| Roots of unity of E are powers of ζ; O_E = ℤ[β, ζ] | FieldsAndPlaces 482; `Derivatives/Field/PrimeDecomposition.lean` | BREAKS as stated | False for H·K(ζ). The relative different is no longer P′(ζ). R1-PROOF replaces it under hypothesis (S′) only. |
| Class number one of ℚ / units of ℤ | `Reduction/Data/Existence.lean` 354 (N = a² + b²), 310 (norm p₀p₁ by pigeonhole in Cl(K)) | PORTED | Both use only i ∈ E and K; unchanged. |
| b-places −g^e, Behrend set in (ℤ/q₁)ˣ | Existence 45-49; `AdmissibleData.lean` 58, 134 | NEEDS WORK | Lives in the cyclotomic factor; fine when H̃ ∩ ℚ(ζ_{q₁}) = ℚ, index bookkeeping otherwise. |
| Level primes ≡ 1 mod q₂² (Siegel–Walfisz) | Existence 288-343 | NEEDS WORK | If p₀, p₁, N must also split in H̃, needs Siegel–Walfisz for a fixed field. Team item C3; "whether they must split" is unchecked. |
| Chowla–Selberg constant, CM type induced from K | FieldsAndPlaces 204, 300 | PORTED | K is unchanged; only rd_E changes. |
| Odd Ш bound, e ≥ 1 | `Lib/Cyclotomic/OddSha.lean` 414, 535, 593, 645 | BREAKS; replaced on paper at ℓ = 2 only | See (c), (d). |
| Odd Ш bound, e = 0 | OddSha 317 | PORTED | Already stated for any CM E. |
| **E ⊂ ℚ(μ_{q₁d}) in the denominator bound** | `Congruences/FirstOrder/DenominatorBound.lean` 74-80, 352-359 | NEEDS WORK; **not in any team note** | An inertia element at ℓ of G_ℚ is shown to fix E because the conductor is prime to ℓ and smaller than halfGap². Replacement: ℓ unramified in E and disc(E) inside the same size bound. Easy, but it changes a size hypothesis. |
| **E ⊂ ℚ(μ_N) in the prime triangle** | `Congruences/FirstOrder/TrianglePrimes.lean` 645 (`hE`, `hN : N + t < y`) | NEEDS WORK; **not in any team note** | Proof body not read by the team (R2-CHECK says so) or by me. |
| **Local Galois groups at ℓ ∣ q₁d** | `Congruences/LocalLoss/Basic.lean` 148-163, 279-288 | NEEDS WORK, possibly BREAKS; **not in any team note** | Line 148: an element of Gal(ℚ̄_ℓ/ℚ_ℓ) fixing μ_{q₁d} fixes every embedding of E. That is false for H·K(ζ) when H is ramified or non-split at ℓ. Line 279 (`cmSign_eq_of_mem_bPlaces`) is a case split "ℓ ∣ q₁ or ℓ = d"; primes ramified in H are a new case with no analogue written. |
| Explicit constants | OddSha 645 (2^(4T²⁷)·h_E); `FitTwistsExist.lean` 155-170 | NEEDS WORK | Team checked the consumer needs log X ≤ x^2000 only (L9-ATTACK-1 §1). I confirm the consumer lines but not the arithmetic. |

**How a zero of a Hecke L-function is detected.** Not through Hecke characters at all. The criterion sees only "Frobenius of a rational prime is trivial on L₀", hence ζ_{L₀}, and L(s, χ) divides ζ_{L₀} with nonnegative order. The team wrote this replacement (ZERO-DETECTION.md, criterion statement and proof sketch) and it matches my derivation. What is missing is its hypothesis (b). DESIGN-B-STAGE1 correctly ruled out feeding χ through the U(1) machinery.

## (c) The Step-9 gap

**Intrinsic.** `Congruences/FirstOrder/TraceRelations.lean` 72-93 consumes the bound for every e < D.t and every ℓ, for the field D.E, inside Ribet's method applied to a representation whose trace is a main summand plus t consecutive powers of the cyclotomic character (file header; lines 572-591). Those t powers come from the theta lift from rank r to rank r + t. That is a feature of the lift over any CM E.

**Only the proof is cyclotomic.** `OddSha.lean` 414 splits the module by Dirichlet characters mod N and passes to cocycles of G_ℚ; lines 535-645 use Stickelberger sums and a Kolyvagin system of Jacobi sums. None of that exists over a real quadratic F. The definition (`Lib/GaloisRep/Main/SelmerModules.lean` 174-186) and the e = 0 case (OddSha 317) are general.

**What the general case needs.** For E abelian over totally real F the odd classes in twist −e split into ψ-parts with ψ(c) = (−1)^{e+1}, exactly the parity where L(ψ, −e) ≠ 0. Bounding them at every ℓ, 2 included, with one integer, is a statement of the strength of Brumer–Stark / the main conjecture over F. There is no reduction to E₀ = K(ζ): that controls only the Gal(E/E₀)-invariant part. If H is abelian over ℚ the problem is cyclotomic again and the theorem has no new content.

**Was the gap real?** Yes. **Was it easy all along?** No. The remark's "easily" refers to passing from RH to GRH for Dirichlet characters. For number fields it says only: "I expect, with more time, the Extended Riemann Hypothesis too" (remark.pdf p. 1). The team's NOVELTY note reads this correctly. Closing the gap takes Dasgupta–Kakde, DKSW (a preprint) and Gambheera–Popescu; none is formalised, and the odd-ℓ part is not written out.

## (d) DKSW

**Text.** The PDF's own text was used. The extraction drops the "≠" glyph: (A3) and Thm 2.3 print "= ∅" where the introduction (p. 3) makes clear the set is non-empty. Under the quotation limit I work with, statements are given in formula form with pointers; the verbatim text is in a local extraction of the arXiv PDF (not included), at lines 138-175 (§1.1, Thm 1.1), 177-240 (§1.2, Thm 1.2), 400-460 (Thm 2.4 and proof).

- **§1.1 standing data (p. 3-4).** F totally real of degree n; H/F finite abelian, H CM; G = Gal(H/F); S, T finite disjoint sets of places; S ⊇ S_∞ ∪ S_ram; T satisfies the Deligne–Ribet condition: two primes of different residue characteristic, or one prime of residue characteristic > n + 1.
- **Thm 1.1 (p. 4).** For 𝔭 ∉ S ∪ T split completely in H and 𝔓 | 𝔭: there is u ∈ H* with |u|_w = 1 for all w ∤ 𝔭; Σ_σ χ(σ)·ord_{σ⁻¹𝔓}(u) = L_{S,T}(χ, 0) for all χ; u ≡ 1 mod 𝔮O_H for 𝔮 ∈ T.
- **§1.2 (p. 4-5).** (A1) Σ ∪ Σ′ ⊇ S_∞ ∪ S_ram. (A2) the units ≡ 1 mod Σ′ have no torsion. M⁻ := M/(1 + c)M. For a prime p: (A3) Σ ≠ ∅; (A4) Σ ⊇ {v ∈ S_ram : v | p}; (A5) Σ′ ⊇ {v ∈ S_ram : v ∤ p}. Thm 1.2: Fitt_{ℤ_p[G]⁻}(∇^Σ_{Σ′}(H)_{p,−}) = (Θ_{Σ,Σ′}/2^t), t = #(S_∞ ∩ Σ′), with χ(Θ/2^t) = L_{Σ,Σ′}(χ⁻¹, 0)/2^t for odd χ.
- **Thm 2.4 (p. 8).** With S, T as in Thm 1.1: Θ^#_{S,T}/2^{n−1} ∈ Ann_{ℤ[G]⁻}((Cl^T(H)⁻)^∨), equivalently Θ_{S,T}/2^{n−1} ∈ Ann_{ℤ[G]⁻}(Cl^T(H)⁻). Proof: away from 2 from Dasgupta–Kakde; at 2 from Thm 1.2 with Σ = {w} ∪ {v ∈ S_ram : v | 2}.

**Is it used correctly (L9-ATTACK-2)?** Yes. I rechecked each step.

1. Hypotheses at every layer E_n = E(μ_{2^n}): E_n is CM and abelian over F. S = S_∞ ∪ {primes ramified in E} already contains the 2-adic primes (ζ₁₆ ∈ E) and is the ramification set of every E_n. T = {𝔮}, q ≥ 5 and unramified in E (the Opus repair is needed: 5, 7, 11 ramify in E). The threshold n + 1 = 3 depends on F only.
2. **p = 2 with 2 ramified in every layer.** No obstacle. Thm 2.4 has no hypothesis at 2. In its proof the ramified 2-adic primes go into Σ by (A4). The auxiliary-prime complication in DKSW's introduction concerns the opposite case, H/F unramified above 2. (A2) holds because 2-power roots of unity are not ≡ 1 modulo a prime above odd q, and q-power ones are excluded by q > n + 1 with 𝔮 unramified.
3. Annihilation, not a Fitting ideal, is what Thm 2.4 gives for the class group. The write-up uses only annihilation and supplies the generator count itself (Step 5). This mirrors the Lean small-prime lemma (`OddSha.lean` 571, annihilator to the power of a number of detecting points). Correct use.
4. M⁻ is the quotient by 1 + c, and oddness in Lean is z(cgc) = −z(g) with no sign from the coefficients (`SelmerModules.lean` 185). So an odd class factors through the quotient. Correct.
5. Step 3 matches `shaLocalSet` (SelmerModules 174-177): for e ≠ 0 the local set is the decomposition elements with trivial cyclotomic character, i.e. D_w ∩ G_{E_∞}. The restricted homomorphism is unramified everywhere and split above 2. The cocycle identity z(ghg⁻¹) = κ(g)^{−e}z(h) is right. The kernel of restriction has length ≤ v(2).
6. Step 2 (determinant, Cayley–Hamilton over Λ_E; rank [E:F]/2) and Step 4 (exactly the ψ with ψ(c) = (−1)^{e+1}; Euler factors at S and T nonzero for e ≥ 1) are right.

**Residual risks, none a misreading of DKSW.**
- The identity κ^{−e}ψ(Θ_∞) = L_{S,T}(ψ⁻¹, −e) at p = 2 is Deligne–Ribet, quoted from memory by the team and by all three reviewers. Nobody opened the paper.
- Thm 2.4 at 2 rests on DKSW Thm 1.2 and on their reference [12] (Ribet's lemma in the residually indistinguishable case).
- **Publication status:** the PDF shows only "arXiv:2310.16399v1 [math.NT] 25 Oct 2023"; no journal reference appears in it. The ℓ = 2 bound, and so the whole theorem, would rest on an unrefereed preprint as far as this source shows.
- Odd ℓ: Gambheera–Popescu is cited, not applied. Large ℓ needs a length bound whose generator count does not grow with ℓ; annihilation alone does not give it.

## Ported steps

| Step | Lean files | Status | Reason |
|---|---|---|---|
| Zero detection (criterion) | `New/Reduction/Zeros/Criterion.lean` | NEEDS WORK | Replacement sketched, correct; hand proof only |
| R3: zero-free twists | `Lib/Analytic/QuadraticTwist.lean` | NEEDS WORK (open) | Degree-2 zero density unwritten; nothing is detected without it |
| Prime sums, place counts | `New/Reduction/PrimeSums.lean` | PORTED (paper) | Normal subgroup + translation |
| Fields, places | `New/Reduction/Data/FieldsAndPlaces.lean`, `New/Derivatives/Field/*` | NEEDS WORK | Non-abelian Γ; O_E, different, roots of unity change |
| Tight frames (R1) | `New/Derivatives/.../ShortVectors.lean`, `TightFrames.lean` | NEEDS WORK | Proved only for H unramified at 2, 3; not audited here |
| Exceptional primes (R2) | `New/UpperBound/Divisibility/MarkedPrimes.lean`, `MarkOperator.lean` | NEEDS WORK | Team pass is tentative; HeckeEdges, LocalDivisibility unread |
| Admissible data | `New/Reduction/Data/Existence.lean`, `AdmissibleData.lean` | NEEDS WORK | Behrend set, level primes, sizes with disc(E) |
| Stably unramified (step 3) | `Lib/GaloisRep/Main/QuadraticStep.lean` | PORTED | μ₅₀₄₀ ⊂ E |
| Unitary groups, theta lifts, Siegel–Weil | `Lib/Adelic`, `Lib/Weil`, `Lib/SiegelWeil` | PORTED (headers only) | Stated for any CM E; proofs not read by anyone |
| Twisting theorem (step 10) | `New/Congruences/Selmer/*` | PORTED (headers only) | In-house, general CM E per headers; bodies unread |
| Odd Ш, e = 0 | `Lib/Cyclotomic/OddSha.lean` 317 | PORTED | General already |
| Odd Ш, e ≥ 1, ℓ = 2 | `Lib/Cyclotomic/OddSha.lean`, `Kolyvagin/*`, `Stickelberger.lean`, `Voronoi.lean` | BREAKS → paper proof | L9-ATTACK-2; conditional on DKSW Thm 2.4 and Deligne–Ribet |
| Odd Ш, e ≥ 1, odd ℓ | same | BREAKS → cited only | Gambheera–Popescu not written out |
| Denominator bound | `New/Congruences/FirstOrder/DenominatorBound.lean` 74-80, 352-359 | NEEDS WORK | Uses E ⊂ ℚ(μ_{q₁d}); unlisted by the team |
| Prime triangle | `New/Congruences/FirstOrder/TrianglePrimes.lean` 645 | NEEDS WORK | Same hypothesis; body unread |
| Local loss at ramified ℓ | `New/Congruences/LocalLoss/Basic.lean` 148-163, 279-288 | NEEDS WORK / may BREAK | Cyclotomic local structure; no case for primes of cond(H) |

## What would change this verdict

A written proof of R3; a read of the bodies of `LocalLoss/Basic.lean` and `TrianglePrimes.lean` with the new E; Deligne–Ribet checked at p = 2 and the odd-ℓ argument written; DRAFT §1 restated to include or exclude even characters with a reason.

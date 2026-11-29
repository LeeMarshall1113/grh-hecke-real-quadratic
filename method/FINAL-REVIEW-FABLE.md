# Final end-to-end review (Fable, hostile): interactions between the ported items

2026-11-28. Paper-level review of the assembled argument, against lsernau/grh-lean at commit
72fead102f66 (local read-only clone). Nothing compiled. Each item was already reviewed on its own;
this review only looks at what one item assumes and another changes. It was written independently of
docs/peer/CODEX-FINAL-REVIEW-2026-11-28.md, which I read afterwards; §6 says where I agree and
where I do not.

## Verdict: FIXABLE

I found **no broken identity and no step that forces a change of field, torus or idele**. The
assembled text does not yet prove Theorem B as stated, for three reasons, all repairable:

- Theorem B's hypothesis list ("R4, R5, R6 and U") omits most of what is actually unproved (G-1).
- Five statements that later items rely on are false or unproved as written in an earlier item,
  with an exact repair in each case (G-2 to G-6).
- Several notes still carry statements that a later note reversed (P-1 to P-6). A reader following
  PAPER §3 top to bottom hits contradictions.

Two of the "REOPENED" labels now in PAPER §3 look too strong to me: R3's step is valid as written
(§6, F5), and R1's false coprimality claim is not needed by either consumer (G-2).

## 1. Real gaps, each with its fix and size

**G-1. Theorem B assumes too little.** PAPER §1: "Assume items R4, R5, R6 and U". Also unproved,
and used: R7 D5 (primes in the level windows that are ≡ 1 mod (q₀d)^{2(s+6)} **and** split
completely in H̃, for all three of p₀, p₁, N; a new analytic statement over F whose citations are
"from memory"); R8 P1-P8; the o₀ redefinition; RB1 restatements R-a to R-d; RB2 repairs G1, G2,
SchurOrbit l.743/823/838, Packing l.216-345; R3 modulo Heath-Brown Thm 1; R1's Lemma A and CRT
step; Corollary B's size substitution (THEOREM-A §8 says no one has checked it).
*Fix:* state Theorem B as conditional on a numbered list of exact lemmas: (i) the split-prime
window theorem, (ii) the normalised sieve inequality in κ_gen, (iii) the twisted seesaw/period
interface, (iv) P ≤ x^{399} for the actual E. Size: half a page of statements, no new mathematics.

**G-2. R1 claims gcd(h, m₀q₁) = 1; only gcd(h, m₀q′) = 1 is proved** (R1-PROOF l.134,
R1-S-PRIME l.70). h = m₀q′X + Tr(β̄^Jγ), and for a prime p | q₀′ with p ∤ m₀q′ the first term is
not 0 mod p, so h mod p is not controlled. In the source the first term was q₁·(…), which is why
`h.Coprime (P.q₁ s)` held.
*But neither consumer needs the stronger claim.* I checked both in the Lean:
- `exists_isTightFrame_of_coprime` (ShortVectors l.584) is the coin problem with the two lengths.
  With 𝒰 of length m₀q′ it needs gcd(h, m₀q′) = 1. Holds.
- `exists_coprime_isTightFrame_sq` (StandardDataProducts l.217) needs, for each prime p, one tight
  frame of length prime to p. Change the case split from `p ∣ q₁` to `p ∣ m₀q′`: if p | m₀q′ use the
  h-frame (p ∤ h), otherwise use 𝒰 (p ∤ m₀q′). Both frames lie in 𝔞₀.
*Fix:* correct the claim to gcd(h, m₀q′) = 1 and change one case split. About 10 Lean lines. The
repair proposed in PAPER (repeat the base frame q₀′ times) also works but is not needed.

**G-3. `q₁_mul_alpha_mem` (WeilData l.326) is false for the new α and appears in no note.**
α = diag_{w|β}(g₀/P′(ζ′)) with g₀ in an inverse different, so q₁α is integral only after
multiplying by δ. Five consumers: Cases l.180, Divisibility l.148, TightFrames l.360,
SpanningForms l.123, ProductsSpan l.139. R4, R5 and R1-S-PRIME never mention the lemma (grep).
*Fix:* δq₁α ∈ Ô; carry the constant δ through the five consumers. δ is fixed before x, so every
size bound moves by a constant that `constantBound` absorbs. About 40 lines; the two size
consumers (Divisibility, SpanningForms) need a re-read.

**G-4. The support of δ is stipulated, not proved, and three items depend on it.** RB1F §3 needs
rad δ | (d+1)/4 for: w̄ ≠ w on supp 𝔞, hence τ̄ = τ (RB1E, filling side); disjointness of supp τ
from the non-split primes of LocalDivisibility; d ∤ δ. R1-S-PRIME defines δ only as "a constant of
E₀". RB1G-DELTA-N.md does not exist, so this was never checked separately.
*Fix:* define δ := N(disc(E_fix/K)) with E_fix = H̃·K(ζ_{q₀′}). E_fix/K is unramified outside q₀
by (A0), so rad δ | q₀, and every prime of q₀ divides (d+1)/4 (q₀/2 | d+1 and 16 | q₀). Also δ clears 𝔇⁻¹ by transitivity. One paragraph. Then add
log δ to `constantBound`.

**G-5. Sieve normalisation: RB2's main-term paragraph and G1 are not one identity yet.**
RB2E shows `prod_abs_realM` is false for realM′ and that the b^{3kf} slack does not absorb
N𝔞^{ck}. The repair (cancel the finite factor a^{−e} before bounding, at exponent 2w+1 for the
Poisson caller and 2w for the distinct-last-entries caller of `boundsDecay_prod`) is exact, but no
note writes both sides of `sieve_constant_le` in κ_gen in one display. Until that is written, "every
N𝔞 factor cancels exactly" is a claim about pieces, not about the inequality.
*Fix:* one page: A = N𝔞, w_i = ϱ−i, r′ = A^{−L}r, both sides of `sieve_constant_le`. Needs the new
`IsAdmissible` field 1 ≤ κ_gen (true: §3).

**G-6. One hypothesis on q₀, not three.** (A0) asks rad disc(H̃) | q₀. (★) asks cond(M) | q₀. D5's
no-exceptional-zero argument and R8 P7 need the *conductor* of H̃(ζ_{q₀})/F, with exponents, to
divide a power structure of q₀d; R5 asks q₀ ≥ C(H̃). These are compatible because q₀ = 18480·q is
free, but they are stated in four files with different strengths, and q₀ must be fixed **before**
d (R3 chooses d in a class mod q₀; Θ = characters of Gal(L₀/F) depends on q₀).
*Fix:* a single standing hypothesis (cond(H̃ ∩ ℚ^{ab}) | q₀, 𝔣(H̃/F) | q₀^∞ with rad disc(H̃) | q₀,
q₀ ≥ C(H̃)), and the order χ → H̃ → q₀ → (ρ, β, H) → d → s, x, b stated once. Half a page.

## 2. Presentation fixes (stale statements a later item reversed)

- **P-1.** RP-ROUTE-B §0 and row 8: "supp 𝔞 above q₀", "T ∩ supp 𝔞 = ∅". Reversed by RB1E §6.3,
  RB1F, RB2: T ⊇ supp 𝔞 is forced, and supp 𝔞 always contains the places above 3.
- **P-2.** RP-ROUTE-B gives κ_eff = κ′·ν; RB2 corrects to κ′/ν = κ_gen.
- **P-3.** RB1C "arbitrary τ, split weights" against RB1E "τ̄ = τ on the filling side". RB1C §2.3's
  coordinate formula has the exponent reversed (second Codex RB1 review); used nowhere.
  RB1-SEESAW §3.3 and §3.6 are withdrawn but still in the file.
- **P-4.** E₀ means H·K(ζ_{q₀′}) in R1, R1-S-PRIME, R4 and H̃·K(ζ_{q₀}) in R6, R7, R8, O0. δ and
  E₁ = E₀ ∩ C′ belong to the first. R1 also writes H where the Galois closure H̃ is needed.
- **P-5.** R7 D9 "keep o₀ on π_{q₀}" is superseded by R8 P8 / O0 C1. R5 C3 says Siegel–Walfisz
  where R7 uses a Newman contour. RB2-SIEVE §5.4 misidentifies m (RB2E corrects).
- **P-6.** PAPER §3 row "(P) via Route B" still says b^22.02; see §3.

## 3. The margin, recomputed (item 4)

From AdmissibleData l.40-125: 10¹²·constantBound ≤ log log b; 100·log log b ≤ log x;
10⁶·log x ≤ log x₁; 10⁶·log x₁ ≤ log b. So log x ≤ 10⁻¹² log b and constants are ≤ (log b)^{10⁻¹²}.

- κ′ = M·m√d/2π with M ≤ b²² (Setup l.495-520) and m√d = ν·rd_E ≤ √3·δ·rd_E.
- rd_E·(const) ≤ x¹² up to e^{constantBound} (ChosenPlaces l.350-440). The new constants h = [H̃:ℚ],
  disc(H̃), δ, C(H̃) are fixed before x; they enter as additive terms in `constantBound`.
- Hence log κ′ ≤ (22 + 12·10⁻¹² + o(1))·log b. **κ′ ≤ b^{22.00000000002} < b²³.** The quoted
  b^22.02 (and Codex's b^22.01) are loose but true.
- κ_gen = M·rd_E/2π ≥ b²⁰/2π ≥ 1. ν = N𝔞^{1/2f} ∈ [√3, √3·δ], since N𝔞 = 3^f·(δ-part) and 𝔞 is
  integral. So 1 ≤ κ_gen ≤ κ′ ≤ b²³ and every monotone use of κ ≥ 1 survives.
- The margin b^{0.99999…} is per factor. It is irrelevant at the k-th-power sites: there only the
  exact cancellation of G-5 works. No crude bound may be substituted.
- N-window: `logLevelMin` (AdmissibleData) is written with M·rd_E/2π = κ_gen, and
  `mainSecondMoment`, `identitySecondMoment` (Setup l.477, 491) and FrameMass do not see ϖ. So the
  window for N is unchanged by Route B. The datum b equals the filling b by `rfl`
  (FillingAdmissible l.735), which closes RB2E's "not verified" point.
- supp 𝔞 against the level: p_i ≥ b¹⁰ > m and N ≥ b¹⁰¹, so M and N are prime to supp 𝔞.

## 4. Interactions checked and found consistent

1. **deltaE / different / self-duality (item 1).** All 18 `deltaE` files and every use of
   `span_deltaE` or the product formula (ChosenPlaces 400/435, WeilData 541, FillingData 499,
   EnergyEstimate 208, GlobalSieve 782-786, Box 156, BesselLevelStructure 585, FrameMass 208, Setup
   111/247, EdgePairEvaluation 1152, LevelIdeles 95-97) are accounted for in the Route B notes. The
   one that fails is `prod_abs_realM` (G-5). Liouville-type sites (`one_le_prod_norm_Φ`:
   SchurOrbit 737, Size 534, Frequencies 213; `isIntegral_frameProducts`: GlobalToLocal 178,
   FramesOverLattice, Packing 315) are each listed in RB2. Frequencies is generic in the denominator
   and is covered once G1 pulls a^{−e} out.
2. **Frobenius fix against R1 and R7 (item 2).** The frames use only E = E₀(ζ′) and left
   multiplication; they do not see g_p. R7's Data sums are ι_p-free because N₀ is central (I
   rechecked that argument). I did not recheck R8 P5 at even exponents; Codex reports it false
   there and the source lemma is odd-only. Accept its fix (u(p^e) = c·φ_p^e, odd e at inert primes).
3. **Ideal-normalised norms (item 3).** G2's weight ϱ(ϱ+1) matches the termDiscNorm′ under which
   pairingBoundConst is exact. R1-S-PRIME's missing lower bound for |τ(P′/g_s)| is not needed
   (R4 §2). R5 predates Route B, but its sites lie on the vacuum side, where 𝔞 does not enter
   (α keeps |α|² = N𝔇).
4. **Theorem A inputs (item 6).** DKSW Thm 2.4 is applied to H = E(μ_{2^k})/F with fixed S ∋ 2,
   fixed T of two odd residue characteristics: exactly its hypotheses; only annihilation of
   Cl^T(H)_− is used. GP Thm 7.16 is applied to E/E⁺, p odd, m ≥ 2, S ⊇ S_ram ∪ S_∞: exactly its
   hypotheses; Prop 7.17(2) is avoided. In the application E/F is abelian (compositum of H̃, FK,
   F(ζ)) although Gal(E/K) is not, and i ∈ E. Smoothing primes must avoid q₁d·disc; available.
5. **Zero detection scope.** L(s,χ) divides ζ_{L₀}; for totally even χ, H̃ is totally real and
   L₀ = H̃(ζ_{q₀}) is CM. R3 needs every β > 1/2 and gets it. Mixed-signature χ is correctly excluded.

## 5. Residual risks that are not interaction gaps

- DKSW is an unrefereed arXiv v1; GP's proof was not read; Heath-Brown Thm 1 was checked only
  through a secondary source.
- R7 D5 is the one new analytic theorem beyond R3. The modulus (q₀d)^{2(s+6)} is x^{O(1)} against
  b ≥ x^{10¹²}, the same regime as the source, but the proof over F is not written.
- No Lean build: silent `CommGroup (P.Φ s)` uses in simp/grind cannot be excluded on paper.
- Unread proof bodies remain (listed in RB1C, RB1F, RB2-SIEVE §0).

## 6. Against the Codex final review

- **F1 (R1 coprimality).** Agree the claim is false as written; disagree that it reopens R1. See G-2.
- **F5 (R3, "dropping d ∤ k inside an absolute square").** R3 §4 step 2 applies Cauchy–Schwarz over
  k *first* and then extends the sum of the non-negative terms k|S_k(d)|² to all k. That is valid:
  |Σ_{d∤k} S_k|² ≤ (Σ 1/k)·Σ_{d∤k} k|S_k|² ≤ (Σ 1/k)·Σ_k k|S_k|². The sentence should be reworded,
  and the sum over e ∈ {0,1} written out. Not a gap. Codex's second point (keep both cutoff
  remainders in `totalRemainder_eq`) concerns ZERO-DETECTION and I did not recheck it.
- Items 1 (α denominator, δ), 2 (one normalisation), 3 (parameter order, three primes) agree with
  G-3, G-4, G-5, G-6. Item 4 (partner definition): accepted, not rechecked.

## 7. What I read

**In full:** PAPER.md; THEOREM-A.md; THEOREM-A-CITATIONS.md; RP-ROUTE-B; RP-PRINCIPAL-DIFFERENT;
R4-WEILDATA; RB1-SEESAW; RB1C-FRAMES; RB1D-SCALARS; RB1E-RESIDUAL; RB1F-FILLING; RB2-SIEVE;
RB2E-COVOLUME; R5-UNLISTED-USES; ASSEMBLY-MEMO; N1-REVIEW; R8-PRIME-DECOMPOSITION;
R7-REDUCTION-DATA; O0-SWEEP; R1-PROOF; R1-S-PRIME; ZERO-DETECTION; MISREADING-AUDIT;
R6-F-IN-CYCLOTOMIC; R3-ZERO-DENSITY; CODEX-FINAL-REVIEW; CODEX-RB1-REVIEW-2.

**Lean, read in part:** Setup l.80-100, 223, 477-520; FillingAdmissible l.735-770; AdmissibleData
l.40-125; ChosenPlaces l.350-440; FrameMass l.60-215; StandardDataProducts l.150-260, 360-380;
ShortVectors l.500-520, 580-600; Frequencies l.195-262; GlobalToLocal l.165-180;
PrimeDecomposition l.670-700. Grep only: `deltaE`, `span_deltaE`, `q₁_mul_alpha_mem`,
`isIntegral_frameProducts`, `one_le_prod_norm_Φ`, `boundedNonzeroIntegers`.

**Not read:** EXTENSION-STAGE1; R2-CHECK; R3-REVIEW; L9-ATTACK-2; L9-ODD-ELL; the L9 reviews;
CODEX-RB1-REVIEW (first), CODEX-THEOREM-A-REVIEW, CODEX-R1-REVIEW; Existence.lean (prime windows);
BoundAttained constants with h; the five consumers of `q₁_mul_alpha_mem`; DKSW, GP, DR and
Heath-Brown themselves (I relied on THEOREM-A-CITATIONS for their statements).
RB1G-DELTA-N.md does not exist.

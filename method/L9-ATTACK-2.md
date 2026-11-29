# L9 attack 2 (after an internal decision: paper first, no formalisability restriction)

## Verdict: PROVED at ℓ = 2, conditional on two cited theorems; needs hostile review

L9 at ℓ = 2 follows from

- **DKSW Thm 2.4** (arXiv 2310.16399): Θ_{S,T}(H/F) annihilates Cl^T(H)^- over ℤ[G]^-, prime 2
  included, for H/F abelian CM over totally real F;
- **Deligne–Ribet** integrality and interpolation for the T-smoothed L-values of F;

plus a short Iwasawa twisting argument written out below. No K-theory, no Quillen–Lichtenbaum, no
main conjecture, no μ = 0, no ETNC. The annihilator is a product of L-values L_{S,T}(ψ, −e), whose
size the functional equation bounds. Result: log X₂ ≤ poly(d, t, log N), far below x^2000.

Status of my own checking: I read Thm 2.4 and its hypotheses in the DKSW text. The twisting
argument is mine and has had no second reader. The Deligne–Ribet statements are quoted from
memory (theorem numbers to be confirmed). DKSW is, as far as I checked, an arXiv preprint.

The project lead's reading is right: DKSW and DKS (2312.09849, Theorem 1) are weight 0 only, and
neither states a Tate-twisted consequence. DKS say only that ETNC "should imply" the main
conjecture at 2 and that no proof is in the literature. But weight 0 at every layer of the
cyclotomic ℤ₂-tower is enough for a crude bound, as follows.

## Argument

**Setup.** F real quadratic, E/F abelian CM, ζ₁₆ ∈ E (since 16 | q₀). E_n = E(μ_{2^n}),
E_∞ = ∪E_n, G_∞ = Gal(E_∞/F) (abelian), Γ = Gal(E_∞/E) ≅ 1+16ℤ₂ (procyclic),
Λ_E = ℤ₂[[Γ]], Λ^- = ℤ₂[[G_∞]]/(1+c). κ is the cyclotomic character.
S = {∞, primes of F ramified in E} (this contains the 2-adic primes and all primes ramified in
any E_n). T = {𝔮}, one prime of residue characteristic q ≥ 5, q ∤ cond(E), q ≤ poly. Then T
satisfies the Deligne–Ribet condition of DKSW Thm 1.1 for every E_n/F.

**Step 1 (annihilator in the tower).** By Thm 2.4, Θ_n := Θ_{S,T}(E_n/F) kills
Cl^T(E_n)/(1+c). The Θ_n are norm-compatible (S, T fixed, S ⊇ ramification), so
Θ_∞ = lim Θ_n ∈ ℤ₂[[G_∞]] kills lim (Cl^T(E_n)⊗ℤ₂)/(1+c). This surjects onto X/(1+c), where
X = lim Cl(E_n)⊗ℤ₂ = Gal(L_∞/E_∞), L_∞ the maximal unramified abelian pro-2 extension of E_∞.
Hence Θ_∞ kills X'^- := X'/(1+c), X' the quotient of X split at all places above 2.

**Step 2 (descend the annihilator to Λ_E).** Λ^- is free over Λ_E of rank [E:F]/2 (cosets of
⟨c⟩×Γ in G_∞). Put θ_E = det_{Λ_E}(Θ_∞ | Λ^-). By Cayley–Hamilton θ_E ∈ Θ_∞Λ^-, so θ_E kills X'^-.

**Step 3 (restrict a cocycle).** Let z ∈ shaOdd 2 E O e n, e ≥ 1.
- z|G_{E_∞} is a homomorphism to O/2^n (the twist is trivial there), unramified outside 2, and
  zero on D_w ∩ G_{E_∞} for w | 2 (that is the local set: decomposition elements with κ = 1). So
  it factors through X'. Oddness, z(chc) = −z(h), makes it factor through X'^-.
- The cocycle rule gives z(ghg⁻¹) = κ(g)^{−e} z(h) for g ∈ G_E, h ∈ G_{E_∞}. So
  φ = z|X'^- lies in Hom_{Λ_E}(X'^-, (O/2^n)(−e)), and 0 = φ(θ_E x) = a_e·φ(x) with
  a_e := κ^{−e}(θ_E) ∈ ℤ₂.
- Kernel of restriction: cocycles of Γ, determined by z(γ) for a generator γ. Gal(E_∞/E⁺) is
  abelian, so cγc = γ and oddness gives 2z(γ) = 0. Kernel length ≤ v_O(2).

**Step 4 (identify a_e).** Λ^- ⊗_{Λ_E, κ^{−e}} ℚ₂ ≅ ℚ₂[Gal(E/F)]/(1+(−1)^e c) via g ↦ κ(g)^e g,
which is semisimple. So

  a_e = ∏_ψ (κ^{−e}ψ)(Θ_∞) = ∏_ψ L_{S,T}(ψ⁻¹, −e),

over characters ψ of Gal(E/F) with ψ(c) = (−1)^{e+1}. The second equality is Deligne–Ribet:
the Θ_n are the finite-level images of a ℤ₂-valued measure on G_∞ whose integral against
ψ⁻¹κ^e is (1 − ψ⁻¹(𝔮)N𝔮^{e+1}) L_S(ψ⁻¹, −e). Convention check: DKSW (3) gives
χ(Θ) = L_{S,T}(χ⁻¹, 0), so κ^{−e}ψ lands at s = −e, not s = +e. Since E is CM, c is the complex
conjugation at both real places, so each ψ is totally odd (e even) or totally even (e odd). That
is exactly the parity for which L(ψ⁻¹, −e) ≠ 0; the Euler factors at S and T are non-zero for
e ≥ 1. So a_e is a non-zero rational number (the set of ψ is Galois-stable).

**Step 5 (count generators).** X_Γ is a subgroup of Gal(L'/E), L' abelian pro-2 over E and
unramified outside 2. So the number g of Λ_E-generators of X'^- (Nakayama; Λ_E is local) satisfies
g ≤ rk₂ Cl(E) + Σ_{v|2} dim U_v/U_v² ≤ log₂ h_E + 3d.

**Step 6 (length).** φ is determined by g values in the a_e-torsion of O/2^n, each of length
≤ v_O(a_e). So for all n, O:

  length_O(shaOdd 2 E O e n) ≤ v_O(2) + g·v_O(a_e).

**Step 7 (size).** w_{e+1}(E)·L_S(ψ⁻¹, −e) is an algebraic integer (Deligne–Ribet), so
A_e := a_e·w_{e+1}(E)^{d/2} is a non-zero integer with v₂(A_e) ≥ v₂(a_e). By the functional
equation |L(ψ, −e)| ≤ ζ(1+e)²·(D_F·N𝔣_ψ)^{1/2+e}·(e!/(2π)^{e})², and the S, T factors add
O(e·log(N q)) per character; log w_{e+1}(E) ≤ poly(d, e). Hence log A_e ≤ C·d·e·log(e N q) + poly.
Take

  X₂ = 2·∏_{0<e<t} A_e^g,  log X₂ ≤ t·(log₂ h_E + 3d)·max_e log A_e ≤ x^100, say.

The X of L9 is X₂ times the odd-ℓ integer (Gambheera–Popescu Thm 7.16) times h_E for e = 0. ∎

## Remarks

- **Uniformity in n comes for free**, so the Poitou–Tate / Kahn step in the earlier "KNOWN" bound
  is not needed for ℓ = 2.
- **The same argument works at any small ℓ** (DKSW covers all primes), with g_ℓ ≤ log_ℓ h(E(μ_ℓ)) + O(dℓ).
  That grows with ℓ, so keep Gambheera–Popescu for large ℓ. It gives an independent check at
  small odd ℓ.
- **Lead 1 (Rognes–Weibel, Kolster appendix), not verified.** From memory it gives 2-adic
  Lichtenbaum for totally real *abelian* fields via Wiles; E⁺ here is not abelian over ℚ. Not needed:
  shaOdd is Galois-cohomological, so no K-theory comparison enters.
- **Lead 2 (2-adic main conjecture over F), not needed.** Only annihilation is used, not a
  characteristic ideal. I found no proof in print; DKS call it expected.
- **Lean side note.** NOT LEAN-FEASIBLE: Thm 2.4 is Hilbert modular forms and Ribet's method.
  Steps 2–6 are elementary and would formalise. Section 1 of L9-ATTACK-1.md (quantifier order: no
  escape) stands.

## Sources

- Dasgupta–Kakde–Silliman–Wang, arXiv 2310.16399: Thm 1.1 (hypotheses on S, T), Thm 2.4
  (Θ_{S,T}/2^{n−1} ∈ Ann_{ℤ[G]^-}(Cl^T(H)^-)); read in the text.
- Dasgupta–Kakde–Silliman, arXiv 2312.09849: Theorem 1 (weight 0), §1.1 ("should imply"); read.
- Deligne–Ribet, Invent. Math. 59 (1980): integrality of w_k·ζ(σ, 1−k) and the 𝔠-smoothed
  congruences giving the measure. Quoted from memory; I believe Thm 0.4 and (0.5). Confirm.
- Gambheera–Popescu, arXiv 2303.13603, Thm 7.16 (odd ℓ), as in the brief.

## What remains uncertain (targets for hostile review)

1. Deligne–Ribet at p = 2: that the T = {𝔮}-smoothed Stickelberger elements are exactly the
   finite-level projections of the measure, with the normalisation in Step 4. Standard, but the
   whole bound rests on the specialisation landing at s = −e. Check against Greither–Popescu or
   Gambheera–Popescu §7, who use the same twist for odd p.
2. The meaning of Cl^T(H)^- in DKSW at 2 (I assumed ⊗ℤ[G]^-, i.e. the quotient by 1+c), and that
   one prime 𝔮 with q ≥ 5 meets their T-hypothesis for every layer.
3. Step 3 against the exact Lean definition of `shaLocalSet` and of oddness (read from OddSha.lean
   comments and `apply_eq_zero_of_toAlgAut_eq_conj`, not from the definition file).
4. Step 5: the inequality is crude and I did not optimise or double-check the local unit count.
5. Step 7 constants are schematic; only polynomial size is claimed.
6. Publication status of DKSW; the paper will rest on it.

## Hostile review 1: Codex (~9:20 pm EST 11-28), verdict FIXABLE (docs/peer/CODEX-L9-REVIEW-2026-11-28.md)

Fixes adopted:
- **Step 4:** the specialisation map is g ↦ κ(g)^{−e}·ḡ (the displayed map had a sign slip). The eigencharacters κ^{−e}ψ with ψ(c) = (−1)^{e+1} are unchanged. Deligne–Ribet (0.5) with μ_{c,k} = 𝒩^{k−1}μ_{c,1} gives k = e+1, so s = −e, and the smoothing factor is 1 − ψ⁻¹(𝔮)N𝔮^{e+1}. The conclusion stands.
- **Step 7:** drop the w_{e+1}-integrality claim. Take T-sets from two fixed odd smoothing primes of distinct residue characteristics. For each p, apply Deligne–Ribet with the prime away from p, then restore the other factor. The Euler factors from adjoining p to S are p-adic units for e > 0. So a_e is a non-zero rational integer, and X₂ uses |a_e|, bounded by the functional equation.
- Confirmed by Codex:
  - DKSW §1.2 defines M_− = M/(1+c)M.
  - Thm 2.4 even gives annihilation by Θ/2^{[F:ℚ]−1}.
  - The T-threshold depends only on [F:ℚ], so it is uniform in the tower.
  - Θ_n are compatible under group-ring projection, and the inverse-limit surjections hold.
  - Step 3 matches the Lean local set exactly.
  - Step 5 needs no total ramification (X_Γ is a direct summand).
- Open: the final substitution with the actual x (Codex did not check it), and the fresh hostile reviewer (running).

## Hostile reviews 2 and 3 (11-28, ~4:40 pm EST): both pass

- **Opus (L9-REVIEW-HOSTILE.md):** no fatal error. Read DKSW: M_- = M/(1+c)M; Thm 2.4 (9) kills Cl^T(H)_-; normalisation χ(Θ) = L_{S,T}(χ⁻¹,0) from (3), (4), (11); no 2-unramified hypothesis; arXiv-only v1 (25 Oct 2023), no journal ref found. Lean: `tateTwist` = κ^{−e} (Lib/GaloisRep/Main/SelmerModules.lean), cocycle rule z(gh) = z(g) + ρ(g)z(h), oddness z(cgc) = −z(g). Step 3 holds, s = −e. Repairs:
  - T condition: q ∤ w(E)·cond(E). "q ≥ 5" alone is wrong, because μ₅, μ₇ ⊂ E.
  - Θ_∞ ∈ lim ℤ₂[G_n]_−.
  - d := [E:ℚ].
  - Step 7: smoothed Deligne–Ribet values lie in ℤ[1/q], so take A_e = q^M·a_e.
- **Fable (L9-REVIEW-FABLE.md), sources = this write-up + DKSW only:** CORRECT, conditional. All flagged points check out, and the determinant specialises to exactly [E:F]/2 L-values. Its residual risk (an extra (−1)^e in oddness) is RESOLVED by the coordinator from TateTwistCocycles.lean: odd classes "change sign under conjGal", conjGal g = cgc is an automorphism of G_E, and c does not act on the coefficients. Minor repairs: cite DKSW (4) for the convention; w-exponent ≥ [E:F]/2; q unramified in E.
- **Not checked by any reviewer:** Deligne–Ribet's theorem numbers and their p = 2 statement; DKSW's proof internals; odd-ℓ input (Gambheera–Popescu); the e = 0 lemma for E outside ℚ(μ_N) (the class number bound; expected general).
- **L9 at ℓ = 2: all 3 hostile reviews pass with minor repairs.** The comfort bar still needs the misreading audit.

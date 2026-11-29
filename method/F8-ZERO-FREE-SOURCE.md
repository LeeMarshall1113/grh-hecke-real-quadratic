# F8: a checkable source for the Hecke zero-free region in F7 §1.3

Purpose: close the "Remaining analytic input (open)" bullet of F7-PRIMES-CONDUCTOR.md §1.3.
The input (Z) is: for a fixed field F and finite-order Hecke characters λ of F, L(s,λ) ≠ 0 near
s = 1 in a region of width ≍ c_F / log N𝔣_λ, except possibly one simple real zero for real λ. The
consequence F7 uses is: for non-real λ with Q ≤ X^{2A}, L(s,λ) ≠ 0 and |L′/L(s,λ)| ≤ X on
|s−1| ≤ 1/X.

Status labels: **VERIFIED** means I read the statement on arXiv (ar5iv HTML) this session.
**RECALLED** means I did not read it.

## 1. Primary citation (VERIFIED)

A. Zaman, *Explicit estimates for the zeros of Hecke L-functions*, J. Number Theory 162 (2016)
312–375; arXiv:1502.05679 (v4). The journal reference is as listed on the arXiv abstract page.

**Theorem 1.1** (read on ar5iv; I checked the wording, the layout below is mine). Let K be a number
field, 𝔮 an integral ideal and r ≥ 1 an integer, and suppose d_K (N𝔮) n_K^{n_K} is sufficiently
large. Then the product ∏_{χ mod 𝔮, ord χ ≥ r} L(s,χ) has **at most 1 zero, counting
multiplicity**, in

  σ ≥ 1 − c / (log d_K + ¾ log N𝔮 + n_K ν(n_K)),  |t| ≤ 1,

where c = 0.0875 for r = 1. If this exceptional zero ρ₁ exists, then **ρ₁ and its character χ₁ are
both real**. Here "Hecke character mod 𝔮" means a character of the narrow ray class group
I(𝔮)/P_𝔮 (paper, §1). ν is a fixed increasing function with ν ≥ 4 and ν(x) ≫ log(x+4).

How it meets F7's requirements:

- **It is about Hecke characters of the fixed field, not the Dedekind zeta of the big field.**
  Take K = F. The λ of G_Q = Gal(H̃(μ_Q)/F) are, by class field theory, characters of a narrow ray
  class group of F mod 𝔮_Q := 𝔣(H̃/F)·Q. That modulus works because the conductor of F(μ_Q)/F
  divides Q·∞, and the narrow group already allows the infinite places. So
  N𝔮_Q ≤ N𝔣(H̃/F)·Q², and the denominator is ≤ (3/2)log Q + O_F(1) ≤ 3A log X + O_F(1). This is
  the conductor-uniform shape F7 needs. A region in log d_L with L = H̃(μ_Q) would be too weak, but
  this is not that.
- **Only real characters can have an exceptional zero.** The theorem says so explicitly. It is
  also stronger than F7 needs: there is at most one exceptional zero among all χ mod 𝔮_Q together.
- **Primitivity.** The theorem is stated for χ mod 𝔮 and does not require χ to be primitive. An
  imprimitive L differs from its primitive one only by finitely many factors
  (1 − χ(𝔭)N𝔭^{−s}), which have no zeros in σ > 0. So nothing changes near s = 1.
- **The theorem only covers |t| ≤ 1.** That is enough here, since F7 only needs |s−1| ≤ 1/X.
- **"Sufficiently large."** K = F is fixed and N𝔮_Q → ∞ with Q, so this holds for all large Q.
  The finitely many smaller moduli give finitely many λ. Each non-real one has L(1,λ) ≠ 0, so each
  gets a fixed disc, as F7 does for the real λ at l.150.
- **The constant is effective.** No Siegel ineffectivity enters for the non-real λ.

Prior sources, as Zaman's introduction describes them (VERIFIED that he cites them; their own
statements are RECALLED):

- Fogels [Fog62] studied the analytic properties of Hecke L-functions; this is the classical
  non-explicit region.
- Ahn–Kwon [AK14] give explicit regions for Hecke L-functions.
- Kadiri [Kad12] treats ζ_K.
- LMO79 and Weiss [Wei83] give non-explicit K-uniform results.

I did not read Fogels, Weiss, LMO or Iwaniec–Kowalski Thm 5.35 themselves.

## 2. Zero count and explicit formula (VERIFIED)

J. Thorner, A. Zaman, *Explicit results on the distribution of zeros of Hecke L-functions*,
arXiv:1510.08086. I did not see a journal reference in what I read.

- **Lemma 2.5.** Let χ be a Hecke character and s = σ+it with σ > 1, and let 0 < r ≤ 1. Then the
  number of zeros ρ with 0 < β < 1 and |s−ρ| ≤ r is at most
  {4 log D_K + 2 log N𝔣_χ + 2n_K log(|t|+3) + 2n_K + 4 + 4δ(χ)}·r + 4 + 4δ(χ).
  For fixed K this is O(log(N𝔣_χ(|t|+3))). This is the count F7 attributes to IK Prop 5.7.
- **Explicit formula.** Lemma 2.2 of Zaman 2016 (above) is the full Hadamard partial-fraction
  formula for −L′/L(s,χ), χ primitive. Thorner–Zaman's Lemma 2.1 cites Theorem 5.6 and Proposition
  5.7 of their reference [15]. I believe [15] is Iwaniec–Kowalski, but I did not see their
  bibliography (RECALLED).
- **Local form (RECALLED, from IK Prop 5.7(3)).** −L′/L(s,χ) = −Σ_{|s−ρ|<1} 1/(s−ρ) + O(log 𝔮(χ,s))
  in the critical-strip range. It follows from Lemma 2.2 plus the zero count by the standard
  Davenport Ch. 15 argument.

## 3. Check of the F7 §1.3 derivation: it holds

Let λ be non-real, |s−1| ≤ 1/X and ℒ := log d_F + ¾ log N𝔮_Q + 2ν(2) ≤ 3A log X + O(1).

1. **No zero in the disc.** By §1, no zero ρ of L(s,λ) has β ≥ 1 − c/ℒ and |γ| ≤ 1. Since
   1/X < c/(2ℒ) for large X, L(s,λ) ≠ 0 on the disc.
2. **Bound on L′/L.** Use the local formula. A zero with |s−ρ| < 1 and |γ| ≤ 1 has
   |s−ρ| ≥ c/ℒ − 1/X ≥ c/(2ℒ). A zero with |γ| > 1 has |s−ρ| ≥ |γ| − 1/X ≥ 1 − 1/X; these lie
   outside Zaman's rectangle but are harmless.
3. **Counting them.** Apply Lemma 2.5 at s′ = 1 + 1/X + it with r = 1. Every ρ with |s−ρ| < 1 − 2/X
   lies in that disc. The thin shell 1 − 2/X ≤ |s−ρ| < 1 also contributes O(ℒ), by the same lemma
   at a second centre. So there are O(ℒ) zeros.
4. **Conclusion.** |L′/L(s,λ)| ≪ ℒ·(2ℒ/c) + ℒ ≪ (A log X)² ≤ X for X large. This is F7's claim,
   with the constant depending only on F and A.

**Verdict.** (Z) is now sourced and VERIFIED for Hecke characters of the fixed field, in the |t| ≤ 1
form that is all F7 needs: Zaman 2016 Thm 1.1, with the exceptional zero real and of a real χ. The
zero count is VERIFIED (Thorner–Zaman Lemma 2.5). The local partial-fraction formula is the one
RECALLED step, but it is textbook (IK Prop 5.7; Davenport Ch. 15). With these, F7 §1.3's open
analytic item closes.

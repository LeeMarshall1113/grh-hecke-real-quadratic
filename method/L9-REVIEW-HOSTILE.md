# L9 attack 2: hostile review (ℓ = 2 via DKSW Thm 2.4)

## Verdict: CORRECT, conditional on DKSW Thm 2.4 and Deligne–Ribet, with four small repairs. No fatal error found.

I tried to break the argument at the points listed and did not find a fatal step. The twist sign
is right, and the specialisation lands at s = −e, where the L-values are algebraic and non-zero.
The minus part in DKSW is the quotient by (1+c), which is what Step 1 needs. The descent needs no
control theorem, because only an upper bound is used. The repairs (R1–R4) are wording and citation
fixes.

## 1. DKSW statements (arXiv 2310.16399, HTML read 2026-11-28)

- §1.2: "Z[G]_- = Z[G]/(1+c)" and "M_- = M ⊗_{Z[G]} Z[G]_- = M/(1+c)M". So Cl^T(H)_- is the
  **quotient by 1+c**, not the (1−c)-image or the kernel of 1+c. This is the strong form that
  Step 1 needs: lim Cl^T(E_n)_- maps onto X/(1+c).
- Thm 2.4, (9): "Θ_{S,T}/2^{n−1} ∈ Ann_{Z[G]_-}(Cl^T(H)_-)". The form (8) uses Θ^# on the
  Pontryagin dual, and the paper says the two are equivalent. So the element that kills the class
  group itself is Θ, **not Θ^#**. With Θ^# the specialisation would move to s = +e, so this was the
  point to check, and it is fine. Here n = [F:Q] = 2, so even Θ/2 kills it. Using Θ is weaker and
  is fine.
- Normalisation: (4) gives χ(Θ/2^t) = L(χ^{-1},0)/2^t, and (3) in Thm 1.1 gives
  Σ χ(σ) ord_{σ^{-1}𝔓}(u) = L_{S,T}(χ,0). Applying (11) to (3) gives χ(Θ) = L_{S,T}(χ^{-1},0), as
  claimed. Cross-check: with this convention the classical case is Stickelberger's θ = Σ{a/m}σ_a^{-1}
  killing Cl, and the eigenspace A(ω^{1−k}) is killed by B_{1,ω^{k−1}} ~ B_k/k (Herbrand). That
  matches Step 4 with κ^{−e}, k = e+1.
- Hypotheses: S ⊇ S_∞ ∪ S_ram, and S ∩ T = ∅. T must satisfy "two primes of different residue
  characteristic, or one prime of residue characteristic larger than n+1", where n = [F:Q] = 2.
  The proof of 2.4 goes through Thm 1.2, which also needs (A2): there are no non-trivial roots of
  unity that are ≡ 1 mod T. There is **no hypothesis on 2 being unramified**. For p = 2 the proof
  puts the ramified primes above 2 into Σ by (A4).
- Publication status: arXiv only (v1, 25 Oct 2023, 56 pp, no journal-ref in the arXiv API). A web
  search found no journal version. The companion result "away from 2" is Annals 197 (2023).

## 2. The tower: norm-compatibility and T

- S = {∞} ∪ {primes of F ramified in E}. This contains the primes above 2, because ζ_16 ∈ E and
  e(2|F) ≤ 2 force ramification at 2 in E/F. So S ⊇ S_ram(E_n) for every n. With S fixed, the
  inflation of characters gives π_{n+1,n}(Θ_{S,T}(E_{n+1})) = Θ_{S,T}(E_n). That is standard and
  correct.
- One 𝔮 works at every layer. The DR condition (q > 3) depends only on F. For (A2) at E_n, a root
  of unity ≡ 1 mod 𝔔 with 𝔔 | q must have q-power order. 𝔮 ∤ cond(E) forces μ_q ⊄ E, and E_n/E is a
  2-extension ramified only above 2, so μ_q ⊄ E_n. Note that "q ≥ 5" alone would be wrong: E ⊇ μ_5040
  contains μ_5 and μ_7. It is the condition q ∤ cond(E) that excludes them (**R1**: state it as q ∤ w(E)·cond(E)).
- **R2.** Step 1 writes Θ_∞ ∈ Z_2[[G_∞]]. It is safer to say Θ_∞ ∈ Λ^- = lim Z_2[G_n]_-. Only
  odd characters are evaluated, so nothing changes. (DR integrality also puts Θ_n in Z[G_n].)

## 3. Step 3 against the Lean definitions

The definitions are in `grh/src/Lib/GaloisRep/Main/SelmerModules.lean`, l.156–186:

- `tateTwist ℓ E Λ e g = cyclotomicInv g ^ e = κ(g)^{−e}`. The cocycle rule is
  `cocycleRelations` (`grh/src/Lib/General/Algebra/FittingIdealsAndLengths.lean` l.161):
  z(gh) = z(g) + ρ(g)z(h). So z(ghg^{-1}) = κ(g)^{−e} z(h) for h with κ(h) = 1. **The sign is
  κ^{−e}, as Step 3 uses.**
- `shaLocalSet` for e ≠ 0 is {g ∈ decompGroup Gal(Ω/E) A, A | ℓ, cyclotomicChar Ω ℓ g = 1}. These
  are exactly the decomposition groups of G_{E_∞} at all places above 2, because E_∞ = E(μ_{2^∞}).
- `selmerModule … (placesDividing E ℓ)` gives cocycles that vanish on inertia outside 2.
- Oddness is `z (conjGal g) = −z g`, with conjGal g = c g c and c = `cmConj` ∈ Gal(Ω/ℚ), restricting
  to complex conjugation on E.

So z|G_{E_∞} is a homomorphism. It kills all inertia and the 2-adic decomposition groups, so it
factors through X'. It is odd, so it factors through X'/(1+c), and it is Λ_E-semilinear for κ^{−e},
which extends to Λ_E by continuity. Step 3 is correct.

Kernel (coordinator point a). If z|G_{E_∞} = 0, then z is inflated from Γ, and continuity
determines it by z(γ). The image of cγ̃c in Γ is γ, because κ is a homomorphism to an abelian group
and Γ embeds in Z_2^× through κ. So 2z(γ) = 0, and the kernel has length ≤ v_O(2). shaOdd consists
of cocycles, not classes, so coboundaries fall into the same kernel. Only the exact sequence
0 → ker → shaOdd → Hom_{Λ_E}(X'^-, (O/2^n)(−e)) is used. Surjectivity is never needed, so no
H^0 / μ_{2^∞} terms or control theorem enter.

## 4. Step 4: specialisation and parity

- Λ^- is free over Λ_E of rank [E:F]/2. The subgroup ⟨c⟩×Γ ⊂ G_∞ has ⟨c⟩ ∩ Γ = 1. So the
  specialisation of det_{Λ_E} is the product of ρ(Θ_∞) over the ρ with ρ|_Γ = κ^{−e} and ρ(c) = −1.
  That is ρ = κ^{−e}ψ with ψ(c) = (−1)^{e+1}, as claimed.
- Evaluation. On a coset, ρ(Θ_n) = Σ_σ ζ_{S,T}(σ,0) κ(σ)^e ψ^{-1}(σ). Deligne–Ribet's 𝔮-smoothed
  measure (𝔮 ∤ 2S) has coset moments ζ_{S,T}(σ,−k) against N^k = κ^k. Odd finite-order characters
  determine an element of Λ^-, so this measure's image in Λ^- is Θ_∞. That gives
  ρ(Θ_∞) = (1 − ψ^{-1}(𝔮)N𝔮^{1+e})·L_S(ψ^{-1},−e). The cyclotomic character itself is used, not
  ⟨κ⟩, so no Teichmüller correction enters at p = 2.
- Non-vanishing. For e ≥ 1, L(ψ^{-1},−e) ≠ 0 exactly when ψ(c_v) = (−1)^{e+1} at both real places,
  and c is the conjugation at both. The trivial ψ (e odd) gives ζ_F(−e) ≠ 0. The Euler factors at S
  are 1 − ψ^{-1}(𝔭)N𝔭^e with |N𝔭^e| ≥ 2, so they are ≠ 0, and at 𝔭 | 2 they are 2-adic units. The T
  factor is ≠ 0. Its 2-adic valuation is at most log_2(1+q^{2(1+e)}) (coordinator point c), and that
  sits inside a_e, which is bounded in Step 7. There are no trivial zeros.

## 5. Steps 5 and 6

- Λ_E = Z_2[[Γ]] is local, and X'^- is compact, so topological Nakayama applies:
  g = dim_{F_2} X'^-/(2,γ−1).
- Gal(L_∞/E) = X ⋊ Γ, because Γ ≅ Z_2 is free. Its commutator subgroup is (γ−1)X. So X_Γ =
  Gal(M/E_∞) sits inside Gal(M/E), a quotient of Gal(L'/E) (pro-2, abelian, unramified outside 2).
  This needs **no total ramification** of E_∞/E (coordinator point b). Number of generators is
  monotone for subquotients of finitely generated Z_2-modules.
- d(Gal(L'/E)) ≤ rk_2 Cl(E) + Σ_{v|2}([E_v:Q_2]+1) ≤ log_2 h_E + 2[E:Q]. So "3d" is correct with
  d = [E:Q] (**R3**: define d).
- Step 6: (O/2^n)[a_e] has length ≤ v_O(a_e), and a_e = κ^{−e}(θ_E) ∈ Z_2. Correct.

## 6. Step 7: size

- The stated integrality "w_{e+1}(E)·L_S(ψ^{-1},−e) is an algebraic integer" is quoted from memory.
  **R4**: it is not needed. DR's smoothed values satisfy Δ_𝔮(σ,−e) ∈ Z[1/q]. So a_e ∈ Z[1/q] ∩ Z_2,
  and A_e := q^M·a_e is an integer with v_2(A_e) = v_2(a_e). Alternatively keep the w-factors; they
  only raise v_2, which is harmless.
- Functional-equation size: log|L(ψ,−e)| = O(e·log(e·D_F·N𝔣_ψ)). The S factors add O(e·Σ log N𝔭),
  the T factor adds O(e·log q), and there are [E:F]/2 characters. log h_E = poly(d, log D_E) by
  Minkowski / Brauer–Siegel upper bounds. So log X_2 ≤ t·g·max_e log A_e is polynomial. The constants
  are schematic, but polynomiality is sound.

## Could not check

- Deligne–Ribet (Invent. 59, 1980) theorem numbers, and the p = 2 statement of the smoothed
  measure. DKSW cite "[9] Corollary 8.9" for the congruences and use them at p = 2, which is
  indirect support.
- The internals of DKSW's proof of Thm 2.4 (Ribet's method at 2, Prop 4.7, Lemma 4.21). I checked
  only the statements. DKSW is an unrefereed preprint as far as I can tell; that is a real
  dependency for a paper.
- The odd-ℓ input (Gambheera–Popescu Thm 7.16) and the e = 0 lemma
  (`length_shaOdd_zero_le_addVal_classNumber`) for E not inside ℚ(μ_N). These were out of scope.

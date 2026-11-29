# Theorem A: a uniform Stickelberger bound for twisted odd Selmer groups

> **Status and provenance**
>
> - **AI-generated.** The statement, the proofs and this text were written by AI agents (Claude). They
>   were assembled from L9-ATTACK-2.md (ℓ = 2), L9-ODD-ELL.md (odd ℓ) and MISREADING-AUDIT.md (d), and
>   checked against the Lean files named in §1.3.
> - **Reviewed by AI referees only.** The reviews are grh/method/L9-REVIEW-HOSTILE.md,
>   grh/method/L9-REVIEW-FABLE.md, docs/peer/CODEX-L9-REVIEW-2026-11-28.md (ℓ = 2),
>   docs/peer/CODEX-L9-ODD-REVIEW-2026-11-28.md (odd ℓ) and
>   docs/peer/CODEX-THEOREM-A-REVIEW-2026-11-28.md (this theorem, verdict FIXABLE; its fixes are merged
>   here). The citations were checked against the sources in grh/paper/THEOREM-A-CITATIONS.md.
> - **No human referee yet.** No human has checked any proof in this file.
> - **[DKSW] is an arXiv preprint** (2310.16399v1, no journal reference as of 2026-11-28). The ℓ = 2 part
>   depends on it.

## 1. Set-up

### 1.1 Fields and characters

Fix an algebraic closure Ω of ℚ inside ℂ, and let c ∈ Gal(Ω/ℚ) be complex conjugation. All number
fields are subfields of Ω.

- F is a totally real number field, r_F := [F:ℚ]. Since F ⊂ ℝ, c fixes F.
- E ⊃ F is a finite abelian extension with E a CM field. Write G := Gal(E/F), E⁺ for the maximal real
  subfield, and d := [E:ℚ]. The restriction of c to E is the CM involution, also written c. It is
  central in G and equals the complex conjugation at every real place of F.
- For a prime ℓ, κ = κ_ℓ : G_ℚ → ℤ_ℓ^× is the ℓ-adic cyclotomic character, and G_K := Gal(Ω/K).
  For a prime 𝔵 not dividing ℓ, κ(Frob_𝔵) = N𝔵 with Frob_𝔵 the arithmetic Frobenius.
- w(E) is the number of roots of unity in E, and D_K is the absolute discriminant of K.
- O is the ring of integers of a finite extension of ℚ_ℓ. It has normalised valuation v_O,
  ramification index e_O, and residue degree f_O. Thus v_O(a) = e_O·v_ℓ(a) for a ∈ ℚ_ℓ.

**Ramification set S.** S is the set of archimedean places of F together with the finite primes that
ramify in E or lie above 2. In other words S = S_∞ ∪ S_ram(E/F) ∪ {𝔭 | 2}. Write S_f for its finite
part.

**Smoothing set T = {𝔮₁, 𝔮₂}.** Here 𝔮ᵢ is a prime of F of residue characteristic qᵢ, and

- (T1) q₁ ≠ q₂, and both are odd;
- (T2) qᵢ ∤ w(E)·N_{F/ℚ}(𝔣(E/F)), where 𝔣(E/F) is the conductor.

By (T1) and (T2), S ∩ T = ∅ and each 𝔮ᵢ is unramified in E. Condition (T1) is the Deligne–Ribet
condition of [DKSW, §1.1] in its first form: T contains two primes of different residue
characteristic. That condition depends on F and T alone, so it holds for every abelian extension of F
in which T stays outside S. For every such extension H, it also makes the group O_H^{×,T} := {u ∈ O_H^× : u ≡ 1 mod 𝔔 for every prime 𝔔 of H
above T} torsion-free. A root of unity ζ ≠ 1 with ζ ≡ 1 mod 𝔔 has order a power of the residue
characteristic of 𝔔, and q₁ ≠ q₂. That torsion-freeness is the hypothesis under which [GP, (2.4)]
gives integrality. (This is not the group of units of O_H[1/T], which contains μ(H).) Both primes are used:
at odd ℓ, §5(f) needs one of them to have residue characteristic ≠ ℓ.

**L-values.** For a character ψ of G and s ∈ ℂ, L_S(ψ, s) = ∏_{𝔭∉S}(1 − ψ(𝔭)N𝔭^{−s})^{−1}. This is
the primitive Hecke L-function of ψ with its Euler factors at the finite primes of S removed. Define

  L_{S,T}(ψ, s) := ∏_{𝔮∈T}(1 − ψ(𝔮)N𝔮^{1−s}) · L_S(ψ, s).

For e ≥ 1 put

  Ψ_e := {ψ ∈ Ĝ : ψ(c) = (−1)^{e+1}},  a_e := ∏_{ψ∈Ψ_e} L_{S,T}(ψ⁻¹, −e).

So Ψ_e is the set of totally odd ψ when e is even, and of totally even ψ when e is odd. It has
[E:F]/2 elements and is stable under inversion and under Aut(ℂ).

**Stickelberger elements.** For a finite abelian CM extension H/F unramified outside S, with
Gal(H/F) = G_H, put

  Θ_{S,T}(H/F) := ∑_{σ∈G_H} ζ_{S,T}(σ, 0)·σ⁻¹ ∈ ℚ[G_H].

Here ζ_{S,T}(σ, s) is the T-smoothed partial zeta function of σ. With this convention
χ(Θ_{S,T}) = L_{S,T}(χ⁻¹, 0) for every character χ of G_H. This follows from the definition. It is
the convention of [DKSW, eq. (4)], which states it for odd χ, and of [GP, §2, (2.2)–(2.4)]. More
generally, GP's Θ^T_{S,H/F}(s) = ∏_{v∉S}(1 − e_vσ_v⁻¹Nv^{−s})⁻¹ ∏_{v∈T}(1 − e_vσ_v⁻¹Nv^{1−s})
satisfies χ(Θ^T_{S,H/F}(s)) = L_{S,T}(χ⁻¹, s). For a ℤ[G_H]-module M, M_− := M/(1+c)M
[DKSW, §1.2].

### 1.2 The module

For e ≥ 1, n ≥ 0, write M_{e,n} := O/ℓⁿO, on which g ∈ G_E acts by κ(g)^{−e}. This is the twist
O/ℓⁿ(−e).

**Definition.** Ш⁻_{e,n} = Ш⁻(ℓ, E, O, e, n) is the O-module of maps z : G_E → O/ℓⁿ with the following
properties:

1. (continuity) z is locally constant;
2. (cocycle) z(gh) = z(g) + κ(g)^{−e} z(h) for all g, h ∈ G_E;
3. (unramified outside ℓ) z(g) = 0 for every g in the inertia group I_A ⊂ G_E of every place A of Ω
   above a finite place of E not dividing ℓ;
4. (local condition above ℓ) z(g) = 0 for every g ∈ D_A ∩ ker κ, where D_A ⊂ G_E is the decomposition
   group of a place A of Ω above ℓ;
5. (oddness) z(cgc) = −z(g) for all g ∈ G_E.

These are cocycles, not cohomology classes. Coboundaries that satisfy conditions 1–5 are elements of
Ш⁻_{e,n}. For e = 0 the Lean object is different: it consists of the everywhere-unramified
homomorphisms, with no oddness condition. It enters only in Corollary B.

**Remarks.** (i) For g, h ∈ G_E, conditions 1 and 2 give

  z(ghg⁻¹) = (1 − κ(h)^{−e}) z(g) + κ(g)^{−e} z(h).   (1.1)

(ii) In oddness, c acts only on the argument. Complex conjugation does not act on the coefficients,
which have no G_ℚ-structure in the definition. Since κ(c) = −1, the operator z ↦ c·z(c(·)c) of
§5(b) multiplies odd cocycles by (−1)^{e+1}. That is the source of the parity in Ψ_e.

### 1.3 Match with the Lean definitions

Lean: `New.Selmer.shaOdd ℓ E Λ e ν` (grh/src/Lib/GaloisRep/Main/SelmerModules.lean, l.174–186), with
Λ = O. It is used in New/Congruences/FirstOrder/TateTwistCocycles.lean and bounded in
Lib/Cyclotomic/OddSha.lean.

| Lean | Here |
|---|---|
| `QuotSpan (ℓ ^ ν : Λ)`, values `Unit → …` | O/ℓⁿO, rank one (n = Lean's ν) |
| `tateTwist ℓ E Λ e g = cyclotomicInv g ^ e` | κ(g)^{−e} (the twist (−e), not (+e)) |
| `selmerModule (tateTwist …) (placesDividing E ℓ) ∅`: `cocycleRelations` z(gh) = z(g) + ρ(g)z(h), `locConst`, zero on `inertiaAbove` of places not dividing ℓ | conditions 1, 2, 3 |
| `shaLocalSet ℓ E e`, e ≠ 0: g ∈ `decompGroup Gal(Ω/E) A`, A.valuation ℓ < 1, `cyclotomicChar Ω ℓ g = 1` | condition 4 |
| `z (conjGal g) = -z g`, conjGal g = cmConj·g·cmConj | condition 5 |
| `length O`, `addVal O X` | length_O, v_O(X) |

The statement being replaced is `New.exists_length_shaOdd_le` (OddSha.lean, l.645). It supplies, for E
inside ℚ(μ_N), one integer X ≠ 0 with X ≤ 2^{4(N+t+3)^{27}}·h_E such that
length_O Ш⁻(ℓ, E, O, e, n) ≤ v_O(X) for all ℓ, O, e < t, n. Corollary B gives that conclusion for E
abelian CM over a totally real F with √−1 ∈ E, with no hypothesis E ⊂ ℚ(μ_N). Its explicit X satisfies
log X ≤ 17P⁵. The Lean hypothesis `HasEnoughRootsOfUnity O …` is not needed.

## 2. Statement

Put

  g_E := dim_{𝔽₂} Cl(E)/2Cl(E) + d + #{v | 2 in E} ≤ log₂ h_E + 2d,

  Y_e := (e · lcm(1, …, d) · ∏_{p ≤ de+1} p)^d  (p prime).

**Theorem A (uniform Stickelberger bound for twisted odd Selmer groups).** Let F be totally real, E/F a
finite abelian CM extension, and S, T as in §1.1. For each e ≥ 1, a_e is a non-zero rational integer.
For every n ≥ 0 and every O:

1. (ℓ odd)  length_O Ш⁻(ℓ, E, O, e, n) ≤ v_O(a_e) + v_O(Y_e), and v_O(Y_e) = 0 if ℓ > de + 1.
2. (ℓ = 2, assuming √−1 ∈ E)  length_O Ш⁻(2, E, O, e, n) ≤ v_O(2) + g_E·v_O(a_e).

Hence, with A_e := 2·a_e^{g_E}·Y_e ∈ ℤ∖{0}, length_O Ш⁻(ℓ, E, O, e, n) ≤ v_O(A_e) for every prime ℓ
(when √−1 ∈ E), every e ≥ 1, every O, and every n. The bound does not depend on n.

In particular Ш⁻(ℓ, E, O, e, n) = 0 for every odd ℓ ∤ a_e with ℓ > de + 1.

## 3. External inputs

**(DKSW)** [DKSW, Thm 2.4, eq. (9)]. Let H/F be a finite abelian CM extension, G_H = Gal(H/F), and
S′, T′ finite disjoint sets of places with S′ ⊇ S_∞ ∪ S_ram(H/F) and T′ satisfying the Deligne–Ribet
condition of [DKSW, §1.1]. Then Θ_{S′,T′}(H/F)/2^{r_F−1} ∈ ℤ[G_H]_− annihilates Cl^{T′}(H)_−, at every
prime, 2 included. (Equation (8) states the equivalent form for Θ^# and the Pontryagin dual.) We use
only the weaker fact that Θ_{S′,T′}(H/F) annihilates Cl^{T′}(H)_−. The theorem has no hypothesis at 2:
in its proof the ramified 2-adic primes go into Σ by (A4) (checked in MISREADING-AUDIT (d)). DKSW is an
arXiv preprint, v1 of 25 Oct 2023, with no journal reference found. The Annals paper of Dasgupta–Kakde
[DK] proves the result away from 2.

**(DR)** [DR, (0.4), (0.5) = (8.2)]. Let p be a prime and 𝔣 an integral ideal of F divisible by every
prime above p. Let 𝒢_𝔣 := lim_j Cl⁺_F(𝔣p^j) be the *narrow* ray class group mod
𝔣p^∞, with the moduli 𝔣p^j·∞₁⋯∞_{r_F} including every real place. The Artin map identifies it
with the Galois group of the maximal abelian extension of F unramified outside the primes above
𝔣p, with ramification allowed at every real place. Let 𝒩 : 𝒢_𝔣 → ℤ_p^× be the norm
character, 𝒩(Frob_𝔵) = N𝔵. On 𝒢_𝔣 this is κ. For a locally constant function ε on 𝒢_𝔣 and an
element σ ∈ 𝒢_𝔣, put ε_σ(x) := ε(σx) and

  Δ_σ(1−k, ε) := L(1−k, ε) − 𝒩(σ)^k L(1−k, ε_σ),

where L is imprimitive at the primes dividing 𝔣p. [DR, (0.4)] is the integrality theorem: if
∑_k ε_k 𝒩^{k−1} is ℤ_p-valued, then ∑_k Δ_σ(1−k, ε_k) ∈ ℤ_p. This holds for every p, 2 included.
[DR, (0.5) = (8.2)] states that ε ↦ Δ_σ(1−k, ε) is a ℤ_p-valued measure μ_{σ,k} on 𝒢_𝔣, and that
μ_{σ,k} = 𝒩^{k−1}μ_{σ,1}. Write μ_σ := μ_{σ,1}. For a finite-order character χ, χ_σ = χ(σ)χ. So for
every integer k ≥ 1,

  ∫_{𝒢_𝔣} χ·𝒩^{k−1} dμ_σ = (1 − χ(σ)𝒩(σ)^k)·L(1−k, χ).   (3.1)

This is an exact identity between algebraic numbers, once an embedding ℚ(χ) ⊂ ℚ̄_p is fixed. It
carries no sign ambiguity. (DR's Cor 8.9, the extra 2^{r_F−1}-divisibility at weight 0, is not used
here. DKSW cite it as "[15] Corollary 8.9".) DR assume F ≠ ℚ only in the modular-forms part of their
proof. For F = ℚ the measure is classical [DR, §1].

**(Int)** [GP, (2.4)], crediting Cassou-Noguès (Invent. Math. 51, 1979) and [DR]. If H/F is abelian,
S ⊇ S_ram(H/F) ∪ S_∞ and O_H^{×,T} (units ≡ 1 modulo every prime above T) is torsion-free, then Θ^T_{S,H/F}(1−k) ∈ ℤ[Gal(H/F)] for
every k ≥ 1.

**(GP)** [GP, Thm 7.16]. Let K/k be a finite abelian extension of number fields, G = Gal(K/k), p an
odd prime, S ⊇ S_ram(K/k) ∪ S_∞(k), and m ≥ 2. Put H^i := H^i_et(O_{K,S}[1/p], ℤ_p(m)) and
e_m := ∏_{v∈S_∞(k)}(1 + (−1)^m σ_v)/2, where σ_v is the generator of the decomposition group at v.
(This is 0 unless k is totally real.) Then

  Fitt_{ℤ_p[G]}(H¹_tors) · Θ_{S,K/k}(1 − m) = e_m · Fitt_{ℤ_p[G]}(H²).

Here Θ_{S,K/k}(s) is GP's element above with T = ∅. For K/k = E/E⁺, every σ_v equals the CM
involution j, so e_m = (1 + (−1)^m j)/2. Theorem and equation numbers are those of arXiv 2303.13603v1.
The Codex referee reports that the published version keeps Theorem 7.16. We have not checked the
published numbering ourselves. GP's proof rests on Dasgupta–Kakde and on reduction lemmas of
Greither–Popescu, which we have not read.

**(PT)** Poitou–Tate duality [NSW, Thm 8.6.7; Milne ADT, Thm I.4.10(a)]. Let Σ be a finite set of places
of E containing those above ℓ and ∞, and M a finite G_{E,Σ}-module of ℓ-power order. Then Ш¹_Σ(M) and
Ш²_Σ(M^∨(1)) are finite and dual to each other. Also cd_ℓ G_{E,Σ} ≤ 2 when ℓ is odd, or when ℓ = 2
and E is totally imaginary [NSW, (8.3.18)].

**(FE)** Hecke's functional equation and the rationality of L-values (Siegel–Klingen–Shintani; also
[DR]). For a primitive character ψ of F with ψ(c_v) = (−1)^k at all real places v and an integer
k ≥ 2, L(ψ, 1 − k) ∈ ℚ(ψ)^× and L(ψ^σ, 1 − k) = σ(L(ψ, 1 − k)) for σ ∈ Aut(ℂ). If the sign is wrong at
some real place, L(ψ, 1 − k) = 0. Moreover

  |L(ψ, 1−k)| = (D_F N𝔣_ψ)^{k−1/2} (2(k−1)!/(2π)^k)^{r_F} |L(ψ̄, k)|.

## 4. Proof at ℓ = 2 (assume √−1 ∈ E)

Put E_k := E(μ_{2^k}), E_∞ := ⋃E_k, G_k := Gal(E_k/F), G_∞ := Gal(E_∞/F) and Γ := Gal(E_∞/E). Since
E_∞ = E·F(μ_{2^∞}), the group G_∞ is abelian. Each E_k is CM (a compositum of CM fields), and c ∈ G_∞
is its complex conjugation. Since μ₄ ⊂ E, κ embeds Γ as an open subgroup of 1 + 4ℤ₂, so Γ ≅ ℤ₂. Fix a
topological generator γ. Put Λ_E := ℤ₂[[Γ]], a compact local ring with maximal ideal 𝔪 = (2, γ−1), and
Λ⁻ := ℤ₂[[G_∞]]/(1+c) = lim_k ℤ₂[G_k]_−.

E_∞/E is unramified outside 2, so S ⊇ S_ram(E_k/F) for every k, and T ∩ S = ∅.

**Step 1 (annihilation up the tower).** Put Θ_k := Θ_{S,T}(E_k/F). By (DKSW) with H = E_k, Θ_k kills
Cl^T(E_k)_−. Since Cl^T(E_k) → Cl(E_k) is onto and ⊗ℤ₂ and (·)_− are right exact, Θ_k kills
(Cl(E_k)⊗ℤ₂)_−. Because S and T are fixed and S contains all ramification, the Θ_k are compatible
under the projections ℤ[G_{k+1}] → ℤ[G_k]: both sides have the same value L_{S,T}(χ⁻¹, 0) at every
character χ of G_k. The norm maps on class groups are equivariant. So

  Θ_∞ := (Θ_k)_k ∈ lim_k ℤ₂[G_k]_− = Λ⁻

kills lim_k (Cl(E_k)⊗ℤ₂)_− = X/(1+c)X. Here X := Gal(L_∞/E_∞) ≅ lim Cl(E_k)⊗ℤ₂, and L_∞ is the
maximal unramified abelian pro-2 extension of E_∞. The inverse limit is exact because the groups are
finite. Let X′ be the quotient of X by the closed subgroup generated by the decomposition groups at the
places above 2, that is, the Galois group of the maximal subextension of L_∞ split at those places.
Then Θ_∞ kills X′_− := X′/(1+c)X′.

**Step 2 (descent to Λ_E).** Since ⟨c⟩ ∩ Γ = 1, ℤ₂[[G_∞]] is free over ℤ₂[[⟨c⟩×Γ]] on a set of
representatives of G_∞/(⟨c⟩×Γ) ≅ G/⟨c⟩. Since ℤ₂[[⟨c⟩×Γ]]/(1+c) ≅ Λ_E, Λ⁻ is a free Λ_E-algebra of
rank r := [E:F]/2. Put

  θ_E := det_{Λ_E}(Θ_∞ | Λ⁻) ∈ Λ_E.

Cayley–Hamilton applied to multiplication by Θ_∞ gives θ_E ∈ Θ_∞Λ⁻. Hence θ_E kills X′_−.

**Step 3 (restriction to the tower).** Let z ∈ Ш⁻_{e,n} and φ := z|_{G_{E_∞}}.

(a) For h ∈ G_{E_∞}, κ(h) = 1. So by condition 2, φ is a continuous homomorphism G_{E_∞} → O/2ⁿ. By
condition 3 it kills the inertia groups at all places not above 2. Condition 4 says that it kills
D_A ∩ ker κ = D_A(Ω/E_∞) for every A | 2, which is the full decomposition group in G_{E_∞}. The fixed
field of ker φ is therefore an abelian 2-extension of E_∞ that is unramified and split above 2. So φ
factors through X′.

(b) c normalises G_{E_∞}, and conjugation by c induces the action of c ∈ G_∞ on X′. Oddness gives
φ((1+c)x) = 0. So φ factors through X′_−.

(c) By (1.1), z(ghg⁻¹) = κ(g)^{−e} z(h) for g ∈ G_E, h ∈ G_{E_∞}. So
φ(γx) = κ(γ)^{−e}φ(x). By continuity, φ(λx) = κ^{−e}(λ)·φ(x) for λ ∈ Λ_E, where
κ^{−e} : Λ_E → ℤ₂ is the continuous ring map extending γ ↦ κ(γ)^{−e}. Thus

  φ ∈ Hom_{Λ_E}(X′_−, (O/2ⁿ)(−e)),  and  a_e^{(2)} · φ = 0,  with a_e^{(2)} := κ^{−e}(θ_E) ∈ ℤ₂,

because θ_E kills X′_−.

(d) Kernel. Suppose φ = 0. Then z(gh) = z(g) for h ∈ G_{E_∞}, so z is inflated from the procyclic group
Γ, and by continuity it is determined by z(γ̃) for one lift γ̃ of γ. Since G_∞ is abelian, cγ̃c and γ̃
have the same image in Γ. So z(cγ̃c) = z(γ̃), and oddness gives 2z(γ̃) = 0. The kernel of z ↦ φ
therefore embeds in (O/2ⁿ)[2], of length ≤ v_O(2). Only this exact sequence is used. Surjectivity onto
Hom is never needed, so no control theorem, μ_{2^∞}-term or H⁰-term enters.

**Step 4 (a_e^{(2)} = a_e).** The determinant commutes with base change along κ^{−e} : Λ_E → ℤ₂. The
map g ↦ κ(g)^{−e}·ḡ on G_∞ (ḡ the image in G) gives a ring homomorphism

  Λ⁻ ⊗_{Λ_E, κ^{−e}} ℤ₂ ≅ ℤ₂[G]/(1 + (−1)^e c).

It restricts to κ^{−e} on Λ_E: γ ↦ κ(γ)^{−e}, and c ↦ κ(c)^{−e}c = (−1)^e c, which equals −1 in the
target. It is an isomorphism, since both sides are free ℤ₂-modules on representatives of G/⟨c⟩. After
⊗ℚ̄₂ the target is semisimple of dimension r. Its characters are the ψ ∈ Ĝ with 1 + (−1)^eψ(c) = 0,
that is, the r characters ψ ∈ Ψ_e. Pulled back to G_∞ they are the characters ρ_ψ := κ^{−e}ψ. Hence

  a_e^{(2)} = κ^{−e}(θ_E) = ∏_{ψ∈Ψ_e} ρ_ψ(Θ_∞).

To evaluate ρ_ψ(Θ_∞), apply (DR) with p = 2, σ = Frob_{𝔮₁}, and 𝔣 := 𝔣(E/F)·∏_{𝔭∈S_f}𝔭. The primes
dividing 2𝔣 are exactly those of S_f, so DR's L is L_S. Every E_k is CM, so it is ramified at all real places
of F, and it lies in the narrow ray class field of F of modulus 𝔣2^j·∞₁⋯∞_{r_F} for some j. Hence
G_∞ is a quotient of 𝒢_𝔣. The prime 𝔮₁ is prime to 2𝔣 by (T1), (T2). Put

  μ_T := (δ₁ − N𝔮₂·δ_{Frob_{𝔮₂}}) ∗ μ_{Frob_{𝔮₁}},

pushed forward to G_∞. It is ℤ₂-valued, being an integer combination of translates of a ℤ₂-valued
measure. For a finite-order character χ of 𝒢_𝔣 and k ≥ 1, (3.1) and ∫f d(δ_τ∗μ) = ∫f(τx)dμ(x) give

  ∫ χ𝒩^{k−1} dμ_T = (1 − χ(𝔮₂)N𝔮₂^k)(1 − χ(𝔮₁)N𝔮₁^k)·L_S(χ, 1−k) = L_{S,T}(χ, 1−k).   (4.1)

At k = 1, (4.1) gives ∫χ dμ_T = L_{S,T}(χ, 0) = ∑_{σ∈G_k} χ(σ)ζ_{S,T}(σ, 0) for every character χ of
G_k. Characters separate points, so the pushforward of μ_T to G_k is ∑_σ ζ_{S,T}(σ, 0)δ_σ. Hence Θ_∞ is
the image of μ_T under inversion ι(σ) = σ⁻¹. Then (4.1) with χ = ψ⁻¹ and k = e+1 gives

  ρ_ψ(Θ_∞) = ∫ (κ^{−e}ψ)(σ⁻¹) dμ_T(σ) = ∫ ψ⁻¹κ^{e} dμ_T = L_{S,T}(ψ⁻¹, −e).

Therefore a_e^{(2)} = ∏_{ψ∈Ψ_e} L_{S,T}(ψ⁻¹, −e) = a_e exactly, and v₂(a_e) = v₂(a_e^{(2)}) ≥ 0.

**Step 5 (generators).** Put 𝒢 := Gal(L_∞/E). It is pro-2, since E_∞/E and L_∞/E_∞ are.

(i) *Splitting.* Let γ̃ ∈ 𝒢 be a lift of γ. The closed subgroup ⟨γ̃⟩ is procyclic pro-2 and surjects
onto Γ ≅ ℤ₂, so ⟨γ̃⟩ ≅ ℤ₂ maps isomorphically to Γ. Hence 𝒢 = X ⋊ ⟨γ̃⟩, with γ̃ acting on X by γ.

(ii) *Abelianisation.* X is abelian, so the closed commutator subgroup of 𝒢 is (γ−1)X, which is closed
because X is compact. Hence 𝒢^ab ≅ X_Γ × Γ, where X_Γ := X/(γ−1)X. So 𝒢^ab = Gal(M/E) with
L_∞ ⊇ M ⊇ E abelian and pro-2.

(iii) *Class field theory.* M/E is unramified outside the places above 2, because L_∞/E_∞ is
unramified and E_∞/E is unramified outside 2. (E is totally complex, so the archimedean places
impose nothing.) So Gal(M/E) is a quotient of 𝔊 := Gal(M_2/E), where M_2 is the maximal abelian pro-2
extension of E unramified outside 2. Class field theory gives an exact sequence

  ∏_{v|2} U_v^{(1)} → 𝔊 → Cl(E) ⊗ ℤ₂ → 0,

with U_v^{(1)} the principal units of E_v. (The pro-2 completion of O_v^× is U_v^{(1)}, because the
residue field has odd order.) Since −1 ∈ E_v, U_v^{(1)} ≅ ℤ₂^{[E_v:ℚ₂]} × μ_{2^∞}(E_v) is generated
by [E_v:ℚ₂] + 1 elements. Summing over v and using ∑_{v|2}[E_v:ℚ₂] = d gives d(𝔊) ≤ g_E. Hence
d(X_Γ) ≤ d(Gal(M/E)) ≤ g_E, so dim_{𝔽₂} X_Γ/2X_Γ ≤ g_E. Total ramification of E_∞/E is not needed.

(iv) *Compact Nakayama.* X′_− is a quotient of X, so X′_−/𝔪X′_− is a quotient of
X/(2, γ−1)X = X_Γ/2X_Γ. It is therefore finite, of 𝔽₂-dimension g ≤ g_E. Lift a basis to
x₁, …, x_g ∈ X′_−, and let Y be the closed Λ_E-submodule they generate. Then N := X′_−/Y is compact
and N = 𝔪N. Since 𝔪^k → 0 in Λ_E and N is profinite, ⋂_k 𝔪^k N = 0, so N = 0. Thus X′_− is generated
over Λ_E by g ≤ g_E elements.

**Step 6 (length).** With x₁, …, x_g as in Step 5, φ is determined by the φ(xᵢ). By Step 3(c),
a_e·φ(xᵢ) = φ(θ_E xᵢ) = 0, so φ(xᵢ) ∈ (O/2ⁿ)[a_e], of length ≤ v_O(a_e). With Step 3(d),

  length_O Ш⁻(2, E, O, e, n) ≤ v_O(2) + g_E·v_O(a_e).  ∎(ℓ = 2)

## 5. Proof at odd ℓ

Put m := e + 1 ≥ 2, ε := (−1)^m, and Σ := {places of E above ℓ or ∞}.

**(a) Reduction to O = ℤ_ℓ.** O ≅ ℤ_ℓ^{e_O f_O} as a ℤ_ℓ-module, and κ^{−e} acts by scalars in ℤ_ℓ.
All five conditions are coordinatewise, so Ш⁻(O) ≅ Ш⁻(ℤ_ℓ)^{e_O f_O}. Hence
length_O Ш⁻(O) = e_O·length_{ℤ_ℓ} Ш⁻(ℤ_ℓ). Since v_O = e_O v_ℓ on ℤ, it suffices to treat O = ℤ_ℓ.
Write M := ℤ/ℓⁿ(−e).

**(b) Cocycles inject into ε-classes.** Let N be the closed normal subgroup generated by the inertia
groups at places not above ℓ. This set is conjugation-stable, κ is trivial on it, and (1.1) shows that
z vanishes on N. So z is inflated from G_{E,Σ}. Now let b(g) = (κ(g)^{−e} − 1)x be a coboundary. Then
b(cgc) = b(g), since κ(cgc) = κ(g). If b is odd, 2b = 0, so b = 0. Hence z ↦ [z] ∈ H¹(G_{E,Σ}, M) is
injective. The involution c∗z := c·z(c(·)c) = (−1)^e z(c(·)c) is the action of Gal(E/E⁺) on H¹. It sends
odd z to εz. So the image lies in H¹(G_{E,Σ}, M)^ε.

**(c) Local condition above ℓ.** For each place w | ℓ of E fix A | w. Put H_A := D_A ∩ ker κ and
U_w := κ(D_A) ⊂ ℤ_ℓ^×. Condition 4 and the cocycle rule give z(gh) = z(g) for h ∈ H_A, so z|_{D_A} is
inflated from U_w ≅ D_A/H_A. This gives a map Ш⁻ → ⊕_{w|ℓ} H¹(U_w, M). Inflation is injective on H¹,
and E is totally complex, so the kernel lands in Ш¹_Σ(M)^ε. Hence

  length Ш⁻ ≤ length Ш¹_Σ(M)^ε + ∑_{w|ℓ} length H¹(U_w, M).

Write U_w = μ′ × (1 + ℓ^a ℤ_ℓ), with μ′ ⊂ μ_{ℓ−1} and a ≥ 1. The index [ℤ_ℓ^× : U_w] is the degree of
E_w ∩ ℚ_ℓ(μ_{ℓ^∞}) over ℚ_ℓ, so it divides d_w := [E_w:ℚ_ℓ]. Thus (ℓ−1)/|μ′| and ℓ^{a−1} divide d_w.
Since |μ′| is prime to ℓ, H¹(U_w, M) = H¹(1+ℓ^aℤ_ℓ, M^{μ′}). There are two cases.

- If ζ^e ≠ 1 for some ζ ∈ μ′, then M^{μ′} = 0 and H¹(U_w, M) = 0.
- Otherwise |μ′| divides e, so (ℓ−1) | e·d_w and ℓ ≤ de + 1. Then H¹ = M/(u^{−e} − 1)M for a generator
  u of 1 + ℓ^aℤ_ℓ, of length ≤ a + v_ℓ(e) ≤ 1 + v_ℓ(d_w) + v_ℓ(e).

There are at most d places w and d_w ≤ d, so ∑_w length H¹(U_w, M) ≤ v_ℓ(Y_e), and the sum is 0 if
ℓ > de + 1.

**(d) Duality.** By (PT), Ш¹_Σ(M) ≅ Ш²_Σ(ℤ/ℓⁿ(m))^∨. The pairing satisfies ⟨cx, cy⟩ = ⟨x, y⟩,
because c permutes the places of Σ and preserves local invariants. Since ℓ is odd, the ε-parts are dual
to each other. As cd_ℓ G_{E,Σ} ≤ 2 [NSW, (8.3.18)], H²(G_{E,Σ}, ℤ/ℓⁿ(m)) = H²(G_{E,Σ}, ℤ_ℓ(m))/ℓⁿ. The
ε-eigenspace is the e_m-part (j = c|_E). Let S_E be the set of places of E above S. Then

  length Ш¹_Σ(M)^ε ≤ length e_m H²(O_E[1/ℓ], ℤ_ℓ(m)) ≤ length e_m H²(O_{E,S_E}[1/ℓ], ℤ_ℓ(m)).

For the second inequality: the kernel of the localisation map is a quotient of ⊕_v H⁰(k(v), ℤ_ℓ(m−1)),
over v ∈ S_E not above ℓ. Each term is 0 for m ≥ 2, because Frobenius acts on ℤ_ℓ(m−1) by
Nv^{m−1} ≠ 1 and ℤ_ℓ is torsion-free. Nothing here depends on n.

**(e) The order, via (GP) for K/k = E/E⁺.** The hypotheses hold. E/E⁺ is abelian of order 2, E⁺ is
totally real, and the set S⁺ of places of E⁺ above S contains S_ram(E/E⁺) ∪ S_∞. Also m ≥ 2 and
p = ℓ > 2. Now ℤ_ℓ[⟨j⟩] = e_mℤ_ℓ × (1−e_m)ℤ_ℓ, and Fitting ideals split along the factors.

Moreover H¹_tors = H⁰(E, ℚ_ℓ/ℤ_ℓ(m)) lies in the e_m-part. This is elementary: j acts on
H⁰(E, ℚ_ℓ/ℤ_ℓ(m)) by κ(j)^m = (−1)^m. (GP also state this as [GP, Prop 7.17(2)]. We do not use that proposition.) So the e_m-component of (GP)
reads

  v_ℓ(#e_m H²) = v_ℓ(#H⁰(E, ℚ_ℓ/ℤ_ℓ(m))) + v_ℓ(χ_m(Θ_{S⁺,E/E⁺}(1−m))),

where χ_m(j) = (−1)^m. Since χ_m = χ_m⁻¹, the inverse in GP's convention is immaterial. By Artin
formalism, Ind_{E⁺}^{F} χ_m = ⊕_{ψ∈Ψ_e} ψ, with the same S-Euler factors removed. So
χ_m(Θ_{S⁺}(1−m)) = ∏_{ψ∈Ψ_e} L_S(ψ⁻¹, −e). Ψ_e is closed under inversion. Both sides are finite and
non-zero by (FE).

We apply GP to E/E⁺ and not to E/F. For E/F with ℓ | [E:F], turning a Fitting ideal into an order
would need a norm lemma, which is not available. Over the quadratic extension the group ring is a
product of two copies of ℤ_ℓ.

**(f) Absorbing H⁰ into the smoothing.** By (T1) choose i with qᵢ ≠ ℓ, and let
ℓ^k = #H⁰(E, ℚ_ℓ/ℤ_ℓ(m)). For a prime 𝔔 | 𝔮ᵢ of E⁺, let Fr ∈ G_{E⁺} be a Frobenius at 𝔔. It is
unramified in E(μ_{ℓ^∞}) and κ(Fr) = N𝔔. Fr acts on the G_{E⁺}-stable module H⁰(E, ℚ_ℓ/ℤ_ℓ(m)) by
N𝔔^m. If 𝔔 splits in E, Fr ∈ G_E acts trivially, so N𝔔^m ≡ 1 (mod ℓ^k). If 𝔔 is inert, Fr·c ∈ G_E
acts trivially, so N𝔔^m ≡ κ(c)^m = (−1)^m (mod ℓ^k). Either way 1 − χ_m(𝔔)N𝔔^m ≡ 0 (mod ℓ^k). The
identity ∏_{𝔔|𝔮ᵢ}(1 − χ_m(𝔔)X^{f_𝔔}) = ∏_{ψ∈Ψ_e}(1 − ψ⁻¹(𝔮ᵢ)X), at X = N𝔮ᵢ^m, then gives

  v_ℓ(∏_{ψ∈Ψ_e}(1 − ψ⁻¹(𝔮ᵢ)N𝔮ᵢ^{e+1})) ≥ k.

The factor for the other prime 𝔮_{i′} is a non-zero rational integer: it is an algebraic integer, it is
fixed by Aut(ℂ), and it is ≠ 0 since |N𝔮^{e+1}| > 1. So v_ℓ(#e_m H²) ≤ v_ℓ(a_e).

This is the step that needs two smoothing primes of distinct residue characteristic. With a single
prime 𝔮 and ℓ = q, there is no factor prime to ℓ to absorb H⁰, and integrality alone does not supply
one.

**(g) Conclusion.** By (a)–(f),

  length_O Ш⁻(ℓ, E, O, e, n) ≤ e_O(v_ℓ(a_e) + v_ℓ(Y_e)) = v_O(a_e·Y_e).  ∎(ℓ odd)

## 6. a_e is a non-zero integer

*Non-vanishing.* By (FE), each L(ψ⁻¹, −e) with ψ ∈ Ψ_e is non-zero. The parity is (−1)^{e+1} at every
real place, because c is the conjugation at each of them, and k = e + 1 ≥ 2 puts the argument in the
range of absolute convergence after the functional equation. If e is odd, the trivial character gives
ζ_F(−e) ≠ 0. The S-factors 1 − ψ⁻¹(𝔭)N𝔭^e and the T-factors are non-zero. So a_e ≠ 0.

*Integrality.* Apply (Int) to H = E with k = e + 1. O_E^{×,T} is torsion-free by (T1), so
Θ^T_{S,E/F}(−e) ∈ ℤ[G]. By §1.1, ψ(Θ^T_{S,E/F}(−e)) = L_{S,T}(ψ⁻¹, −e), so a_e is the product of the
values of an element of ℤ[G] at the ψ ∈ Ψ_e. It is therefore an algebraic integer. Since Ψ_e is
Aut(ℂ)-stable, (FE) gives a_e ∈ ℚ. So a_e ∈ ℤ∖{0}. ∎

(Step 4 and §5(e)–(f) give v₂(a_e) ≥ 0 and v_ℓ(a_e) ≥ v_ℓ(#e_m H²) ≥ 0 independently. Step 4 needs only
the ℤ₂-valued measure μ_T, not √−1 ∈ E.)

## 7. What is new, and what is not

**Odd ℓ: not new in substance.** Theorem A(1) is essentially [GP, Thm 7.16] applied to E/E⁺, plus
Poitou–Tate duality and an elementary local term. The passage from GP's H² to the cocycle module Ш⁻ is
routine. Earlier results of the same kind are the Iwasawa main conjecture of Wiles [Wi] for totally
real fields, which gives orders of eigenspaces of H² by L-values for odd p. Others are the Fitting
ideal of H²(O_F[1/S], ℤ_p(r)) for F/ℚ abelian and p odd in Burns–Greither [BG], and Kurihara's
results on twisted Stickelberger elements in Fitt H²(O_F[1/p], ℤ_p(r)) for F/k abelian with k totally
real, under hypotheses [Ku03, §12]. The equivariant main conjecture of Johnston–Nickel [JN], with
Coates–Sinnott away from 2, is a further source. Theorem A(1) adds only the explicit form of the bound
for this module.

**ℓ = 2, F = ℚ: known.** The equivariant Tamagawa number conjecture for the Tate motives ℚ(r)_L, with
L/ℚ abelian, was proved by Burns–Greither [BG] for odd p and completed at p = 2 by Flach [Fl]. It
determines the 2-parts of the twisted H², which covers Theorem A(2) for E abelian over ℚ. That is the
case E ⊂ ℚ(μ_N) that OddSha.lean handles.

**ℓ = 2, general totally real F.** We found no statement of Theorem A(2) in the literature. The
closest work is Kurihara [Ku25]. We read the author's version of that paper (from his homepage; it
thanks the referee and the volume editors, so it is presumably close to the published text, which we
have not compared). What it proves at p = 2:

- [Ku25, Thm 4.1]: the equivariant Iwasawa main conjecture for abelian extensions of totally real
  fields, p = 2 allowed, deduced from [DK] and [DKSW]. It gives Det RΓ_c(O_{F_∞,S}, ℤ_p(1))⁻¹ in terms
  of the Deligne–Ribet p-adic L-function. Its cohomology is the S-ramified Iwasawa module X_{F_∞,S} of
  a totally real field, with S ⊇ S_p ∪ S_∞ ∪ S_ram.
- [Ku25, Lemma 4.2]: at p = 2, the minus part of the Selmer module Sel_S(K_∞) of K = F(μ_4), twisted
  by (1), embeds in X_{F_∞,S} with cokernel of order 2. Its T-smoothed version has a principal Fitting
  ideal given by the 2-adic L-function.

Its results on minus class groups of CM fields over the cyclotomic tower (§3, Thms 3.1–3.7) and the
link to the totally real side (Prop 4.4) are stated for odd p only. It states no Tate-twisted bound
and nothing about our module Ш⁻. Our proof does not use [Ku25]. It uses the same input, [DKSW] at
every layer, directly.

Does Theorem A(2) follow from [Ku25]? We think it is probably deducible. One would apply Thm 4.1 to
E⁺ ⊂ E = E⁺(μ_4), pass from X_{E⁺_∞,S} to the odd twisted cohomology of E by Lemma 4.2(1), and then
specialise at a power of κ. That route needs a 2-adic descent with possible trivial zeros, and a
comparison with the local condition D_A ∩ ker κ above 2. [Ku25] does not carry these out, and we have
not. So we do not claim that Theorem A(2) is new in substance. Our contribution is an explicit bound
for this cocycle module and its application to the GRH argument. That bound may be deducible from
[Ku25].

**What we do claim.**

1. **An explicit bound for the exact module.** It holds for the raw cocycle module the GRH proof
   uses: cocycles rather than classes, oddness with no coefficient sign, and the local set
   D_A ∩ ker κ. The bound is the product of [E:F]/2 smoothed L-values, a generator count g_E and an
   elementary local factor Y_e, with the cost v_O(2) of the restriction kernel at 2. It does not
   depend on n. Uniformity in n is not a separate novelty: once (DKSW) applies at every layer with
   fixed S, T, it follows formally from the generator bound and the restriction-kernel estimate.
2. **Its use in GRH.** Corollary B replaces the Jacobi-sum argument of OddSha.lean, which needs
   E ⊂ ℚ(μ_N), in step 9 of Alpöge's proof.

Related work we have not used: Dasgupta–Kakde–Silliman [DKS] use norm-compatible families and inverse
limits integrally at weight 0. Taleb [Ta] proves an equivariant main conjecture at all primes and the
Coates–Sinnott conjecture, assuming μ = 0 and the 2-adic main conjecture. (Taleb was pointed out by
the Codex referee; we have checked only the abstract.) GP use cyclotomic twisting and descent at odd
primes.

The ℓ = 2 bound rests on an unrefereed preprint [DKSW]. Any paper using it must say so.

**Repairs merged.** From the L9-ATTACK-2 reviews: the specialisation map g ↦ κ(g)^{−e}ḡ (Codex); two
smoothing primes of distinct odd residue characteristic (Codex); qᵢ ∤ w(E)·N𝔣(E/F) (Opus R1);
Θ_∞ ∈ lim ℤ₂[G_k]_− (Opus R2); d := [E:ℚ] (Opus R3); the convention cited from DKSW (4) (Fable); qᵢ
unramified in E (Fable); oddness with no coefficient sign, checked against SelmerModules.lean l.185
(Fable's condition 3). From CODEX-THEOREM-A-REVIEW-2026-11-28: Step 4 is now an exact identity
(DR (0.4), (0.5) = (8.2), k = e+1), and the Θ^# remark is removed. Step 5 is spelled out. Both
smoothing primes are kept and the single-prime aside (former "A_e = q^M·a_e") is deleted. The novelty
section is narrowed. From THEOREM-A-CITATIONS: the GP authors, title and journal version, NSW (8.3.18),
the GP Prop 7.17(2) hypotheses (the proposition is no longer used), the DK and DR pages, DKSW's "[15]", the Soulé citation (replaced by a
one-line argument), the RS constant, and §6 integrality via GP (2.4).

## 8. Corollary B: the form consumed by step 9

**Corollary B.** Let F, E, S, T be as in Theorem A, with √−1 ∈ E, and let t ≥ 1. Put

  X := 2 · h_E · ∏_{0<e<t} |a_e|^{g_E} · Y_e ∈ ℤ_{>0}.

Then, for every prime ℓ, every O, every e < t and every n ≥ 0,

  length_O Ш⁻(ℓ, E, O, e, n) ≤ v_O(X),

where for e = 0, Ш⁻ is the Lean module of everywhere-unramified homomorphisms. Moreover, with
P := max{3, d, t, log D_E, log h_E, log N𝔮₁, log N𝔮₂},

  log X ≤ 17 P⁵.

In particular log X ≤ x^{2000} whenever P ≤ x^{399} and x ≥ 2.

*Proof.* For e = 0: an unramified homomorphism factors through Cl(E)⊗ℤ_ℓ, so its length is at most
v_O(h_E). This is `New.length_shaOdd_zero_le_addVal_classNumber` (OddSha.lean l.317), proved in Lean
for every CM field. For e ≥ 1, Theorem A applies, and each of v_O(2) + g_E v_O(a_e) and
v_O(a_e Y_e) is ≤ v_O(X).

Size. Let ψ ∈ Ψ_e. By (FE) with k = e + 1, and using ζ_F(k) ≤ ζ(2)^{r_F} and
2ζ(2)/(2π) < 1, we get |L(ψ⁻¹, −e)| ≤ (D_F N𝔣_ψ)^{e+1/2}(e!)^{r_F}. Each Euler factor has absolute value
at most 2N𝔭^e at S and 2N𝔮^{e+1} at T. The conductor–discriminant formula gives
∑_{ψ∈Ψ_e} log(D_F N𝔣_ψ) ≤ log D_E. Also ∑_{𝔭∈S_f}(log 2 + e log N𝔭) ≤ 2(e+1)P, and (r/2)·r_F = d/2.
Hence

  log|a_e| ≤ (e+½)P + (d/2)(e log e + 2(e+1)P + 3(e+1)P) ≤ 4P³.

Next, g_E ≤ log₂h_E + 2d ≤ 4P. The Rosser–Schoenfeld bound θ(x) ≤ ψ(x) < 1.03883x for x > 0
[RS, Thm 12, p. 71] gives log Y_e ≤ d(log e + 1.04d + 1.04(de+1)) ≤ 2.1P³. Summing over 0 < e < t,

  log X ≤ log 2 + log h_E + 16P⁵ + 2.1P⁴ ≤ 17P⁵.  ∎

*Application.* In Alpöge's construction E, t and the conductor grow with x, and nothing is chosen after
E (L9-ATTACK-1 §1). Corollary B therefore needs P ≤ x^{399} for the actual E = H·K(ζ_{q₁}) and smoothing
primes. L9-ATTACK-1 §1 records sizes such as towerExp ≤ 32 log x and f ≤ x^{12}, which would put P far
below x^{399}. That substitution is bookkeeping outside Theorem A. No reviewer has checked it, and it
must be checked against Sizes.lean and AdmissibleData.lean. The smoothing primes can be taken with
log N𝔮ᵢ = O(log(d D_E)), since only finitely many primes divide w(E)N𝔣(E/F). Taking qᵢ ≥ 3 coprime to
these suffices.

## References

- [BG] D. Burns, C. Greither, *On the equivariant Tamagawa number conjecture for Tate motives*, Invent.
  Math. 153 (2003), 303–359.
- [DK] S. Dasgupta, M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. (2) 197 (2023), no. 1,
  289–388, doi:10.4007/annals.2023.197.1.5.
- [DKS] S. Dasgupta, M. Kakde, J. Silliman, arXiv:2312.09849, Theorem 1 (weight 0) and §1.1.
- [DKSW] S. Dasgupta, M. Kakde, J. Silliman, J. Wang, *The Brumer–Stark conjecture over ℤ*,
  arXiv:2310.16399v1 (25 Oct 2023), preprint, no journal reference. Used: §1.1, §1.2, eqs. (4), (8),
  (9), Thm 2.4.
- [DR] P. Deligne, K. Ribet, *Values of abelian L-functions at negative integers over totally real
  fields*, Invent. Math. 59 (1980), no. 3, 227–286. Used: (0.4), (0.5) = (8.2), §1.
- [Fl] M. Flach, *On the cyclotomic main conjecture for the prime 2*, J. reine angew. Math. 661 (2011),
  1–36, doi:10.1515/CRELLE.2011.082.
- [GP] R. Gambheera, C. D. Popescu, *An unconditional equivariant main conjecture in Iwasawa theory and
  applications*, Res. Math. Sci. 12 (2025), no. 4, Paper No. 95, doi:10.1007/s40687-025-00578-8
  (online 25 Nov 2025); arXiv:2303.13603 (v1, 23 Mar 2023; the arXiv listing title omits
  "equivariant"). Used, with arXiv v1 numbering: Thm 7.16 and §2 (2.2)–(2.4). Prop 7.17(2) is mentioned in §5(e) for comparison only. The journal
  metadata is from the Crossref record of the DOI. The Springer landing page redirected to a sign-in
  check, so we did not read the published text.
- [JN] H. Johnston, A. Nickel, *An unconditional proof of the abelian equivariant Iwasawa main
  conjecture and applications*, arXiv:2010.03186; to appear in Amer. J. Math. (listed as forthcoming
  by the journal; no volume found).
- [Ku03] M. Kurihara, *Iwasawa theory and Fitting ideals*, J. reine angew. Math. 561 (2003), 39–86,
  §12.
- [Ku25] M. Kurihara, *On class groups and Iwasawa modules of CM-fields*, in *Arithmetic of
  L-Functions*, EMS Ser. Congr. Rep., EMS Press, 2025, 149–183, doi:10.4171/ECR/20/6. Read in the
  author's version (kurihara.math.keio.ac.jp/ClassGroupsIwasawaModules.pdf). Used: Thm 4.1,
  Lemma 4.2, §3, Prop 4.4.
- [NSW] J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Thm 8.6.7,
  (8.3.18) (checked against online ed. 2.3). J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed.,
  Thm I.4.10(a).
- [RS] J. B. Rosser, L. Schoenfeld, *Approximate formulas for some functions of prime numbers*,
  Illinois J. Math. 6 (1962), 64–94, Thm 12. (Checked via a secondary source, not the paper.)
- [Ta] R. Taleb, *An equivariant main conjecture in Iwasawa theory and the Coates–Sinnott conjecture*,
  Doc. Math. 18 (2013), 749–783, doi:10.4171/dm/413.
- [Wi] A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. 131 (1990), 493–540.
- P. Cassou-Noguès, Invent. Math. 51 (1979) (integrality, via [GP, (2.4)]).
- L. Alpöge, proof of GRH for Dirichlet L-functions (remark at alpo.ge/remark.pdf); Lean development
  lsernau/grh-lean.

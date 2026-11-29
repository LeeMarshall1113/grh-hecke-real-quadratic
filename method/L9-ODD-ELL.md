# L9, odd ℓ and assembly into one X

## Verdict: PROVED-MODULO one cited theorem (Gambheera–Popescu Thm 7.16) and standard duality

For odd ℓ and 1 ≤ e < t, uniformly in n and O:

  length_O shaOdd(ℓ, E, O, e, n) ≤ v_O(a_e) + v_O(Y_e),

where a_e is the same integer as in L9-ATTACK-2 (after the Codex repair) and Y_e is an explicit
local factor that is trivial for ℓ > de + 1. There is **no generator count**. The odd-ℓ part therefore
adds only O(d²t²) to log X. Option A, the ℓ = 2 argument run at every ℓ, does **not** give a polynomial
X on its own (§1). Option B does, but with one change from the brief: apply GP Thm 7.16 to the
**quadratic** extension E/E⁺, not to E/F. There the group ring at odd ℓ is a product of two copies of
ℤ_ℓ, so the Fitting ideal is exactly an order. Over ℤ_ℓ[Gal(E/F)] with ℓ | [E:F], going from a
Fitting ideal to an order needs a norm lemma that I could not prove cleanly.

Notation: d = [E:ℚ]; m = e + 1 ≥ 2; ν is the exponent in O/ℓ^ν (the brief's n). S = S_∞ ∪ S_ram(E/F),
as in ATTACK-2. 𝔮₁, 𝔮₂ are the two smoothing primes of ATTACK-2: odd residue characteristics
q₁ ≠ q₂, qᵢ ∤ w(E)·cond(E). And

  a_e = ∏_{ψ(c)=(−1)^{e+1}} (1−ψ⁻¹(𝔮₁)N𝔮₁^{m})(1−ψ⁻¹(𝔮₂)N𝔮₂^{m}) L_S(ψ⁻¹, −e) ∈ ℤ∖{0}.

## 1. Option A fails to be polynomial (as the brief feared)

Restricting to K = E(μ_ℓ) and running Steps 1–6 of ATTACK-2 over K gives length ≤ g_ℓ·v_ℓ(a_e) + O(1),
where g_ℓ ≥ the number of local generators, Σ_{v|ℓ}[K_v:ℚ_ℓ] = [K:ℚ]. For ℓ ∤ disc(E) that is
d(ℓ−1). The primes ℓ | a_e can be as large as |a_e| = exp(poly). So Σ_ℓ g_ℓ v_ℓ(a_e) log ℓ can reach
about d·|a_e|·log|a_e|: log X is exponential in the size parameters.

The ω^{−e}-eigenspace refinement cuts g_ℓ down to the F_ℓ-dimension of a mod-ℓ Selmer group over E.
But an annihilator bounds only the exponent of a module, not its rank. Bounding that dimension needs an
order statement, which is Option B anyway. Option A stays useful as an independent check for ℓ ≤ poly.

## 2. Argument (odd ℓ, e ≥ 1)

**(a) Reduce to O = ℤ_ℓ.** O is free of rank r = e_O·f_O over ℤ_ℓ, and the twist acts by scalars in
ℤ_ℓ. All defining conditions of shaOdd are coordinatewise, so shaOdd(O) ≅ shaOdd(ℤ_ℓ)^r as
ℤ_ℓ-modules. Hence length_O = e_O·length_{ℤ_ℓ} shaOdd(ℤ_ℓ), while v_O = e_O·v_ℓ on integers.

**(b) Cocycles to classes, injectively.** Put M = ℤ/ℓ^ν(−e). Let z ∈ shaOdd be zero on the inertia
groups away from ℓ, and let N be their normal closure. Since κ is unramified there, the cocycle rule
gives z|N = 0, so z factors through G_{E,Σ}, Σ = {v | ℓ∞}. A coboundary b(g) = (κ^{−e}(g)−1)x satisfies
b(cgc) = b(g), because κ(cgc) = κ(g). Oddness then forces 2b = 0, so b = 0 since ℓ is odd. Hence
z ↦ [z] ∈ H¹(G_{E,Σ}, M) is injective.

Let c act by (c*z)(g) = c·z(cgc) = (−1)^e z(cgc). Odd z then has c*z = (−1)^{e+1} z, so the image lies
in the ε-eigenspace, ε = (−1)^{e+1} = (−1)^m.

**(c) Local condition.** In the Lean file `shaLocalSet` (SelmerModules.lean, read directly), for
e ≠ 0, is the set of g ∈ D_A with κ(g) = 1, for places A | ℓ. Let H_A = D_A ∩ ker κ. Then z|D_A is
inflated from D_A/H_A ≅ U := κ(D_A) ⊆ ℤ_ℓ^×, and κ^{−e} is trivial on H_A. This gives a map
shaOdd → ⊕_{w|ℓ} K_w with K_w = H¹(U_w, M). Inflation on H¹ is injective, so the kernel lies in
Sha¹_Σ(M)^ε.

K_w is small. Write U = μ' × (1+ℓ^aℤ_ℓ). The index of U in ℤ_ℓ^× is [E_w ∩ ℚ_ℓ(μ_{ℓ^∞}):ℚ_ℓ], which
divides d_w = [E_w:ℚ_ℓ]. So |μ'| ≥ (ℓ−1)/d_w and ℓ^{a−1} | d_w.
- If ω^{−e}|μ' ≠ 1 then M^{μ'} = 0 and K_w = 0.
- Otherwise |μ'| divides e, which forces ℓ ≤ de + 1, and K_w = M/(u^{e}−1)M has length
  ≤ a + v_ℓ(e) ≤ 1 + v_ℓ(d_w) + v_ℓ(e).

So Σ_w length K_w ≤ v_ℓ(Y_e) with Y_e := (e · lcm(1,…,d) · ∏_{p ≤ de+1} p)^d, and K_w = 0 for
ℓ > de + 1.

**(d) Duality.** Poitou–Tate gives Sha¹_Σ(M) ≅ Sha²_Σ(ℤ/ℓ^ν(m))^∨, with ⟨cx, cy⟩ = ⟨x, y⟩ because c
preserves local invariants. So, ℓ being odd, (Sha¹)^ε is dual to (Sha²)^ε. Since cd_ℓ G_{E,Σ} = 2,
H²(ℤ/ℓ^ν(m)) = H²(G_{E,Σ}, ℤ_ℓ(m))/ℓ^ν. Hence

  length (Sha¹)^ε ≤ length e_m H²(O_E[1/ℓ], ℤ_ℓ(m)) ≤ length e_m H²(O_{E,S}[1/ℓ], ℤ_ℓ(m)),

with e_m = (1+(−1)^m j)/2. The last map is the localisation (Gysin) injection: its kernel is a quotient
of ⊕ H⁰(k(v), ℤ_ℓ(m−1)) = 0 for m ≥ 2. Everything is uniform in ν.

**(e) The order, from GP Thm 7.16 for K/k = E/E⁺.** The hypotheses hold: E/E⁺ is abelian, E⁺ is
totally real, the S above (places of E⁺ over S_F) contains S_ram(E/E⁺) ∪ S_∞, n = m ≥ 2 and p = ℓ > 2.
Now R = ℤ_ℓ[⟨j⟩] = e_mℤ_ℓ × (1−e_m)ℤ_ℓ and Θ_S(1−m) = e_mΘ_S(1−m), and Fitting ideals split along the
two factors. Projecting the theorem to the e_m factor gives

  #e_m H² = #H¹_tors · |χ_m(Θ_{S,E/E⁺}(1−m))|_ℓ^{−1}.

Here H¹_tors = H⁰(E, ℚ_ℓ/ℤ_ℓ(m)) (GP Prop 7.17(2) says e_m acts as the identity on it), and χ_m is
the character of ⟨j⟩ with χ_m(j) = (−1)^m. By GP's definition (§2, Θ^T_{S}(s) built from σ_v^{−1}),
χ(Θ_S(s)) = L_S(χ⁻¹, s). Ind_{E⁺}^{F} χ_m = ⊕_{ψ(j)=(−1)^m} ψ, with the same S-Euler factors removed, so

  v_ℓ(#e_m H²) = v_ℓ(w_m(E)) + v_ℓ(∏_{ψ(c)=(−1)^{e+1}} L_S(ψ⁻¹, −e)).

The set of ψ is closed under inversion, so the sign convention is immaterial.

**(f) Absorb w_m into the smoothing.** Choose i with qᵢ ≠ ℓ. The element δ = ∏_{𝔔|𝔮ᵢ}(1−σ_𝔔⁻¹N𝔔^m)
kills H¹_tors. Its χ_m-value, ∏_ψ(1−ψ⁻¹(𝔮ᵢ)N𝔮ᵢ^m), therefore has v_ℓ ≥ v_ℓ(w_m(E)). The other
smoothing factor is a non-zero rational integer. Hence v_ℓ(#e_mH²) ≤ v_ℓ(a_e).

**(g) Conclusion.** length_O shaOdd(ℓ, E, O, e, ν) ≤ e_O·(v_ℓ(a_e) + v_ℓ(Y_e)) = v_O(a_e·Y_e). In
particular shaOdd vanishes for odd ℓ ∤ a_e with ℓ > de+1, as the brief predicted.

Integrality of a_e is not needed for (a)–(g), only for X to be an integer. It comes from GP (2.4)
(Cassou-Noguès, Deligne–Ribet): Θ^T_S(1−m) ∈ ℤ[G] when E_T^× is torsion-free, which holds since
q₁ ∤ w(E). a_e is then a product of algebraic integers that is also rational, so a_e ∈ ℤ. This agrees
with ATTACK-2's Codex repair.

## 3. e = 0

`New.length_shaOdd_zero_le_addVal_classNumber` (OddSha.lean, l. 317) assumes only
`[Field E] [NumberField E] [IsCMField E] [Algebra E Ω]`. It has no `h_sub : E ⊆ ℚ(μ_N)`, so it holds
for any CM field E and every prime ℓ, 2 included: length ≤ v_O(h_E). Verified from the source.

## 4. The final X and its size

With g = ⌊log₂ h_E⌋ + 3d ≥ 1 (ATTACK-2 Step 5):

  **X = 2 · h_E · ∏_{0<e<t} |a_e|^g · Y_e.**

Each case is bounded by the valuation of a divisor of X:
- e = 0, any ℓ: v_O(h_E).
- ℓ = 2, e ≥ 1: v_O(2) + g·v_O(a_e) (ATTACK-2).
- ℓ odd, e ≥ 1: v_O(a_e) + v_O(Y_e) ≤ v_O(|a_e|^g Y_e).

Size: log X ≤ log 2 + log h_E + g·Σ_e log|a_e| + Σ_e log Y_e. Each term:
- log h_E ≤ poly(d, log D_E) (Minkowski).
- log|a_e| ≤ C·d·e·log(eNq) + poly (ATTACK-2 Step 7).
- log Y_e ≤ d(log e + 1.04 d + 1.02(de+1)) (Chebyshev bounds on ψ and θ).

So the odd-ℓ part adds O(d²t²), and log X ≤ (log₂h_E + 3d)·t·max_e log|a_e| + O(d²t² + log h_E),
which is polynomial and dominated by X₂ as before.

## 5. Sources

- Gambheera–Popescu, arXiv 2303.13603v1 (23 Mar 2023), read in the PDF:
  - **Thm 7.16:** "(Fitt_{Zp[G]} H¹_K(S,p,n)_tors)·Θ_{S,K/k}(1−n) = e_n(K/k)·Fitt_{Zp[G]} H²_K(S,p,n)",
    for K/k abelian, S ⊇ S_ram ∪ S_∞, n ≥ 2, p > 2, where H^i = H^i_et(O_{K,S}[1/p], Zp(n)). It is
    proved unconditionally (no μ = 0) in §7.3. Thm 7.14 is its K-theory form.
  - **Prop 7.17(2):** e_n·(H¹)_tors = (H¹)_tors.
  - **§2, (2.2)–(2.4):** the definition of Θ^T_S(s); integrality (2.4).
  - The text before Thm 7.16 gives e_nΘ_S(1−n) = Θ_S(1−n) and δ_T(1−n) = ∏(1−σ_v⁻¹Nv^n).
- OddSha.lean and SelmerModules.lean (lsernau/grh-lean), read via gh: `shaOdd`, `shaLocalSet`,
  `tateTwist`, and the e = 0 lemma.
- From memory (theorem numbers not checked):
  - Poitou–Tate for Sha¹/Sha² and cd_ℓ G_{E,Σ} = 2 for odd ℓ (Milne, ADT I.4.10; NSW 8.6.7, 8.3.17).
  - The localisation sequence for H²(·, ℤ_ℓ(m)) (Soulé 1979).

## 6. Unchecked

1. GP's proof internals. Thm 7.16 rests on their Thm 6.30 and on the reduction lemmas 6.12–6.15 of
   Greither–Popescu [11], which I did not read. I also did not check GP's publication status beyond
   arXiv v1.
2. That GP's Galois action on H² is the conjugation action I use (only the involution j matters).
3. The c-equivariance of the Poitou–Tate pairing and the eigenspace matching in (d). This is standard,
   but no reviewer has checked it.
4. The local computation in (c), in particular the index argument giving ℓ^{a−1} | d_w.
5. The size constants are schematic. Only polynomiality is claimed.
6. Second reader: none yet. The switch from E/F to E/E⁺ (§0) is the step most worth attacking.

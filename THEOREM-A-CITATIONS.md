# Theorem A: citation and novelty check

*2026-11-28. Checked against the sources themselves: arXiv TeX and PDF of 2310.16399v1 and 2303.13603v1, a scan of DR (Ribet's site), NSW online ed. 2.3, and Milne ADT (2nd ed. PDF). THEOREM-A.md is unchanged.*

## 1. Marked items

| Item in THEOREM-A.md | What the source says | Verdict |
|---|---|---|
| [DKSW] title | "The Brumer–Stark Conjecture over ℤ", Dasgupta–Kakde–Silliman–Wang. Only v1 (25 Oct 2023), no journal reference. | MATCH |
| [DKSW, Thm 2.4, eq. (9)] | Thm 2.4 gives Θ^#_{S,T}/2^{n−1} ∈ Ann((Cl^T(H)_−)^∨) as (8), or equivalently Θ_{S,T}/2^{n−1} ∈ Ann_{ℤ[G]_−}(Cl^T(H)_−) as (9). Here n = [F:ℚ], S ⊇ S_∞ ∪ S_ram, S ∩ T = ∅, and T meets the DR condition (§1.1). No condition at 2. In the proof Σ = {w} ∪ {v ∈ S_ram, v ∣ 2}, which uses (A4). | MATCH |
| [DKSW, eq. (4)] | χ(Θ_Σ^{Σ′}/2^t) = L_{Σ,Σ′}(χ⁻¹,0)/2^t, stated **for odd χ only**, for an element of ℤ_p[G]_−. The draft says "every χ". That is harmless, because even χ give 0 when S ⊇ S_∞. | MATCH (wording) |
| [DKSW, §1.1] DR condition; [§1.2] M_− | §1.1 says T contains two primes of different residue characteristic, or one prime of residue characteristic > n+1. §1.2 defines M_− = M/(1+c)M. | MATCH |
| "DKSW cite [9] Corollary 8.9" | The printed citation is **[15]** Corollary 8.9 (PDF l.242). | MISMATCH (bracket number) |
| [DK] pages | Ann. of Math. (2) 197 (2023), no. 1, **289–388**, doi 10.4007/annals.2023.197.1.5 | fill in |
| [DR] pages | Invent. Math. 59 (1980), no. 3, **227–286** | fill in |
| [DR, (0.4)] | Integrality theorem. If φ = Σ_k ε_k 𝒩𝔵^{k−1} ∈ ℤ_p for every prime-to-𝔣 ideal 𝔵, then Σ_k Δ_c(1−k, ε_k) ∈ ℤ_p, where Δ_c(1−k,ε) = L(1−k,ε) − 𝒩(c)^k L(1−k,ε_c) and ε_c(x) = ε(cx). It holds for any prime p, 2 included. | MATCH |
| [DR, (0.5)] | μ_{c,k} : ε ↦ Δ_c(1−k,ε) is a ℤ_p-valued measure, and μ_{c,k} = 𝒩^{k−1}μ_{c,1}. It lives on G, the ray class group mod 𝔣p^∞ (𝔣 divisible by every prime above p). | MATCH |
| [DR, §8] | (8.2) Main Theorem: μ_c is a measure with values in ℤ̂, and ∫ε𝒩^{k−1}dμ_c = Δ_c(1−k,ε). Better to cite "(0.5) = (8.2)". | MATCH |
| [DR, Cor 8.9] | For each odd ε, Δ_c(0,ε) ∈ 2^{r−1}ℤ̂. This is the weight-0 extra 2-divisibility. Theorem A does not use it. | MATCH (not used) |
| Integrality of Θ_{S′,T′} [DR; Cassou-Noguès] | GP (2.4): Θ^T_{S,H/F}(1−n) ∈ ℤ[G] for all n ≥ 1, if H_T^× is torsion-free and S ⊇ S_ram. It is credited to Cassou-Noguès (Invent. Math. 51, 1979) and DR. Two T-primes of distinct residue characteristic give torsion-freeness. | MATCH. §1.1's "excludes μ_q" is GP's hypothesis only for a single 𝔮. |
| [GP] authors, title | **Rusiru** Gambheera, Cristian D. Popescu (the draft has "T."). The arXiv listing says "An unconditional main conjecture in Iwasawa theory and applications". The PDF title says "An Unconditional **Equivariant** Main Conjecture in Iwasawa Theory and Applications". Only v1 (23 Mar 2023), no journal found. The later arXiv 2503.23192 (GP) and 2503.23320 (Gambheera) are separate papers with p > 2. | MISMATCH (initial). Fill in the title. |
| [GP, Thm 7.16] | (K/k,S) abelian with S ⊇ S_ram ∪ S_∞, n ≥ 2, p > 2: Fitt(H¹_K(S,p,n)^tors)·Θ_{S,K/k}(1−n) = e_n(K/k)·Fitt(H²_K(S,p,n)), with H^i = H^i_et(O_{K,S}[1/p], ℤ_p(n)) and e_n = ∏_{v∈S_∞(k)}(1+(−1)^nσ_v)/2. k totally real is not required (e_n = 0 otherwise). For E/E⁺, e_n = (1+(−1)^n j)/2. | MATCH |
| [GP, Prop 7.17(2)] | e_n(H¹_K)^tors = (H¹_K)^tors ≅ ℤ_p(n)_Γ. It is stated **under the reduced hypotheses** (K CM, S_p ⊆ S, μ_p ⊆ K). §5(e) uses it for general E. The needed fact is elementary: j acts on H⁰(E,ℚ_ℓ/ℤ_ℓ(m)) by (−1)^m. State it that way, or cite it with the hypotheses. | MATCH (with caveat) |
| [GP, §2 (2.2)–(2.4)] | Θ^T_{S,H/F}(s) = ∏_{v∉S}(1−e_vσ_v⁻¹Nv^{−s})⁻¹ ∏_{v∈T}(1−e_vσ_v⁻¹Nv^{1−s}). So χ(Θ) = L_{S,T}(χ⁻¹,s), the same σ⁻¹ convention as DKSW. (2.2) is compatibility under projection, (2.3) is rationality, (2.4) is integrality. | MATCH |
| [NSW, Thm 8.6.7] | (8.6.7) Poitou–Tate duality: for A a finitely generated G_S-module with #tor(A) ∈ ℕ(S), there is a perfect pairing Ш¹(G_S,A′) × Ш²(G_S,A) → ℚ/ℤ. | MATCH |
| [NSW, (8.3.17)–(8.3.18)] | (8.3.17) concerns **function fields** (scd_p G_S = 2). (8.3.18): if S_p ∪ S_∞ ⊆ S and k is totally imaginary when p = 2, then cd_p G_S ≤ 2. Only ≤ 2 is needed. | MISMATCH: cite (8.3.18) only, and say "≤ 2" |
| [Milne ADT, Thm I.4.10] | Thm 4.10(a): for M finite of order a unit on S, Ш¹_S(K,M) and Ш²_S(K,M^D) are finite and dual. | MATCH |
| [Soulé] | Invent. Math. 55 (1979) 251–295. No statement number found. None is needed: ⊕_v H⁰(k(v), ℤ_ℓ(m−1)) = 0 for m ≥ 2. | NOT FOUND (unnecessary) |
| [RS, Thm 12] | Illinois J. Math. 6 (1962) 64–94, Thm 12 (p. 71): ψ(x) < 1.03883x for x > 0. Checked via Metamath ax-ros335, not the paper. | MATCH (secondary) |

## 2. The 2-adic Deligne–Ribet step (§4 Step 4)

**The measure.** DR (0.5) and (8.2) give, for every c ∈ G, a measure μ_c = μ_{c,1} on G = Gal(F_S^{ab}/F). Its values are in ℤ̂, so in ℤ₂ in particular. Here S_f is the set of primes dividing 𝔣p, the ray class group mod 𝔣p^∞ allows ramification at ∞, and L is the S_f-imprimitive L-function. Take c = Frob_{𝔮₁}, with 𝔮₁ ∉ S and q₁ odd. This is the draft's μ_{𝔮₁}. It requires 𝔮₁ prime to 𝔣·2, which (T1)/(T2) ensure. G_∞ = Gal(E_∞/F) is a quotient of G because S ⊇ {𝔭 ∣ 2} ∪ S_ram. **Integral at 2: yes, unconditionally.** (0.4)/(8.2) carry no restriction on p.

**Interpolation.** With 𝒩 = κ (arithmetic Frobenius at 𝔵 maps to N𝔵):

∫χκ^e dμ_c = ∫χ dμ_{c,e+1} = Δ_c(−e,χ) = (1 − χ(𝔮₁)N𝔮₁^{e+1}) L_S(χ,−e).

So "μ_{c,k} = 𝒩^{k−1}μ_{c,1} with k−1 = e" is exactly right. **There is no sign ambiguity.** The equality is exact, so "up to a sign" and "a_e^{(2)} = ±a_e" can become "=". At weight 0, μ_c of the coset σ equals ζ_S(σ,0) − N𝔮₁·ζ_S(c⁻¹σ,0). Summed against χ, this gives (1−χ(𝔮₁)N𝔮₁)L_S(χ,0), which is DKSW's (2) with T = {𝔮₁}.

**The second smoothing.** μ_T = (δ₁ − N𝔮₂δ_{σ_{𝔮₂}}) ∗ μ_{𝔮₁} is still ℤ₂-valued, being an integer combination of translates. Against χκ^e it contributes the factor 1 − χ(𝔮₂)N𝔮₂·N𝔮₂^e = 1 − χ(𝔮₂)N𝔮₂^{e+1}. Hence ∫ψ⁻¹κ^e dμ_T = L_{S,T}(ψ⁻¹,−e). The inversion step is also correct: Θ_k = Σζ_{S,T}(σ,0)σ⁻¹, so ρ_ψ(Θ_∞) = ∫(κ^{−e}ψ)(σ⁻¹)dμ_T. **The source gives exactly what Step 4 uses.**

**Small points.**
1. Cite "(0.5) = (8.2)". (0.4) is the integrality form.
2. DR assumes K ≠ ℚ only in the modular-forms part. For F = ℚ the measure is classical (DR §1).
3. Cor 8.9 is a weight-0, odd-ε refinement. Theorem A does not need it.
4. The integrality of a_e follows directly from GP (2.4) at n = e+1, because Θ^T_S(−e) ∈ ℤ[G]. That is a cleaner reference for §6.

## 3. Novelty

**Odd ℓ: not new. It is essentially a corollary of a stated theorem.** GP Thm 7.16 (refined Coates–Sinnott in étale form, unconditional, p > 2) gives #e_mH²(O_{K,S}[1/p], ℤ_p(m)) as Θ_{S,K/k}(1−m) times the order of H¹_tors. §5 applies it to E/E⁺ and adds Poitou–Tate and an elementary local term. The step to Ш⁻ is routine. Earlier versions:
- Wiles, Ann. of Math. 131 (1990) 493–540. The main conjecture gives orders of ε-parts of H² by L-values for odd p. The exact theorem number was not checked.
- Burns–Greither, Invent. Math. 153 (2003). They compute the Fitting ideal of H²(O_F[1/S], ℤ_p(r)) for F/ℚ abelian, p odd.
- Kurihara, J. reine angew. Math. 561 (2003) 39–86, §12 (Thm 12.2, Cors 12.3–12.5). Twisted Stickelberger elements lie in Fitt H²(O_F[1/p], ℤ_p(r)) for F/k abelian with k totally real, under hypotheses. For F/ℚ abelian it gives a refinement of Coates–Sinnott Conjecture 1.
- Ellerbrock–Nickel, arXiv 2203.12945 v2. Annihilation of higher K-groups by Stickelberger elements, "ignoring 2-primary parts" (abstract).
- Johnston–Nickel, arXiv 2010.03186 (Amer. J. Math., per the Exeter repository). Coates–Sinnott away from 2.

**ℓ = 2, F = ℚ: known in substance.** The ETNC for Tate motives ℚ(r)_L, with L/ℚ abelian and r ∈ ℤ, is proved by Burns–Greither 2003 for odd p and completed at 2 by Flach (J. reine angew. Math. 661 (2011), doi 10.1515/CRELLE.2011.082). It determines the 2-parts of the twisted H². This covers the E ⊂ ℚ(μ_N) case that OddSha.lean handles.

**ℓ = 2, general totally real F: no stated result found.**
- DKS (arXiv 2312.09849, l.320) say in Dec 2023 that the ETNC should imply the main conjecture at p = 2, but no proof is in the literature. They point to Atsuta, JNT 204 (2019) 624–660, which proves it at 2 assuming μ = 0 and Leopoldt.
- **Closest statement:** M. Kurihara, "On class groups and Iwasawa modules of CM-fields", EMS Ser. Congr. Rep. (2025) pp. 149–183, doi 10.4171/ECR/20/6. From its abstract: using DKSW, it gives a simpler proof of the equivariant Iwasawa main conjecture **including p = 2**. It also computes unconditionally the Fitting ideal of the Pontryagin dual of the minus class group of the cyclotomic ℤ_p-extension of a CM field.
- Theorem A(2) uses only annihilation of X′_− by Θ_∞, which is weaker than the Fitting-ideal statement, then specialises at κ^{−e}. An expert would likely call A(2) a corollary of Kurihara 2025 plus descent. The full text is paywalled and was **not read**, so whether a twisted statement appears there is unchecked. **Read it before claiming novelty.**
- GP 2503.23192 and Gambheera 2503.23320 are p > 2 only. No "higher Brumer–Stark" paper found treats 2-parts for general F.

**Verdict.** A(1) is a corollary of GP 7.16 plus Poitou–Tate. A(2) is known for F = ℚ (Flach plus Burns–Greither). For general F it appears unstated, but it is close to Kurihara 2025. §7's "no new conceptual result" stance is right. The list of contributions should cite Kurihara 2025 and Flach 2011.

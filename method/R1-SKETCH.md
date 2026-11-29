# R1 sketch: a tight frame without ζ-separation (coordinator, 11-28 ~7:45 pm EST)

**Where R1 is used.** `New/Derivatives/Vacuum/ShortVectors.lean`:
- `isTightFrame_orbit` (l.237) and `exists_isTightFrame_coprime` (l.508, length h = `dualResolutionFactor`, coprime to q₁).
- `exists_isTightFrame_of_coprime` (l.585): all lengths m ≥ q₁h + R(q₁+h), by the coin problem with q₁ and h.
- `New.Data.exists_isTightFrame`: length p₀p₁ = D.M.

A tight frame of length h is a family v in 𝔞₀ = E ∩ αÔ, where α is the idele of `WeilData E`, with Σ_w σ(w)·conj τ(w) = h·δ(σ,τ) for σ, τ in the CM type Φ. Every element of Φ restricts to the same embedding ι₀ of K.

**What breaks for E = H·K(ζ).**
- `phi_mul` and `Equiv.mulLeft` hold for any Galois E/K: with Φ τ := ι₀∘galOfPlace τ the group law is exact, and nothing needs it to be abelian.
- What fails is `h_split` (l.246): Σ_i σ(ζ)^i·conj τ(ζ)^i = q₁·δ needs σ ≠ τ ⇒ σ(ζ) ≠ τ(ζ). In the new E, places that differ on H agree on ζ.
- So the powers of ζ are no longer a tight frame, and the base length q₁ is gone.

**Rational construction (no group law).**
- Let b_1..b_n be a ℤ-basis of 𝔞₀, B_full the n×n matrix ι(b_k) over all embeddings ι, and G = B_full*·B_full, so G_kl = Tr_{E/ℚ}(conj b_k·b_l). G is rational, symmetric and positive definite.
- Then B_full·G⁻¹·B_full* = I, so on the rows Φ we get B·G⁻¹·B* = I_Φ.
- Write G⁻¹ = Σ_i d_i·p_i·p_iᵀ (LDLᵀ) and L = M²·N, where M clears the denominators of the p_i and N those of the d_i. Then L·G⁻¹ = Σ_i (N d_i)·(M p_i)(M p_i)ᵀ, and each N d_i is a sum of four integer squares.
- Hence u_w = Σ_k a_{w,k}·b_k ∈ 𝔞₀ satisfy Σ_w σ(u_w)·conj τ(u_w) = L·δ(σ,τ). This holds even over all embeddings.

**The problem: L is coprime to q₁ only in luck.**
- At ℓ | q₁ ramified in E, G⁻¹ has ℓ-denominators unless α makes 𝔞₀ locally self-dual.
- The relevant local form is the CM-type condition, which pairs only embeddings over ι₀. The relative diagonal idempotent e_Δ of E⊗_K E is the target: z = Σ_w u_w⊗conj u_w should equal h·e_Δ there.
- ℓ | q₀ splits in K as 𝔩·𝔩̄. Here d ≡ q₀/2 − 1 mod q₀ and d ≡ 7 mod 8; check odd ℓ.
- At 𝔩, the term u⊗conj u reads (u_𝔩) ⊗ conj(u_𝔩̄), and the components u_𝔩, u_𝔩̄ are independent (CRT).
- By polarisation (u+v)⊗conj(u+v) − u⊗conj u − v⊗conj v, with u supported at 𝔩 and v at 𝔩̄, **signed** sums of Hermitian squares span 𝔞₀,𝔩 ⊗ conj(𝔞₀,𝔩̄) locally.
- So a unit length h at ℓ is locally possible iff e_Δ ∈ 𝔞₀,𝔩 ⊗ conj 𝔞₀,𝔩̄ (up to an ℓ-unit), i.e. iff α_𝔩·conj α_𝔩̄ generates (a sublattice compatible with) the inverse relative different at 𝔩. The original β^j trick (β ∈ 𝔩 \ 𝔩̄, Tr β^j a unit) is the special case E = K(ζ).

**Remaining steps (open).**
1. Check the local condition against the actual `WeilData` definition of α, for general CM E. That class is stated for general E in the repo.
2. Global: pass from signed to positive combinations. Add T·S_pos with S_pos = D·G⁻¹, integral and positive definite, and T ≡ 0 mod every ℓ | q₁. This keeps h mod ℓ.
3. Integral sums of squares with L coprime to q₁. This is easy for odd ℓ (diagonalise over ℤ_(ℓ)). For ℓ = 2, even sub-blocks block LDL; fix it, for example by representing S with Iₙ over ℤ₂ and using a Hasse/Kneser argument, or by a direct construction.
4. Then the downstream needs of `exists_short_isTightFrame_coprime`: h ≤ the weight b, and a member with `HasUnitLinearForm`. This is the vector ζ·e(f−1) in the original.
5. Alternative design: a product frame. Take the original K(ζ)-frame (length h₀, coprime to q₁) times relative frames for the abelian steps F·K(ζ)/K(ζ) and E/F·K(ζ); lengths multiply. This only helps if the relative frames have unit length at ℓ, which is the same local question.

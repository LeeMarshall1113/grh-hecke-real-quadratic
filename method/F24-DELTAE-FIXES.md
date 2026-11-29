# F24: fixes to F18/F21 after the Fable review (deltaE, Route B)

Written 2026-11-28 (US Eastern date), 20:10 EST.

**Verdict: FIXABLE, no GAP.** Every fix that F18F21-REVIEW-FABLE.md asks for closes on paper. Two of
them need statement changes beyond F21's table:
- the τ⁻¹ in `simpleRootSum_adelicToFin` (§2);
- the entry-indexed level multiples in Box/ReducedPoints (§3, row B1).

No factor grows with k. The only k-dependent quantities are powers of ν and A. They either cancel
exactly (OrbitSize, SchurOrbit l.702, FrameMass) or are absorbed at κ_gen, as in F22.

Source: the read-only clone a local copy at 72fead102f66. It was read and
grepped only, never built. Paths below are under grh/src/New/. [V] means read, with file:line;
[R] means recalled from an earlier note.

Notation, from F18/F23:
- ϖ′ = m√−d with m = δq′/2, so ϖ̄′ = −ϖ′.
- (ϖ′) = 𝔇·𝔞 with 𝔞 integral, and A = N𝔞.
- τ is a finite idele with τÔ = 𝔞Ô, τ̄ = τ, and τ_w = 1 off supp 𝔞.
- ϖ_loc = ϖ′/τ, an element of 𝔸_f E with ϖ_loc Ô = 𝔇Ô.
- ν = A^{1/2f}, so |ϖ′|_v = m√d = ν·rd at every v.
- κ_gen = M·rd/2π, so |realM′| = ν·κ_gen.
- t = diag(a^{ϱ−i} on e_i; 1 on X₀ ⊕ Ez; ā^{−(ϱ−i)} on e*_i), and latticeBasis′ = besselLatticeBasis·t.

## 1. One character convention (review fix 1)

**Adopted: (L), the self-dual character.** It is fixed once, at Spanning/Unfolding/Setup.lean
l.240-243 [V]. The source line is
`selfDualChar := (Circle.coeHom.compAddChar (ψf E)).mulShift ↑(-S.deltaE.val⁻¹)`.
It becomes

    selfDualChar′ := (Circle.coeHom.compAddChar (ψf E)).mulShift (-(S.τ * (S.ϖ′ : 𝔸f E)⁻¹)),

so selfDualChar′ x = ψf(−τx/ϖ′) = ψf(−x/ϖ_loc). The multiplier is now a general element of 𝔸f E,
no longer `algebraMap` of an element of E.

**It is F15's object.** In 𝔸f E we have −τϖ′⁻¹ = −ϖ_loc⁻¹, so the two `mulShift`s are equal.
`charOnPlaces′ := selfDualChar′.compAddMonoidHom (adeleOfLocal T)` (GlobalSieve l.73-74 [V]) is
then F15's ψ_f(−·/ϖ_loc) restricted to T.

F15 §0 l.11 and F22 §3c say "ψ_f(−·/ϖ′) at T equals ψ_T(a⁻¹·)". That describes the *Poisson
frequency*, which is the global character written in local terms: ψ_f(−y/ϖ′) = selfDualChar′(τ⁻¹y).
It does not describe the character that charOnPlaces carries. This matches F15's correction item 1:
keep the self-dual charOnPlaces and move the twist into f′y = ratPoint(…; a⁻¹y).

**(G) is retired.** (G) is F21's choice: the global ψf(−x/ϖ′) at Setup plus "twisted
self-duality". It fails twice:
- at FillingLevel l.451, `self_dual := h_dual`, whose target FinitePlaceDensity l.81 [V] is the
  untwisted `(∀ r ∈ O, ψ (r * a) = 1) ↔ a ∈ O`;
- at BLS h_fin l.269-275 (§2).

### 1a. Re-verification under (L)

**Unfolding/BesselLevelStructure.lean (BLS) l.572-589, `forall_selfDualChar_mul_eq_one_iff` [V].**
- The statement is kept verbatim: (∀ r ∈ Ô, χ(r a) = 1) ↔ a ∈ Ô.
- The old proof does the principal cancellation through h_cancel (l.578-581) and span_deltaE
  (l.585). That cancellation needs a global ϖ, so the proof is new:
  1. Put x = −τϖ′⁻¹a. By forall_ψf_mul_eq_one_iff (Lib/Adelic/Adeles/StrongApproximation.lean
     l.177-179 [V]), the left side is equivalent to ∀ d ∈ 𝔇, d·x ∈ Ô.
  2. At each w, choose d ∈ 𝔇 with v_w(d) = exp(−mult_w 𝔇) by CRT.
  3. Since v_w(τ/ϖ′) = exp(mult_w 𝔇) (F23 hc′), d·x is integral at w exactly when a_w is.
  4. For the converse, every d ∈ 𝔇 has v_w(d) ≤ exp(−mult_w 𝔇), so a ∈ Ô gives d·x ∈ Ô.
- Size: about 25 lines, replacing l.576-589.

**Lean rows and their status under (L):**
- **BLS l.591-592 `selfDualChar_eq_one_of_mem`, and BLS l.775-797 `unipotentChar_eq_of_mem_principalLevel`** (uses it at l.797) [V]. Verbatim. The membership M⁻¹σ(u) ∈ Ô is in lattice coordinates, which is the coordinate system of `GFin`.
- **Setup l.737 `unipotentChar u = selfDualChar(ideleM⁻¹·simpleRootSum u)`** [V]. Verbatim, with selfDualChar′.
- **GlobalSieve l.62-65 `selfDualChar_apply`** [V]. Becomes rfl for mulShift(−τϖ′⁻¹). It is no longer `algebraMap`, so the callers' `simp` sets lose `map_neg, map_inv₀`; this is cosmetic.
- **GlobalSieve l.82-89, `charOnPlaces_evalPlaces` and continuity** [V]. Verbatim. They use only `selfDualChar_eq_one_of_mem`.
- **FillingLevel l.355-362 `forall_charOnPlaces_mul_eq_one_iff`** [V]. Verbatim. It reduces to BLS l.572 at l.361.
- **FillingLevel l.400-452 `exists_integralPlace`** [V]:
  - psi (l.428) is χ′ ∘ adeleOfLocal;
  - continuous_psi (l.430, const_mul) is unchanged;
  - `self_dual := h_dual` (l.451) is untwisted and matches FinitePlaceDensity l.81 [V].
  - Status: verbatim.
- **FillingLevel l.502-504 `star_neg_inv_deltaE`; l.509-521 `charOnPlaces_apply_eq_ψf`, `charOnPlaces_add_star`** [V]. star(−τϖ′⁻¹) = −τ̄·(ϖ̄′)⁻¹ = τϖ′⁻¹, using τ̄ = τ and ϖ̄′ = −ϖ′. Replace `coe_star_ringOfIntegers` by `star_mul'` together with the τ̄ field. Closes.
- **MainTerm/SiegelTopBound.lean l.64-124** [V]:
  - The multiplier becomes −τϖ′⁻¹, with inverse −ϖ′τ⁻¹;
  - h_inv (l.99) holds;
  - the skewness at l.122 comes from the previous row;
  - only T-components are used.
  - Closes.
- **Climbing l.960-1014, the test at l.982** [V]. Verbatim, through BLS l.572.

### 1b. F21 rows rewritten

These replace F21's entries for the rows named in review fix 1.

| F21 row | Site | Under (L) | Status |
|---|---|---|---|
| 21 | GlobalSieve l.62-89 | χ′ = ψf(−·/ϖ_loc). charOnPlaces′ is χ′ ∘ adeleOfLocal T. selfDualChar_apply is rfl for the 𝔸f multiplier | Closes verbatim apart from the simp set |
| 27 | BLS l.572-589 | **Untwisted** statement, kept verbatim. New place-by-place proof (§1a) | Closes. Callers unchanged |
| 28 | BLS l.591, l.775-797 | Verbatim, in lattice coordinates | Closes |
| 29 | BLS l.241-302 | The archimedean side keeps the literal realM′ = M·Φ_vϖ′/2πi. The finite side h_fin needs §2's τ⁻¹ | Closes with §2 |
| 30 | FillingLevel l.355-362, 400-452, 502-521 | Untwisted self-duality, so h_dual matches FinitePlaceDensity l.81. Skewness from τ̄ = τ and ϖ̄′ = −ϖ′ | Closes |
| 31 | SiegelTopBound l.64-124 | Multiplier −τϖ′⁻¹. The T-local character is χ′, which is self-dual | Closes |
| 33 | Climbing l.978-982 | Test against all r ∈ Ô, untwisted | Closes |

## 2. The missed consumer: simpleRootSum_adelicToFin (review fix 2)

**Source, BLS l.206-215 [V].**
`@[local simp] lemma simpleRootSum_adelicToFin (u : S.G (𝔸 E)) : simpleRootSum (S.adelicToFin u) = (simpleRootSum u).2`.
Its h_entry is proved by `simp` over latticeBasis.

**Why it changes.**
- toLatticeBasis = (U.conj LB).symm, i.e. g ↦ LB⁻¹ g LB (CongruenceSubgroups l.374-376; Setup l.333-334 [V]).
- With LB′ = LB·t, entry (i, i+1) becomes t_i⁻¹·u_{i,i+1}·t_{i+1} = a^{−(ϱ−i)}a^{ϱ−i−1}u = τ⁻¹u.
- This includes the last entry (ϱ−1, z): t_z = 1, and the z column of besselLatticeBasis is e_z (Bessel/Basic l.640-648 [V]).

**Ported lemma, and a companion:**

    simpleRootSum_adelicToFin′ : simpleRootSum (S.adelicToFin u) = τ⁻¹ * (simpleRootSum u).2
    simpleRootSum_fin_eq′      : (simpleRootSum u).2 = τ * simpleRootSum (S.adelicToFin u)

Proof: h_entry gains the factor t_i⁻¹t_{i+1} = τ⁻¹, and then `simp` with the t entries.

**Callers.**

1. **BLS l.263-285, h_fin at l.269-275 [V].** The claim is unipotentChar(adelicToFin x) = ψf z.2,
   with z = toAdele(−(Mϖ′)⁻¹)·σ(x).
   - LHS = χ′(M⁻¹τ⁻¹σ(x).2) = ψf(−ϖ′⁻¹·τ·τ⁻¹·M⁻¹σ(x).2) = ψf z.2.
   - **Closes.**
   - Under (G) the left side would be ψf(−ϖ′⁻¹τ⁻¹M⁻¹σ.2) ≠ ψf z.2. That is the second failure of (G).

2. **Climbing l.737-770, `pairOccursAt_succ`, h_char at l.765-768 [V].**
   - r = M·ϖ′·(−t) (l.756).
   - unipotentChar′ = ψf(−ϖ′⁻¹·τ·M⁻¹·τ⁻¹·Mϖ′(−t)·d) = ψf(t d).
   - **Closes**, with one extra `mul_inv_cancel` on τ before eq_of_forall_ψf_mul_eq (t dense in E).
   - The test element keeps τ⁻¹ as a finite idele. Density is used only for t ∈ E, which is unchanged.

3. **BesselFormula l.259-276, hz_fin at l.273 [V].**
   - `simp [hz, ← S.simpleRootSum_adelicToFin, hx_fin, …]` rewrites σ(x).2 backwards.
   - Use the companion instead: σ(x).2 = τ·σ(adelicToFin x) = τ·0 = 0 (from hx_fin and simpleRootSum_eq_zero_of_mem_besselH). So z.2 = 0.
   - **Closes** after replacing `←` by `simpleRootSum_fin_eq′`.

4. **SeriesPeriod l.370-398 [V].** It uses the lemma only through rows 1 and 28 (l.386-390, l.396). **Closes.**

5. **GlobalSieve l.242-263, `stdAddChar_div_deltaE` [V].**
   - Corrected right side:

         ∏_v wave(2πi/Φ_vϖ′ · Φ_v y · z_v) × charOnPlaces′ T (τ_T⁻¹ · ratToPlaces T y · evalPlaces T z.2).

   - h_fin (l.259-262): ψf(−yz/ϖ′) = χ′(τ⁻¹yz). Since τ = 1 off T (§4), τ⁻¹yz differs from adeleOfLocal T(τ_T⁻¹ y_T z_T) by an element of integralOff T, and χ′ is trivial there.
   - The archimedean factor keeps the global ϖ′.
   - This is RB2-SIEVE §3 item 3 [R], written in (L) form. **Closes.**

6. **GlobalSieve l.270-295, `mem_ratIntegralOff_of_transform_ne_zero` [V].**
   - h_arg (l.288-293) uses a·(y − adeleOfLocal T(evalPlaces T y)), which vanishes at T.
   - The new frequency carries τ⁻¹. Add one lemma: τ⁻¹·(y − adeleOfLocal T(evalPlaces T y)) = y − adeleOfLocal T(evalPlaces T y), because τ_w = 1 off T. Then l.277 is verbatim through BLS l.572.
   - **Closes.**

## 3. Consumers not read before (review fix 3)

**Hypotheses.** realM′ still satisfies the IsAdmissible fields one_le_abs_realM and abs_realM_le:
- νκ_gen ≥ κ_gen ≥ 1;
- νκ_gen ≤ b^23 by the window (F21 row 16 [R]; RP-ROUTE-B §3 [R]).

**Columns.**
- "Literal": the line holds as written for realM′.
- "κ_gen": it holds after F22's Λ_gen/κ_gen substitution, with ν-powers cancelling exactly.

| # | Site | Use | Status |
|---|---|---|---|
| B1 | RemainingTerms/Box l.259-266 `norm_basisScale_div_le_one` (one_le_abs_realM, l.263-264) [V] | lower bound only | **Literal** |
| B2 | Box l.145-181 `exists_isResidueDomain` (span_deltaE l.156, b^26 at l.170-172); Unfolding/ReducedPoints l.308-310, l.355-367, l.600-621; Setup l.400-412 [V] | Under t, the class-unipotent frame entry at (b,a) lies in M·𝔞^{e}, e = e(a,b), not in M·𝓞_E. ReducedPoints l.355-367 goes through classCoord_eq_fromBlocks, which is false with t (RB2 §4.1 [R]) | **Statement change.** levelMultiples and IsResidueDomain become entry-indexed: M·𝔞^e. Cover with M·m^e·𝓞 ⊆ M·𝔞^e (m ∈ 𝔞), giving norm_le ≤ b^26·m^e. Then norm_gramSchmidtMatrix_le (l.272-284) becomes b^26·m^e/\|realM′\|^e = b^26·(2π/(M√d))^e ≤ b^26. Closes; bodies beyond these lines not verified |
| F1 | RemainingTerms/FrameCount l.266-276 (one_le_abs_realM l.269; abs_realM_le l.272) [V] | two-sided window | **Literal** for the line. The consumer count (l.284-299) needs the ν-kept form (RB2 §4.4/§5.3 [R]): **κ_gen** |
| O1 | RemainingTerms/OrbitSize l.165-191 (l.173, l.175) [V] | window | **Literal**, and also at κ_gen |
| O2 | OrbitSize l.140-158, l.201-219 `pairingBoundConst_le_mul` [V] | ends in frameScaleProd | **κ_gen.** frameScaleProd must be Λ_gen (F22 corr. 1). Exact identity: pairingBoundConst(κ′)/termDiscNorm^e = pairingBoundConst(κ_gen)/termDiscNorm′^e, since ν^{fϱ(ϱ+1)(−2e)} = A^{−ϱ(ϱ+1)e}. No loss |
| S1 | RemainingTerms/SchurOrbit l.156-179, l.263-264, l.339-346 (hκ l.343), l.638-654 [V] | identities in realM, positivity | **Literal** |
| S2 | SchurOrbit l.663-714 `kernelBound_le` (hw l.679; h_jacobian l.702) [V] | w drops in the i-th power and cancels exactly in the k-th power | k-th power: **literal** (exact cancellation). i-th power: see S3 |
| S3 | SchurOrbit l.728-761, h_one_le l.737 (isIntegral_frameProducts: "a nonzero minor is an integer, so ≥ 1") [V] | integrality | Under t the minor lies in 𝔞^{−w_j}, so its norm is ≥ A^{−w_j/2·…}, not ≥ 1. **κ_gen:** keep ν^Σ, which exactly cancels the 𝔞-denominator. Without that, the loss is ≤ A^{i·w_j/2}, an i-th power and not a k-th power, which is absorbable (F15 corr. 6, RB2 §5.2B [R]) |
| P1 | Unfolding/Packing l.190-212 `norm_Φ_frameProducts_sub_le` (t = realM^{ϱ−b}realM^{ϱ−a}; ht via one_le_abs_realM, l.196-199) [V] | lower bound used to drop \|t\| ≥ 1 | **Literal.** It is an upper bound on frameProducts differences, and dropping \|t\| only weakens it |
| P2 | Packing l.229-244 `one_le_pow_mul_norm_basisScale_div` (one_le_abs_realM l.233; abs_realM_le l.240) [V] | window | **Literal** (νκ_gen ≤ b^23) |
| P3 | Packing l.216-224 `termsOver.isIntegral_inl_besselFrame` [V] | `simp [besselLatticeBasis, …]`: the entry (inl a, frame b) is integral | **Statement change**, same family as B2: under LB′ the entry picks up t-factors, so it lies in 𝔞^{−(ϱ−a)}. Its consumer is a packing count of the same shape as Terms; fix it with ν^{(ϱ−a)} (RB2 §6.3 [R]). Body not re-derived here |
| T1 | Unfolding/Terms l.541-559 `IsNear.norm_frameProducts_le` (grw [← one_le_abs_realM] l.557) [V] | drops \|realM\|^{…} ≥ 1 | **Literal** for this upper bound b^{134n}. Downstream minors (l.564-) use integrality as in S3: **κ_gen** (RB2 §6.4 [R]) |

**Nothing fails.**

### 3a. towerExp, classified by file

towerExp has 512 hits in 45 files. Only 35 hits, in 7 files, pass it to `P.deltaE` (grep
`deltaE \(?…towerExp`). The other 477 use it as an exponent of the level q₂ = …p^towerExp
(Congruences, Reduction, UpperBound/Divisibility, SpanningTheorem l.186-229, …). Those never see ϖ
and are unaffected.

The 7 files:

| File | Lines | Does more than pass through? | Status |
|---|---|---|---|
| Spanning/Bessel/FillingData | l.465 `deltaE := P.deltaE D.towerExp` | no | becomes ϖ′; plus the τ field (§4) |
| Spanning/Unfolding/FillingAdmissible | l.749-756 h_varpi, h_kappa; l.760-764 [V] | yes | the h_kappa / κ_gen site of F21 row 16 and F22. norm_deltaE_le: m√d ≤ b holds by the window [R RP-ROUTE-B §3] |
| Spanning/Unfolding/FrameMass | l.88-206 [V] | yes | Below |
| Derivatives/Field/ChosenPlaces | l.422, 434-438 [V] | yes | h_prod (l.434) is false for ϖ′, since ∏v(ϖ′) = rd^f·A^{1/2}. F21 rows 4-8 [R] replace it with rd = A_rd·towerDeg·√d. Window unchanged |
| Derivatives/Vacuum/ShortVectors | l.701 √d ≤ τ(ϖ) [V] | yes, a lower bound | m√d ≥ √d: **literal** |
| UpperBound/Seesaw/EdgePairEvaluation | l.1142-1151 genericConst [V grep] | yes | F18/F23 (c′ = −(j·Mϖ′)⁻¹; v(c′)v(τ) = v(aā)) [R F23 §2.3] |
| UpperBound/Seesaw/LevelIdeles | l.84-111 [V grep] | yes | F18 §4 as corrected in §6 below |

**FrameMass.**
- l.88 and l.94-107 are windows: 2 ≤ m√d ≤ b holds.
- l.133-134 and l.150-151 need (2π)² ≤ w and w·r ≤ x^18.
- l.206-208 (h_different, via `prod_deltaE_eq_rootDiscr_pow`) is **false** for ϖ′: the off factor is A^{(i+1/2)/2} per rank i, i.e. A^{O(kϱ)} over Ico k r.
- **Repair (RP-ROUTE-B I2 [R]).** Define unitSphereMass with w_v := |ϖ′|_v/ν = rd. Then:
  - h_different is ∏ rd = rd^f;
  - log_prod_unitSphereMass and prod_frameMass_mul_openCellConst_eq (l.329-350) hold verbatim;
  - the per-place windows become (2π)² ≤ rd and rd·r ≤ x^18, which hold by rootDisc_mem_Icc (x^10 ≤ rd ≤ x^12).
- RP-ROUTE-B I2 says unitSphereMass/frameMass are bookkeeping consumed only by FrameMass and FillingAdmissible. My grep agrees: frameMass/unitSphereMass occur only in FrameMass and FillingAdmissible (plus prod_deltaE in Derivatives/Field). So the A^{O(k)} factor is a definitional mismatch with an exact repair, not a GAP.
- I did not read whether the docstring's "measure 2/|ϖ|_v" is tied to an archimedean Fourier inversion. If it were, the ν^{dim} change would be compensated by the finite measure on the global Poisson side.

## 4. supp τ ⊆ T is derived, not a field (review fix 4)

**Source.** FillingLevel l.117-136, `exists_places_integralOff` [V], concludes (among other things)
`S.latticeBasis ∈ intGL 𝔰.BesselIndex (integralOff T)`. mem_intGL (CongruenceSubgroups l.211-212
[V]) means that the entries of g and of g⁻¹ are integral off T. The proof (filter atTop and
StarStable) goes through for LB′, whose entries are finite adeles.

**Derivation.**
1. Entry (inl a, inl a) of LB′ = besselLatticeBasis·t is 1·τ^{ϱ−a}, since besselLatticeBasis is the identity on the e-block (Bessel/Basic l.640-648 [V]).
2. The same entry of LB′⁻¹ is τ^{−(ϱ−a)}.
3. Take a = ϱ−1, which is allowed since ϱ ≥ 10^5. Then τ_w and τ_w⁻¹ are both integral off T, so |τ_w| = 1 and ord_w 𝔞 = 0 there.
4. Hence supp 𝔞 ⊆ T. By the field "τ_w = 1 off supp 𝔞", τ_w = 1 off T.

This is the form §2 rows 5-6 use.

**Filling fields under Route B.**
- ϖ′ : 𝓞 E with star ϖ′ = −ϖ′ and ϖ′ ∈ 𝔇;
- τ : (𝔸f E)ˣ with τÔ = 𝔞Ô, τ̄ = τ, and τ_w = 1 off supp 𝔞;
- v_w(ϖ′) = v_w(τ)·exp(−mult_w 𝔇).

No field mentions T.

## 5. F21's headline claim corrected (review fix 5)

F21 §7 says "GAP at l.208 … every other consumer CLOSED". The correct headline is that two consumer
chains are **not literal**:
- h_kappa at FillingAdmissible l.753-756 (F21's l.208 site);
- the unipotentCovolume / frameScaleProd chain (Setup l.250-263 → OrbitSize l.201-219 → SchurOrbit).

Both close **only** with F22's Λ_gen/κ_gen redefinitions, extended by F22 correction 1 to Setup
531-534, EnergyEstimate 153/291, FillingAdmissible 559-570 and CutoffIntegral 494-499, 595-633,
728-745. Without them there is an A^{2E₁} break.

In addition, the following need the statement changes of this note: §2, §3 B2/P3/S3/T1, and
FrameMass (§3a).

## 6. F18 corrections (review fixes 4 and 5)

**Review fix 4: F6 is replaced by the conjugate-pair construction.**
- supp 𝔞 lies over 3δ, hence over q₀, since rad δ | q₀ [R F14].
- Every prime of q₀ splits in K [R review; FieldsAndPlaces l.7, 16]. So no w ∈ supp 𝔞 has w̄ = w.
- Choose τ_w at one place of each pair {w, w̄} with τ_wÔ_w = 𝔞_w, and set τ_{w̄} := conj(τ_w). Set τ = 1 elsewhere.
- Then τ̄ = τ by construction, τÔ = 𝔞Ô because 𝔞 is conjugation-stable ((ϖ̄′) = (ϖ′) and 𝔇̄ = 𝔇), and τ = 1 off supp 𝔞.
- v_w(ϖ′) = v_w(τ)·exp(−mult_w 𝔇) is (ϖ′) = 𝔇𝔞 read place by place.

**Review fix 5.**
- Delete F18 §4's intermediate line "v(genericConst′)·v(jαᾱ) = v(τ)", and delete step 2.
- The ported LevelIdeles conclusion is v(c′)·v(τ) = v(ideleA · star ideleA), as proved in F23 §2.3 [R].

## 7. Not read, or recalled only

- Packing and Terms below the lines in §3 (the count bodies): [R RB2 §6.3-6.4].
- Box/ReducedPoints bodies beyond the cited lines for the entry-indexed change B2.
- LevelIdeles l.84-111 and EdgePairEvaluation l.1142-1151: grep lines only here; F18/F23 cover them.
- Whether FrameMass's measure is tied to an archimedean Fourier inversion (§3a).
- The window inequalities m√d ≤ b and νκ_gen ≤ b^23: [R RP-ROUTE-B §3; F21 row 16].
- Nothing was compiled or executed against the source.

## Pointer: F25 (2026-11-28 20:34 EST)

The six fixes in F24-REVIEW-FABLE (P3, P1, k-th-power site, B2, towerExp, windows) are closed
on paper in F25-DELTAE-FIXES-2.md; verdict CLOSED, no GAP. Corrections to this note: the
Packing exponent is 𝔞^{b−a} (RB2 §6.4, not §6.3); row S2's k-th power is settled by item A at
SchurOrbit hD_vol (l.821-838), not at l.702; and the old deltaE lemmas must be kept, since
ShortVectors l.697 (one_le_norm_phi_relDifferentGen) uses hasLogBound_deltaE.

**VERDICT: FIXABLE. No GAP found.** The mathematics of the F29 section holds against the source. Two bookkeeping errors need fixing before anyone ports from it: (R1) F29.0 misses one caller of GlobalToLocal l.244, so a ninth signature changes; (R2) X1 item 6(c) and the X2 table contradict each other about SiegelTopBound l.818. Items 3, 4 and 5 are correct as written, with one wording nit each.

# F29 review (hostile referee pass, Fable)

Written 2026-11-28, 9:02 pm EST. Target: the section "Corrections after Fable review (F29)" of `F27-TWISTED-HEADS.md` (l.213-466). Source: grh-lean at 72fead1, read-only, paths relative to `grh/src/New/` unless stated. Nothing was downloaded, built or run. Labels: **[V]** read at the cited file:line in this pass; **[D]** derived here on paper from [V] inputs; **[R]** taken from a project note without re-reading the source.

Notation as in F29: LB′ = LB·t, t = diag(a^{w_a} on e_a; 1; ā^{−w_a} on e*_a), w_a = ϱ−a, α_a = (aā)^{w_a}, A = N𝔞, ν^{2f} = A, (Hα) = "α_a⁻¹ integral off T".

## 1. The eight twisted statements -- CORRECT, one FIXABLE inconsistency (R2)

**GlobalToLocal l.152-162, l.468-480, l.922-940 -- CORRECT.**
- l.152 [V]: translate = B_c⁻¹γB_c′ (BesselLevelStructure l.158-170 [V]), so with LB′ on the right translate′ = t⁻¹·translate·t. Then translate′(w_pσ) = (t⁻¹w_pt)(t⁻¹·translate(σ)·t) = w_{αp}·translate′(σ). `weylOn` (Lib/DiscreteSeries/Bruhat/FloorGroups l.135-142 [V]) sends e_a ↦ p_a e*_a and e*_a ↦ (p̄_a)⁻¹e_a, so the head is α·p with a positive exponent. [D]
- l.468 [V]: `rw [l.152, map_mul]` then an entrywise simp. evalPlaces T is a star ring hom, so the image head is α_T·q. No (Hα) needed. [D]
- l.922 [V]: the `rw` chain is `scaledOrbitalIntegral`, `← l.468`, `besselOrbitalIntegral_besselVector_apply`, `l.845`. With q′ = α_T·q in both the first argument and `headDensity 𝔰.ϱ q′ 1`, the back-rewrite by the twisted l.468 fires on w_{q′}·toPlaces(translate′σ). The ∞-side keeps the rational γ. [D]

**SiegelTopBound l.551, l.637, l.846 -- CORRECT except (R2).**
- l.551 [V]: heads occur at l.557, 567, 580; h_tensor (l.593-596) calls l.922 and l.262. Replacing all three by ω′ is consistent. R is rational. [D]
- l.637 [V]: heads at l.656, 659. h_point uses `translateByClassReps_mem_floorGroup`, still true for translate′ (t⁻¹Xt fixes e_a, e*_a). l.695 calls l.551. [D]
- l.846 [V]: heads at l.867, 872-873, 879. l.938 needs ω′ p ϱ = ω p ϱ, true since w_ϱ = 0. r is a free variable. [D]

**(R2) FIXABLE: l.818 `x₀Part_mem_integralOff`.** X1 item 6(c) says "the statement of that lemma (l.818) is unchanged" and that it is "called with hT_basis₀" (the untwisted LB). The X2 table says l.818 is "V ... l.818 itself is V, called with hT_basis₀". These cannot both hold: the hypothesis at l.818 reads `S.latticeBasis ∈ intGL …` [V], and after the port `S.latticeBasis` is LB′, so hT_basis₀ does not typecheck against it. The mathematics is right: l.826-827 rewrite to `vectorOfLastEntry`, which contains the literal `(besselLatticeBasis 𝔰 π)⁻¹` (Frames/StandardLevel l.61-62 [V]), so l.827 needs the *untwisted* LB in intGL.
- **Exact fix (pick one).** (i) Restate l.818 with `besselLatticeBasis 𝔰 S.piN ∈ intGL 𝔰.BesselIndex (integralOff T)`, classify it **E/N**, not V, and keep the call at l.894 with hT_basis₀. (ii) Keep l.818's text (now about LB′), derive hT_basis₀ inside its proof as the first line, and leave l.894 verbatim.
- hT_basis₀ itself: LB = LB′·t⁻¹ and t ∈ intGL(integralOff T). This follows from hT_basis′ alone: the (e_a,e_a) and (e*_a,e*_a) entries of LB′ and LB′⁻¹ are a^{±w_a} and ā^{∓w_a}, because LB is `fromBlocks 1 0 0 (fromBlocks M 0 0 1)` (Spanning/Bessel/Basic l.640-648 [V]). [D]

**EnergyEstimate l.368 -- CORRECT. The cancellation is exact.**
- Finite exponent: `headDensity` = ∏_{a<j}(modulus(p_a q_a)^{1/2})^{k+1+2(ϱ−(a+1))} (Frames/Densities l.63-64 [V]; same exponent at EnergyEstimate l.379 [V]). For a < ϱ this is d_a = k−1+2w_a.
- Infinite exponent: `normalizingConst` = ∏_v √c_G ∏_{a:Fin 𝔰.n} fs_{v,a}^{kPred+2·a.rev} / card (l.140-143 [V]). 𝔰.n = ϱ+1, so a.rev = ϱ−a = w_a. With k = kPred+1: kPred+2·a.rev = k−1+2w_a = d_a. The source's own `h_const` (l.396-401 [V]) confirms it: for a : Fin ϱ the exponent is kPred+2(a.rev+1) with a.rev = ϱ−1−a.
- Index convention: `frameScaleSq v a = realM v ^ (2(ϱ−a)) / N` (Unfolding/Setup l.250 [V]), same a as the head index in x v a (l.376 [V]) and as the floor of `weylOn`. So a.rev, w_a, the fs exponent and the t exponent all use one index. **a.rev matches w_a = ϱ−a.** [D]
- A^{+Σ}: ∏_v∏_a (ν^{2w_a})^{d_a} = ν^{2fΣ} = A^{Σ}, v over the f infinite places of E.
- A^{−Σ}: modulus = genIndex⁻¹ (GlobalToLocal l.503-504 [V], for any unit of LocProd T), and genIndex is normalised so that √genIndex(x) = ∏_v‖Φ_v x‖ over the same f places (l.498 [V]). So genIndex_T(α_a) = N_{E/ℚ}(𝔞𝔞̄)^{w_a} = A^{2w_a} once supp 𝔞 ⊆ T, and modulus(α_a)^{1/2} = A^{−w_a}. The two A use the same norm (RP-ROUTE-B l.16, l.87 [R]: ∏_v|vϖ′|² = |disc|·N𝔞). [D]
- The a = ϱ factor is untouched (w_ϱ = 0, α_ϱ = 1, headDensity stops at a < ϱ). The result is an identity with no residue in k. [D]
- Needs, beyond (Hα): α_a integral, and modulus multiplicative on (LocProd T)ˣ. Both are stated or standard; not a gap.

**EnergyEstimate l.479 -- CORRECT.** h_weight (l.519-522 [V]) is the l.368 call; l.541-544 calls l.846 with h_last by `simp [padTuple]`. hT_basis is in scope (l.491 [V]).

## 2. F29.0: α⁻¹ integral off T -- the finding is CORRECT; the caller list is FIXABLE (R1)

- The need is real. l.254 feeds `big_cell_factors_mem_intGL`, whose hp is `((p a)⁻¹).val ∈ R` (Bruhat/BigCell l.386-392 [V]); l.267 feeds `weylOn_mem_intGL`, whose hx is `x a ∈ R ∧ Ring.inverse (x a) ∈ R` (l.151-153 [V]). With head α·p both need α_a⁻¹ ∈ integralOff T, and T is arbitrary at l.244 and l.262. l.845 calls l.244 at l.867 [V].
- The one-line derivation is correct, and stronger than stated: hT_basis′ gives a^{±w_a}, ā^{±w_a} ∈ integralOff T directly as entries of LB′, LB′⁻¹ (see R2), so neither "a integral" nor star-stability of T is needed. [D]
- Callers that hold hT_basis: SiegelTopBound l.846-847, EnergyEstimate l.479/491, l.561/572 [V]. l.551 and l.637 do not, and take (Hα) as an argument from l.846. Correct.

**(R1) FIXABLE: a fourth caller of l.244 is missing.** `exists_amplitudeSum_eq_sum_cosetAmplitude` (GlobalToLocal l.383-451) calls `isIntegralOff_of_mem_termsOver` at **l.437** [V]. Its only T-hypothesis is h_entry_units (l.385); it does **not** hold hT_basis. F29.0 lists l.244, l.262, l.845, l.922, l.551, l.637 and never mentions l.383.
- **Exact fix.** Add the instance argument (Hα) to l.383 (a ninth changed signature; `NamesLink` and the conclusion are verbatim). Its single caller is `linkSecondMoment_isOpenElement_le` at EnergyEstimate l.659 [V], which obtains hT_basis at l.641 from `exists_places_integralOff`. Derive (Hα) there, immediately after l.641, so that it serves both l.659 and l.674.
- With that, every chain ends at a holder of hT_basis: l.244 ← {l.437 ← l.659, l.867 ← l.940 ← l.594 ← l.695 ← l.934}; l.262 ← l.595. [V grep over all of grh/src]

## 3. range_inclHFin: x ∈ besselH commutes with t -- CORRECT

- `besselH = T.floorGroup 𝔰.n` (FloorGroups l.804 [V]): isometries whose columns at e_a, e*_a, z are standard.
- Rows: for an isometry x fixing e*_a, h(e*_a, xv) = h(x e*_a, xv) = h(e*_a, v), and h(e*_a, ·) is the e_a-coordinate, since the lattice Gram is hyperbolic on (e, e*) with no cross terms (LB is the identity there; t is J-unitary). Same for e_a. So x = 1 ⊕ M ⊕ 1 and commutes with the diagonal t. [D]
- Direction check: `toLatticeBasis = (U.conj LB).symm` and `coe_ratToFin` gives LB⁻¹gLB (Setup l.333-334, 555-558 [V]), so `symm x = LB′xLB′⁻¹ = LB(txt⁻¹)LB⁻¹ = LBxLB⁻¹`. Step 3, inclHFin′ k = t⁻¹(LB⁻¹·toBesselH k·LB)t = t⁻¹xt = x, is right. The source proof at l.141 does need LB ∈ agreeWithOneOn, which LB′ fails. [V, D]
- The fallback (diagonal conjugation preserves each `agreeWithOneOn` condition) is also valid.

## 4. Setup l.555 `coe_ratToFin` stays rfl -- CORRECT, consistent with N-F19-2 and F23

- l.555-558 [V] is `rfl` between `(S.ratToFin γ).val` and `S.latticeBasis⁻¹ * … * S.latticeBasis`. It holds exactly when the matrix inside `toLatticeBasis` is definitionally `S.latticeBasis`.
- Nit: "iff toLatticeBasis is defined through `S.latticeBasis`" is too strong. N-F19-2 (F19 l.384-395 [V]) writes `U.conj (besselLatticeBasis·t)` with `latticeBasis := besselLatticeBasis·t`; `latticeBasis` is an `abbrev` (l.329 [V]), so that is still rfl. The two notes agree; F29's spelling is the safer one. If toLatticeBasis keeps the literal LB, the lemma is false, not merely non-rfl.
- F23: its torus T has w_b = τ^{−n_b} (first half) and τ̄^{−n_b} (second half) (F23 §0 [V]). For Y₀ the string is (a, ϱ, 2ϱ−b) (FillingAdmissible l.92 [V]), s = 2ϱ+1, giving τ^{ϱ−a} on e_a, 1 at z, τ̄^{−(ϱ−c)} on e*_c. That is exactly t. So F23's xFin = L·T·γ equals u·toBesselH(u⁻¹)·LB·t·γ, which is `Fits.exists_point_eq` (PoincareSeries l.82-84 [V]) with `S.latticeBasis` = LB′; h_lat (FillingAdmissible l.69-73 [V]) is right-multiplied by t with no commutation needed. Consistent. [D]

## 5. X3 -- CORRECT (conditional, as F29 itself says)

- **ShortAndEnough is outside Theorem C's import cone.** Its only importer is Reduction/MainInequality l.2 [V grep over grh/src]. LongForms imports FitTwistsExist, SpanningForms, LiftVolumeHeight, IntegralTargetForms, ArchimedeanSize (l.1-5 [V]); none can reach it.
- **c_ss is used only through its equation and its nonvanishing.** I read ShortAndEnough in full [V]. `seesawConst : ℂˣ` (l.170) occurs at l.175 (`scaledInclusion`, as c⁻¹), l.223-225 (equation; `simp [scaledInclusion, h_eq]` cancels c⁻¹·c) and nowhere else by name. `scaledInclusion` is then used through linearity (l.181, 204), through the equation (l.219, 267, 313-329) and through nonvanishing (l.388). No inequality contains |c_ss|. It is a unit of ℂ, not a positive real.
- **poincareScale's value is used only in `hasAmplitudeBlocks_scaledPoincare`.** All occurrences: SpanningTheorem l.143 (def), 147 (pos), 156 (`scaledPoincare`), 318 and 325 (≠ 0) [V grep over grh/src]. None in ShortAndEnough beyond the docstring at l.19. The value enters at l.168-178 through `petersson_poincare`; l.257, 270, 339 use it only via that theorem.
- The other crossings (F29 X3(a) table) check out by import and by name [V]: Spanning/Multiplicities is imported from Determinant but does not touch any filling or lattice-basis declaration [V grep].
- Caveats, none a gap: (i) "no bound changes" is conditional on seesaw′ delivering Ψ with the *unchanged* `IsChainDatum` (h_cov's `weylNormSq_compositeLift_le hΨ` at l.277 reads its size clause), i.e. on F23/R1, and on Theorem B′ (F22 + item 1); F29 says so. (ii) `goodProjTranslate` is indexed by `D.spaceY 0`, whose xFin is twisted; its insensitivity rests on `lowerChain_principalRep`, which I did not re-read [R].

## Not covered

F15's twisted sieve body and `S.sieve` at l.609; F22's r_gen/Λ_gen definitions; `seesaw_identity` for the twisted map; the 17 `classCoord_eq_fromBlocks` consumers; SiegelTopBound l.706-730 (`classes_eq_and_eq_of_inv_mul_mem_congruenceSubgroup`) under translate′.

## Summary

| Item | Verdict |
|---|---|
| 1. Eight twisted statements; l.368 cancellation; a.rev = w_a | CORRECT; **FIXABLE (R2)**: l.818 must be restated with literal `besselLatticeBasis`, or derive hT_basis₀ inside it |
| 2. F29.0, (Hα) | Finding and derivation CORRECT; **FIXABLE (R1)**: add (Hα) to GlobalToLocal l.383 (call at l.437), supplied at EnergyEstimate l.641/659 |
| 3. range_inclHFin, x commutes with t | CORRECT |
| 4. coe_ratToFin rfl; N-F19-2, F23 | CORRECT (drop "iff": defeq to `S.latticeBasis` suffices) |
| 5. X3 | CORRECT, conditional on F22/F15/F23 as stated |
| **Overall** | **FIXABLE, no GAP** |

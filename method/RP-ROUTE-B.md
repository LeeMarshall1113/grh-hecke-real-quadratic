# RP-ROUTE-B: gap (P) by a global element plus a finite idele

2026-11-28. Paper level. I read these Lean files (lsernau/grh-lean, grh/src): `Unfolding/Setup`,
`BesselLevelStructure`, `CutoffIntegral`, `FrameMass`, `FillingAdmissible`, `SeriesPeriod`,
`PoincareSeries` (`Fits`), `BesselFormula`, `Climbing`, `RemainingTerms/Box`,
`MainTerm/{GlobalSieve, SiegelTopBound, FillingLevel}`, `Seesaw/{LevelIdeles, EdgePairEvaluation
l.1140-1155, AdmissibleCombinations l.1-100}`, `Objects/Rows l.150-275`. A code search for
`deltaE` gives 18 files, and all of them are covered. Nothing is Lean-checked.

## Verdict: REDUCED

Route B works on paper on the **filling side**. No identity breaks:
- The global triviality needs only ϖ′ ∈ E.
- Every finite-place statement transports by conjugation with a unitary torus t.
- Every volume identity picks up powers of N𝔞, and these cancel exactly against
  ∏_v|vϖ′|² = |disc E|·N𝔞 (the product formula).
- All sizes lie in their windows.

What is left:
- **(R1) Seesaw compatibility, unchecked.** `Fits.exists_point_eq` forces the seesaw space Y₀
  to carry the same torus. Its finite-place lemmas (GluedLevel, StandardLines, Sandwich,
  AdmissibleEvaluation) were not read at supp 𝔞.
- **(R2) A design choice for the sieve.** Either put supp 𝔞 into the sieve set T, or let entries
  lie in fractional ideals off T. Either is mechanical. Neither is costed beyond the estimate in §5.

No new mathematics is needed apart from R1.

## 0. The data

- ϖ′ = m√−d, with m = δq′/2 ∈ ℕ. Then ϖ′ ∈ 𝔇_{E/ℚ} and ϖ̄′ = −ϖ′ (RP §5).
- (ϖ′) = 𝔇𝔞 with 𝔞 = m𝔇_{E/K}⁻¹. This ideal is integral, satisfies 𝔞 = 𝔞̄, and is supported
  above q₀, where w̄ ≠ w.
- Pick a ∈ (𝔸_f)^× with aÔ = 𝔞Ô and ā = a. Put a_w̄ := conj(a_w), and a = 1 off supp 𝔞.
- **ϖ_loc := ϖ′/a** is a finite idele that generates 𝔇 at every finite place. It is not an
  element of E.
- Torus on V = ⟨e₁..e_ϱ⟩ ⊕ X₀ ⊕ Ez ⊕ ⟨e*⟩, with frame index i = 0..ϱ and z at i = ϱ:

  **t = diag(a^{ϱ−i} on e_i; 1 on X₀ ⊕ Ez; ā^{−(ϱ−i)} on e*_i).**

  Properties of t:
  - It is J-unitary for any a, since h(te_i, te*_i) = ā^{ϱ−i}ā^{−(ϱ−i)} = 1. So the condition
    ā = a is only a convenience.
  - det t = 1.
  - It commutes with `besselLatticeBasis` (which acts only on e_{k₀}, z) and with H = U(X₀).
  - It fixes z.
  - For u ∈ 𝖴, σ(t⁻¹ut) = a⁻¹σ(u) on the simple roots.

  t is the finite-adelic twin of `basisScale` (κ_v^{ϱ−a} on e_a): **same weights, a in place of
  κ.** This one fact drives every cancellation below.
- **piN device (task 1).** `latticeBasis := besselLatticeBasis 𝔰 piN` (Setup l.329). The
  rational group `G E` lives in the standard basis. `GFin`, K = `latticeStabilizer`, K(M) and
  `unipotentChar` live in the lattice basis, through `toLatticeBasis` (conjugation by a
  non-principal finite idele matrix). Route B is the same device with
  **latticeBasis′ := besselLatticeBasis 𝔰 piN · t**.

## 1. Every use of "ϖ global generator" or "Ô self-dual", with its fate

Notation: σ_std is in standard coordinates and σ_lat in lattice coordinates, so σ_std = a·σ_lat
on 𝖴.

| # | Place | What it uses | Route B |
|---|---|---|---|
| 1 | BLS l.258-302 `prod_wave_simpleRootSum_*`, BesselFormula l.255-270 | ψ(−σ_std/(Mϖ)) trivial on E; finite factor = `unipotentChar` | ψ(−σ_std/(Mϖ′)) is still trivial (ϖ′ ∈ E). New lemma `simpleRootSum_adelicToFin`: σ_lat = a⁻¹σ_std. Define `selfDualChar x := ψ_f(−x/ϖ_loc)`, so unipotentChar(x_f) = ψ_f(−σ_lat/(Mϖ_loc)) = ψ_f(−σ_std/(Mϖ′)). **Holds.** |
| 2 | BLS l.572-592 `forall_selfDualChar_mul_eq_one_iff`, `selfDualChar_eq_one_of_mem`; consumers BLS l.796, Climbing l.982, FillingLevel l.361, GlobalSieve l.86/277 | Ô self-dual for ψ_f(−x/ϖ) | With ϖ_loc, Ô is self-dual at every w. The proof changes: replace `span_deltaE` by the local statement "ϖ_loc Ô = 𝔇Ô". **Holds** in lattice coordinates. |
| 3 | FillingLevel l.502, Setup l.284 `coe_realM`, SiegelTopBound l.66-122, EdgePair l.1151 | ϖ̄ = −ϖ; κ_v real | ϖ̄′ = −ϖ′ and ā = a, so ϖ̄_loc = −ϖ_loc. κ′_v = Mm√d/2π. **Holds.** |
| 4 | Climbing l.756 (r = Mϖ(−t)), l.767 | a global r cancels the constant | r = Mϖ′(−t) ∈ E. The factor a cancels as in row 1. **Holds.** |
| 5 | Box l.153-171 | ϖ ∈ 𝔇 and \|vϖ\| ≤ b only | m√d ≤ √3δ·rd ≤ b. **Holds.** The residue domain should be taken modulo the twisted entry lattice: harmless, since M ∈ 𝔞^{±k}M. |
| 6 | GlobalSieve l.238-290 (Poisson in frame entries, global character ψ(yz/ϖ)) | ψ(·/ϖ) trivial on E; Ô self-dual **off T** | Poisson summation is valid for any ϖ′ ∈ E^×. Off T, the twisted entry lattices are 𝔞^{−w}Ô, not Ô. **This is R2.** |
| 7 | SiegelTopBound (density off T = Gauss sums of the lattice, ≤ (1+b⁻⁶)vol^k) | lattice and character standard off T | The last frame vector is z, which t fixes. tL is isometric to L. Off supp 𝔞 nothing changes. At supp 𝔞, transport by t. Covered by R2. |
| 8 | FillingLevel l.398 `exists_integralPlace` (ψ_T = ψ_f(−x/ϖ) at T) | 𝒪_T self-dual for ψ_T | Unchanged if T ∩ supp 𝔞 = ∅. The places in T lie above M = p₀p₁ ≥ b^{19}, so they are disjoint from supp 𝔞 ⊂ {w \| q₀δ}. Under R2(a) it needs P.ψ = ψ_T(−·/ϖ_loc) and charOnPlaces = P.ψ(·/a). |
| 9 | CutoffIntegral l.389-418, 523-534 (`genIndex_det_freeBlock` = N^{−f}, `unipotentCovolume_eq_prod`) | lattice index of the free blocks | **Changes**, see §2 (I1). |
| 10 | FrameMass l.88-206, FillingAdmissible l.749-764 | ∏_v\|vϖ\| = rd^f; per-place windows | ∏_v\|vϖ′\| = rd^f·N𝔞^{1/2}. **Changes**, see §2 (I2). |
| 11 | FillingAdmissible l.542-580 `scaledSiegelConst_le`, `h_covolume` | cov·Λ is ϖ-free | **Changes**, see §2 (I3). |
| 12 | LevelIdeles l.84-111 `v_gradingY_genericConst_eq_ideleA_mul_star` | v_w(ϖ) = v_w(𝔇), through `span_deltaE` | v_w(ϖ′) = v_w(𝔇)+v_w(𝔞). Restate for the idele c·a: v(c·a) = v(aā)·… → v(ideleA·star ideleA). ideleA itself is unchanged. ~30 lines. |
| 13 | EdgePair l.1151, SeriesPeriod l.144-282 `hj_genericConst` (genericConst = −(jMϖ)⁻¹) | global identity | Automatic with ϖ′. **Holds.** |
| 14 | `Fits.exists_point_eq` (PoincareSeries l.82): V.xFin = u·η·latticeBasis·k | Y₀'s lattice equals the filling's lattice | Y₀ needs gradedLatticeBasis·t. t commutes with gradedLatticeBasis for odd s and is J-unitary, so Rows l.182-243 (the existence of Y₀) goes through verbatim. **R1:** the seesaw lemmas that use Y₀'s explicit lattice were not checked at supp 𝔞. |

ShortVectors and `ideleAbs` are already independent of deltaE (R4 §2).

## 2. Volumes and periods (task 2): the N𝔞 bookkeeping

**Principle.** On a root space of weight w (meaning κ^w at ∞ and a^w at f), two things happen:
- the rational lattice changes from Ô to a^{−w}Ô, which multiplies its covolume by N𝔞^{w};
- the archimedean rescaling contributes ∏_v|κ′_v|^{−2w}.

So only the product N𝔞^{w}·∏|κ′|^{−2w} is meaningful. It equals the generator-world value with
∏_v|κ_v|² = (M/2π)^{2f}|disc|, because ∏_v|κ′_v|² = (M/2π)^{2f}·|disc|·N𝔞. **The cancellation
is exact, root by root.**

**(I1) Unipotent covolume (CutoffIntegral).**
- Row a has free columns e_b, e*_b (b > a) and the middle block. The e_b/e*_b pairs cancel
  (a·ā⁻¹ = 1 since ā = a).
- So `genIndex (det freeBlock c a) = N^{−f}·N𝔞^{#_a(ϱ−a)}`, with #_a = 2(ϱ−1−a)+k+1.
- The diagonal (e_a, e*_a) real coordinate gives N𝔞^{ϱ−a}.
- Total:

  **cov′·Λ′ = [unipotentOrder/(N^k)^f/vol^{ϱ(ϱ+k)}·|D|^{ϱ/4}]·N𝔞^{E₁}**, with
  E₁ = Σ_{a<ϱ}(ϱ−a)(k+2(ϱ−a)),

  where Λ′ = `frameScaleProd` is built from κ′.
- Change `unipotentCovolume` by the factor N𝔞^{E₁}. `lintegral_classCutoff_eq_unipotentCovolume`
  is re-proved through the new `genIndex`.

**(I2) Frame masses (FrameMass).** `unitSphereMass` and `frameMass` are bookkeeping: they are used
only in FrameMass and FillingAdmissible.
- Replace |vϖ| by rd in `unitSphereMass`. Then `log_prod_unitSphereMass` and
  `prod_frameMass_mul_openCellConst_eq` hold verbatim, with no product formula needed.
- The per-place bounds (l.88-178) need 2 ≤ rd ≤ b, (2π)² ≤ rd and rd·r ≤ x¹⁸.
  - rd ≥ √d·q′/(2√3) ≫ 40.
  - rd ≤ m√d.
  - All hold.

> **SUPERSEDED (11-28, F10-CHAIN-STATEMENTS.md).** The "a fortiori" argument below mixes Λ(κ′) with ν_gen and is off by A^{2E₁}, a k-th-power loss. Use the gen form of F2F3-SIEVE-MARGINS §2: covolume ν′ = C/Λ_gen, with unipotentCovolume redefined as C/Λ_gen. Do not port the text below as written.

**(I3) `scaledSiegelConst_le` (an IsAdmissible field; verified in FillingAdmissible).**
- The left side, scaledSiegelConst = |R̄₀|·|Ū|·n_X·siegelConst, does not depend on ϖ.
- By (I1) the right side gains N𝔞^{2E₁} ≥ 1, so the verification is the old one times
  N𝔞^{2E₁}, and holds a fortiori.
- The consumers of this hypothesis must stay exact. The matching N𝔞^{−E₁} sits in the count of
  frames f_l = e_l ∈ a^{−(ϱ−l)}·tL. Under R2(a) it is a T-local density at supp 𝔞. Under R2(b) it
  is the covolume of the twisted entry lattices in `poissonConst` / `measurePreserving_scale_
  evalPlaces`.
- Each such factor is the Jacobian of t on frame-entry coordinates. By the principle above it
  cancels the κ′ factor in the same lemma. **I checked the principle, not every lemma.**

**(I4) Period** |σs₀|² = rd_E/√d: this uses `self_dual` and N𝔇_{E/K} only (R4 §2). It does not
change.

**(I5) Haar normalisation.** vol(Ô) = (2/rd)^f is a fixed measure and is not tied to ϖ. It does
not change.

## 3. Sizes (task 3)

The numbers:
- |vϖ′| = m√d = δq′√d/2 at **every** place, with no phase.
- **N𝔞 = m^{2f}/N𝔇_{E/K} ≤ (3δ²)^f.** Proof: 𝔇_{E/K} ⊆ 𝔇_{K(ζ′)/K}𝓞_E, and the latter has
  norm (q′²/12)^f, since |τP′(ζ′)| = q′/(2√3) (R4 §2).
- Per place, (N𝔞)^{1/2f} = m√d/rd ≤ √3δ.

| Window (consumer) | Check |
|---|---|
| (2π)² ≤ \|vϖ′\| (FrameMass l.134) | q′ ≥ 6, d ≥ 3 ✓ |
| 2 ≤ \|vϖ′\| ≤ b (FrameMass l.88, `norm_deltaE_le`) | m√d ≤ √3δ·rd ≤ b^{1/1000}·√3δ ✓ |
| \|vϖ′\|·r ≤ x¹⁸ (FrameMass l.151) | same scale as the original c·T·√d, up to the constant δ√3; inside [const, T^{13/11}] ✓ |
| x¹⁰ ≤ \|vϖ′\| ≤ x¹² (`hasLogBound_deltaE` instance) | q′ ≍ T ≍ x¹¹ ✓, if δ√d stays within x^{±1}, as for the original |
| 1 ≤ \|κ′_v\| ≤ b²³ (IsAdmissible) | κ′ = Mm√d/2π. M ≥ b^{19} for the lower bound. M ≤ b^{22} (p_i ≤ b^{11}) and m√d ≤ b^{0.01} for the upper ✓ |
| Liouville bounds (RemainingTerms: termDisc ≠ 0 ⇒ \|N\| ≥ 1) | Entries now lie in 𝔞^{−w}, so \|N(termDisc)\| ≥ N𝔞^{−O(ϱ²)}. In normalised coordinates this is the old bound with κ replaced by κ_eff = κ′·(m√d/rd) ≤ b^{22.02}/2π. Fits under b²³ ✓. A global multiplier m^{ϱ²} would **not** fit, so use the idele, not m. |

The norm of a is controlled per place by the constant 3δ². Every N𝔞 that does not cancel enters
through κ_eff. Within the b²³ window, the slack is about b^{0.98}.

## 4. What still has to be decided or checked

- **R1 (seesaw).** Y₀ must be built from gradedLatticeBasis·t. The existence proof (Rows l.182)
  is unaffected. Unchecked: the lemmas of GluedLevel, StandardLines, Sandwich and
  AdmissibleEvaluation that read Y₀'s explicit basis (8 files use `gradedLatticeBasis`). They
  must survive at supp 𝔞, away from the chosen places.
  - Expected to hold, since t is unitary and fixes X₀ ⊕ Ez. The steps Y₀ ↔ Y₁ may need t on Y₁
    too.
- **R2 (sieve).** Choose one:
  - (a) Put supp 𝔞 ∪ conj into T. Off T, nothing changes. `exists_integralPlace` gets
    ψ_T(−·/ϖ_loc), and the T-local test functions are read in the variable z/a. The local factors
    at supp 𝔞 come from the old unramified ones by t-transport (Jacobian N𝔞^{…}). This is the
    smaller change.
  - (b) Keep T and state "integral off T" per entry as "in a^{−w}Ô off T". This touches
    Frequencies, Denominators, SiegelLemma and Count.
- RemainingTerms beyond Box was not read. The κ_eff argument in §3 is the claim to check there.

## 5. Lean cost (task 4), rough

| Area | Declarations | Lines |
|---|---|---|
| `Filling` fields (`diffIdele`, `star_diffIdele`, local-generator field replacing `span_deltaE`), `latticeBasis′`, `selfDualChar`, `unipotentCovolume` | 6-8 | 80-120 |
| Torus lemmas (J-unitary, commutes with `besselLatticeBasis`, action on 𝖴 entries, σ_lat = a⁻¹σ_std) in Bessel/Basic | 6-10 | 150-250 |
| BesselLevelStructure (rows 1, 2, Eichler integrality) | 8-12 | 150-250 |
| CutoffIntegral (I1) | 3-4 | 60-100 |
| FrameMass (I2), FillingAdmissible (I3, IsAdmissible fields, `Fits`) | 8-10 | 150-250 |
| Box, Climbing, BesselFormula, LevelIdeles, ChosenPlaces/PrimeDecomposition (new deltaE = m√−d, explicit) | 8-12 | 150-250 |
| R2(a): T-side (GlobalSieve, SiegelTopBound, FillingLevel, GlobalToLocal, supp 𝔞 ⊆ T, local factors at supp 𝔞) | 10-20 | 400-800 |
| RemainingTerms κ_eff (Liouville with fractional ideals) | 5-15 | 150-400 |
| R1 seesaw | 5-25 | 100-800 (unknown) |
| **Total** | **≈ 60-115** | **≈ 1.4k-3.2k** |

R1 is the main uncertainty and R2 the main known cost. Route A (RP §3) avoids both in the absorbed
case.

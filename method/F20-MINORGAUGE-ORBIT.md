# F20: minorGauge′ under the twist, and the j < ϱ branch of the orbit bound

Written 2026-11-28 19:34 EST. Paper level only. **Nothing here is Lean-checked.**
Source: `lsernau/grh-lean` @ `72fead102f663d5c7a407964a13dc0cf9d977207`, local clone, read only, never
executed. Paths are relative to `grh/src/New/Spanning/`.

Labels: **[V]** = I read those source lines this session. **[R]** = recalled, or taken from a project file
(F12, F15, RB2) without re-reading the source.

This closes (or fails to close) the NARROW GAP of F15 §2.5-2.6:
1. maxGauge is built from minorGauge (subframeMinor, isotropicRowsIndex), not from minorNorm. Its
   A-power under the twist had not been checked.
2. The j < ϱ branch, where w_j < ϱ(ϱ+1).

## 0. Conventions

- 𝔞 is an ideal of E and A = N_{E/ℚ}𝔞, so genIndex(a) = A and genIndex(aā) = A². This matches F15 §0
  (genIndex(α_i) = A^{2w_i}, α_i = (aā)^{w_i}) and RB2 §5.1 item 2 (two copies of D̃ give A^{2w_j}).
- Z = frameProducts γ is the **rational** matrix. Z_ab ∈ 𝔞^{−(ϱ−a)}𝔞̄^{−(ϱ−b)} (RB2 §2) [R]. The
  lattice-coordinate Gram is frameGram k = D·Z·D̄ with D = diag(a^{ϱ−a}) (RB2 §4.1) [R].
- Index weights are ω(a) = 2(ϱ−a), so ω(ϱ) = 0. For a set I of frame indices, a minor on I × I lies in
  (𝔞𝔞̄)^{−Σ_I(ϱ−a)}, and |N_{E/ℚ}| of a nonzero one is ≥ A^{−Σ_I ω(a)}.
- w_j := 2Σ_{a<min(j,ϱ)}(ϱ−a), so w_ϱ = w_{ϱ+1} = ϱ(ϱ+1), and w_j < ϱ(ϱ+1) for j < ϱ.
- Primed quantities: minorNorm′_j = A^{w_j}·minorNorm_j and termDiscNorm′ = A^{ϱ(ϱ+1)}·termDiscNorm
  (RB2 §4.2, F15 §2.4). Proposed here: **minorGauge′_j := A^{w_j}·minorGauge_j**,
  **maxGauge′_j := max(minorGauge′_j, termDiscNorm′)**, levelGauge′_j := M^{2 min(ϱ,j) f}·maxGauge′_j.
  isotropicRowsIndex and torsionIndex keep their **definitions**. Both are already written in lattice
  coordinates through `(S.latticeMiddle (𝔸f E)).frameGram k` (BorderedDeterminant l.404-414 [V]),
  so in the port they automatically become the twisted lattice indices i_lat, i′_lat.

## 1. Part 1: the A-power of minorGauge′

### 1.1 Definitions [V: BorderedDeterminant l.404-448]

- `subframeIndices j = {a | a < j ∨ a = top}` (l.425), with top = ϱ.
- `subframeMinor j γ` = det of Z on subframeIndices j (l.431).
- `minorGauge j c c' γ = |N(subframeMinor)| / (i_k · i_{k⁻¹} · N^f)` (l.438-442), with
  k = translateByClassReps c c' γ.
- `maxGauge = max(minorGauge, termDiscNorm)` (l.447).
- `levelGauge = M^{2 min(ϱ,j) f}·maxGauge` (Data l.74 [V]).
- `termSize = orbitBound(cellRank γ, maxGauge)` (Data l.97 [V]).

### 1.2 Weight of subframeMinor = w_j (the gap item)

subframeIndices j consists of {a < j} together with the top index ϱ, and ω(ϱ) = 0. So:
- for j < ϱ, the weight is Σ_{a<j}ω(a) = w_j;
- for j ∈ {ϱ, ϱ+1}, the set is the whole frame and the weight is Σ_{a≤ϱ}2(ϱ−a) = ϱ(ϱ+1) = w_j.

**So subframeMinor and the leading minor δ_j carry the same weight w_j for every j.**

The source states this as an exact rational identity:
`HasCellRank.abs_norm_subframeMinor` (l.718-730 [V]) gives |N subframeMinor| = N^{2f}·minorNorm_j.
Its proof (l.681-708 [V]) is about the rational Z alone:
- it pads with identity rows and uses `det_updateRow_of_mulVec_eq_single`;
- it gets |Φ_v x_top| = 1 from `star_mul_last_eq_of_frameImage_eq`.

It uses no integrality, so it holds **verbatim** in the port. Multiplying by A^{w_j} gives the primed
form A^{w_j}|N sfm| = N^{2f}·minorNorm′_j.

Hence `minorGauge_eq` (l.747-758 [V]) ports as

  **minorGauge′_j = N^f·minorNorm′_j / (i_lat·i′_lat)**    (∗)

That is l.749 times A^{w_j}, with the **same** lattice indices on both sides.

### 1.3 maxGauge′ = A^{w_j}·maxGauge on cell-rank-j terms

`maxGauge_eq` (l.768-778 [V]) says maxGauge = max(tDN, N^f·minorNorm_j)/(i·i′). Its proof splits on
termDisc = 0:
- **termDisc = 0** (j ≤ ϱ by `HasCellRank.lt_iff_termDisc_ne_zero`, Terms l.121 [V]): tDN = tDN′ = 0,
  so maxGauge′ = N^f·minorNorm′/(i i′) = A^{w_j}·maxGauge.
- **termDisc ≠ 0:** this forces j = ⊤, where i = i′ = 1 (`isotropicRowsIndex_top`, l.470, which is
  formal: L_ϱ ≤ L_⊤). Here w_⊤ = ϱ(ϱ+1), so both arguments of the max scale by A^{ϱ(ϱ+1)}.

So **maxGauge′_j = A^{w_j}·maxGauge_j and levelGauge′_j = A^{w_j}·levelGauge_j for every γ of cell
rank j.** The weights never mix: the only comparison of termDiscNorm with a minor happens at j = ⊤.

### 1.4 Every consumer of the gauges, checked

| consumer | what it needs | primed version | status |
|---|---|---|---|
| SchurOrbit `sq_tsum_amplitudeMajorant_doubleCoset_le` l.876-913 [V] | h_ratio (l.905-909): N^f/minorGauge = (i/√mN)(i′/√mN), from minorGauge_eq. Then two copies of tsum_schurIntegral_le | N^f/minorGauge′ = (i_lat/√mN′)(i′_lat/√mN′), by (∗) | closes **if** tsum_schurIntegral_le′ gives (i_lat/√mN′)^k (see §1.5) |
| SchurOrbit `tsum_amplitudeMajorant_orbit_le` l.963-1001 [V] | h_gauge: maxGauge = minorGauge under h_disc_le; then a pure identity in x | identical, with primes | A-free algebra: **closes** |
| Size `enorm_amplitudeSum_le_orbitBound`, on_K l.681-688 [V] | on K, maxGauge = tDN (j = ⊤, indices 1, hγK.out.le) | maxGauge′ = tDN′; then the open cell at tDN′ (F12 §1.3) [R] | **closes** (K′ = K, §2) |
| LinkLattice `exists_hasLevelLifts_linkDiscSq_le` l.795-840 [V] | linkDiscSq·(i i′ t)² ≤ minorNorm² (h_disc, from l.403 and l.409-424 [V]), then minorGauge_eq | needs l.403 primed: linkDiscSq·latticeIndex² = minorNorm′² (RB2 §5.1 item 2) [R]; l.409 divisibility is lattice-coordinate [V statement, OrthogonalLifts l.425-436] | closes given RB2c |
| Cut `abs_norm_minor_gram_linkVectors_mul_le` l.208-243 [V] | D·mN² ≤ G², G = max(tDN, N^f·mN) | D is weight 0 (z⁺, Υ⁻¹z⁺ lie in X₀⊕Ez, where t = 1). r = 0, 1: G ≥ N^f·mN, times A^{w_j}. r = 2 (j = ⊤): D·mN² = tDN² (l.236), both sides A^{2ϱ(ϱ+1)} | **closes** |
| Cut `minorNorm_sq_le_linkDiscSq_mul` l.255-304 [V to l.305] | x² ≤ linkDiscSq·D (Liouville, lattice coordinates), then the row above | x²·mN′² ≤ linkDiscSq·G′², because A^{w_j}G = G′ (§1.3) | **closes** given the unprimed Liouville step ports (RB2 §5.1 item 1) [R] |
| Cut `nonempty_linkSplitting` l.544-636 [V] | final calc, `simp [levelGauge, maxGauge_eq, minorGauge_eq]; field_simp` | the same identity with primes | **closes** |
| Gain `torsionIndex_mul_discriminant_commonPart_le` l.373-435 [V] | `discriminant_sq_mul_le` (from Cut), with levelGauge | levelGauge′ | **closes** |
| Gain `pairDiscriminant_sq_le` l.826-856 [V] | the line above, plus lattice-coordinate lemmas | unchanged | **closes** |
| Gain `IsNear.levelGauge_le` l.867-919 [V] | mN ≤ b^{270n²f}, tDN ≤ b^{270n²f}, i, i′ ≥ 1, h_exponent: 46i + 60n + 270n² ≤ n³ (·f) via 376n² ≤ n³ | with F15 §2.2's ν-sharpening, mN′, tDN′ ≤ b^{270n²f}: verbatim. Without it, the loss is A^{w_j} ≤ b^{2ϱ(ϱ+1)f} and the need is 106n + 272n² ≤ 376n², true for n ≥ 2 | **closes** either way |
| Gain `levelGauge_pos`, LinkLattice `maxGauge_pos` l.479-490 [V] | positivity, finite indices | the indices are nonzero from latticeIndex ≠ 0 (l.414-424 [V]), which follows from mN′ > 0 | **closes** |
| LinkVectors `prod_norm_det_gram_linkVectors` l.361-382 [V] | rational Gram = N^f·tDN/minorGauge_⊤ | the ratio tDN′/minorGauge′_⊤ = tDN/minorGauge_⊤, since both carry A^{ϱ(ϱ+1)} | **closes** (at ⊤ only) |
| Sum l.66-164 and the termSize sums [V by grep; l.60-170 read] | levelGauge enters only through pairDiscriminant_sq_le, levelGauge_le, levelGauge_pos and the identity termSize_sq_le | all primed above. orbitBound is A-free: D_j, n_p, τ, M carry no κ (OrbitSize l.15-34, 50-60 [V]) | **closes** |

### 1.5 The Schur site: the one place where an A-power is real content

`tsum_schurIntegral_le` (SchurOrbit l.806-865 [V]) gives the bound
i^k·τ·∏_v kernelBound/vol D, using `hD_vol : 1 ≤ volume D` (l.835).
- The index i is **the same** `isotropicRowsIndex j (translateByClassReps …)`. It comes from
  `tsum_orbit_le_of_isLatticeTranslate` (l.413-443 [V]), which colours by
  `latticeMiddle.frameGram (translateByClassReps …)`. That is the lattice-coordinate Gram, so in the
  port it is i_lat, as in (∗).
- `kernelBound_le` (l.663-714 [V]): the factor w = |realM_v|^{Σ_{a<j}(ϱ−a)} **cancels exactly in the
  k-th power** (h_jacobian, l.702-711). It is dropped only in the i-th power (l.712, `hw : 1 ≤ w`).
  So the k-th-power factor is the rational |δ_j|_v with no A, and the i-th-power loss is at most
  A^{i·w_j/2} ≤ b^{ϱ²(ϱ+1)f}, far inside pow_le_tailScale (RB2 §5.2 B) [V arithmetic].
- `prod_kernelBound_le` (l.728-777 [V]): `h_one_le : 1 ≤ P` (l.737) is false in the port; only
  P ≥ A^{−w_j/2} holds. It is used only in h_small, the i-th power, so this is not a k-th power.
- **The k-th power gain must come from vol D.** With the twisted IsLatticeTranslate, the columns of l
  lie in 𝔞^{ϱ−a}(Λ∩X₀) for a < min(ϱ,j), so the column lattice has index A^{kΣ_{a<i}(ϱ−a)} =
  A^{k·w_j/2}, and vol D ≥ A^{k w_j/2}.
  - I re-derived the column condition from `HasCellRank.exists_isLatticeTranslate` (l.354-403 [V]):
    classCoord·l = Wᴴ with W integral against the rows of D·ξ·D̄. The column scaling D̄ cancels in
    l = x·ξ′/M, and the row scaling D_i leaves column a of l in a^{ϱ−a}·(integral).
  - Then (i_lat/√mN)^k·A^{−k w_j/2} = (i_lat/√mN′)^k, which is what (∗) needs.
- **No double counting.** i_lat counts cosets of the twisted *row* lattice in frameGram k, and vol D
  measures the twisted *column* lattice of translates. These are different lattices, and each enters
  once. Both were 1 = 1 in the source when 𝔞 = 1.

`exists_isAddFundamentalDomain_columnLattice` must return N𝔞^{k w_j/2} ≤ volume D. This is the
**new lemma** of RB2 §5.2 A [R]. It is not new to F20, and it is not proved here.

## 2. Part 2: the j < ϱ branch

### 2.1 The structure in the source [V: Size l.654-704]

`enorm_amplitudeSum_le_orbitBound` splits T (all of cell rank j) by
K = {γ : N^f·minorNorm_j γ < termDiscNorm γ} (l.669).
- **On K** (l.681-688): `disc_ne` (l.678-680) gives termDisc ≠ 0. Then `obtain rfl : j = ⊤` by
  HasCellRank (l.687). K is used **only at j = ⊤**, through `enorm_amplitudeSum_le_orbitBound_top`.
- **Off K** (l.689-692): `enorm_amplitudeSum_le_of_termDiscNorm_le` (l.588-641) uses
  h_disc_le := not_lt, and per orbit `tsum_amplitudeMajorant_orbit_le` (l.636).

### 2.2 Correction to F15 §2.5 item 2 and to the task statement

The premise "for j < ϱ, K is handled by orbitBound rather than by comparison" is **backwards**.
- For j ≤ ϱ, every γ ∈ T has termDisc γ = 0 (Terms l.121 [V]), so termDiscNorm γ = 0 and **T ∩ K = ∅**.
- All j ≤ ϱ terms go through the **comparison** branch, `tsum_amplitudeMajorant_orbit_le`.
- Its hypothesis h_disc_le there reads 0 ≤ N^f·minorNorm_j, which is trivially true.
- The orbitBound-top (open cell) branch is reached only at j = ϱ+1, where w_j = ϱ(ϱ+1).

### 2.3 The port

- **K′** := {N^f·minorNorm′_j < termDiscNorm′}.
  - At j = ⊤ the two sides share the factor A^{ϱ(ϱ+1)}, so K′ = K.
  - At j ≤ ϱ, K′ ∩ T = ∅ = K ∩ T.
  - `K_stable` (l.670-673) uses only the invariance of minorNorm_j and termDiscNorm under two-sided
    besselU action. Constant factors do not affect it, so K′ is stable, verbatim.
  - `disc_ne`′: tDN′ = 0 ⇒ not (· < 0). Verbatim.
- **Off K′, j ≤ ϱ:** h_disc_le′ is 0 ≤ N^f·minorNorm′_j. It is true, and no weight comparison
  happens. So w_j < ϱ(ϱ+1) is **never** compared with ϱ(ϱ+1).
- **Off K′, j = ⊤:** tDN′ ≤ N^f·minorNorm′_⊤ ⇔ tDN ≤ N^f·minorNorm_⊤, so the weights match
  (F15 §2.4).
- **tsum_amplitudeMajorant_orbit_le′** (l.963-1001 [V]): after `h_gauge` (maxGauge′ = minorGauge′
  under h_disc_le′, by maxGauge′_eq and minorGauge′_eq) the proof is
  `sq_tsum_amplitudeMajorant_doubleCoset_le′` followed by an identity. That identity
  (l.978-1001: h_dim, h_gain, h_moment_le, b_pow_div_M_sq_le, then field_simp/ring) involves only
  τ, b, M, k, f, D_j, n_p, identitySecondMoment. **None of them carries A**, so it holds verbatim.
- **On K′ (j = ⊤):** `enorm_amplitudeSum_le_orbitBound_top`′ with x = tDN′.
  - The lower bound 1 ≤ tDN′ replaces `one_le_prod_norm_Φ` at l.533-534 (F12 §1.3) [R].
  - `prod_pairingBoundSq_le`′ is an identity, pBC(κ′)/tDN^e = pBC_gen/tDN′^e (F12 §1.3) [R].
  - `IsNear.inv_pow_le_orbitBound`′ (OrbitSize l.115-134 [V]) needs
    M^{2ϱfk}·tDN′^k ≤ b^{2k³f}. Two routes:
    - With the ν-sharpened `termDiscNorm_le` (OrbitSize l.79-83 [V], through
      `norm_map_termDisc_le` l.67-74 [V] and F15 §2.2 [R]), tDN′ ≤ b^{270n²f}, and h_exponent
      (l.121-125) is verbatim.
    - Crude, tDN′ ≤ A^{ϱ(ϱ+1)}b^{270n²f} ≤ b^{(270n²+2ϱ(ϱ+1))f} (using ν ≤ b [R]). The need is
      46ϱfk + (270n²+2ϱ(ϱ+1))fk ≤ 2k³f, which holds since k ≥ 1000(2ϱ+2)⁹ (l.123 [V]). This is F12's
      G2 slack, and it is polynomial.

**The A-powers close in both branches.**

## 3. The other callers F15 left unread

- **Gain l.866-917** (`IsNear.levelGauge_le`) [V]: see the table in §1.4. It closes with or without
  the ν-sharpening.
- **FrameParts l.650** (`genIndex_M_mul_leadingMinor_le`, l.640-661 [V]) and **l.686**
  (`genIndex_frameModulus_le`, l.675-690 [V]): both are upper bounds b^{2n³f} from
  norm_map_leadingMinor_sq_le.
  - In the port, genIndex of the twisted (idele) frameModulus d·a^{2w_j} (RB2 §4.4) picks up A^{2w_j}.
  - With the ν-sharpening this cancels exactly.
  - Crude, the need is 46 + 540n² + 4ϱ(ϱ+1)·(≤ 2) ≤ 2n³ against 600n² ≤ 2n³: it holds.
  - Not a k-th power.
- **GlobalToLocal l.199** (`leadingMinor_mem_boundedNonzeroIntegers`, l.166-200 [V]): it needs
  IsIntegral (becomes δ ∈ (𝔞𝔞̄)^{−ϱ(ϱ+1)/2}) and ‖Φ_v δ‖² ≤ b^{270n²}.
  - The sharpened bound b^{270n²}ν^{−2w_l} ≤ b^{270n²} holds because ν = A^{1/2f} ≥ 1.
  - boundedNonzeroIntegers′ is still finite: a fixed fractional ideal, with bounded conjugates.
  - **Correction to RB2 §3 item 2.** Its "𝔞^{−ϱ(ϱ+1)}" should read (𝔞𝔞̄)^{−ϱ(ϱ+1)/2}. Under the
    convention of §0 this matters only for which ideal you name: finiteness holds either way.
- **OrbitSize l.82** (`IsNear.termDiscNorm_le`) [V]: see §2.3, the open-cell bullet.

## 4. Hostile checks

1. **Is subframeMinor really of weight w_j, or w_j + ω(top)?** ω(top) = ω(ϱ) = 2(ϱ−ϱ) = 0. If the
   frame were indexed so that top had nonzero weight, (∗) would fail by A^{ω(top)}, and the failure
   would occur inside the k-th power in h_ratio. top = ϱ is fixed by `subframeIndices`
   (`a = 𝔰.top`, l.426 [V]), and RB2 §4.1 sets D_ϱ = 1 [R]. **OK.**
2. **Could i_lat differ from i between the Schur site and the gauge?** No. There is one definition
   (l.404), and both the Schur site (l.442 rewrites by it) and the LinkLattice site (l.409) use it at
   the same k = translateByClassReps c c' γ. Its numerical value under the twist is never compared
   with a rational quantity. **OK.**
3. **Sign of the twist exponent.** If the lattice minor were δ·(aā)^{−w_j/2}, the primes would carry
   A^{−w_j}. The Jacobi step (LinkLattice l.303 per RB2 §5.1 item 2) needs the lattice-coordinate
   list to be integral, and δ ∈ (𝔞𝔞̄)^{−w_j/2} forces the positive power. RB2 §4.4 flagged this sign
   as "not checked per lemma". The integrality argument settles it at the level of the gauges. **OK
   at paper level.**
4. **maxGauge′ defined as max(minorGauge′, tDN′) versus A^{w_j}·maxGauge.** These agree only on terms
   of cell rank j. termSize uses j = cellRank γ (Data l.98 [V]), and every consumer carries
   HasCellRank j γ. **OK.**
5. **A loss hidden in an i-th power, not a k-th.** Checked:
   - kernelBound_le l.712 (hw);
   - prod_kernelBound_le l.737 (h_one_le);
   - each is ≤ b^{O(ϱ³)f} against τ = b^{kf/4}. **OK.**
6. **Is tsum_amplitudeMajorant_orbit_le stated for j = ⊤ too?** Yes (hj : j ≠ 0 only). At ⊤ off K,
   tDN ≤ N^f·mN, and both primes carry A^{ϱ(ϱ+1)}. **OK.**
7. **Cell rank 0** is excluded by h_not_rank_zero (Size l.592, 767-769 [V]). There, w_0 = 0, which
   would be harmless anyway.

## 5. What this rests on that I did not read

All of these are items of earlier files. None is new to F20:
- the twisted bridge frameGram k = D·Z·D̄ and `classCoord_eq_fromBlocks` (RB2 §4.1) [R];
- LinkLattice l.242-330: linkDiscSq·latticeIndex² = minorNorm′² (RB2 §5.1 item 2) [R];
- the Liouville step `liouville_gram` and `HasIntegralLifts.le_genIndex_det_zRowBlockDiagonal` in the
  port (RB2 §5.1 item 1) [R];
- the new lemma vol D ≥ A^{k w_j/2} and the twisted `IsLatticeTranslate` / `columnLattice` (RB2 §5.2 A)
  [R; the column condition re-derived in §1.5 from l.354-403 [V]];
- the open-cell port, pBC(κ′) = A^{−eϱ(ϱ+1)}·pBC_gen and 1 ≤ tDN′ (F12 §1.3) [R];
- the ν-sharpened `norm_map_leadingMinor_sq_le` (F15 §2.2) [R]. Every use here also closes without
  it, from existing slack;
- `exists_lifts_linkDiscSq_le` body before l.400, `isotropicRowsIndex_mul_dvd_submoduleIndex` past
  its first step, `torsionIndex` uses, and `tsum_schurWeight_fibre_le` /
  `exists_majorant_lintegral_le_kernelBound` (SchurOrbit l.531-632), which I did not read line by line.

## 6. Verdict

**CLOSED** on paper for both parts of the F15 narrow gap.
- (1) minorGauge′ carries A^{w_j}, exactly the power of minorNorm′_j. subframeMinor and δ_j have the
  same weight because the extra index ϱ has weight 0, and l.718-730 is a rational identity. So
  maxGauge′ = levelGauge′/M^{…} = A^{w_j}·(source gauge) on every cell-rank-j term. Every consumer
  listed in §1.4 closes with that normalisation.
- (2) The j < ϱ branch never compares weights. For j ≤ ϱ, termDisc = 0, so K ∩ T = ∅, and
  h_disc_le′ is 0 ≤ N^f·minorNorm′_j. The orbitBound chain (orbit_le, orbitBound, termSize) is A-free
  once the gauge is primed.

This is conditional on the inherited items of §5, above all the vol D ≥ A^{k w_j/2} lemma: without
it, Schur misses the primed gauge by A^{k w_j/2}, a k-th power. That is the RB2 §5.2 A item, not a
new gap.


## Corrections after Codex review (docs/peer/CODEX-F20-*-REVIEW-2026-11-28.md, triaged in F26)


**Corrections after Fable and Codex review (F15F20-REVIEW-FABLE.md; CODEX-F20, 11-28)**

1. **§1.5 l.121-122, §5 and §6 l.247-248.** The lemma N𝔞^{k w_j/2} ≤ vol D is proved on paper at
   RB2-SIEVE.md l.514-547 (§6.2), and stated at l.360-370. F15F20-REVIEW §0 re-derives it from
   SchurOrbit l.223-229, 354-403 and ColumnLattice l.245-273. The derivation:
   - [L:L′] = A^{k w_j/2}, by local freeness of the rank-k coefficient lattice Λ₀;
   - vol D′ = [L:L′]·vol D ≥ A^{k w_j/2}.

   The twisted lattice L′ is used both for the fundamental domain and for the unfolding sum
   (SchurOrbit l.835-845). The three statement changes are listed in F24-REVIEW §2c: hD_vol,
   ColumnLattice l.245 and IsLatticeTranslate l.223-229. Drop "[R] not proved here".
2. **§1.5 l.104-105.** The step that fails under the twist is h_one_le at SchurOrbit l.737
   (prod_kernelBound_le), not hw at l.712. This is cosmetic. The loss is still ≤ A^{i·w_j/2}, an
   i-th power (F15 corr. 6).
3. **§1.5 l.107** is correct as written. It already carries the factor i
   (A^{i w_j/2} ≤ b^{i w_j f} ≤ b^{ϱ²(ϱ+1)f}, with A ≤ b^{2f}), against the budget e ≤ 10⁵n⁹f of
   pow_le_tailScale (Terms l.484). Codex's "drops a factor i" does not apply.
4. **Notation.** w_j here is 2Σ_{a<min(j,ϱ)}(ϱ−a), not F15 §1's w_i = ϱ−i (F15 corr. 4).

---------------------------------------------------------------------------------------------

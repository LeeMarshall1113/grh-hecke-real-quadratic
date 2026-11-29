# RB2e: covolume and N𝔞 bookkeeping under Route B (paper check)

Checked against lsernau/grh-lean at commit 72fead102f66, read-only, on 2026-11-28.
Notation: ν = N𝔞^{1/2f} = m√d/rd, κ′ = ν·κ_gen, weight w_i = ϱ−i.

## Verdict: REDUCED

`unipotentCovolume` cancels **exactly**. Two restatements stand between the plan and a proof.
Neither is a bound, and both are exact identities once written in κ_gen:

- **(G1) decayConst kept in κ′ (RB2-SIEVE §1).** It leaves an uncancelled
  N𝔞^{(2ϱ+1)(k−n⁷)/2}. The first line that fails is EnergyEstimate
  `scaledSiegelConst_mul_decayConst_le` (h_kappa/h_left, around l.204-218). It needs
  `prod_abs_realM` (GlobalSieve, around l.785), which uses `span_deltaE` and is false for realM′. It
  propagates to `sieve_constant_le` h_error (l.316-336). The slack there is about b^{3kf}, which does
  not absorb N𝔞^{ck} in general.
  **Repair:** in `boundsDecay_prod` (GlobalSieve l.835-866), pull a^{−e} out of the frequency, with
  e = 2(ϱ−i)+1 or 2(ϱ−i). Keep the factor √genIndex(a^{−e})^{k−n⁷} = N𝔞^{−e(k−n⁷)/2}; do not discard
  it by monotonicity of `frequencyDecay`. Then apply `sum_frequencies_le` with x′ = ν^e·x_gen. The
  lower bound comes from 1 ≤ κ_gen. The upper bound is |x′| ≤ |κ′|^{2ϱ+1} ≤ b^{23(2ϱ+1)}. The result
  is exactly decayConst_gen.

- **(G2) `isIntegral_termDisc` (Size l.414).** Its caller at Size l.533-534 is
  `one_le_prod_norm_Φ (isIntegral_termDisc hγ_over) ...`. The lemma rests on
  `isIntegral_frameProducts`, which is false under Route B, because the entries lie in 𝔞^{−w}.
  **Repair:** termDisc = |D_{ϱ+1}|² − N²|D_ϱ|² is homogeneous: both terms carry total weight
  2Σw = ϱ(ϱ+1) in each conjugate. So a^{ϱ(ϱ+1)}ā^{ϱ(ϱ+1)}·termDisc is integral, and
  1 ≤ N𝔞^{ϱ(ϱ+1)}·termDiscNorm. This is exactly the termDiscNorm′ under which
  pairingBoundConst(κ′)/termDiscNorm^e = pBC_gen/termDiscNorm′^e, which I checked in
  OrbitSize. Use the idele here, not m: a global m^{ϱ²} would not fit (RP-ROUTE-B l.145 agrees).

## Item by item

1. **`unipotentCovolume` (Setup l.260), via `lintegral_classCutoff_mul_sq_le`.** Exact.
   `lintegral_classCutoff_eq_unipotentCovolume` is an equality, and SchurTest uses it as an identity.
   - Free block: the finite index N𝔞^{w_a−w_j} cancels the archimedean ∏_v ν^{2(w_j−w_a)}.
   - Middle k+1 columns: weight 0 on both sides.
   - Skew diagonal: index N𝔞^{ϱ−a} (exact, since 𝔞𝔞̄ = N_{E/E⁺}(𝔞)O_E) against ν^{−2f(ϱ−a)}.
   - So cov′ = C·N𝔞^{E₁}/Λ(κ′) = C/Λ(κ_gen), which matches RP-ROUTE-B (I1).
   - Statements to restate (they are not gaps): `exists_classBasis_eq_fromBlocks` /
     `genIndex_det_freeBlock` (classBasis′ = classBasis·t), and `imSkewLattice` /
     `exists_rowCoords_snd_eq` (skew s ∈ (𝔞𝔞̄)^{ϱ−a}).
   - Consumers that use cov only as an identity are unaffected: SchurOrbit `tsum_schurIntegral_le`,
     FillingAdmissible `h_covolume`, SpanningTheorem `poincareScale`, Size, Sum, MomentBounds,
     Moments, SquareExpansion, AmplitudeSums.
   - Checked to be exact in κ_gen:
     - poissonConst′ = poissonConst_gen;
     - r(κ′)·headDensity(α) = r_gen;
     - the pairingBoundConst identity above.
   - The only failure is G1.
2. **`jacobi_perp_discriminant` (LatticeCovolumes).** CLOSED. The body is abstract (saturation,
   unimodular J, block determinants) and never sees t.
3. **`cosetAmplitude_eq_kloostermanSum_smul` (GlobalToLocal l.845).** CLOSED, given RP rows 1-2. The
   statement does not depend on the head. α·p enters only in
   `scaledOrbitalIntegral_smul_eq_cosetAmplitude` (around l.468/922), which is RB2d item 11.
4. **Unread tails.**
   - Cut after l.440: weight 0, fine.
   - SchurTest after l.300: abstract, fine.
   - Gain l.465-575: rational linear algebra with no norm step, fine.
   - Packing l.495-538: partition of unity, `tsum_classCutoff_eq_one`; it never sees N𝔞, fine.
   - Callers of `isIntegral_termDisc`: G2.
5. **Standing assumptions.**
   - *m√d ≤ b:* holds. In RP-ROUTE-B, m = δq′/2 (l.30), and m√d ≤ √3δ·rd ≤ b (l.67, l.141), so
     `norm_deltaE_le` holds for ϖ′ with |vϖ′| = m√d at every place.
   - *supp 𝔞 ⊆ T:* forced by condition 4 / `hT_basis` for latticeBasis′ = besselLatticeBasis·t
     (RB2-SIEVE l.44). RP-ROUTE-B row 8 ("T ∩ supp 𝔞 = ∅", l.70) contradicts this and should be
     dropped, as RB2-SIEVE says.
   - *datum b = Filling b:* **not verified.** I read LevelAndTwists l.205-252, which gives
     m·log b ≤ log N and b^{101} ≤ N. I did not read the construction of the Filling from the
     datum.
   - One correction to RB2-SIEVE §5.4: the m in `log_N_mem_Icc` is D.m, the number of lifts
     (≥ 10000), not 2ϱ+2. The conclusion N > b is unaffected.

## Read in full
- Setup l.180-560
- CutoffIntegral (all 749 lines)
- SchurTest (all 326 lines)
- EnergyEstimate l.140-686
- LatticeCovolumes l.1-60 and l.200-420
- GlobalToLocal l.500-942
- OrbitSize l.140-390
- Cut l.395-545
- Gain l.465-575
- Packing l.495-538
- Size l.405-545
- LevelAndTwists l.205-252
- RP-ROUTE-B
- RB2-SIEVE

## Skimmed only
- GlobalSieve: l.102, l.531, around l.785-800, and the body l.820-866
- OrbitSize l.40-70
- Terms l.126
- BorderedDeterminant l.419
- SchurOrbit l.780-830
- FillingAdmissible l.530-580
- SpanningTheorem l.130-200
- The other unipotentCovolume consumers, via grep only
- Not read: the datum-to-Filling construction (for b), and the proof of `one_le_abs_realM`

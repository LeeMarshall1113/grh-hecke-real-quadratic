# RB2-SIEVE: Route B item R2, the sieve set T and the remaining terms

2026-11-28. Paper level; nothing Lean-checked.

## Verdict: REDUCED

- **T-side: closed on paper.** Putting supp 𝔞 into T is allowed, costs nothing, and is in fact
  forced by an existing hypothesis. The main term stays exact; the error term keeps its slack.
- **RemainingTerms: reduced, not closed.** One uniform renormalisation (fractional ideals plus
  ideal-normalised norms) is needed. I checked it at three places where a k-th power is taken. I
  did not read the proofs inside Cut, Gain, LinkLattice, LinkVectors, FrameCount, FrameParts,
  FramesOverLattice, BorderedDeterminant.
- **One correction to RP-ROUTE-B §3 (Liouville row).** A crude bound |N(termDisc)| ≥ N𝔞^{−O(ϱ²)}
  does **not** fit: it is raised to the power 10⁵n⁴+k−1 and n ≥ 10⁵. The loss must cancel exactly,
  and it does (§2).

Read in full: `MainTerm/FillingLevel`, `MainTerm/SieveSystem`. Read in part: `GlobalSieve`
(l.1-110, 236-300, 400-860, 1125-1206), `EnergyEstimate` (l.273-310, 480-686), `Unfolding/Terms`
l.610-632, `OrbitSize` l.50-160. For the other RemainingTerms files: module docstrings, definitions
of the gauges, and every occurrence of `realM`, `IsIntegral ℤ`, `latticeBasis`, `unipotentChar`.

## 1. The sieve set T

**Definition.** T is not constructed. It is obtained once, in
`linkSecondMoment_isOpenElement_le` (EnergyEstimate l.641), from
`exists_places_integralOff S.entrySet` (FillingLevel l.117), which says that every sufficiently
large conjugation-stable finite set of finite places works.

**All conditions on T** (complete list; these are the only hypotheses passed down):
1. `T.StarStable`.
2. Every t in the finite set `entrySet` (quotients of bounded nonzero leading minors) and its
   inverse are T-integers.
3. `ideleM⁻¹ ∈ integralOff T`. So T **contains** every place above M. T does not avoid the level.
4. `S.latticeBasis ∈ intGL (integralOff T)` (basis and inverse).
5. `(N : E)⁻¹` is a T-integer.

There is no coprimality condition, no size bound, no splitting condition, and no condition
"T avoids q" of any kind. The final bound (1+b⁻⁴)·b^{−6k|Sg|}·mainSecondMoment·cov² does not
depend on T. The local theory at T (`exists_integralPlace`, `exists_isFillingData`) is proved for
an arbitrary T: the skew unit i, the trace-one element τ and unimodularity of `latticeMiddle` are
global facts, so places above 2, 3 and ramified places are already admitted.

**Adding supp 𝔞.** Allowed. Under Route B it is automatic: `latticeBasis′ = besselLatticeBasis·t`
and t, t⁻¹ are integral at w iff a_w is a unit, so condition 4 already forces supp 𝔞 ⊆ T. RP-ROUTE-B
row 8 ("T ∩ supp 𝔞 = ∅") describes a situation that never occurs and should be dropped.

Assumption I did not check: supp 𝔞 contains no place above p₀p₁ or N (needed so that the level
unit and `piN` are untouched at supp 𝔞). It holds if M and N are coprime to q₀δ.

**What actually changes at T.** In lattice coordinates the Gram matrix, K, K(M), the level unit and
`IsFillingData` are unchanged, because t is unitary. `charOnPlaces` is still self-dual on O and
trivial on traces, since ϖ_loc generates 𝔇 everywhere and ϖ̄_loc = −ϖ_loc. Two things change:

- *Heads.* `toPlaces` of the rational Weyl element w_p is w_{αp} with
  **α_i := (aā)^{ϱ−i}|_T = a^{2(ϱ−i)}|_T**, a unit of `LocProd T`. This is the finite twin of
  `frameScaleSq v i`. The entry t at position i is read at T as α_i·t.
- *Global character.* ψ(yz/ϖ′) at T is `charOnPlaces(a_T⁻¹·y·z_T)`.

**Cost.**

> **SUPERSEDED (11-28): G1 in FINAL-REVIEW-FABLE, F2F3-SIEVE-MARGINS §2 and F10-CHAIN-STATEMENTS.md.** This paragraph mixes Λ(κ′) with ν_gen, which costs A^{2E₁}. The valid normalization is r′ = A^{−L}r (= r_gen), ν′ = C/Λ_gen, and both BoundsDecay callers evaluated at κ_gen.

*Main term: exact, no factor.* The tolerance is (1+b⁻⁹), so a constant factor is not affordable,
and none arises. In Poisson step i the substitution x_T ↦ α_i x_T has Jacobian
genIndex(α_i) = N𝔞^{2(ϱ−i)}, total N𝔞^{ϱ(ϱ+1)}. `headDensity` at the heads αy changes by
N𝔞^{−Σ_a(ϱ−a)(k−1+2(ϱ−a))}. Together the bound gains N𝔞^{2E₁}, with
E₁ = Σ_{a<ϱ}(ϱ−a)(k+2(ϱ−a)). This equals the gain of (cov′Λ′)² in RP-ROUTE-B (I1), found there
independently. `prod_poissonConst_eq` is purely archimedean and holds verbatim with κ′.

*Error term: no new estimate for the decay.* The frequency at T becomes ξ·a^{−e}, with
e = 2(ϱ−i)+1 for Poisson and e = 2(ϱ−i) for two different last entries. Since a is integral,
genIndex(ξa^{−e}) ≤ genIndex(ξ) and denomIndex(ξa^{−e}) ≥ denomIndex(ξ). So
**`frequencyDecay(ξa^{−e}) ≤ frequencyDecay(ξ)` pointwise**, ξ stays a unit, and
`boundsDecay_prod` with `decayConst` in κ′ is used unchanged. It needs only 1 ≤ κ′ ≤ b²³, which
RP-ROUTE-B §3 gives.

*Error term: weights.* Partial products of T-heads are the lattice-coordinate minors δ·a^{w},
w ≤ ϱ(ϱ+1). `isIntegral_headProduct_and_norm_le` becomes "headProduct ∈ 𝔞^{−w}, bounded". The
count and `prod_max_inv_norm_mul_sqrt_genIndex_le` each lose at most N𝔞^{w}, and the weight
exponent is n⁶. Total loss ≤ (3δ²)^{f·n⁸}. `sq_sum_globalWeight_le` has slack b^{139·n⁹·f}
(l.1108: 260n⁹f + 100n²f ≤ 400n⁹f). Absorbed.

## 2. RemainingTerms beyond Box

**T does not occur.** No file in RemainingTerms mentions T, `integralOff`, `S.latticeBasis`,
`deltaE` (outside Box) or any additive character. `unipotentChar` enters only through
`S.Agrees s`, a condition on the finite group `ResidueGL` in lattice coordinates. It is unchanged
by RP-ROUTE-B row 1.

**Untouched files.** t is the identity on X₀ ⊕ Ez. Every file about lattices in X₀ is therefore
unchanged: Discriminants, SiegelLemma, LatticesOfCorank, ColumnLattice, Count, OneRealPlace,
SchurTest, Denominators, OrthogonalLifts.

**The one real change.** `isIntegral_frameProducts` (Terms l.618) is proved from
`frameGram_translateByClassReps`: the lattice-coordinate frame Gram equals Z = `frameProducts γ`.
With t it equals a^{ϱ−i}·ā^{ϱ−j}·Z_ij. So

**Z_ij ∈ 𝔞^{−(2ϱ−i−j)}, not 𝓞_E.**

Leading minors: δ_j ∈ 𝔞^{−w_j}, w_j = 2Σ_{a<j}(ϱ−a). `termDisc` ∈ 𝔞^{−2ϱ(ϱ+1)}. The hypothesis
`IsIntegral ℤ (Z a b)` appears in statements at FrameCount l.533, 682; FrameParts l.562, 607, 660;
FramesOverLattice l.128-378; Box l.79-126.

**Why a crude bound breaks.** `prod_pairingBoundSq_eq` gives
pairingBoundConst / termDiscNorm^{10⁵n⁴+k−1}. With only termDiscNorm ≥ N𝔞^{−ϱ(ϱ+1)} the loss is
(3δ²)^{f·n²·k}, against savings of size b^{kf/4}. That fails for n ≥ 10⁵.

**Why the exact version works.** Put ν := N𝔞^{1/2f} = m√d/rd and
**κ_gen := κ′/ν = M·rd/2π**, and define ideal-normalised norms 𝒩(x) := |N x|·N𝔞^{w} for x ∈ 𝔞^{−w},
so 𝒩(x) ≥ 1 for x ≠ 0. Then:
- `pairingBoundConst` ∝ ∏_v(∏_a frameScaleSq v a)^{−2e}, and ∏_a frameScaleSq ∝ κ′^{ϱ(ϱ+1)}.
  So pairingBoundConst(κ′)/termDiscNorm^e = pairingBoundConst(κ_gen)/termDiscNorm′^e with
  termDiscNorm′ = N𝔞^{ϱ(ϱ+1)}·termDiscNorm ≥ 1. Exact. (Checked.)
- SchurOrbit l.153-175: the scaled minor is (κ^{Σ_{a<j}(ϱ−a)})²/N^j·‖δ_j‖_v. Its product over v
  is the κ_gen expression in 𝒩(δ_j)^{1/2}. Exact. (Checked at statement level; l.698 says the
  power of κ cancels in the k-th power.)
- 1 ≤ κ_gen ≤ b²³ holds, so every window lemma holds for κ_gen. The five places that discard
  κ ≥ 1 (SchurOrbit l.343, 679; FrameCount l.269; OrbitSize l.173; Box l.264) hold verbatim for κ′.

So the claim to prove is: **RemainingTerms holds verbatim with κ ↦ κ_gen, "integer" ↦ "element of
𝔞^{−w}", |N| ↦ 𝒩.** RP-ROUTE-B §3 wrote κ_eff = κ′·ν; the direction is κ′/ν. Both lie in the window.

**Not verified.**
- Cut, Gain, LinkLattice, LinkVectors, BorderedDeterminant: the gauges `minorGauge`, `minorNorm`,
  `linkDiscSq` mix `Algebra.norm` of minors with adelic indices. With Λ′∩A = ⊕𝔞^{ϱ−i}e_i each
  index–minor relation should become the same relation for 𝒩. I checked the definitions only.
- Box and FrameCount point counts: lattice points of 𝔞^{−w} in a box are at most N𝔞^{w} times the
  integral count. These counts are not raised to a power k, as far as I saw; I did not trace each
  to its consumer.

## 3. Recommendation: option (a), in the form "heads carry α"

Take (a). It is not a choice: condition 4 on T already contains supp 𝔞, T is free, and the bound
is T-independent. Option (b) would re-open Frequencies, Denominators-type statements and the
off-T self-duality for no gain, because off T nothing has changed. The whole T-side change is that
the scale of entry i becomes an idele, (frameScaleSq′ v i)_v at infinity and α_i at T, of the same
shape as before. The main term is exact by the product formula; the error term needs one monotonicity
remark and existing slack. Option (b)'s fractional ideals are still needed, but only in
RemainingTerms and `entrySet`, where T plays no role.

**Changed statements.**
1. `exists_places_integralOff`: unchanged (supp 𝔞 enters through `latticeBasis′`).
2. `boundedNonzeroIntegers`: "IsIntegral" → "δ ∈ 𝔞^{−ϱ(ϱ+1)}". Still finite.
3. `selfDualChar x := ψ_f(−x/ϖ_loc)`; `stdAddChar_div_deltaE`: right side
   `charOnPlaces T (a_T⁻¹ · ratToPlaces y · z_T)`. `mem_ratIntegralOff_of_transform_ne_zero`:
   unchanged (a = 1 off T).
4. `ratPoint`, `scaledEntry`, `scaledHead`: extra factor α_i at T.
   `poissonConst i := volÔ·genIndex(α_i)/∏_v frameScaleSq′ v i²`.
5. `sum_ratPoint_le_mul_add_integral_of_fourier_le`, `BoundsDecay`: frequencies
   ratPoint(c/frameScaleSq′)(y)·(1, a^{−e}), e ∈ {2(ϱ−i), 2(ϱ−i)+1}; proved from the old
   `boundsDecay_prod` by the monotonicity above.
6. `sieve`, `mul_sum_norm_sum_cosetAmplitude_sq_le`, `gramScalar_mul_headDensity`: heads
   y p t := α · (ratToPlaces ∘ padTuple p t). `sq_sum_globalWeight_le`: same statement, new proof.
7. `sieve_constant_le`: unchanged in form; uses (I1), (I3) of RP-ROUTE-B.
8. `isIntegral_frameProducts`: Z_ij ∈ 𝔞^{−(2ϱ−i−j)}. `termDiscNorm`, `minorNorm`, `minorGauge`:
   multiplied by the matching power of N𝔞.

## 3a. Open after RB2 (superseded by section 4)

- The unverified list in §2. This is the remaining risk of R2.
- supp 𝔞 disjoint from the places above M and N.
- GlobalToLocal and SiegelTopBound were not read beyond their uses of `hT_basis` and `piNAt`;
  they are statements at T about arbitrary heads, so α should pass through.

## 4. RB2b: the eight RemainingTerms files, supp 𝔞, GlobalToLocal, SiegelTopBound

2026-11-28. Paper level. Nothing Lean-checked.

### Verdict: REDUCED, to item RB2c (§4.7). No break found.

All three sites where a gauge is raised to the power k cancel exactly. One I confirmed by reading
the code (site 1), one by computing from the code's definition (site 2), one only by the
structure of the proof (site 3). What is left is the proof I did not read through (RB2c). Three
statements in §1-§2 above were too optimistic and are corrected in §4.4.

**How much was read.** Not the full bodies: the eight files are about 5,300 lines. I read every
line that mentions integrality, `Algebra.norm`, `genIndex`, `termsOver`, `realM`, the bridge lemma
and the gauges, with their surrounding statements, plus these bodies: FramesOverLattice
l.136-262, FrameCount l.95-112, 520-548, 672-700, SchurOrbit l.215-230, 436-474, Terms l.446-462.
For Cut, Gain, LinkLattice, LinkVectors, BorderedDeterminant I read statements, definitions and
the Liouville lines, not the calc chains. So the task as set ("read the proof bodies") is not
complete; §4.7 names what remains.

### 4.1 The single source of change: one bridge lemma

`frameGram_translateByClassReps` (Terms l.450) says that the lattice-coordinate frame Gram of
h_c⁻¹γh_c′ equals `finAdeleMatrix (frameProducts γ)`. Its proof uses "`classCoord c` fixes the
frame". With t this is false. The true statement is

**frameGram k = D · finAdeleMatrix Z · D̄, D = diag(a^{ϱ−i}), i = 0..ϱ (so D_ϱ = 1).**

Its companion `classCoord_eq_fromBlocks` ("the change to the lattice basis keeps the coordinates
in the isotropic space") is also false with t; it is used 13 times in seven of the eight files.

Everything else in Cut, Gain, LinkLattice, LinkVectors and BorderedDeterminant is already written
adelically: lattices are `classCoord c * finAdeleMatrix t * w` over Ô, indices are `genIndex` of
adelic determinants, and the Liouville steps are `one_le_genIndex` of an integral adelic matrix
(Gain l.245-250, l.804; Cut l.182-197). In the lines I read they never use "a rational integer
has norm ≥ 1". The class lattices are already non-principal, so this machinery does not care that
𝔞 is not principal. A rational norm enters only through `genIndex_algebraMap` after the bridge.
With the corrected bridge each such step produces |N(minor)|·genIndex(det D-block), which is the
ideal-normalised norm.

### 4.2 The renormalisation, stated exactly

- w_j := 2·Σ_{a<min(j,ϱ)}(ϱ−a). Leading minor δ_j ∈ 𝔞^{−w_j}.
- `minorNorm′ j := N𝔞^{w_j}·minorNorm j`; `termDiscNorm′ := N𝔞^{ϱ(ϱ+1)}·termDiscNorm`;
  `minorGauge′`, `maxGauge′`, `levelGauge′` built from these. `isotropicRowsIndex`,
  `torsionIndex`, `linkDiscSq`, `latticeDisc` are defined in lattice coordinates and keep their
  definitions.
- κ_gen = M·rd/2π replaces κ wherever a near bound is stated (§4.4).
- No comparison mixes weights. `termDiscNorm` is compared with `N^f·minorNorm j` only for
  j ≥ ϱ, where both have weight ϱ(ϱ+1); for j < ϱ the term discriminant is zero. The rational
  identity in Cut l.236 (Gram determinant of the link vectors times minorNorm² = termDiscNorm²)
  has a weight-0 Gram determinant, so it holds for the primed quantities unchanged.

### 4.3 The three k-th-power sites

1. **Open cell** (`prod_pairingBoundSq_eq`, OrbitSize l.146): exact, read. See §2.
2. **Schur orbit** (`tsum_schurIntegral_le`, SchurOrbit l.726-812): the bound is
   (isotropicRowsIndex/√minorNorm)^k. **Exact, but a definition must change.**
   `IsLatticeTranslate` (l.223) asks that the columns of l lie in Λ∩X₀. With t the move with
   X₀→e_a entry must send Λ_{X₀} into M·𝔞^{ϱ−a}e_a, so column a of l lies in
   **𝔞^{ϱ−a}(Λ∩X₀)**. The lattice of translates is sparser by N𝔞^{k·Σ_{a<i}(ϱ−a)} = N𝔞^{k·w_j/2},
   and the mean over the orbit is integral/covolume, so the bound becomes
   minorNorm^{−k/2}·N𝔞^{−k·w_j/2} = minorNorm′^{−k/2}. Computed by me from the definition, for
   j ≤ ϱ and j = ϱ+1; the Lean proof of the kernel integral (the factor (b¹³/M²)^{ikf}, and
   `eichlerShift`) was not read. If `IsLatticeTranslate` were kept as it stands, the bound would
   be off by exactly N𝔞^{k·w_j/2}, a k-th power that nothing absorbs. So this restatement is
   required, not cosmetic.
   The κ-cancellation at l.698 is purely archimedean and stays as it is.
3. **Gain** (`pairDiscriminant_sq_le`): disc(L₁₂)² ≤ levelGauge·levelGauge′/…, fed into
   `orbitBound` with exponent k. L₁₂ ⊂ Λ∩X₀ is untouched. By §4.1 the adelic proof should yield
   the inequality for the primed gauges. **This is the step I did not read line by line: RB2c.**

Sites 1 and 2 use the same normalisation as site 3 needs, so the three are mutually consistent.

### 4.4 Corrections to §1-§2

- **§2 "the five κ ≥ 1 sites hold verbatim": true but not enough.** The point counts need the
  sharper form. `encard_range_frameProducts_le` (FramesOverLattice l.138) counts integral
  matrices in a box of radius b^{134n} and gets b^{270n³f}; the count of shared vectors is
  b^{366n⁴f}. Counting elements of 𝔞^{−w} in the same box loses up to (3δ²)^{f·O(n³)} and
  (3δ²)^{f·O(n⁴)}, the same order in the exponent as the bounds themselves. I did not measure
  the slack in those two constants, so I do not claim the loss is absorbed.
  Fix: the near bound `norm_frameProducts_le` must keep the factor ν^{−w} (ν = m√d/rd), which
  the present proofs discard through 1 ≤ |realM v|. That needs 1 ≤ κ_gen in place of 1 ≤ κ.
  Then the packing argument is exact: nonzero x ∈ 𝔞^{−w} has ∏_v ν^{w}‖x‖_v ≥ 1.
  Sites to sharpen: Box l.264, FrameCount l.269, OrbitSize l.173, SchurOrbit l.343, l.679.
- **`frameModulus`** (FrameCount l.520, FramesOverLattice l.232-262). The congruence modulus
  d = M·det(YYᴴ) is a rational number used as an adele. With t it must be the idele
  d·a^{2w_j}. Its index is then the normalised norm, and the frame count is unchanged.
- **`paddedLeading`** mixes entries of Z with rows of 1, which looked inhomogeneous. It is not:
  Y = D′⁻¹·G′·D̄⁻¹ with G′ integral and D′ = diag(a^{ϱ−a} for a<j; ā^{−(ϱ−a)} for a≥j). The
  adjugate and `sharedVectors` are graded the same way. The subring
  `O = (Ô E).comap (algebraMap E _)` used in these proofs has to be replaced by D-twisted adelic
  integrality throughout FrameCount, FrameParts, FramesOverLattice.
- **`exists_mem_classUnipotent₀_frameImage_mul_eq`** (FrameCount l.672-700): the integral
  skew-hermitian σ becomes σ_{ii′} ∈ M·𝔞^{2ϱ−i−i′}.
- **`LinkVectors` l.182-227**: "(a i : 𝔸f E) ∈ Ô" for the A-coordinates becomes a_i ∈ 𝔞^{ϱ−i}
  (sign of the exponent by the side of the pairing; not checked per lemma).

### 4.5 supp 𝔞 against the places above M and N

- **M: always disjoint, no choice needed.** supp 𝔞 lies above primes dividing m, since 𝔞 | (m).
  `norm_deltaE_le` gives m√d ≤ b, and `le_levelPrime` gives p_i ≥ b^{10}. So p_i ∤ m.
- **N: not guaranteed, and I found nothing that breaks.** The only constraints on N that I saw
  in Setup are prime, 5 ≤ N ≤ b^{60n}; I did not read how N is chosen in FillingAdmissible
  (l.720-740), so N | m is not excluded. If it happens: t is the identity on X₀ ⊕ Ez and `piN`
  acts only on e_{k₀} and z, so they commute at every place. The last entry (index ϱ) has
  α_ϱ = 1, so `lastEntrySphereIndex (piNAt T)` and `siegel_constant_eq` see no twist. This is an
  argument from the shape of the two matrices, not from reading every use of `hT_N`.
- The support of 𝔞 is fixed by ϖ′; only the idele a within its class is a choice. So "choose 𝔞
  away from N" is not available. If a later reading finds a use of N that needs it, the remedy
  is to choose N ∤ m, which costs at most log₂ b excluded primes.

### 4.6 GlobalToLocal and SiegelTopBound

Read: GlobalToLocal's bridge statements (by search) and SiegelTopBound's declaration list. Not
read: the bodies of either file.

- `translateByClassReps_weylElem_mul` (GlobalToLocal l.152): the adelic Weyl element becomes
  w_{αp}, α_a = a^{2(ϱ−a)}. `toPlaces_translateByClassReps_weylElem_mul` (l.468) follows. This is
  where the T-heads acquire α, as §1 assumed. Both proofs are simp over the classCoord blocks and
  must be redone.
- l.178: `IsIntegral.det (isIntegral_frameProducts …)` feeds `boundedNonzeroIntegers`. Change as
  in §3 item 2.
- `psi_simpleRootSum_eq_unipotentChar` (l.534) and the principal-level statement (l.514) are in
  lattice coordinates, unchanged given row 1 of RP-ROUTE-B.
- SiegelTopBound: the Gauss sums (`ψf_quadric_eq_mul`, `normDensity_indicator_eq_mul`) concern
  the X₀-lattice and the self-dual character, both unchanged; off T, a = 1. The last-entry
  sphere sits at index ϱ, weight 0. I expect the heads α·y to pass through once l.468 is
  restated, but that is from statements only.

### 4.7 RB2c, the remaining item

Read the calc chains of `Cut.minorNorm_sq_le_linkDiscSq_mul` (l.255-304),
`Cut.nonempty_linkSplitting` (l.544-640), `Gain.LinkSplitting.one_le_mul_linkDiscSq` (l.200-262)
and `Gain.pairDiscriminant_sq_le` (l.820-866), with the corrected bridge, and confirm that each
rational norm in the conclusion comes from a `genIndex` of a D-twisted minor. Also the kernel
integral in SchurOrbit l.630-760, and the bodies of SiegelTopBound l.551-968. If a step there
uses a rational norm that does not pass through the bridge, the gain inequality fails at a k-th
power and Route B breaks at that line. Second, smaller: measure the slack in b^{270n³f} and
b^{366n⁴f}, or carry out the ν-sharpening of §4.4.

## 5. RB2c: the calc chains, the count constants, the choice of N

2026-11-28. Paper level. Nothing Lean-checked.

### Verdict: REDUCED, to item RB2d (§5.7). No break found.

The six targets were read. Every k-th-power site still cancels exactly, but two of them only
after a statement is sharpened, and I found three places where the code bounds instead of
cancelling. Those three are listed in §5.2 with the line. None of them is fatal: each has an
exact replacement. Helper lemmas called by the six targets were not all read (§5.7).

**Read line by line:** Cut l.160-304 and l.544-707; LinkLattice l.200-440, 590-636, 745-870
(added because the real comparison is there, not in Cut); Gain l.200-262, 555-921;
SchurOrbit l.193-222, 346-640, 663-875; SiegelTopBound l.440-740; ColumnLattice l.236-275;
BorderedDeterminant l.60-110, 160-222, 395-450. **Scanned by pattern only:** SiegelTopBound
l.740-968.

### 5.1 The six targets

1. **`Cut.minorNorm_sq_le_linkDiscSq_mul` (l.255-304): holds verbatim.** The Liouville step
   (l.296, `liouville_gram`) pairs the link lattice with the vectors z⁺ and Υ_γ⁻¹z⁺, which lie
   in X₀ ⊕ Ez. The index bound (l.160-197) uses only the last row of `framePair`, index ϱ,
   where D_ϱ = 1, and integrality in lattice coordinates (l.194). `h_norm` (l.236) is a rational
   identity of weight 0. The statement is homogeneous of degree 2 in the gauges, so it holds for
   the primed and the unprimed quantities alike.
2. **`Cut.nonempty_linkSplitting` (l.544-640): goes through, primed.** Its only input with a
   rational norm is `exists_hasLevelLifts_linkDiscSq_le` (LinkLattice l.795), which rests on
   `IsOrthogonalLift.linkDiscSq_mul_sq_eq` (LinkLattice l.242). That is the actual bridge site:
   - l.277 `hF : F = classOf c q (listPair j γ)` by `classCoord_mul_listPair` is false with t.
     The lattice-coordinate lists are F = F_rat·D̃, D̃ = diag(a^{ϱ−a}) on the indices a < j, twice.
   - l.283 `hG` then reads genIndex det(D̃ᴴ G D̃) = N𝔞^{2w_j}·(N^{2f}·minorNorm)² =
     (N^{2f}·minorNorm′)². Jacobi (l.303) needs F integral, which holds for F and not for F_rat.
   - Result: linkDiscSq · latticeIndex² = minorNorm′², an equality. Exact.
   The level condition (l.822, the bridge again) is unaffected because M is a unit at supp 𝔞.
   This is where §4.5 is used.
3. **`Gain.LinkSplitting.one_le_mul_linkDiscSq` (l.200-262): holds verbatim.** Rational vectors
   of X₀ ⊕ Ez⁺ and adelic bases only. Its hypothesis comes from
   `HasIntegralLifts.isIntMatrix_linkForm` (Cut l.640-707), which is written in lattice
   coordinates with the unimodular J and k ≡ 1 mod M.
4. **`Gain.pairDiscriminant_sq_le` (l.820-866): holds, primed.** Pure bookkeeping over
   `map_commonPart_le`, `submoduleIndex_pairLattice_dvd_torsionIndex` and
   `one_le_pairDiscriminant` (l.627-800), all stated with `frameGram k`, `frameImage k`,
   `isotropicFramePair k`. One line changes: l.595 (`classCoord_eq_fromBlocks`), where the
   A-block of `classCoord` is D⁻¹ and not 1. The vector there is an arbitrary adelic one, so
   ξ is replaced by (D·a) ⊕ e·r and nothing else moves.
5. **SchurOrbit kernel integral (l.630-812): exact after three changes.** See §5.2, items A, B.
6. **SiegelTopBound (l.551-968): no rational norm or Liouville step.** All integrality is "off
   T" (`x₀Part_mem_integralOff`, via `hT_basis`, which holds with supp 𝔞 ⊆ T). The heads enter as
   `Units.map (ratToPlaces T) ∘ a p` in `h_weight`, `headSumNormSq`, `fiberPairing` (l.556-640);
   these become α·ratToPlaces(a p). `orbitPoint_toPlaces_translateByClassReps` (l.707) lives in
   X₀ ⊕ Ez and is unchanged. The rational heads stay units off T, so `h_head` is unchanged.

### 5.2 Places where the code bounds instead of cancelling

- **A. SchurOrbit l.823 and l.838, `hD_vol : 1 ≤ volume D` (k-th power).** The mean over the
  fundamental domain D of the lattice of translates is bounded by dropping vol D ≥ 1. With t the
  lattice is ∏_{a<i} 𝔞^{ϱ−a}(Λ∩X₀) (confirmed by reading l.354-404 and l.474: the coefficient
  matrix W is integral against the rows of D·Z·D̄). Its covolume is N𝔞^{k·w_j/2} times the old
  one. The archimedean kernel bound `kernelBound_le` (l.663-716) is unchanged in terms of the
  rational |δ|: the power |realM|^{2k·Σ} cancels there as before. So the gain
  minorNorm^{−k/2} → minorNorm′^{−k/2} comes only from vol D, and
  `exists_isAddFundamentalDomain_columnLattice` (ColumnLattice l.245) must return
  **N𝔞^{k·Σ_{a<i}(ϱ−a)} ≤ volume D** in place of 1 ≤ volume D. That is true (a sublattice of
  that index in a lattice with covolume ≥ 1) but it is a new lemma. If it is left as 1 ≤ volume D,
  the Schur bound misses the Gain bound by N𝔞^{k·w_j/2}.
- **B. SchurOrbit l.743, `h_one_le : 1 ≤ P` (i-th power, i = min(ϱ,j)).** "The minor is a nonzero
  integer of E." False with t: P ≥ N𝔞^{−w_j/2} only. Exact repair: l.680 discards
  w = |realM|^{Σ} through `hw : 1 ≤ w`; keep its factor ν^{Σ}. Then P·∏_v ν^{2Σ} = √𝒩(δ_j) ≥ 1.
  Without the repair the loss is N𝔞^{i·w_j/2} ≤ b^{n³f}, inside the slack of `pow_le_tailScale`
  (used up to 135n²fϱ, available to 10⁵n⁹f). Not a k-th power.
- **C. The two counts (FramesOverLattice l.138-160, l.203-222).** §5.3.

### 5.3 Slack in b^{270n³f} and b^{366n⁴f}

Size of the loss: ν = m√d/rd ≤ b by `norm_deltaE_le`, so N𝔞 = ν^{2f} ≤ b^{2f}. (This is sharper
than (3δ²)^f and is the bound to use.)

- **270n³f: enough, with zero margin.** The packing radius b^{134n} becomes b^{134n}·ν^{w_ab},
  w_ab = 2ϱ−a−b, and Σ_{a,b} w_ab = n²ϱ. With 1 + 2x ≤ bx the count is at most
  b^{2f(134n³ + n²ϱ + n²)} = b^{270n³f}. Equality in the exponent. A single entry with w = 2ϱ
  does not fit b^{135n}; only the product does, so `encard_le_of_isIntegral_norm_le` (Box l.77)
  needs a version with one radius per entry.
- **366n⁴f: enough.** Entry weights are at most ϱn + ϱ < n², there are ϱn entries, so the loss
  is below b^{2ϱn³f}. The slack is b^{2ϱn³f}·3^{−2ϱnf} from the radius (182n² → 183n²) times
  b^{366n³f} from ϱ → n in `h_exponent`.
- **Recommended instead: the ν-sharpening.** The unit-frame Gram has entries
  Z_ab·|realM|^{2ϱ−a−b} up to powers of N (this is what `norm_det_subframeBlock` and
  `norm_det_shiftScaling` encode: basisScale(e_a) = |realM|^{ϱ−a}/√N). So "near" gives
  ‖Z_ab‖_v ≤ R·|realM_v|^{−w_ab}, and realM′ = ν·realM_gen. Keeping ν^{−w_ab} makes both counts
  identical to the present ones, with the normalised product ≥ 1 for nonzero differences. It
  needs **1 ≤ |realM_gen|, i.e. 1 ≤ κ_gen = M·rd/2π**, which holds: M = p₀p₁ ≥ b^{20} and rd ≥ 1.
  I did not read the proof of `one_le_abs_realM`, so the form of realM is inferred from the two
  determinant lemmas, not from its definition.

### 5.4 The choice of N

N is not constrained in `Filling` beyond prime, 5 ≤ N ≤ b^{60n}. But the datum it comes from
(New/Reduction/Data/LevelAndTwists.lean l.208-252) has `log_N_mem_Icc`: m·log b ≤ log N, with
m = 2ϱ+2 there, and l.252 gives 101·log b ≤ log N. So N ≥ b^{101} > b ≥ m√d, where the last m is
Route B's. N is prime, hence **N ∤ m automatically**, and supp 𝔞 is disjoint from the places
above N as well as above M. Nothing needs to be imposed; to use it inside the `Filling` layer,
carry `b < N` as a field (FillingData l.522 already derives `five_le_N` from the same bound).
This assumes Route B keeps the hypothesis m√d ≤ b in place of `norm_deltaE_le`.

### 5.5 Corrections to §4

- §4.3 site 2 said the Schur site was "computed, not read". It is now read, and the lattice
  restatement of `IsLatticeTranslate` is confirmed, but §4 missed that the gain needs item A.
- §4.5 said N | m was not excluded. It is excluded (§5.4).
- §4.7 named Cut and Gain as the place of the comparison. It is LinkLattice l.242-330.

### 5.6 Changed statements, complete list for RemainingTerms

`frameGram_translateByClassReps` (D-twisted); `classCoord_eq_fromBlocks` (A-block D⁻¹);
`classCoord_mul_listPair`; `minorNorm`, `termDiscNorm`, `minorGauge` (primed);
`IsLatticeTranslate` and `columnLattice` (columns in 𝔞^{ϱ−a}(Λ∩X₀));
`exists_isAddFundamentalDomain_columnLattice` (volume ≥ N𝔞^{kΣ}); `prod_kernelBound_le` (keep
ν); `hasLevelLifts_of_col_mem` and `exists_isLatticeTranslate` (rows of `frameGram k`, not of
`finAdeleMatrix (frameProducts γ)`); `norm_frameProducts_le`, `norm_sharedVectors_le` (keep
ν^{−w}); `frameModulus` (idele); the subring O in FrameCount, FrameParts, FramesOverLattice.

### 5.7 RB2d, what is still unread

Called by the six targets and judged only from their statements, which are in lattice
coordinates: `jacobi_perp_discriminant`, `isotropicRowsIndex_mul_dvd_submoduleIndex`,
`HasLevelLifts.exists_orthogonal_split`, `discriminant_sq_le` (the common-part step, Cut l.584),
`torsionIndex_mul_discriminant_commonPart_le` (Gain l.263-555),
`exists_majorant_volumeRatio_inv_pow` (one real place), `lintegral_boxCutoff_le_of_average`,
`tsum_le_of_le_classCutoff_mul` (the packing in the fibre, SchurOrbit l.531; weight 0 by its
statement). Also `one_le_abs_realM`, `IsNear.norm_map_leadingMinor_sq_le` (feeds
`levelGauge_le`, Gain l.866; needs the same ν-sharpening as §5.3 to keep
levelGauge′ ≤ b^{n³f}), `scaledOrbitalIntegral_smul_eq_cosetAmplitude` (where the heads become
α·p), and SiegelTopBound l.740-968 beyond the pattern scan. A rational `IsIntegral` or
`one_le_prod_norm_Φ` step inside any of these would be a further site of type B or C.

## 6. RB2d: the helper lemmas, item A, and 1 ≤ κ_gen

**Verdict: REDUCED, to item RB2e (named in §6.5). No BREAK found.** Item A is proved on paper
(§6.2). The ν^{−w} sharpening and 1 ≤ κ_gen are confirmed by reading (§6.3). Of the twelve
helpers, seven are unchanged, four change in statement, and one keeps its statement but hides a
new rational-integrality site (Packing l.216-345, type B, weight not a k-th power), which
cancels exactly. Three things are not closed: the body of the library lemma
`jacobi_perp_discriminant`, the constant `unipotentCovolume` for Λ′, and
`cosetAmplitude_eq_kloostermanSum_smul`.

Notation as in §5: ν = N𝔞^{1/2f}, |realM′_v| = ν·κ_gen, κ_gen = M·rd/2π, e′_a = a^{ϱ−a}e_a,
weight of the frame index a is ϱ−a (0 at a = ϱ, the vector z).

### 6.1 The twelve helpers

| # | Lemma | Where | Read | Result |
|---|---|---|---|---|
| 1 | `jacobi_perp_discriminant` | `Lib/General/NumberTheory/LatticeCovolumes.lean` (not in New/Spanning) | call site only (LinkLattice l.284-303) | unchanged (library statement); body NOT read |
| 2 | `isotropicRowsIndex_mul_dvd_submoduleIndex` | OrthogonalLifts l.426-503 | full | unchanged |
| 3 | `HasLevelLifts.exists_orthogonal_split` | Cut l.110-146 | full | unchanged |
| 4 | `HasLevelLifts.discriminant_sq_le` | Cut l.364-440 | to l.440, tail not read | unchanged |
| 5 | `torsionIndex_mul_discriminant_commonPart_le` | Gain l.373-431 | full; l.263-372 by pattern; l.433-470 statements | unchanged in form (primed gauges) |
| 6 | `RealPlace.exists_majorant_volumeRatio_inv_pow` | OneRealPlace l.928 | statement and first lines | unchanged |
| 7 | `lintegral_boxCutoff_le_of_average` | SchurTest l.251-300 | to l.300 | unchanged in form; constant `unipotentCovolume` NOT checked |
| 8 | `tsum_le_of_le_classCutoff_mul` | Packing l.448-500 | to l.500, plus l.180-440 | statement unchanged; **new type-B site** below it, exact |
| 9 | `one_le_abs_realM` | Setup l.509, FillingAdmissible l.763 | full | holds for realM′; new fact 1 ≤ κ_gen needed |
| 10 | `IsNear.norm_map_leadingMinor_sq_le` | Terms l.564-581 | full | changed |
| 11 | `scaledOrbitalIntegral_smul_eq_cosetAmplitude` | GlobalToLocal l.922-941 | full | changed |
| 12 | SiegelTopBound l.740-968 | MainTerm/SiegelTopBound.lean | full | changed in one hypothesis |

Notes, by number.

1. Abstract statement over a unimodular J₀ and adelic matrices F, n, p. Its hypotheses at the
   call site (`hJ₀`, `hF_int`, `h_prim`, `h_orth`, `h_rank`, `hG_gram`) are in lattice
   coordinates of the class, and were treated in §5 (LinkLattice l.242-330). The lemma itself
   does not see t. Body unread.
2. Entirely adelic: `framePair k`, `isotropicFramePair k`, `frameGram k`, a chain of lattice
   indices L₁ ⊆ L₂ ⊆ L₃ ⊆ L₄. No rational step.
3. Adelic block triangularisation, `genIndex_det_eq_one`, Gram determinant of `linkMetric` on
   the middle space (weight 0).
4. Lattice coordinates throughout (`frameGram k`, `frameMiddle k`, `termLattice`). It uses
   `classCoord_eq_fromBlocks` only for the middle block, which t does not touch. The
   M-divisibility uses `hn_level` in lattice coordinates.
5. Bookkeeping over `nonempty_linkSplitting`, `D.one_le_mul_linkDiscSq`,
   `D.discriminant_sq_mul_le`. No norm or integrality step of its own.
6. One archimedean place, no `S`. The bound has ‖det(subframeBlock Z)‖^{−(k+i)}; that k-th
   power is item B of §5.2, handled at its caller.
7. Abstract averaging over `classUnipotent₀ c` with `exists_classCutoff_eq_mul`. The constant
   enters through `lintegral_classCutoff_mul_sq_le c`, not read. See §6.5.
8. See §6.4.
9. See §6.3.
10. New statement: ‖Φ_v(δ_l)‖² ≤ b^(270n²)·ν^{−2w_l} for the leading minor of order l. Proof is
    `det_le` over the sharpened entries of §6.3. Taking the product over v, the ν-power is
    exactly N𝔞^{−w_l}, so minorNorm′ ≤ b^(270n²f) and `levelGauge′ ≤ discriminantBound`
    (Gain l.866-917) as before. No integrality step.
11. New statement: the local head is q_i = α_i·ratToPlaces T (p i), α_i = a^{2(ϱ−i)} at T (sign
    by convention), on both sides:
    `F.scaledOrbitalIntegral Z q (…)⁻¹ (a,b) • besselOrbitalIntegral … =
    (F.headDensity ϱ q 1).toReal • F.groupMeasure.real F.congruenceSubgroup • S.cosetAmplitude …`.
    Reason: translateByClassReps′(w_p σ) = t⁻¹(…)t, σ ∈ floorGroup commutes with t, and
    t⁻¹w_p t = w_{αp}. The archimedean factor still uses the rational p. `headDensity` is a
    product of powers of moduli, so headDensity(αq) = headDensity(α)·headDensity(q), a constant
    in p. The proof calls `cosetAmplitude_eq_kloostermanSum_smul`, not read.
12. `siegel_sum_le_lintegral_sphere` (l.738-815): unchanged. It sees only the class, the
    X₀-part of γz and t = ⟨z, γz⟩, all of weight 0. `x₀Part_mem_integralOff` (l.817-829):
    unchanged, given supp 𝔞 ⊆ T (§1), which makes `hT_basis` true for latticeBasis′.
    `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity` (l.831-968): the local heads
    `ω p := Units.map (ratToPlaces T) ∘ a p` (l.878) become α·(that). `h_weight` must be stated
    for the new ω. `h_head` (rational units off T) is unchanged. `exists_step_sum_fiberPairing`
    and `sum_lastEntryDensity_nonneg_and_eq_inv_mul_lintegral` take ω as arbitrary local unit
    sequences and need only last entry t, which holds since α_ϱ = 1. No rational integrality
    step other than "integral off T".

### 6.2 Item A on paper

Claim: the twisted `exists_isAddFundamentalDomain_columnLattice` (ColumnLattice l.245-273) gives
N𝔞^{k·Σ_{a<i}(ϱ−a)} ≤ volume D′.

How the code gets 1 ≤ volume D. L is the image under `conjColumnsAtInfinity` of i-tuples of
vectors of Λ₀ = Λ ∩ X₀. The Euclidean product of two points of L is
Σ_v Re Φ_v(Σ_l (qᴴq′)_ll) = ½·Tr_{E/ℚ}(…), an integer (`isIntegral_conjTranspose_mul`,
`exists_int_eq_sum_re`). So L is an integral lattice in the standard basis, its Gram determinant
is a positive integer, and its covolume is ≥ 1
(`exists_isAddFundamentalDomain_of_integral volume e h_volume L`).

Twisted lattice. Under Route B column a of the tuple lies in a^{ϱ−a}Λ̂₀, that is in 𝔞^{ϱ−a}Λ₀.
So L′ = ⊕_{a<i} 𝔞^{ϱ−a}Λ₀ ⊆ L = ⊕_{a<i} Λ₀.

Index. Λ₀ is a finitely generated torsion-free O_E-module of rank k, hence projective, hence
locally free of rank k. For an integral ideal 𝔟, Λ₀/𝔟Λ₀ ≅ (O_E/𝔟)^k locally at every prime, so
[Λ₀ : 𝔟Λ₀] = N𝔟^k. With 𝔟 = 𝔞^{ϱ−a}:

  [L : L′] = ∏_{a<i} N𝔞^{k(ϱ−a)} = N𝔞^{k·Σ_{a<i}(ϱ−a)}.

Adelically this is genIndex(a^{ϱ−a})^k per column, the same computation as
`submoduleIndex_smul_intVectors` at LinkLattice l.613.

Volume. A fundamental domain of L′ is a disjoint union of [L:L′] translates of one of L, so

  volume D′ = [L : L′]·volume D ≥ N𝔞^{k·Σ_{a<i}(ϱ−a)}.  ∎

This is an equality of covolumes times the old bound, so nothing is lost: the factor is exactly
the k-th power that SchurOrbit l.838 needs (§5.2 item A). Lean route: build D′ as the union of
coset translates, or use Mathlib's covolume and relative-index relation for ZLattices (I did not
check the lemma name). The statement `1 ≤ volume D` becomes `N𝔞^{k·Σ_{a<i}(ϱ−a)} ≤ volume D`.

One assumption: 𝔞 is integral and the exponents ϱ−a are ≥ 0, so L′ ⊆ L. Both hold.

### 6.3 `one_le_abs_realM`, the ν^{−w} sharpening, 1 ≤ κ_gen

- `realM v = (M·Φ_v(ϖ)/(2πi)).re` and `abs_realM_eq : |realM v| = M‖Φ_v ϖ‖/(2π)`.
  `one_le_abs_realM` and `abs_realM_le : |realM v| ≤ b^23` are fields of `IsAdmissible`
  (Setup l.509-511), proved in FillingAdmissible l.763-766 from `D.le_of_hasLogBound`.
- Under Route B |realM′| = M·m√d/2π = ν·κ_gen. `one_le_abs_realM` holds (ν ≥ 1, κ_gen ≥ 1).
  `abs_realM_le` holds provided m√d ≤ b, the same assumption as §5.4.
- **1 ≤ κ_gen holds:** κ_gen = M·rd/2π, M = p₀p₁ ≥ b^20 (`le_levelPrime : b^10 ≤ levelPrime i`,
  Setup l.92), rd ≥ 1, b ≥ 1000. It is not a field of `IsAdmissible` today and must be added, or
  stated as ν^e ≤ |realM′|^e.
- **The sharpening.** `IsNear.norm_frameProducts_le` (Terms l.541-562) proves
  `h_entry : |realM w|^(ϱ−i+(ϱ−j))·‖Φ w (Z_ij)‖ ≤ N·‖frameVector (y w) i‖·‖frameVector ((γ⁻¹y) w) j‖`
  and then throws the realM power away with `grw [← one_le_abs_realM, one_pow, one_mul, …]`.
  Keep it: ‖Z_ij‖_v ≤ b^(134n)·(νκ_gen)^{−(2ϱ−i−j)} ≤ b^(134n)·ν^{−(2ϱ−i−j)}. The last step is
  exactly 1 ≤ κ_gen. New statement of `norm_frameProducts_le`: the right side gains
  ν^{−(2ϱ−i−j)}.

So (3) is confirmed. The code already proves the sharp inequality and discards it in one line.

### 6.4 New site: rigidity of frames (Packing l.216-345)

`tsum_le_of_le_classCutoff_mul` counts frames with `encard_image_frameImage_le` (l.359-437),
which is a volume packing argument resting on `frameImage_eq_frameImage_one_of_close`
(l.286-345). That lemma has two rational-integrality steps of type B, both through
`h_rigid` (l.305-312): `IsIntegral ℤ (f g − f 1)`, then `eq_zero_of_forall_norm_lt_one`.

- (i) l.315, f = `frameProducts · b a`. Under Route B the difference lies in 𝔞^{−(2ϱ−a−b)}, not
  in O_E. `norm_Φ_frameProducts_sub_le` (l.190-212) discards t = realM^{ϱ−b}·realM^{ϱ−a} by
  `ht : 1 ≤ |t|` (l.199).
- (ii) l.324, f = γ(inl a, besselFrame b), integral by `termsOver.isIntegral_inl_besselFrame`
  (l.216-226). **False as stated under Route B:** the entry of the twisted translate is
  a^{−(ϱ−a)}·γ_ab·a^{ϱ−b}, so γ_ab ∈ 𝔞^{b−a}, fractional when b < a. The `simpa` at l.225 breaks.
  The scale factor is `one_le_pow_mul_norm_basisScale_div` (l.229-245):
  1 ≤ b^(23ϱ)·|realM|^{(ϱ−b)−(ϱ−a)}.

Repair, exact in both cases. Replace `eq_zero_of_forall_norm_lt_one` by: if x ∈ 𝔞^e (e ∈ ℤ) and
‖Φ_v x‖ < ν^e at every v, then x = 0 (a nonzero x has |N x| ≥ N𝔞^e = ν^{2fe}).

- (i) Keep t. Then ‖Φ_v(diff)‖ ≤ N·ρ·δ·(νκ_gen)^{−(2ϱ−a−b)} < ν^{−(2ϱ−a−b)}, using 1 ≤ κ_gen.
- (ii) The chain l.335-343 gives ε·(νκ_gen)^{a−b} ≤ b^(6n+2)·R·δ, so
  ε ≤ ν^{b−a}·κ_gen^{b−a}·b^(6n+2)·R·δ. For b ≥ a, κ_gen^{b−a} ≤ b^(23ϱ) from |realM′| ≤ b^23 and
  ν ≥ 1. For b < a, κ_gen^{b−a} ≤ 1 from 1 ≤ κ_gen. Either way ε < ν^{b−a}.
  New statement of l.229: ν^{a−b} ≤ b^(23ϱ)·‖basisScale ratio‖ (integer exponent).

The power of ν cancels exactly, so the statements of `frameImage_eq_frameImage_one_of_close`,
`encard_image_frameImage_le` and `tsum_le_of_le_classCutoff_mul` are unchanged, with the same
constants. The exponent there is `finrank ℝ V`, not k, so this was never a k-th-power site. It
was missed in §4 and §5 because Packing is in Unfolding, not RemainingTerms.

Other callers of `isIntegral_frameProducts` (Terms l.618), by grep: GlobalToLocal l.178, Box
l.92, FrameCount l.113, FramesOverLattice l.128-378, SchurOrbit l.737, all already in §2, §4,
§5; and Size l.416 `isIntegral_termDisc`, which is new to this list. Under Route B termDisc lies
in a negative power of 𝔞, matching termDiscNorm′ = N𝔞^{ϱ(ϱ+1)}·termDiscNorm of §4; I did not
trace its callers.

### 6.5 What RB2e is

Not closed, in order of risk:

1. **`unipotentCovolume` for Λ′** (Setup l.260), entering through
   `lintegral_classCutoff_mul_sq_le` (SchurTest, not read). Expected: the same expression with
   κ_gen in `frameScaleProd`, by the product formula. The exponent d = Σ_{a<ϱ}(2a+k+1) contains
   k, so this is a k-th-power site and an exact check is required. Highest risk of the three.
2. **`jacobi_perp_discriminant`** body (`Lib/General/NumberTheory/LatticeCovolumes.lean`).
   Library lemma, expected unchanged.
3. **`cosetAmplitude_eq_kloostermanSum_smul`** (GlobalToLocal, before l.895): that the head
   α·p passes through it.
4. Unread tails: Cut l.440 to the end of `discriminant_sq_le`; SchurTest after l.300; Gain
   l.470-555 bodies; Packing after l.500; callers of `isIntegral_termDisc` (Size l.416).
5. Standing assumptions, unchanged from §5: datum b = Filling b; Route B keeps m√d ≤ b;
   supp 𝔞 ⊆ T.

### 6.6 Changed statements added by this section

- `exists_isAddFundamentalDomain_columnLattice`: `N𝔞^{k·Σ_{a<i}(ϱ−a)} ≤ volume D`.
- `IsNear.norm_frameProducts_le`: extra factor ν^{−(2ϱ−i−j)}.
- `IsNear.norm_map_leadingMinor_sq_le`: extra factor ν^{−2w_l}.
- New field or lemma: 1 ≤ κ_gen.
- `termsOver.isIntegral_inl_besselFrame`: γ_ab ∈ 𝔞^{b−a}.
- `isIntegral_frameProducts`: entry in 𝔞^{−(2ϱ−a−b)} (already in §5.6 as the D-twisted bridge).
- `one_le_pow_mul_norm_basisScale_div`: ν^{a−b} ≤ b^(23ϱ)·‖ratio‖.
- `eq_zero_of_forall_norm_lt_one`: ideal version with ν^e.
- `scaledOrbitalIntegral_smul_eq_cosetAmplitude` and
  `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`: local heads α·p.

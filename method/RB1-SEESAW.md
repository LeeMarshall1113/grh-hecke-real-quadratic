# RB1: Route B on the seesaw side, at the primes of supp 𝔞

2026-11-28. Paper level, nothing Lean-checked. Read in full: Seesaw/{GluedLevel, StandardLines,
Sandwich, AdmissibleEvaluation, LevelIdeles}. Read in part: AdmissibleCombinations l.1-130,
Objects/Rows l.1-454, StringPowers, UnfoldingStages l.295-335 and l.1030-1170, EdgePairEvaluation
l.760-830 and l.1130-1199. Docstrings and key lemmas only: Frequency, Neighbour*, GoodDatum, Cut,
IntegralAsCosetSum, SeesawIdentity.

## Verdict: CLOSED on paper -- superseded by §R (REDUCED to R-a..R-d; §3.3 and §3.6 withdrawn)

The seesaw survives Route B. Two changes are needed:
- the torus goes on **every** Y_k, not only on Y₀;
- the identity v(c) = v(aā) is restated as **v(c′·τ) = v(aā)**.

No identity breaks, no class-group sum appears, and no global element goes missing, because
**the seesaw lattices are already idelic**. Their lines are the fractional ideals 𝔩_i of
`powerIdele a s i` = a^{s−i}ā^{−1−i}, with a = `D.ideleA` an arbitrary idele. They meet global
objects only through c = `genericConst`, and only by valuation. In the new coordinates 𝔢′^i, each
Route B lattice equals the old one in the old coordinates 𝔢^i, ideal for ideal.

Lean cost: ≈ 12-20 declarations and 230-440 lines, replacing "R1: 100-800, unknown" (RP-ROUTE-B
§5). There is no size cost.

## 0. Notation

- **τ.** This is Route B's idele (RP-ROUTE-B §0 calls it a), renamed to avoid a clash with
  `D.ideleA`. It satisfies τ̄ = τ and τÔ = 𝔞Ô, where 𝔞 = 𝔞̄ is supported at split places above
  q₀δ. It also gives ϖ′ = ϖ_loc·τ.
- **Constants.** The old constant was c = −(jMϖ)⁻¹ (EdgePair l.1151). The new one is
  **c′ = −(jMϖ′)⁻¹**. LevelIdeles l.86 proves v(c) = v(aā) from v(jαᾱ) = −v(𝔇), and that step
  does not involve ϖ. So **v(c′) = v(aā) − v(τ)**.
- **String exponents.** The grading Y has a string of length s, with
  𝔢^b = `stringPower b` = c^{n_b}·e_b (StringPowers l.47). Here
  - n_b = b − ⌊s/2⌋ on the first half of the string;
  - n_b = b − ⌊(s−1)/2⌋ on the second half;
  - n_b + n_{s−1−b} = 0;
  - for odd s, n_b = 0 exactly at the middle vector.
- **String torus.** T_k(τ) = diag(1 on X⊕Unit; τ^{−n_b} on string vector b) on Y_k.

**Lemma 0.**
- (i) T_k is J-unitary for `gradedGram`. Pair b with s−1−b: τ̄^{−n_b}τ^{n_b} = 1, because τ̄ = τ.
  Also det T_k = 1, since Σn_b = 0.
- (ii) T_k commutes with `gradedLatticeBasis e a π u`:
  - for even s that basis is diagonal;
  - for odd s, T fixes both y and z, the vectors joined by the glue column y/π̄ + uz/(ππ̄).
- (iii) **T₀ is the filling torus t.** By `besselIndexEquiv` (Rows l.44), string index b goes to
  e_b (b < ϱ), to z (b = ϱ) and to e*_{2ϱ−b}. The weight of t is τ^{ϱ−b} on e_b and
  τ̄^{−(ϱ−(2ϱ−b))} = τ^{ϱ−b} on e*_{2ϱ−b}. Since s = 2ϱ+1 gives n_b = b−ϱ, this is τ^{−n_b}.
  The orientation agrees.
- (iv) **Line identity.** Write Λ′ for the lattice of gradedLatticeBasis·T_k. Then t_b·𝔢′^b ∈ Λ′ iff
  t_b ∈ lineIdele·(τc′)^{−n_b}·Ô. Since v(τc′) = v(aā), this is the old condition
  t_b ∈ lineIdele·c^{−n_b}·Ô. **In 𝔢′-coordinates, Λ′_k has the same lines 𝔩_i as the old Λ_k.**

**New hypothesis.** `SpansLattice′ a π u τ` :⇔ ∃ k ∈ GL(Ô), xFin = gradedLatticeBasis·T(τ)·k. By
(ii) this is xFin = T(τ)·xFin_old, so the point of Y_k moves by T_k ∈ SU(Y_k)(𝔸_f).

## 1. Why every Y_k needs T_k, not only Y₀

`map_stringMapFin_latticePlus` (StandardLines l.431, used in UnfoldingStages l.1044) says
sh Λ_k⁺ = a·Λ_{k+1}⁻ with **one common** constant (`hconst_eq`); sh′ is built from c′ and sends
𝔢′^i to 𝔢′^i. If Y_k is twisted and Y_{k+1} is not, the two sides differ by τ^{±1} on each line and
the identity fails. If both are twisted, (iv) reduces it to the old one.

The twists stop in time: Y_{2ϱ} has string length 1, so T = 1; Y_{2ϱ+1} has none; Y_m is standard.
So the **last double lift is untouched**.

**Existence** (Rows l.182): put L·T_j in place of L. Unimodularity holds by (i)-(ii), since
(LT)ᴴJ(LT) = LᴴJL. The correction k at the chosen places is built as before, since T = 1 there
(chosen places lie above p₀p₁, supp τ above q₀δ; RP-ROUTE-B row 8).

## 2. Lemma by lemma

In the table, (a) is what the lemma uses, (b) whether it survives the twisted lattice and the
character, and (c) the changed statement and its cost.

| Lemma | (a) uses | (b) | (c) change, cost |
|---|---|---|---|
| GluedLevel `exists_inclXFin_sub_one_eq` | rows of xFin at X⊕Unit = D·(rows of k) | yes: T = 1 on those rows | hL ↦ hL′; one `simp` lemma for the diagonal. ~10 lines |
| GluedLevel `inclXFin_mem_stdLevel`, `inclXFin_mem_levelOf` | the previous lemma; π a unit off P | yes, verbatim | signature only |
| AdmComb `isUnimodular_gradedLatticeBasis_gram` | N = ππ̄ | yes, by Lemma 0(i) | new corollary for L·T. ~20 lines |
| StandardLines `gradedLatticeBasis_mulVec_apply_inl/inr`, `mem_lattice_iff`, `isGraded` | explicit columns of the basis | yes: T is diagonal and graded | `lineIdele` gains the factor τ^{−n_b}. ~30 lines |
| `mem_latticeMinus_iff`, `mem_latticePlus_iff` | lines; the middle glue, with N at the middle | yes: the middle weight is 1, so the glue is unchanged | statements in the new `lineIdele`. ~10 lines |
| `mem_lattice_and_stringProj_eq_zero_iff`, `exists_pole_…`, `odd_of_…`, `exists_place_generates_…` | the middle line and X⊕Unit only | yes, verbatim | signature only |
| `lineIdele_divStar_pow`, `lineIdele_inv_mul_stringSum_mem_iff` | **global c against the local idele a: v(c) = v(aā)** | yes, with **hc′: v(c′τ) = v(aā)**. The τ^{n_b} factors cancel (Lemma 0(iv)) | exponent bookkeeping in τ. ~40 lines |
| `stringSum_mem_latticeMinus/Plus_iff`, `map_stringMapFin_latticePlus` | the previous lemma, `powerIdele_eq_mul` | yes, with all Y_k twisted by the same τ | hc ↦ hc′. ~15 lines |
| Sandwich `hasLatticeBounds_or_latticeSplitsAt` | only `odd_and_exists_place_…` (the middle line); q a unit above N | yes, verbatim | signature only |
| Sandwich `smul_latticeMinus_le_of_map_latticePlus`, `hasBoundedOrbit_zero`, `conj_scalarFin_mem` | generic in V.lattice x, plus `isGraded` | yes | none |
| AdmEval `inv_xFin_mulVec_mem_of_spansLattice` | entries of the vector on X⊕Unit and at the middle only | yes: the middle weight is n = 0 | a lemma "T is 1 at the middle". ~15 lines |
| AdmEval `isIntMatrix_gradeZeroRows` | rows at X′⊕Unit (even s) | yes: T = 1 there | ~5 lines |
| AdmEval `latticeLift_eq_…`, `isIntMatrix_latticeLift`, `zeroTermLattice_splitting_eq`, `isAdmissibleEval_finEval` | formal identities in xFin; L ∩ I^⊥/I in lattice coordinates; self-duality | yes, see §3 | none |
| AdmEval `liftsNeighbours_middle/lastDoubleLift`, `matchesDenominators_*` | X⊕Unit and middle coordinates; u, u″, flipScale | yes: T does not touch u (GoodDatum `latticeScale_two_mul` is unchanged) | signature only |
| LevelIdeles `v_gradingY_genericConst_eq_ideleA_mul_star` | **span_deltaE: (ϖ) = 𝔇** | **changes** | v(c′·τ) = v(aā). Same proof with ϖ′ = ϖ_loc·τ. ~30 lines (RP-ROUTE-B row 12) |
| LevelIdeles `spansLattice_gradingY`, UnfoldingStages `map_stringMapFin_latticePlus_gradingY` | Rows l.261 | yes | add τ. ~10 lines |
| EdgePair `gradingY.genericConst` | c ≠ 0, c̄ = c | yes: ϖ̄′ = −ϖ′ and j̄ = −j | c′ := −(jMϖ′)⁻¹. ~5 lines |
| EdgePair `stackedStringMap_apply`, UnfoldingStages `exists_add_eq_homAtPoint_stackedStringMap` | **rational identities with c** | yes: c′ ∈ E | none |
| Frequency `exists_mapsTo_lattice_…`, `smul_map_stringMapFin_latticePlus_le` | generic: the Heisenberg-fixed datum, α (Weil data), rational sh | yes. α and ψ do not involve ϖ | none |
| Rows `pointDatumY`, `thetaKernelY_omega_pointDatumY_eq_smul`, GoodDatum | data in lattice coordinates; tame parts at the level places | yes. They are defined in lattice coordinates, so they are generic | none |
| Cut, IntegralAsCosetSum, SeesawIdentity | stdLevelIndex, multiplicities dividing q^n, lattice bounds | yes. Everything is in lattice coordinates, and det T = 1 | none (§3) |

## 3. Where a global object meets a local lattice

These are the identities that compare a global object with the local lattices at supp 𝔞, which is
where a non-principal ideal usually bites. Each one is checked below.

1. **Global constant against local idele** (LevelIdeles l.86, StandardLines hc). This is the
   only place where ϖ enters the seesaw lattices. It is a valuation identity, and the finite idele
   τ satisfies it. No global element of 𝔞 is needed.
2. **Global vectors 𝔢^i against the lattice lines 𝔩_i.** Lattice membership is only ever asked of
   adelic coefficient vectors (`exists_stringSum_eq` is over 𝔸_f). No lemma needs an E-point of a
   line.
   - The 𝔩_i were non-principal already in the original, since a = α/(chosenIdele)‾ is an
     arbitrary idele.
   - Lemma 0(iv) makes the Route B 𝔩_i literally the old ones.
   - So any need for a global generator would already have broken the original proof.
3. **Theta sums and rational quotients** (theta kernels on Hom(Y_j, Y_{j+1}), [R_j], `ratBessel`,
   U(X_j)(E)\U(X_j)(𝔸_f)/J). The point moves by T_k ∈ SU(Y_k)(𝔸_f), which changes coordinates
   only: ω(T) is linear on the Hom model, with splitting character at det T = 1. The class sets
   come from the X-parts, where T = 1, and det T = 1 rules out a U(1)-component shift (ϑ∘det,
   `chainChar`). **No sum over ideal classes appears**: T is unitary and nothing asks it to be
   rational.
4. **Zero terms** (`zeroTermLattice_splitting_eq`, Frequency's splitting).
   - I and I^⊥ are coordinate subspaces of the graded Hom basis. T_Hom is diagonal in that basis,
     so xFin′⁻¹I = xFin⁻¹I.
   - The image of iFin and the removed planes lie in grade zero, which is X, X″, the middles z, z″
     and X′⊕Unit. The weight of T is 1 on all of these.
   - So L ∩ I^⊥/I and the neighbour lattice are unchanged.
5. **The Bessel character on R_j**, ψ(c′·(n−1)_{gradeOne, X′}). It is trivial on R_j(E) because
   c′ ∈ E. In lattice coordinates the entry at gradeOne (n = −1) carries τ, so the character reads
   ψ(c′τ·(n−1)_lat), and the conductor is the old one since v(c′τ) = v(aā). This is the seesaw
   twin of RP-ROUTE-B row 1 (σ_lat = a⁻¹σ_std).
6. **Haar constants.** `stdLevelIndex` and the mass of J are intrinsic to lattice coordinates.
   If `besselMeasure` is normalised in lattice coordinates, the unipotent covolume changes by
   N𝔞^{e} with e fixed. That is a non-zero constant depending only on D, which SeesawIdentity
   already pulls out. The admissible constant (`c * card`, AdmEval l.616) is free, so no
   denominator is added.

**Edge case.** ϑ.Q (prime to MN, Rows l.74) may meet supp 𝔞, so T can be non-trivial at a level
place. `pointDatumY` and `levelY` are defined in lattice coordinates and used only there, so this
costs nothing.

## 4. Sizes

None. Every bound used (β, κ, δ, the twist denominators, the multiplicities, B) lives in lattice
coordinates, where the lattices are the old ones (Lemma 0(iv)). τ enters only through
v(c′τ) = v(aā).

## 5. Lean cost

| Item | Declarations | Lines |
|---|---|---|
| `stringTorus`, its J-unitarity, det = 1, commutation with `gradedLatticeBasis`, weight 1 at the middle and on X⊕Unit | 4-6 | 60-100 |
| `SpansLattice′` (or a τ argument on `gradedLatticeBasis`/`lineIdele`), and the edits in StandardLines | 3-5 | 60-120 |
| GluedLevel, AdmEval, Sandwich signatures and small patches | 2-4 | 30-60 |
| Rows `exists_space…` with L·T; LevelIdeles hc′; UnfoldingStages | 2-3 | 50-100 |
| T₀ = t through `besselIndexEquiv`, feeding `Fits.exists_point_eq` | 1-2 | 30-60 |
| **Total** | **≈ 12-20** | **≈ 230-440** |

RP-ROUTE-B's total becomes ≈ 1.4k-2.9k lines; R2 (the sieve) is now the main cost.

## 6. Not done

- §3 assumes that Neighbour*, GoodDatum, Cut and IntegralAsCosetSum are generic in lattice
  coordinates. I read only their docstrings and key lemmas.
- I did not check how `besselMeasure` is normalised (§3.6).
- T₀ = t rests on Lemma 0(iii) and RP-ROUTE-B row 14. It was not checked against
  `latticeStabilizer` in the Lean.

## R. Response to Codex (2026-11-28, RB1b)

**Verdict: REDUCED**, no longer CLOSED. It is reduced to the four Lean-level items R-a to R-d below. I found no breaking identity.

Codex's two checks have these outcomes:
- **Support-to-cut** is generic and goes through once R-a is in place.
- **Character matching** is the original identity with ϖ replaced by ϖ′, provided R-c is done.

### R.1 What I concede

- **§3.3 is wrong as worded.** Codex is right. Conjugating only the finite component by T_k does not preserve the diagonal rational subgroup. A rational unipotent element linking two strings of different T-weight is determined by its infinite part, but its finite part moves. "Changes coordinates only" is therefore not a valid argument. I withdraw it.
- **§3.6 is unsupported.** There is no N𝔞^e Haar factor:
  - `besselMeasure` is `(ratBessel.subgroupOf besselGroup).quotMeasure haar` (BesselIntegral, near l.243).
  - `IntegralAsCosetSum` normalises its finite Haar measure by giving R_f ∩ A mass 1.
  - Neither normalisation involves the frame, so det T = 1 plays no role. I withdraw the claim.

### R.2 Why the repair is Codex's change 1, and why the Lean needs no transport

The proof never transports a quotient. Every theta, quotient and invariance lemma is stated generically over `Space`/`Grading`. Each space carries its own rational structure through its own point (`ratCoordMatrix g = x g x⁻¹`). Three checks support this:

- **`besselRow`** (BesselIntegral l.240) is `genericConst * (V.ratCoordMatrix n − 1)(v p.1)(indexEquiv (inl p.2))`. It is in rational coordinates, and the scalar is the global element c′ = −(jMϖ′)⁻¹.
- **Rational invariance** in SeesawIdentity (l.413-470) uses `fixesLeft_ratBessel_unfoldStage` and `hz'.rat_mul`. Both are generic in the space.
- **Frame lookup.** I grepped BesselIntegral, IntegralAsCosetSum, SeesawIdentity, NeighbourLattice and NeighbourVacuum for `SpansLattice`, `gradedLatticeBasis`, `ideleA`, `latticeScale` and `xFin`. None of them matches.

So the correct repair defines each Y_k in Route B as a new space: the same rational hermitian space, with finite frame xFin(Y_k) = gradedLatticeBasis·T_k·γ_k. The generic lemmas then apply verbatim. Nothing is conjugated.

Frame-specific facts enter only through a few lemmas:

| Lemma | Used in |
|---|---|
| `spansLattice_gradingY` | Cut l.192, GoodDatum l.84-194, LevelIdeles, UnfoldingStages |
| `v_gradingY_genericConst_eq_ideleA_mul_star` | LevelIdeles, UnfoldingStages |
| `exists_spaceY_xFin_eq` | FillingAdmissible l.56-66, Rows, LevelIdeles |
| `exists_space_isStd_of_le_and_gram_eq_of_lt` | FillingAdmissible, Rows, DeepLevelVanishing l.690-697 |

Codex's change 2 covers these lemmas, and I accept it: the existing `SpansLattice` fails at nonunit places of τ and must be restated for the twisted frame.

### R.3 Check 1: twisted support-to-cut

- **IsStageCut and exists_isStageCut** (Cut l.60-240) work in lattice coordinates (`Gf`, `stdLevel`). Their only frame-specific input is `inclXFin_mem_stdLevel` with `spansLattice_gradingY` (l.192), so they need R-a and nothing else.
- **`exists_finite_representatives`** (Lib/Weil/Periods/LatticeBounds.lean l.195) needed a separate read. It is generic in `V`:
  - its bounds q̄^kΛ⁻ ⊆ Λ′⁻ and q^kΛ′⁻ ⊆ Λ⁻ are taken relative to `V.lattice 1`, which is the twisted standard lattice;
  - finiteness uses only openness and compactness of `V.lattice 1` (l.110-130);
  - `latticeMinus_componentOn` uses only v(q_w) = 1 off Q.
- **The twist modulus may meet supp 𝔞.** This is harmless. Places in supp τ \ Q are reset to the component of the point 1, which carries T there automatically, because everything is measured in the frame V.xFin·x.
- **The X-translate step** (`exists_lattice_inclXFin_mul_eq`) needs the X-part of the lattice of 1 to be unimodular. T_k is 1 on X ⊕ Unit, so that part is unchanged.
- **`hasLatticeBounds_of_unfoldStage_ne_zero`** (used by SeesawIdentity's `h_cover_ne_zero`) needs R-a, plus `map_stringMapFin_latticePlus` for consecutive twisted frames. My §1 already shows that both neighbours must be twisted, and Codex agrees.
- **Off-q integrality** (`IsStageCut.integral`) concerns `localLevel` in lattice coordinates. It follows from R-a in the same way.

### R.4 Check 2: character matching at the filling–seesaw interface

- **`Fits.exists_point_eq`** (PoincareSeries l.82-84) demands V.xFin = u·toBesselH(η)·S.latticeBasis·k, with k integral and ≡ 1 at the chosen places. T₀ is not integral on supp 𝔞, so the condition fails for the untwisted filling.
- **It holds verbatim for the twisted filling S′** with S′.latticeBasis = S.latticeBasis·t, which is Route B's filling torus:
  - T₀ = t under `besselIndexEquiv`.
  - t commutes with `gradedLatticeBasis` (Lemma 0) and with toBesselH(η), since η is scalar on κ ⊂ X₀ where t = 1.
  - Hence `filling_fits` (FillingAdmissible l.56-66) goes through with γ unchanged.
  - The chosen-place reduction survives because supp τ lies above q₀δ, which is disjoint from the chosen places above p₀, p₁. This is the "retain the chosen-place reduction" point in Codex's change 2.
- **The downstream comparison is mechanical.** `finiteEquiv_eq_conj_adelicToFin`, `finiteEquiv_mem_latticeStabilizer_iff` and `mem_stdPrincipalLevel_iff` (l.187-243) are stated in S′'s lattice basis. They use only `exists_point_eq`, so the stabiliser comparison I flagged as unchecked in §6 follows.
- **The characters are global on both sides:**
  - in rational coordinates, the Bessel row carries c′ = −(jMϖ′)⁻¹ as an element;
  - the filling character is ψ(−σ_std/(Mϖ′)).
  - The matching is the original algebra with ϖ ↦ ϖ′, provided no step in it uses (ϖ) = 𝔇.
  - Where a step does use valuations, it becomes v(c′τ) = v(aā) (R-c). Codex is right that equal valuations cannot identify character values. The values come from the global identity, and the valuations are used only for conductors and lattice membership.

### R.5 Codex change 3 (Neighbour*, GoodDatum)

- `isAdmissibleEval_finEval` (AdmissibleEvaluation l.596; corrected from l.558, which is a docstring, per F16-REVIEW-FABLE §1.4 item 7) consumes `SpansLattice`, `LiftsNeighbours` and `MatchesDenominators`. All three are restated for the twisted frames (R-d).
- **GoodDatum.**
  - The uniform scalar `h_scale` uses only `latticeScale`, `flipScale` and `chosenRatio`, which are unchanged.
  - `liftsNeighbours` (l.84-194) goes through `spansLattice_gradingY` and therefore through R-a.
  - The off-q integrality of the translated points is again a lattice-coordinate statement.
  - I see no step where uniformity in ϑ depends on the frame, but I have not read l.453 onwards in full.

### R.6 The reduced items

- **R-a.** A twisted `SpansLattice` for gradedLatticeBasis·T_k, with direct `powerIdele` membership formulas, and `map_stringMapFin_latticePlus` for consecutive twisted frames.
- **R-b.** Re-choose `spaceY` with xFin = gradedLatticeBasis·T_k·γ_k, which re-proves `exists_space_isStd_of_le_and_gram_eq_of_lt` and `exists_spaceY_xFin_eq`. Add the twisted filling S′ (latticeBasis·t).
- **R-c.** Audit every use of v(genericConst) = v(aā) and of "(ϖ) = 𝔇" in LevelIdeles, UnfoldingStages, Rows and EdgePairEvaluation (`stackedStringMap`, l.694), and replace each with the scalar c′τ.
- **R-d.** The Neighbour*/GoodDatum lattice comparison, i.e. the three hypotheses of `isAdmissibleEval_finEval` in the twisted frames.

The cost estimate in §5 still applies: the work is these four items, not a transport lemma.

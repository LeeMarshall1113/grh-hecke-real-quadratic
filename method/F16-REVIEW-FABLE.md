# F16 review (Fable, independent referee)

Written 2026-11-28, 7:45 pm EST. Target: `grh/method/F16-SPAN-INDEX.md` (span_short′, indexLe′).
Source: lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207 (local clone, HEAD checked,
read only, nothing executed). All source paths below are under `grh/src/`.

Labels: **[V]** = I read the cited line(s) in this session. **[R]** = recalled from a sibling note
or from an earlier reading that I did not repeat; not to be relied on as verified.

Verdict words: CLOSED (no real gap), FIXABLE (exact fixes given), GAP (failing line given).

## 0. Summary

| Item | Verdict |
|---|---|
| 1. seesaw′ integrality clause (R-a, R-d) | **FIXABLE**: not proved as a whole in grh/method; I could not break it and give the proof skeleton; four generic bodies remain unread |
| 2. every l dividing N𝔞 divides q₀ and splits in K; err = gain = 0 | **CLOSED**, on the stipulation rad δ divides q₀ |
| 3. archimedean size bound unchanged by the tori | **CLOSED** as a conclusion; F16's stated reason is wrong and must be replaced (FIXABLE text) |
| 4a. GoodDatum l.260-575 | **CLOSED** (frame-generic) |
| 4b. `exists_err_gaugeLe_compositeLift` | **CLOSED** for F16's purpose; it carries the F13 obligation, not a Route B one |
| 4c. cut-point integrality at supp 𝔞 \ Q | **CLOSED** by construction, modulo one unread library body |

No failing source line was found. The verdicts of F16 stand as conditional verdicts; the condition
(item 1) is true on paper as far as I could check, but F16 and its siblings do not contain the proof.

## 1. Is the integrality clause of seesaw′ proved in grh/method?

### 1.1 What is on file

- R-a (twisted SpansLattice and `map_stringMapFin_latticePlus`): argued on paper in
  `grh/method/RB1C-FRAMES.md` §2.1-2.3; its verdict block (l.6) says "CLOSED for R-a and R-b". [V]
- R-d (LiftsNeighbours / MatchesDenominators / GoodDatum in twisted frames): **not proved anywhere.**
  - `RB1C-FRAMES.md` §4 says R-d was not checked; §2.5 is a side check of the middle double lift only. [V]
  - `RB1E-RESIDUAL.md` §3 covers `zeroTermLattice_splitting_eq` only, given hL′. [V]
  - `RB1-SEESAW.md` §R.5 says GoodDatum was not read from l.453 on. [V]
  - `RB1F-FILLING.md` §1: the vanishing of IsChainDatum at supp τ is "what R-a/R-b must deliver. Not
    re-proved here". [V]
  - `F12-LAST-CHECK-REPAIRS.md` l.194: "still **assumed**, not proved". [V]
  - `F10-CHAIN-STATEMENTS.md`: R-a/R-b restatements "are assumed". [V]
  - grep for "R-d" outside RB1*: only F16 and `FINAL-REVIEW-FABLE.md` l.28. [V]
- So: R-a has a paper proof at RB1C-FRAMES.md §2.1-2.3; R-d has none. F16's condition is open on file.

### 1.2 Is it true? Attempt to prove or break

I tried to break it at each place where the source uses the frame of Y_k. I could not. The argument:

**(a) Which stages are twisted.** [V] `New/UpperBound/Objects/Rows.lean` l.244-267.
- `spaceY j` is standard for j ≥ m (`isStd_spaceY_of_le`, l.248) and graded with
  xFin = gradedLatticeBasis · k, k in intGL, k ≡ 1 at the chosen places, for j < m
  (`exists_spaceY_xFin_eq`, l.261-267).
- Hence Route B twists only Y_j, j < m. **Y_m is standard and T_m = 1.** F16 never says this; it is
  what makes items 2 and 3 clean (the target lattice, the Weyl Gram and the class count all live on
  the standard group of Y_m).

**(b) What the consumers need.** [V] `New/Reduction/ShortAndEnough.lean` l.217-225, 254-286, 304-336.
- Both span_short and `normalizedPoincare_mem_integralVectors` use only: the identity
  `exists_lowerChain_poincare_eq`, and `IsChainDatum ϑ Ψ` for the Ψ it returns.
- `IsChainDatum` (`New/UpperBound/Objects/Columns.lean` l.960-964 [V]) is an X-side predicate:
  support in admissibleTranslations normQ ∩ supportedTranslations(M·normQ), coefficients integral
  away from normQ, size bound, invariance of the glued tensor. It does not mention any Y frame.
- So the integrality clause is exactly: the Ψ′ produced by the twisted seesaw is an IsChainDatum.

**(c) supportedTranslations.** [V] `New/UpperBound/Seesaw/SeesawIdentity.lean` l.642-647 and
`New/UpperBound/Divisibility/ChainValuation.lean` l.112-148 (`exists_supported_translateDatum_eq`).
- Obtained on the X side from admissibleTranslations: the part of x at places prime to M·normQ is
  integral, fixes the vacuum and is dropped. No Y frame. Unchanged under Route B.

**(d) admissibleTranslations.** [V] `New/UpperBound/Seesaw/GoodDatum.lean` l.200-575 (whole range).
- Frame-specific lines in the file: only l.167-196 (`isAdmissibleEval_doubleLiftEvalY`: h_scale
  l.171-173, hL := spansLattice_gradingY l.177 and 191, LiftsNeighbours l.178 and 193-194,
  MatchesDenominators l.179 and 195).
- l.200-575 is generic in the Space: no xFin, SpansLattice or ideleA. It needs (1) cut points in
  localLevel off normQ (`translatedPointDatumY` l.370) and (2) the admissible-evaluation property.

**(e) The admissible evaluation in twisted frames (this is R-d).** [V]
`New/UpperBound/Seesaw/AdmissibleEvaluation.lean`, whole file (811 lines).
- Twisted frame: xFin′ = L · T_k · γ, L = gradedLatticeBasis, γ in intGL (F17 Review item 1 [R]).
- L is block lower triangular: fromBlocks A 0 C D, with C sending the Unit vector to the middle
  string index only and D diagonal (`AdmissibleCombinations.lean` l.78-84 [V]). Therefore:
  - L⁻¹v, for v supported on X ⊕ Unit and the middle string vector, is supported there too;
  - Lᴴw, for w supported on X ⊕ Unit, is supported on X ⊕ Unit.
  - T_k is 1 on X ⊕ Unit and on the middle vector. So T_k drops out of both expressions.
- Uses of hL in the file, each checked against this:
  - `inv_xFin_mulVec_mem_of_spansLattice` l.60-102: only vectors on X ⊕ Unit and middle. Survives.
  - `isIntMatrix_gradeZeroRows` l.165-176: grade-zero rows only. Survives.
  - `isIntMatrix_latticeLift` l.329-337 and `latticeLift_eq_latticeUnitary_add_isotropic` l.279-322:
    through the two above. Survive.
  - `conjTranspose_latticeLift_mulVec_stackedStringMapFin` l.248-260: Bᴴ kills the stacked string
    map by a rational identity. The τ-twisted string coordinates are never asked to be integral.
  - `conjTranspose_iFin_mulVec_mem` l.488-501: X ⊕ Unit only. Survives.
  - `isAdmissibleEval_finEval` l.596-636: consumes only the lemmas above plus h_lift, h_match.
- `LiftsNeighbours` (l.204) for the middle and last double lifts (l.657-697, l.730-779): the lift has
  components on X ⊕ Unit, on X″ ⊕ Unit and at the middle vectors, 0 on the other string vectors
  (F16 §2.4 says this correctly [V]). h_scale involves latticeScale, flipScale, chosenRatio only.
- `MatchesDenominators` (l.210; l.702-709, l.789-804): frame-free.
- The last double lift lands in Y_m, which is standard and untwisted by (a).
- Conclusion: R-d holds with hL replaced by SpansLattice′ := "∃ γ in intGL, xFin = L · T_k · γ".
  No line of AdmissibleEvaluation needs T_k γ to be integral.

**(f) R-a: the lattice lines.** [V] `New/UpperBound/Seesaw/StandardLines.lean` l.65-107, 147-173,
224-301, 386-469; `UnfoldingStages.lean` l.1044-1053, 1104-1168; `LevelIdeles.lean` l.86-132.
- `lineIdele_inv_mul_stringSum_mem_iff` (l.147-173) is valuation-only and enters through hc.
- Twisted: line b carries lineIdele(b)·τ^{−n_b} and coordinate ε_b c′^{n_b} t_b. The product
  (c′τ)^{n_b} has the valuation of (a ā)^{n_b} by hc′: v(c′τ) = v(a ā). So l.147-173 and
  `map_stringMapFin_latticePlus` (l.431-469) go through with the same exponents.
- hc′ itself: `F18-DELTAE-LEVELIDELES.md` §4 gives the replacement for LevelIdeles l.86-114 (only
  l.93-97, `differentIdeal_eq_span_deltaE`, touches the generator [V]). F18 calls its own
  normalisation "conjectural, to be fixed against the source line when ported" [V]. That caveat is
  inherited here.
- T_k is J-unitary for gradedGram: [R] RB1-SEESAW Lemma 0(i) / RB1C-FRAMES §1 (split weights, any τ
  with 𝔞 = 𝔞̄). Not re-derived by me.

**(g) Coefficients.** Integrality away from normQ of the seesaw coefficients: cut-sum normalisation
`normUnit(c₀·C/residueMatrixCount^(2m))` (`SeesawIdentity.lean` l.634 [V]) and the counts
`card_le_residueMatrixCount` (`Cut.lean` l.212-237 [V]) are frame-generic. The zero-term index is
computed in the e′ coordinates where the lattices are the old ones: [R] RB1E-RESIDUAL §3.

### 1.3 What I did not read (item 1 rests on these as [R])

- `Lib/Weil/Periods/LatticeBounds.lean` (`exists_finite_representatives`, l.195).
- `New/UpperBound/Seesaw/Frequency.lean`, `Sandwich.lean` l.195-267, `GluedLevel.lean` l.50-165
  (they call the frame lemmas at Sandwich l.208/253, UnfoldingStages l.578/1126/1158).
- The definition of `liftY` and `Rows.lean` l.182-243.
- RB1 Lemma 0 and the split weights of RB1C §1.

### 1.4 Verdict for item 1: FIXABLE

Exact fixes (all in grh/method; no source change):
1. State SpansLattice′ explicitly: for j < m, ∃ γ in intGL(Ô) with γ ≡ 1 at the chosen places and
   xFin(Y_j) = gradedLatticeBasis · T_j · γ; and T_m = 1, Y_m standard (Rows l.244-267).
2. Add the lemma "L block-triangular, T_j = 1 on X ⊕ Unit and middle" and list, as in 1.2(e), the
   six AdmissibleEvaluation lemmas with the line ranges, each with the one-line reason.
3. State R-d as proved from 1-2 (LiftsNeighbours′, MatchesDenominators unchanged, h_scale unchanged).
4. State that IsChainDatum is X-side (Columns l.960-964) and that supportedTranslations comes from
   ChainValuation l.112-148, so the conclusion "Ψ′ is an IsChainDatum" follows from GoodDatum
   l.200-575 unchanged.
5. Fix hc′ against LevelIdeles l.86-114 (remove F18's "conjectural normalisation").
6. Read the four files of 1.3, or keep them listed as unread.
7. In F16 replace "CLOSED conditional on seesaw′" by a pointer to this proof, and correct
   RB1-SEESAW's citation `isAdmissibleEval_finEval` l.558 to l.596 [V].

## 2. Every l dividing N𝔞 divides q₀ and splits in K; err = gain = 0

- Parameters [V] `New/Reduction/Data/FieldsAndPlaces.lean` l.64-74: 18480 divides q₀; d prime;
  q₀ divides 2(d+1) and q₀ does not divide d+1.
- d ≡ 7 mod 8 [V] l.85-88 (`instPrimeSevenModEight`). So l = 2 splits in K.
- For any prime p dividing q₁ (hence any p dividing q₀): p divides (d+1)/4 [V] l.119-133, and
  `chiK P.d p = 1` [V] l.144-158 (`chiK_eq_one_of_dvd`; the proof gives 4p divides d+1, valid for
  p = 2 and p = 3). `chiK` is the quadratic character mod d
  (`Lib/General/NumberTheory/ImaginaryQuadraticField.lean` l.58 [V]), so chiK = 1 means split.
- l = 3: 3 divides q₀ (l.114 [V]); d ≡ −1 mod 12; −d ≡ 1 mod 3. Split.
- supp 𝔞 = {w above 3} ∪ {w above δ with v_w(δ) > v_w(𝔇_{E/C′})}: [R] RB1F §3 / F18 §0. The primes
  under it divide 3δ. **Stipulation:** rad δ divides q₀ (δ := |disc H̃(ζ_{q₀′})|, RB1G §1.2 [R]).
  This is a choice of δ, not a theorem of the source; F16 Claim 1 uses it without flagging it.
- l ≠ N: [R] (N ≡ 1 modulo q-powers, `N_modEq_one`; not re-read).
- err_l = 0: [V] `ShortAndEnough.lean` l.49 (`divisibilityError_eq_zero`, hypotheses l ≠ N and
  chiK = 1 or x₁ ≤ l), matching clause (b) of `exists_err_gaugeLe_compositeLift`
  (`New/UpperBound/Divisibility/LocalDivisibility.lean` l.494-520 [V]).
- gain_l = 0: [V] `New/UpperBound/Size/Estimates.lean` l.92-98 (`gain_eq_zero`).
- g_l = 0 and the factor is 1 at l: [V] `ShortAndEnough.lean` l.153-166.

Verdict: **CLOSED**, with the stipulation rad δ | q₀ to be written into F16 Claim 1 (it is currently
marked [R] there with "not the source of d"; the source of d is now [V] above).

Correction to F16 §2.3 step 2 case (A): twists with l dividing normQ are not "handled by the support
clause". They are not quantified at all: `mem_integralVectors_targetLattice`
(`New/Reduction/IntegralTargetForms.lean` l.90-93 [V]) ranges over ϑ with normQ prime to l.

## 3. The archimedean size bound and the tori

- The bound used is `weylNormSq_compositeLift_le hΨ (h_size σ) g` (`ShortAndEnough.lean` l.277 [V]).
- Its statement [V] `New/UpperBound/Size/ArchimedeanSize.lean` l.436-447: hypotheses
  `IsChainDatum 1 Ψ` and a bound on the source form φ on X_0; conclusion on
  `compositeLift TameChar.one Ψ φ` at points of Y_m. The proof passes to a weak chain datum and
  `weylNormSq_restrictedChain_le`. It is an X-side bound.
- It reads **no Gram matrix of any Y_k, k < m.** The Weyl norm is that of the standard Y_m, and
  T_m = 1 (item 1.2(a)).
- The other size step, `normSqAt_goodProjTranslate_le` [V] l.526-565: the class count is
  `card_stdClasses_le_exp` for the standard group of Y_m. Frame-free.
- The size clause of IsChainDatum, M^(3 f m n_m²) for Q = ∅, comes from frame-generic counts
  (`Cut.lean` l.212-237, `SeesawIdentity.lean` l.648-654 [V]).

So the conclusion "unchanged" is right. The stated reason is wrong:
- F16 §1.3 step 3 says ArchimedeanSize uses the J-Gram of Y_m and translation weights and that
  J-unitary det-1 tori preserve it. No such Gram is read, and no torus acts on Y_m.
- F16 §1.3 step 5 says "pigeonhole, short lattice points of bounded index span". The source uses
  `span_mono` from `span_isShort_ramifiedSourceForms_eq_top` (`ShortAndEnough.lean` l.254-286 [V]).

Verdict: **CLOSED** (no gap). FIXABLE text: replace §1.3 steps 3 and 5 by the two points above.
The body of `weylNormSq_restrictedChain_le` is [R] (not read).

## 4. The parts F16 left unread

### 4a. GoodDatum l.260-575: CLOSED
Read in full [V]. Generic in the Space; see 1.2(d). Named pieces: `isAdmissibleCombination_pointDatumY`
l.336, `translatedPointDatumY` l.370, `arrowProduct` l.459, `evaluatedDatum` l.494,
`exists_isAdmissibleCombination_gluedVacuum` l.535.

### 4b. `exists_err_gaugeLe_compositeLift`: CLOSED for F16
Read [V] `LocalDivisibility.lean` l.146-181, 355-520.
- At l dividing N𝔞 the case is the first of four (l.415-436): p not in smallNonsplitPrimes, p ≠ N.
  - p ≠ d is derived there (l.426-429). allowedLoss = 0, l = 0, S = all integral source forms.
  - The integrality is `gaugeLe_restrictedChain_one hQ hφ hN hd` (l.161-181), via
    `translateDatum_mem_standardData` (`ChainValuation.lean` l.174-189 [V]) and
    `mem_raises_of_standardData` (`New/UpperBound/Kernels/ThetaLiftGauge.lean` l.298-325 [V]):
    bound (‖c‖/‖δ̄·d‖)^L with c = δ̄ = star piMBar, so the ratio is ‖d‖⁻¹ = 1 as p ≠ d.
  - No hypothesis that p is unramified in E. The lemma is stated for the standard spaces
    hom(X_j, X_{j+1}) and every prime p.
- None of this reads a Y frame, deltaE, 𝔞 or τ: `standardData` and `integralAfter`
  (`New/Derivatives/Vacuum/IntegralVacuum.lean` l.325-339 [V]) are in standard X coordinates.
- What it does depend on in the port: the Weil idele α and periodFactor inside
  `norm_jet_jetSeries_le_pow` ([R] RB1G-DELTA-N l.176-198; body not read by me). That is the F13
  (W1-W5) obligation at primes ramified in E, the same as in the source for p dividing q₁. F16 §2.5
  item 3 says so; that is accurate. It is open **outside** F16, and it is not specific to l | N𝔞.
- The restriction step `GaugeLe.restrictToY` (`ChainValuation.lean` l.296-353 [V]) uses the
  embedding diag(g,1) of the standard Y_m in the standard X_m and p ≠ N only. Untwisted.

### 4c. Cut-point integrality at supp 𝔞 \ Q: CLOSED by construction
[V] `New/UpperBound/Seesaw/Cut.lean` whole file (373 lines).
- `exists_isStageCut` l.100-122: C is taken from `exists_finite_representatives`, supported on
  Q ∪ Q̄; points of C · stdLevel are integral off normQ (l.107-114). `mem_localLevel_of_mem_cutPoints`
  l.157.
- The only frame-specific line is l.191-193 (`inclXFin_mem_stdLevel` with `spansLattice_gradingY`):
  X ⊕ Unit columns only, so it survives by the argument of 1.2(e).
- Integrality at supp 𝔞 \ Q is therefore not a property the twist can spoil; what the twist could
  spoil is the correctness of the cut-sum identity (lattice bounds), which is R-a, item 1.2(f).
- `exists_finite_representatives` body: unread ([R], 1.3).

## 5. Other inaccuracies in F16 (none changes a verdict)

- §2.4 "Fallback" and §2.5 item 1: the estimate that a loss at l | N𝔞 "would be absorbed in
  errorUnit" is not an argument (m, rank and v(A) are not bounded there against f a log³ b with
  constants). It is not needed, since e = 0. Delete it or mark it as not claimed.
- §2.4 facts paragraph gives the torus weight on the second half as τ̄^{−n_b}; RB1C replaced the
  τ̄ = τ assumption by split weights. Cite RB1C §1 for the weights actually used.
- §0: "Route B touches only (ii) and (iv)". Sharper: it touches only (ii); (iv) is the standard
  Y_m (Rows l.248).
- §3 lists helper lemmas of `isAdmissibleEval_finEval` as unread; they are read here (1.2(e)).

## 6. Verdicts

1. Integrality clause of seesaw′ (R-a, R-d): **FIXABLE.** Not proved as a whole in grh/method
   (R-a on paper at RB1C-FRAMES.md §2.1-2.3; R-d nowhere). True as far as I can check: proof in 1.2,
   fixes in 1.4. Residue: four unread generic bodies (1.3), hc′ normalisation (F18 §4), RB1C §1
   weights [R].
2. l | N𝔞 divides q₀, splits, err = gain = 0, including l = 2 and l = 3: **CLOSED**, given the
   stipulated rad δ | q₀.
3. Archimedean size bound unchanged: **CLOSED**; replace F16 §1.3 steps 3 and 5 (wrong mechanism).
4. GoodDatum l.260-575: **CLOSED.** `exists_err_gaugeLe_compositeLift`: **CLOSED** for F16 (carries
   the F13 obligation only). Cut-point integrality at supp 𝔞 \ Q: **CLOSED**.

No GAP verdict. Nothing was edited other than this file; nothing committed.

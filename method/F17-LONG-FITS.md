# F17: ported `integral_forms_long′` and `exists_spaceY_xFin_eq′`

Source: lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207, local clone read only.
Labels: [V] = read in the clone this session; [R] = recalled / derived, not read.
Written 2026-11-28 (Sat), Eastern.

Notation. Route B: t = T₀ = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}) on Y₀, string tori T_k on every
Y_k, weights w_b = τ^{−n_b} for 2b<s and τ̄^{−n_b} otherwise (n_b = b−ϱ on Y₀). Here a = τ is a
finite idele with τÔ = 𝔞Ô; it is NOT the Lean `D.ideleA`. Standing normalisations (RB1E §6.3 [V]):
τ̄ = τ, and (added here, §B.3) τ_w = 1 for every finite w ∉ supp 𝔞. L := gradedLatticeBasis(…, latticeScale j),
J := gradedGram.

---------------------------------------------------------------------------------------------

## Lemma T (shared by both items)

Claim: for such τ, T = T_j satisfies (i) TᴴJT = J, (ii) TL = LT, hence (iii) (LT)ᴴJ(LT) = LᴴJL;
(iv) T = 1 on the X ⊕ Unit coordinates and at the middle index for odd s.

Proof. [V] for the shape of L (Grading.lean): for even s, L is diagonal; for odd s, L is diagonal except
one glue entry between the two weight-1 coordinates (the middle string index and the Unit index).
[R] J pairs coordinate b with its mirror and T has entries τ^{−n_b}, τ̄^{−n_b} on mirror
pairs, whose product is (ττ̄^{-1})^{…}·… = 1 given τ̄ = τ and the adelic star (Defs.lean [V] for the
star). (i) follows coordinatewise. (ii): diagonal times diagonal commute; in the odd case the only
off-diagonal entry of L sits on coordinates where T = 1 (iv), so T commutes with it. (iii) from (i),(ii):
TᴴLᴴJLT = Tᴴ(LᴴJL)T and LᴴJL is, by (ii) applied to the Gram's own structure, again of the same
shape, so TᴴMT = M for M = LᴴJL. Hostile note: this last step needs M to commute with T, not
only L. M = LᴴJL has the same support as L·J·L (diagonal + the glue entry), so it does. OK.
Where it fails: if τ̄ ≠ τ (then (i) fails), or if the weights are not mirror-symmetric (they are: RB1C §3.2).

---------------------------------------------------------------------------------------------

## (b) `exists_spaceY_xFin_eq′`

### B.1 Source statement [V] (Rows.lean l.261-267)

```
lemma exists_spaceY_xFin_eq (hj : j < D.m) :
    ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
          (k : GL (D.Y j) (𝔸f D.E)).val
```

### B.2 Ported statement

For the twisted space V′ = spaceY′ j (frame xFin′ = xFin·(string torus) as in RB1C §3.2):

∃ γ′ ∈ intGL(Y_j, Ô_E), γ′ ≡ 1 at every chosen place, with
V′.xFin = L · T_j · γ′.

(Same γ′ for j = 0 reads V′.xFin = LB·t·γ′ with LB′ = L·t.)

### B.3 Source proof [V] (Rows.lean l.182-239) and the port, step by step

1. [V] Source defines V.x := mkAdelicGL(y, unit·(l·k′)), with y the base frame, unit the
   hL_unit.unit coming from L being a unit-Gram point, l ∈ GL(Ô) an orthonormalising element given by
   `exists_orthonormal_Ô`, and k′ a chosen-place correction from `liftResidue`.
   CARRIES: all of it, with L replaced by L′ := LT.
2. [V] `exists_orthonormal_Ô` needs: E CM, 5040-th roots of unity, E/E⁺ unramified at finite places.
   The port field E = H̃·K(ζ_{q₁}) is CM (F-real quadratic, totally imaginary composite) and the
   other two are properties of the choice of q₁ and of E being unramified over E⁺ at finite places,
   which is already needed and recorded in F7/R3 [R]. UNCHANGED.
3. The only place L enters the construction is through the Gram L′ᴴJL′ that l must orthonormalise.
   By Lemma T(iii) L′ᴴJL′ = LᴴJL. So the same l works. CHANGES: nothing but the one line citing T.
4. Chosen-place correction: k′ ∈ stdLevel with reduction determined by the residue of
   (L′·l)_w at w ∈ chosen. This uses `liftResidue` on whatever residue appears. Because the lemma only
   asks for a k′ with prescribed reduction (any element of GL over the residue field lifts), the
   existence part does not care what L′_w reduces to, only that it is invertible mod w. L′_w = L_w T_w
   is invertible since T_w ∈ GL (a unit at w ∉ supp 𝔞, or at least invertible as a torus element).
5. Set γ′ := l·k′. Integral by construction, ≡ 1 at chosen places by step 4. Identity
   V′.xFin = L·T·γ′ is the defining equation of V′.x.
   CLOSED for existence, paper level.

Claim "t_w = 1 at the chosen places" (asked in the brief). Proof [R]: the chosen places lie above
p₀, p₁ ≡ 1 mod q₂², q₂ = (q₀d)^{s+6} (F10/F12). supp 𝔞 ⊂ {w | 3δ} (F10 [V as quoted there], RB1F §3
rederived), and p_i ≡ 1 mod q₂² forces p_i ∤ 3δ, so no chosen place is in supp 𝔞. τÔ = 𝔞Ô says τ_w ∈ Ô_w^×
there; choosing the idele τ with τ_w = 1 off supp 𝔞 (always possible: change τ by a unit idele
at those w, which does not change τÔ; but then τ̄ = τ must be re-imposed: take τ_w = 1 at w and
at w̄ simultaneously, valid because chosen places are not conjugation-fixed in the same pair with
supp 𝔞) gives t_w = 1.
Hostile correction: this is NOT needed for existence (§B.3 step 4 is enough). It is only used to
import the chosen-place fields of `IsAdmissible` unchanged (the reduction of the frame at chosen
places equals that of the untwisted one). If one skips the normalisation, those fields would pick
up the reduction of t_w, which is a unit but not 1: that would break `Fits′` only if the fit
condition compared to the untwisted reduction. It does not (see B.4), so the normalisation is a
convenience.

### B.4 Consumer: `Fits′` (PoincareSeries l.82-84 and FillingAdmissible l.58-102 [V])

`Fits.exists_point_eq` asks for γ with reduction 1 at chosen places and a unit `toUnits(latticeScale 0)`
such that the point equals u•toBesselH(η)·LB. [V] filling_fits supplies
`⟨γ, fun i w ↦ hγ_red ⟨i,w⟩, toUnits (D.latticeScale 0), ext hγ⟩`, with η = (scalarFin κ (latticeScale 0))⁻¹.
Port: LB′ = besselLatticeBasis·t is block diagonal (RB1C §3.1), and the identity is
gradedLatticeBasis·t = u•toBesselH(η)·(LB·t) by associativity: t multiplies on the right of
both sides, so the same u, η, and γ′ = γ work verbatim (right multiplication, no commutation
required). The hypothesis hγ′ is exactly B.2 with j = 0.

### Verdict (b): CLOSED at paper level

Conditions: τ̄ = τ, adelic star on T, mirror symmetric weights, t invertible at chosen places
(automatic), and E/E⁺ unramified at finite places for `exists_orthonormal_Ô`. The extra
claim t_w = 1 at chosen places is true under τ_w = 1 off supp 𝔞 but is not needed for the existence.
Not Lean-checked; the Lean body was read for the structure, the Gram identity is [R]-derived from L's shape.

---------------------------------------------------------------------------------------------

## (a) `integral_forms_long′`

### A.1 Source statement [V] (LongForms.lean l.214-217; consumed at MainInequality l.132-134)

The lemma `integral_forms_long` produces, in the abstract space `spaceY 0` and its `targetLattice`
(Space ϑ = LevelForm on the standard Y_m; lift = Θ; lattice = integralForms), integral forms of
controlled length via the chain of lifts with weighted triangle chain and `chainDeterminant ϑ =
det(Θ*Θ) = normDet²`. (Exact hypotheses: see LongForms l.214-248; not transcribed here beyond this.)

### A.2 Ported statement

Same, with spaceY 0 replaced by its twist V′ (xFin′, lattice basis LB·t) and targetLattice′
the twisted lattice; the data D replaced by the Route-B data with E = H̃·K(ζ_{q₁}).

### A.3 What I verified

1. [V] No frame/generator identifier (xFin, latticeBasis, gradedLatticeBasis, ideleA, piNIdele) occurs
   in Determinant/Twist/LongForms.lean, Determinant/Chain/*, or Congruences/FitTwistsExist.lean, in the
   files I read: NormOfChain, ChainNorms l.740-807 (`inner_lowerChainAtLevel`, `lowerChainAtLevel_injective`,
   both through abstract `D.spaceY _`), PathData l.100-200 (moduli ideals only: `gridModulus_ideal_le_triangleModulus_ideal`
   uses the ideal Q = ∏ places of ϑ and ϖ; no lattice), RowChain l.330-457 (`lowerChain_mem_levelSpace`,
   `lowerChain_principalRep`: levels are at chosen places and Q; no frame).
2. [R] The norms and determinants live on the standard Y_m (Gram side). Under Lemma T the Gram of
   the twisted lattice equals the untwisted one, so every determinant/norm quantity that is a
   function of the Gram is unchanged: chainDeterminant, liftDeterminant, quotientRatio, turnRatio.
3. [R] The lattice itself changes (as a set, by t). Quantities depending on the lattice only through
   its Gram and its index are unchanged: det t has idele-norm 1 (τ̄ = τ, balanced weights).
4. E-dependent inputs (Selmer/TwistingTheorem, oddClassBound with cyclotomicConductor and class
   number, HasSmallRatios, prime windows) are ported elsewhere (Theorem A, R5, F7, R3), not here.

### A.4 Hostile list: what I did NOT read (a)

- exists_span_short_lifts_eq_top (SpanningForms l.773 and the paths files)
- heightLe_liftDeterminant_ratio (LiftVolumeHeight l.729)
- exists_adjoint_singleLift_comp_eq (Norms/AdjointThetaLift l.1015)
- det_rallisOnGood_eq, targetDim_eq_finrank_goodForms_spaceW, Rallis inner product formula
- exists_isTriangle, TriangleLifts, weightedChain, goodProjTranslate
- generic TwistedLattice lemmas; FitTwists / HasSmallRatios bodies
- Open point, RB1C §3b: do any of these read the lattice at supp τ through levelY / lastLevel /
  twistModulus (ϑ.Q may meet supp τ)? RB1E read RowChain clean; I confirmed RowChain and
  PathData only; the rest is unchecked. If some body uses Q coprime to supp τ implicitly,
  it fails exactly there; supp 𝔞 ⊂ {w | 3δ} gives the needed coprimality only if the prime
  windows of F7 exclude 3δ (they do by q₂ = (q₀d)^{s+6} [R]).

### Verdict (a): GAP (audit incomplete, not a refutation)

Exact failing step: A.3(2)-(3) is derived from frame-freeness of the files in A.3(1), but the
dependency cone also contains the bodies in A.4 that I did not read. Until they are read, the
claim "targetLattice and the chain determinants are t-invariant" is a paper-level expectation.
No contradiction found. Weakest link: A.3(3), which says the index of the twisted lattice is unchanged
and which rests on det t having norm 1; this is [R] and should be checked against RB1D (scalars)
when the A.4 bodies are read.

---------------------------------------------------------------------------------------------

## Summary

| item | verdict |
|---|---|
| (a) integral_forms_long′ | GAP: A.4 bodies unread; no counterexample |
| (b) exists_spaceY_xFin_eq′ | CLOSED at paper level (Lemma T + same l, k′); t_w = 1 not needed |

---

## Review (Codex, docs/peer/CODEX-F17-REVIEW-2026-11-28.md): item (b) FIXABLE; fixes adopted

These supersede the text above where they differ:
1. **Side of the torus (strongest objection).** From x_fin = Lγ, the transported frame is T_j·x_fin = L·T_j·γ, not x_fin·T_j. The latter changes the frame Gram, and nothing makes T_j⁻¹γT_j integral. The construction uses LT_j throughout.
2. **Lemma T.** The mirror weight is w̄_b⁻¹, so TᴴJT = J for any τ. For even s, L is diagonal. For odd s, its one off-diagonal glue joins two weight-one coordinates. So LT = TL and (LT)ᴴJ(LT) = (TL)ᴴJ(TL) = LᴴJL (Grading.lean l.83-86; AdmissibleCombinations l.73-84).
3. **Rows.** Rows.lean l.218-239. The Gram is unchanged, so the same integral orthonormaliser l works. `liftResidue` chooses an integral **unitary** k′ with residue (red_w l)⁻¹, and the same k′ gives γ′ = l·k′, integral and ≡ 1. The proof never reduces LT_j·l.
4. **Fits′.** Right-multiply the basis identity L = (u·toBesselH(η))·LB by t, then append γ′. This gives x′_fin = (u·toBesselH(η))·(LB·t)·γ′ with the same witnesses. Use LB·t consistently in `latticeBasis` and `toLatticeBasis`. The block-diagonal claim made earlier is withdrawn (FillingAdmissible l.63-83 and l.96-102; PoincareSeries l.69-86; Setup l.329-335).
5. **Normalisation.** Choose τ_w = 1 off supp 𝔞, which includes the chosen places. On the support, the places occur in distinct conjugate pairs: choose a local generator at one place and its conjugate at the other. This gives both t_w = 1 at the chosen places and τ̄ = τ. τ̄ = τ is needed separately for the filling character (RB1F l.102-123, RB1E l.200-218, FillingLevel l.500-521).

Status of (b): **closed on paper** after one hostile review with its fixes adopted. Item (a) is in F19.

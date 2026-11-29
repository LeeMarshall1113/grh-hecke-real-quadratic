# F27: α-twisted heads and the besselLatticeBasis sites under Route B

Written 2026-11-28, ~8:40 pm EST. Paper-level only; nothing was built or run in the clone.
Source: lsernau/grh-lean at 72fead102f66, read-only clone a local copy
Paths below are relative to grh/src/New/ unless they say otherwise.
Labels: [V] = read this session, with file:line; [R] = recalled from an earlier note, not re-read.

**No GAP.** Part 1: CLOSED, subject to the conditions in §1.6. Part 2: FIXABLE. Every site
closes. Several statements change, and each change is already written up in a note, except
GlobalToLocal l.152-162 and l.468-480, which are new here (§1.3).

Conventions are Route B as in RP-ROUTE-B / F24 §1:
- (ϖ′) = 𝔇𝔞, A = N𝔞, ν = A^{1/2f}.
- τ = a is a finite idele with τÔ = 𝔞Ô and τ̄ = τ; τ = 1 off supp 𝔞, and supp 𝔞 ⊆ T.
- t = diag(a^{ϱ−i} on e_i; 1 on X₀ ⊕ Ez; ā^{−(ϱ−i)} on e*_i), and LB′ = besselLatticeBasis · t.
- Character convention (L): the character is self-dual, and the twist sits in the Poisson frequency.

---

## 1. Part 1: α-twisted heads at EnergyEstimate l.590-604

### 1.1 What the lemma says

`cosetAmplitude_eq_kloostermanSum_smul` (Spanning/MainTerm/GlobalToLocal.lean l.845-906) [V].
- **Hypotheses:** hp, h_off, and the point x = toPlaces T (translateByClassReps c c' (weylElem ϱ p · σ)).
- **Conclusion:** cosetAmplitude = kloostermanSum • (local orbital integral).
- **Heads:** none appear in the statement. The heads p enter only through x.

The proof is rational bookkeeping plus one integrality step, at l.867, via
`isIntegralOff_of_mem_termsOver` (l.244-257) [V]. That step uses
`translateByClassReps_weylElem_mul` (l.152-162) [V].

So under Route B:
- **The statement is verbatim.** RB2E-COVOLUME item 3 says the same [V, RB2E l.53-55].
- **The proof is verbatim**, apart from l.867, which picks up the twisted form of l.152.

The heads change in exactly two lemmas: l.152-162 and l.468-480.

### 1.2 The conjugation identity (derivation)

`weylElem ϱ p` is defined at Spanning/.../FloorGroups l.162, with `weylOn` at l.135 [V]:
- e_a ↦ p_a e*_a and e*_a ↦ (p̄_a)⁻¹ e_a for a < ϱ;
- it is independent of p ϱ (`weylElem_update` l.594) [V].

Put w_a = ϱ − a.

Then t⁻¹ w_p t sends:
- e_a to a^{w_a} · t⁻¹(p_a e*_a) = a^{w_a} ā^{w_a} p_a e*_a = (aā)^{w_a} p_a e*_a;
- e*_a to ā^{−w_a} · t⁻¹((p̄_a)⁻¹ e_a) = ā^{−w_a} a^{−w_a} (p̄_a)⁻¹ e_a = (conj((aā)^{w_a} p_a))⁻¹ e_a.

On X₀ ⊕ Ez both maps are the identity. Hence

  **t⁻¹ · weylElem ϱ p · t = weylElem ϱ (α · p),  α_a = (aā)^{w_a}  (α_ϱ := 1).**

Properties of this identity:
- It holds for any idele a. It does not need ā = a, and it does not need t to commute with anything else.
- **The sign is positive and forced.** This agrees with F15F20-REVIEW-FABLE §1.5 [R].
- When ā = a it gives α_a = a^{2(ϱ−a)}, which is RB2-SIEVE §6.1 item 11 [R].

One correction to the reason given in item 11 [R]. The identity does not come from "σ commutes
with t". It comes from two facts:
- by definition, translateByClassReps′ c c' g = t⁻¹ · translateByClassReps c c' g · t;
- weylElem commutes with classRep, because classRep is middle-block (BesselLevelStructure l.158) [V].

### 1.3 Ported statements

1. **GlobalToLocal l.152-162, `translateByClassReps_weylElem_mul`.**
   - Now reads translate′ c c' (w_p σ) = w_{α·algebraMap p} · translate′ c c' σ.
   - The heads become finite-adele units α · p.
   - The proof is the old proof plus §1.2. **The statement changes. New.**
2. **GlobalToLocal l.244-257 and l.262-269, the isIntegralOff lemmas.**
   - Both use `big_cell_factors_mem_intGL` and `weylOn_mem_intGL` (Lib/DiscreteSeries/Bruhat/BigCell l.386-392 and l.151) [V]. These are generic over the ring and over p : ℕ → Aˣ, and need only (p a)⁻¹ ∈ R.
   - With p′ = α · p, we have (α_a p_a)⁻¹ ∈ integralOff T, because α = 1 off T.
   - Unimodularity is unchanged: t is J-unitary, so Gram(LB′) = Gram(LB).
   - Verdict: verbatim, with one extra rewrite.
3. **GlobalToLocal l.468-480, `toPlaces_translateByClassReps_weylElem_mul`.**
   - The heads become α_T · (Units.map (ratToPlaces T) ∘ p).
   - **The statement changes. New.**
4. **GlobalToLocal l.845-906.** Verbatim (§1.1).
5. **GlobalToLocal l.922-940, `scaledOrbitalIntegral_smul_eq_cosetAmplitude`.**
   - The local heads become q′ := α_T · (Units.map (ratToPlaces T) ∘ p).
   - The rewrite chain is the same, with item 3 in place of the old l.468.
   - The local lemmas it calls are generic in the heads [V]:
     - TopCorrelation l.259 `scaledOrbitalIntegral`;
     - Densities l.63 `headDensity`;
     - KloostermanSum l.89 and l.216.
6. **Character-side lemmas, verbatim.** These are stated in lattice coordinates with the self-dual character [V]; see F24 §1a/§2 [R]:
   - GlobalToLocal l.519-530, l.785-798 and l.807-831;
   - GlobalToLocal l.638-705, which is rational only.
7. **SiegelTopBound.**
   - **l.551-615 and l.637-698:** these call items 5 and 2 at l.594-595 [V]. Port by replacing the heads with q′.
   - **l.846-966, `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`:**
     - Port by replacing ω p := Units.map (ratToPlaces T) ∘ a p (l.879) with ω′ = α_T · ω throughout [V].
     - `h_last` (a p ϱ = t) survives because α_ϱ = 1.
   - **l.818-827, `x₀Part_mem_integralOff`:** needs hT_basis for LB′. This holds, because supp 𝔞 ⊆ T (F24 §4) [R].
   - **l.738-812:** sees only the class, X₀ and t. Verbatim [V].

### 1.4 The caller: EnergyEstimate l.561-615 [V]

The pieces of `sum_norm_sum_cosetAmplitude_sq_le`:
- x at l.590-591 (rational p);
- y at l.592-593;
- topSum at l.594-596;
- h_siegel at l.597-602;
- h_sieve at l.603-609 (S.sieve);
- `le_of_mul_le_mul_left normalizingConst_sq_pos` at l.614;
- `sieve_constant_le` at l.615.

The port:
- **y′ p t = α_T · y p t.** x keeps the rational p, with the literal fs′.
- **headDensity.**
  - Densities l.63 gives headDensity(q) = ∏_{a<j} (modulus(p_a q_a)^{1/2})^{d_a}, with d_a = k + 1 + 2(ϱ − a − 1) = k − 1 + 2w_a [V].
  - modulus at T is a homomorphism, and modulus(α_a) = A^{−2w_a}, since genIndex(α_a) = A^{2w_a}.
  - Hence **headDensity(α y) = A^{−Σ_a w_a d_a} · headDensity(y).**
- **normalizingConst** (l.140-143) [V].
  - r = ∏_v √c · ∏_a fs_{v,a}^{kPred + 2·a.rev} / card, with a.rev = w_a.
  - With the literal fs′ = ν^{2w} fs_gen this gives r′ = A^{+Σ w_a d_a} · r_gen.
- **h_weight′** (from l.519-522 and l.537-540, at the l.541 call):
  - ρ(fs′, p) · headDensity(α y) = r_gen · √G, exactly.
  - The two A-powers cancel identically. This is the cancellation in F22 §3b [R], now checked against the code's exponent d_a.
- **h_siegel′:** the same inequality with r_gen² (F22 §5 [R]).
- **h_sieve′:**
  - Uses F15's α-twisted GlobalSieve [R], with P′_i = genIndex(α_i) · P_i(fs′) = P_gen,i and decayConst_gen.
  - So ∏ P′ = r_gen² · w_gen.
- **l.614** divides by r_gen² > 0.
- **l.615** is `sieve_constant_le` at gen. It is its only caller (F22 §5) [R].

**No factor that grows with k survives.** One condition: normalizingConst must be restated as r_gen
(normalizingConst at fs_gen), as F22 §3a-c redefines it. If r were left literal at fs′, the
factor A^{Σ_a w_a (k−1+2w_a)} would be left over, and it grows linearly in k in the exponent.
This is the "GAP if convention flips" in F22 §6 [R]. Under convention (L) it does not flip.

### 1.5 SieveSystem

The SieveSystem axioms are stated over arbitrary heads (F15F20-REVIEW-FABLE §1.5) [R]. So the α
heads fit S.sieve once F15 corrections 1-6 are in place [R].

### 1.6 Conditions behind CLOSED

1. F22 restates normalizingConst / Λ at κ_gen (r_gen).
2. F15's α-twisted GlobalSieve.
3. F24 §2: simpleRootSum_adelicToFin′, with τ⁻¹ and its companion.
4. hT_basis for LB′ (supp 𝔞 ⊆ T).
5. The two new statements in §1.3, items 1 and 3.

---

## 2. Part 2: the besselLatticeBasis sites

### 2.1 Cone

I computed the import cones with locally script cone.py (python -I, reading imports only).
All 13 site files are in the import cones of:
- Reduction/ShortAndEnough (Theorem B);
- Determinant/Twist/LongForms (Theorem C);
- Reduction/MainInequality [V].

**F26 l.282, "None of these is in Theorem C's cone", is inaccurate.** The 13 files are in C's
cone, but C reaches Spanning only through `finrank_targetForms_ne_zero`:
- used at Spanning/SecondMoment/SpanningTheorem l.307-308 and in GluingMaps l.1087 [V];
- that lemma is the same as B's first conjunct, `targetDim_pos`, at ShortAndEnough l.403 [V].

So F19's verdict stands: whatever closes B's spanning step closes C's. F26 should be reworded.

### 2.2 Site table

The full grep found more sites than F26 lists. F26 missed BLS 130/214, Climbing, CutoffIntegral,
FillingAdmissible, Packing and Terms. Bessel/Basic (definition at l.640, Gram at l.674) is the
definition itself.

Columns: does the site need the twisted basis, what Route B changes, and whether it closes.

| Site [V] | Twisted? | Route B change | Closes? |
|---|---|---|---|
| Setup l.333-334 `toLatticeBasis` | yes | toLatticeBasis′ g = t⁻¹ (LB⁻¹ g LB) t (F19 / N-F19-2) | yes |
| Frames/FiberMeasures l.142-152, 204-220 | no | generic local, middle-supported vectors | verbatim |
| Frames/StandardLevel l.61-97 (`vectorOfLastEntry`, `form_vectorOfLastEntry`) | no | vector is in the middle block; t⁻¹ = 1 there | verbatim |
| GlobalToLocal l.90-94 | via t | t⁻¹Xt still fixes e_a, e*_a; the proof needs a t-simp | statement verbatim |
| GlobalToLocal l.103-124 | via t | result is middle-supported, LB′⁻¹ = t⁻¹LB⁻¹ | statement verbatim |
| GlobalToLocal l.152-162 | yes | heads α·p (§1.3 item 1) | yes, **new here** |
| GlobalToLocal l.458-465 | no | generic | verbatim |
| SiegelTopBound l.355-372 | no | generic | verbatim |
| SiegelTopBound l.384-409 `testFunction_mulVec` | no | inclHFin′ = inclHFin (t commutes with the middle block); one extra commute lemma | verbatim |
| BLS l.72 (aesop simp set) | no | add the t lemmas (cosmetic) | verbatim |
| BLS l.130 `inclHFin_mem_besselH` | no | inclHFin unchanged | verbatim |
| BLS l.158 `classBasis` | yes | classBasis′ = classBasis · t = t · classBasis | yes |
| BLS l.206-215 `simpleRootSum_adelicToFin` | yes | τ⁻¹ (F24 §2) [R] | yes |
| Climbing l.358-372 `inclHFin_sub_one_eq` | no | one extra t-commute step in h_conj | verbatim |
| Terms l.429-436 `classCoord_conj_splitGram` | no | t is J-unitary | verbatim |
| Terms l.440-447 and l.450-461 (frameImage / frameGram bridge) | yes | frameGram′ = D·Z·D̄ (RB2 §4.1/§5) [R] | yes |
| BorderedDeterminant l.194-198 `classCoord_eq_fromBlocks` | yes | **false as stated**; classCoord′ = t⁻¹ · classCoord; 17 consumers [V grep], handled by RB2 §4.1/§5 and F25 §4 [R] | yes |
| Packing l.216-225 `isIntegral_inl_besselFrame` | yes | γ_ab ∈ 𝔞^{b−a} (F24 P3, F25 §1) [R] | yes |
| CutoffIntegral l.181-189 `exists_classBasis_eq_fromBlocks` | yes | **false as stated** (e-blocks a^w, ā^{−w}); restate per RB2E / F22 corr 5; det factor genIndex(a^w ā^{−w}) = 1; consumers l.222, 381, 485, 491, 496, 568 | yes |
| FillingAdmissible l.70-95 `gradedLatticeBasis` | yes | graded′ = graded · t (RP-ROUTE-B row 14 / R1, F23) [R]; t commutes with the scalar and the middle-block factor | yes |

Notes on the table:
- **BorderedDeterminant consumers [V grep]:** BorderedDeterminant 215, 302; Cut 96; FrameParts 270, 301, 321; FramesOverLattice 189, 246; Gain 595; LinkLattice 192, 722; LinkVectors 183; ReducedPoints 168, 281, 366; SquareExpansion 173.
- **CutoffIntegral, free blocks:** the per-row free blocks pick up powers of N𝔞, which the Λ_gen redefinition absorbs (RP-ROUTE-B I1) [R].

### 2.3 Not re-read this session

The following rest on notes, not on code read here:
- the 17 consumers of `classCoord_eq_fromBlocks`;
- the proof bodies of the CutoffIntegral consumers;
- F15's twisted GlobalSieve body;
- F22's r_gen definitions.

RB2E §4.7 lists the calc chains in Cut, Gain, LinkLattice, LinkVectors and BorderedDeterminant
that it read only at the statement level.

---

## Corrections after Fable review (F29)

Written 2026-11-28, 8:55 pm EST. Answers F27-REVIEW-FABLE.md (FIXABLE, no GAP). Paper-level only;
nothing was built or run. Source re-read this pass [V]: GlobalToLocal l.80-162, 237-269, 453-481,
840-940; SiegelTopBound l.537-698, 706-966; EnergyEstimate l.137-143, 357-407, 462-615;
BesselLevelStructure l.60-170; Unfolding/Setup l.315-383, 540-594; FillingLevel l.100-136;
PoincareSeries l.60-86; FillingAdmissible l.56-136; SpanningTheorem l.111-365; ShortAndEnough
(whole); ArchimedeanSize l.470-563; LongForms l.1-101; Climbing l.385-409; Box l.72-94;
GluedLevel l.95-115.

**Verdicts: X1 FIXABLE, closed (one extra fix found, F29.0). X2 FIXABLE, closed. X3 CLOSED: no
bound that Theorem C uses changes; F19 needs no edit. Overall: no GAP; F27 stands with the
corrections below.**

Notation added here:
- α : ℕ → (𝔸f E)ˣ, α_a = (aā)^{w_a} for a < ϱ and α_a = 1 for a ≥ ϱ (`S.headTwist`).
- α_T := Units.map (evalPlaces T) ∘ α.
- translate′ := `S.translateByClassReps` once `S.latticeBasis` (Setup l.329) is LB′ = LB·t and
  `toLatticeBasis` (l.333) is `U.conj S.latticeBasis` (N-F19-2). By BLS l.158-170 this gives
  classBasis′ = classBasis·t, so **translate′ c c' g = t⁻¹ · translate c c' g · t**.
- fs′ = literal `frameScaleSq` (built from realM′ = ν·κ_gen), fs′_{v,a} = ν^{2w_a}·fs_gen,v,a with
  ν^{2f} = A. r_gen := `normalizingConst` evaluated at fs_gen (F22 §3a-c).
- **(Hα)** := `Fact ((α a)⁻¹ ∈ integralOff T)` for all a, i.e. supp 𝔞 ∪ conj ⊆ T.

### F29.0 New: (Hα) is a hypothesis, and where it comes from

F27 §1.3 item 2 calls l.244-257 and l.262-269 "verbatim, one extra rewrite". That is wrong in one
respect, which the review also missed. After the twisted l.152, `big_cell_factors_mem_intGL`
(l.254) and `weylOn_mem_intGL` (l.267) need (α_a p_a)^{±1} ∈ integralOff T. α_a is integral
(𝔞 integral), but α_a⁻¹ is integral off T only if supp 𝔞 ⊆ T. Nothing in the statements of
l.244 or l.262 gives that, because T is arbitrary there. So **l.244, l.262 and l.845 each gain the
instance argument (Hα)**; their explicit statements are otherwise unchanged. (Hα) is threaded
through l.922, l.551 and l.637 in the same way.

Supply. Every caller that holds hT_basis can derive (Hα) in one line:
- LB′⁻¹ = t⁻¹·LB⁻¹, and LB is the identity on e, e* (Bessel/Basic l.640-658).
- So the (e_a, e_a) entry of LB′⁻¹ is a^{−w_a}, with w_a ≥ 1.
- hT_basis′ makes it integral off T. Since a is integral, a is a unit off T, and ā is as well
  because T is star-stable. That is (Hα).

hT_basis is held by SiegelTopBound l.846 and EnergyEstimate l.479 and l.561. It is produced by
`exists_places_integralOff` (FillingLevel l.117), applied to LB′. So (Hα) is a consequence of
choosing T for LB′, not an extra assumption (this matches the review's remark under 1(d)).

### X1. The eight statements that change

**Citation fixes.**
- `classRep` is Unfolding/Setup l.373 (`S.inclHFin c.out`), not BesselLevelStructure l.158;
  that line is `classBasis`.
- F27 §1.1: the change is in the *proof of l.244-257*, through the twisted l.152. l.867 is textually
  verbatim. Add (Hα) per F29.0.

**1. GlobalToLocal l.152-162 `translateByClassReps_weylElem_mul`.**
- Twisted statement:
  translate′ c c' (w_p σ) = weylElem ϱ (α · (Units.map (algebraMap E (𝔸f E)) ∘ p)) · translate′ c c' σ.
- Proof: translate′(w_p σ) = t⁻¹·translate(w_p σ)·t. The source lemma gives
  w_{p}·translate σ; then t⁻¹ w_p t = w_{αp} (§1.2). Regroup:
  (t⁻¹ w_p t)(t⁻¹ translate(σ) t) = w_{αp}·translate′σ.
- Lean: keep the source `simp` for the untwisted step and add one lemma `torus_conj_weylElem`.

**2. GlobalToLocal l.468-480 `toPlaces_translateByClassReps_weylElem_mul`.**
- Twisted statement: toPlaces T (translate′ c c' (w_p σ)) =
  weylElem ϱ (α_T · (Units.map (ratToPlaces T) ∘ p)) · toPlaces T (translate′ c c' σ).
- Proof: item 1 then `map_mul`. evalPlaces T is a ring hom commuting with star and inverses, so
  it maps weylElem(α·p) entrywise to weylElem(α_T·q). Keep the `set q` device, with
  q′ := α_T · q, so that simp does not unfold the units.
- (Hα) is not needed here: the identity holds for any T.

**3. GlobalToLocal l.922-940 `scaledOrbitalIntegral_smul_eq_cosetAmplitude`.**
- Twisted statement: as the source, plus (Hα), with `let q := α_T * (Units.map (ratToPlaces T) ∘ p)`.
  Then F.scaledOrbitalIntegral Z q (toPlaces T (translate′ c c' σ))⁻¹ (a,b) • ∫(γ) =
  (F.headDensity ϱ q 1).toReal • vol K(M) • cosetAmplitude side c k̄ c' γ.
- Proof: the same `rw` chain, with item 2 in place of l.468.
  - `besselOrbitalIntegral_besselVector_apply Z _ hab` is generic in the heads.
  - l.845 is called with hp, h_off and (Hα).
- The orbital integral at ∞ keeps the rational γ = w_p σ, since t is purely finite.

**4. SiegelTopBound l.551-615 `sum_sq_norm_sum_cosetAmplitude_le_headSumNormSq`.**
- Twisted statement: add (Hα), and replace `Units.map (ratToPlaces T) ∘ a p` by
  ω′ p := α_T * (Units.map (ratToPlaces T) ∘ a p) in two places:
  - h_weight: ρ p · headDensity(ω′ p) = w;
  - the `headSumNormSq Z R ω′ (toPlaces T (translate′ c c' γ))⁻¹` of the conclusion.
- R (the Gram matrix at ∞) is unchanged.
- Proof: v at l.579-581 uses ω′. h_tensor (l.593-596) calls item 3, with
  `isIntegralOff_weylElem_mul` (twisted, with (Hα)) for h_off. The rest is verbatim: the A-cosets,
  h_distinct and `headSumNormSq_eq_sum` are head-generic.

**5. SiegelTopBound l.637-698 `mul_sum_norm_sum_cosetAmplitude_sq_le_fiberPairing`.**
- Twisted statement: add (Hα); `let ω p := α_T * (Units.map (ratToPlaces T) ∘ a p)`, and the
  same ω′ in h_weight.
- Proof is verbatim:
  - h_point and h_sep use `translateByClassReps_mem_floorGroup` (still true: t⁻¹Xt fixes e, e*)
    and the class/X₀/t separation lemma;
  - `sum_headSumNormSq_le_fiberPairing` is generic in ω;
  - l.695 calls item 4.

**6. SiegelTopBound l.846-966 `sum_mul_norm_sum_cosetAmplitude_sq_le_lastEntryDensity`.**
- Twisted statement: h_weight with headDensity(ω′ p) = r·√G, and the conclusion's
  `lastEntryDensity (piNAt T) Z (ω′ p) (ω′ q)`. hT_basis is verbatim text, now about LB′. r stays
  a free variable.
- Proof changes:
  - (a) l.879: `let ω := ω′`.
  - (b) New first lines. (Hα) from hT_basis (F29.0). Then **the missing line:**
    `have hT_basis₀ : besselLatticeBasis 𝔰 S.piN ∈ intGL _ (integralOff T) := LB′·t⁻¹`, using
    `mul_mem hT_basis (inv_mem ht)`, where ht : t ∈ intGL(integralOff T) comes from (Hα).
  - (c) l.893-894: x_int calls `x₀Part_mem_integralOff hT_basis₀`. The statement of that lemma
    (l.818) is unchanged. Its l.827 `inv_mem hT_basis` must see the *untwisted* LB, because
    `vectorOfLastEntry` (StandardLevel l.61-97) contains the literal `besselLatticeBasis` and
    the column is middle-supported, so t⁻¹ acts trivially on it.
  - (d) l.938: ω′ p ϱ = ω p ϱ because α_ϱ = 1. So `simp [ω, h_last, headTwist_rho]`.
  - (e) l.934 calls item 5 with (Hα).

**7. EnergyEstimate l.368-407 `gramScalar_mul_headDensity`.**
- Twisted statement: add (Hα), with x v a = unitOrOne(fs′_{v,a} · Φ_v(padTuple p t a)) (literal,
  as in the source). Then

  (∏_v √c_G · √(|x_ϱ|²−1)^{k−1}/|I_v| · ∏_{a<ϱ} |x_a|^{d_a}) ·
  headDensity(α_T · Units.map(ratToPlaces T) ∘ padTuple p t) = **S.normalizingConst kPred** · √G,

  with d_a = k+1+2(ϱ−(a+1)) = k−1+2w_a, and `normalizingConst` redefined as r_gen.
- **Why the A-power cancels.** Write the exponent bookkeeping as Σ := Σ_{a<ϱ} w_a d_a.
  - Infinite side: |x_a| = fs′_{v,a}|Φ_v p_a|, and fs′ = ν^{2w_a}fs_gen with ν uniform in v. So
    ∏_v ∏_a fs′^{d_a} = ν^{2fΣ}·∏_v∏_a fs_gen^{d_a} = **A^{+Σ}**·(gen product).
  - Finite side: headDensity(αy) = ∏_a (modulus(α_a p_a)^{1/2})^{d_a}. modulus is multiplicative
    at T. Under (Hα), the T-component of α_a carries all of 𝔞, so
    modulus(α_a)^{1/2} = genIndex(α_a)^{−1/2} = A^{−w_a} (l.503: modulus = genIndex⁻¹). So
    headDensity(αy) = **A^{−Σ}**·headDensity(y).
  - The rational part is exactly the source `h_product` (l.389-392): it cancels ∏_v|Φ_v p_a|^{d_a}.
  - The a = ϱ factor has w_ϱ = 0, α_ϱ = 1 and fs_{v,ϱ} = 1/N, so it is unchanged.
  - The remaining constant is ∏_v √c_G ∏_a fs_gen^{kPred+2·a.rev}/|BesselCoord| with
    a.rev = w_a, which is r_gen by definition. The exponents match because d_a = kPred + 2·a.rev.
- So A^{+Σ}·A^{−Σ} = 1 identically. This is an equality, with nothing left over in k.
- Proof: the source simp (l.403-407) plus two rewrites, `frameScaleSq_eq_nu_pow_mul_gen` and
  `modulus_headTwist_rpow_half`.
- If normalizingConst were left literal (r(fs′) = A^{Σ}r_gen), the statement would be false by
  A^{Σ}. This is the trap the review flags.

**8. EnergyEstimate l.479-548 `mul_sum_norm_sum_cosetAmplitude_sq_le`.**
- Twisted statement: r := S.normalizingConst kPred (= r_gen), x literal, and
  y p t := α_T * (Units.map (ratToPlaces T) ∘ padTuple p t) in the conclusion's
  lastEntryDensity. hT_basis is verbatim text, about LB′.
- Proof:
  - derive (Hα) from hT_basis;
  - h_weight (l.519-522) is item 7;
  - h_head is verbatim (rational);
  - l.541-544 calls item 6, with `fun p ↦ by simp [padTuple, headTwist_rho]` for h_last.
- The caller `sum_norm_sum_cosetAmplitude_sq_le` (l.561-615) is text-verbatim:
  - its local y (l.592) becomes the y′ above;
  - h_sieve needs F15's α-twisted `S.sieve` with ∏P′ = r_gen²·w_gen;
  - l.614 uses normalizingConst_sq_pos at gen;
  - l.615 uses `sieve_constant_le` at gen (F22, plus F22-REVIEW F1).
  - Its RHS `unipotentCovolume²` now means (C/Λ_gen)².

The CLOSED verdict of Part 1 now rests on §1.6 conditions 1-4, items 1-8 above, and F29.0.

### X2. The `S.latticeBasis` sites

Classification. **V** = statement verbatim (text unchanged, meaning now LB′); **E** = restated by
an earlier note; **N** = new here.

| Site [V] | Class | Port |
|---|---|---|
| BLS l.101-111 `toLatticeBasis_mem_besselU` | V; proof +1 lemma | aesop must show LB′ = LB·t and LB′⁻¹ = t⁻¹LB⁻¹ are block-triangular for `level`. New lemma: t is diagonal, so `BlockTriangular.mul` with the source facts for LB. `conj_mem_unitriangular` needs only block-triangularity: (B⁻¹)_ii·1·B_ii = 1. |
| BLS l.136-144 `range_inclHFin` | V; proof restructured (below) | — |
| BLS l.158-163 `classBasis`, `classBasis_eq_latticeBasis_mul_classRep` | V | The definition already says `S.latticeBasis`, so classBasis′ = h·LB·t automatically. The proof is `simp [classBasis, classRep, inclHFin, toLatticeBasis]`, valid once toLatticeBasis is `U.conj S.latticeBasis` (N-F19-2). |
| Setup l.555-558 `coe_ratToFin` | V (depends on E: N-F19-2) | Stays `rfl` iff toLatticeBasis is defined through `S.latticeBasis`. If it keeps the literal `besselLatticeBasis` (l.334), rfl fails; that is exactly N-F19-2's warning. |
| Setup l.569-594 `finite_classUnipotent_inter_compact` (l.575/579) | V | `MulAut.conj (LB′·h_c)` recovers u from k = h_c⁻¹ LB′⁻¹ u LB′ h_c for any invertible LB′. `isCompact_intGL` and `finite_setOf_toAdele_mem` are basis-free. h_entry is the same simp via coe_ratToFin. |
| FillingLevel l.117-136 `exists_places_integralOff` | V | `eventually_mem_integralOff` is applied to the finitely many entries of LB′ and LB′⁻¹. Proof verbatim. It is the source of (Hα) (F29.0): the T it returns contains supp 𝔞. |
| PoincareSeries l.82-84 `Fits.exists_point_eq` | E | The text is the same, but it now demands V.xFin = u·h_η·LB·t·k. It is discharged by `filling_fits′` with gradedLatticeBasis·t (RP-ROUTE-B row 14; F17 (b) B.4; F19 §2 (S2)). The h_lat identity (FillingAdmissible l.69-95; it says `D.filling.latticeBasis` at l.73/78) is right-multiplied by t, since t commutes with the scalar and middle-block factors. |
| hT_basis at EnergyEstimate l.491, 572; SiegelTopBound l.818, 847 | V | Text unchanged; about LB′. Consumers derive (Hα) and hT_basis₀ (X1 item 6(b)). l.818 itself is V, called with hT_basis₀. |
| GlobalToLocal l.112 (inside l.103's proof) | already in F27 table | LB′⁻¹ = t⁻¹LB⁻¹ acting on a middle-supported vector. |

No site is N. Every V row is checked against the source line above. The E row rests on F17 (b) B.4
[R], which was not re-read here.

**`range_inclHFin` restructure (BLS l.136-144).** The statement is unchanged. The source proof
`mul_mem (mul_mem _ hx.out) <;> aesop` needs LB, LB⁻¹ ∈ agreeWithOneOn. LB′ is not in it
(t ≠ 1 on e, e*). New proof:
1. **Conjugate by t first.** For x ∈ besselH, x commutes with t:
   - its e_a, e*_a, z columns are standard by definition;
   - its e_a and e*_a rows are standard too, because x preserves h and fixes e*_a and e_a. Then
     h(e*_a, xv) = h(e*_a, v) reads off the e_a-coordinate, and likewise for e*_a;
   - so x = diag(1 on e, e*; M) and t is scalar on each e_a, e*_a.
   Hence toLatticeBasis′.symm x = LB·(t x t⁻¹)·LB⁻¹ = LB·x·LB⁻¹ = toLatticeBasis₀.symm x. This is
   one lemma, `toLatticeBasis'_symm_eq_of_mem_besselH`.
   - Fallback if the row argument is awkward in Lean: diagonal conjugation scales entry (i,j) by
     t_i t_j⁻¹, so it preserves every `agreeWithOneOn` condition. Then t x t⁻¹ ∈ besselH, and
     the same proof runs on t x t⁻¹.
2. Run the source argument on LB:
   - h_mem: LB x LB⁻¹ ∈ besselH, by the source `mul_mem … <;> aesop`;
   - `exists_eq_toBesselH` gives k with LB x LB⁻¹ = toBesselH k (its second hypothesis
     `piN_mul_star` is unchanged).
3. Close: inclHFin′ k = t⁻¹·LB⁻¹·toBesselH k·LB·t = t⁻¹ x t = x, so x is in the range. This uses
   `S.toLatticeBasis.eq_symm_apply` with step 1.

The same commute lemma gives `inclHFin_mem_besselH` (l.129-131): inclHFin′ = inclHFin as maps,
since LB⁻¹·h·LB is middle-block.

### X3. Theorem C's real dependency cone

Corrected statement, replacing F27 §2.1's "only through" [V for every row below]:

**(a) In Theorem C's own import cone.** LongForms → ArchimedeanSize → FillingAdmissible, and
GluingMaps/RowsFromEigensystems → SpanningTheorem. ShortAndEnough is *not* in it: it is imported
only by MainInequality [V grep].

| Declaration | Use in C | Twist-sensitive value? |
|---|---|---|
| `finrank_targetForms_ne_zero` | GluingMaps l.1087 | only ≠ 0 (F19 §4) |
| `goodProjTranslate` (FillingAdmissible l.132) | LongForms l.92-101; ArchimedeanSize l.480-563 | no. It is \|𝖦\|·e₀∘ρ(s), a definition with no frame. Its lemmas use `lowerChain_principalRep` and `firstBlockLift ∈ stdLevel` on Y_m, Y_m standard, and the chosen places, where t = 1. |
| `decreasingPosition_paramW` | RowsFromEigensystems l.455 | no: parameter arithmetic |
| `isIntMatrix_scaleAt_mul_sub_one_mul_scaleAt` (Climbing l.389) | GluedLevel l.114 | no: generic in p, o, κ |
| `encard_le_of_isIntegral_norm_le` (Box l.77) | ClassCount l.181 | no: generic counting |
| `poincareScale`, `goodPoincare`, `isSpread_goodPoincare` | present in the cone (SpanningTheorem), used by C only through `finrank_targetForms_ne_zero` | see (c) |

**(b) Theorem C's inputs, built in ShortAndEnough and handed over at MainInequality l.104-134.**
- h_indep and h_many come from `enough_forms`. That rests on `isSpread_goodPoincare` (l.421),
  `goodPoincare` (range, l.387) and `sourceFormCoords.nontrivial` (l.414). The bound fed to C is
  (1−4/b²)·d_T.
- h_index is `indexLe_normalizedPoincare`, with δ = #t·dim·2·errorUnit. #t is bounded by the
  isSpread constant.
- h_cov comes from Theorem A(a) (l.254-286), through the seesaw equation (l.217-225) and
  `normSqAt_goodProjTranslate_le`.

**(c) How c_ss and poincareScale are actually spent (source, not docstrings).**
- **c_ss = `seesawConst`** (l.170) is the `choose` of `seesaw_identity`, a unit in ℂˣ (not "a
  positive constant", as the review guessed). It appears only in three places:
  - in `scaledInclusion` (l.175);
  - in the defining equation, where l.225 cancels it exactly (`simp [scaledInclusion, h_eq]`);
  - through nonvanishing in `range_normalizedPoincare` (l.388).
  No inequality contains its value.
- **`poincareScale`** = √(vol J·ν)⁻¹ (SpanningTheorem l.143) never appears in ShortAndEnough
  [V grep]. It occurs only in `scaledPoincare` (l.156). Its value is used exactly once, in
  `hasAmplitudeBlocks_scaledPoincare` (l.168-178). There `petersson_poincare` must produce the
  same ν as `S.unipotentCovolume`. Elsewhere only `poincareScale_pos` / ≠ 0 is used (l.318,
  `comap_scaledPoincare_eq_comap_goodPoincare`).
- Under Route B, ν = `unipotentCovolume` is redefined as C/Λ_gen, which is the true covolume of
  `classUnipotent c` (F10/F2F3 §2, superseding RP-ROUTE-B I3). So:
  - poincareScale′ > 0 holds by the same proof;
  - hasAmplitudeBlocks needs `lintegral_classCutoff_eq_unipotentCovolume′`, which is part of
    F22/RB2E (Theorem B′);
  - the bounds downstream keep their statements: near-isometry 5b⁻⁴ (l.257), the second moment
    (1+9b⁻⁴)·mainSecondMoment (l.270), and isSpread 3/2·(8b²)⁻¹ (l.339).
  - mainSecondMoment = D_X²/(deg·mass) contains no covolume. The ν² on the energy side is matched
    by the EnergyEstimate RHS unipotentCovolume², at gen, through X1 items 7-8.
- **Conclusion.** The Route B / κ_gen change alters no number that Theorem C or its three inputs
  read:
  - h_many and the #t bound are statement-verbatim, conditional on Theorem B′ (F22 + X1);
  - h_cov uses neither c_ss's value nor poincareScale;
  - targetDim > 0 is unchanged.
  F19's verdict and text stand. Its N-F19-1 already routes the ShortAndEnough paths to
  F17/F23/F16. **No F19 edit, no GAP.**
- Still conditional, and not re-derived here: the *existence* of a nonzero c_ss, i.e.
  `seesaw_identity` for the twisted Poincaré map (R1/F23), and F15's twisted sieve body.

---

## Corrections after the F29 review (F29-REVIEW-FABLE.md, adopted)

The review found no GAP. Its two fixes are adopted:

1. **SiegelTopBound l.818.** Its hypothesis is stated on `S.latticeBasis`, which becomes LB′, so it cannot be called with hT_basis₀ and also keep its statement unchanged. Restate l.818 with the literal `besselLatticeBasis 𝔰 S.piN` in its hypothesis. The only caller is the l.846 port, which already holds the untwisted LB = LB′·t⁻¹ (X1 item 6). The line "statement unchanged" in X1 item 6(c) and in the X2 table is withdrawn.
2. **F29.0's caller list.** `exists_amplitudeSum_eq_sum_cosetAmplitude` (GlobalToLocal l.383) calls l.244 at l.437 but does not hold hT_basis. Give l.383 the hypothesis (Hα): α⁻¹ is integral off T. This is a ninth changed signature. Derive (Hα) in EnergyEstimate just after l.641, by F29.0's one-line argument from the a^{−w} entry of LB′⁻¹; the caller at l.659 holds hT_basis. Every other chain was checked to end at a holder of hT_basis.

Nit adopted: in X2 item 4, "iff" becomes "if": definitional equality of toLatticeBasis with `S.latticeBasis` is sufficient.

Not covered by either review, and resting on earlier reviewed notes: F15's twisted sieve body, F22's r_gen, the twisted `seesaw_identity` (F23), and `lowerChain_principalRep`.

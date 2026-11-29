# F10 -- Exact statements for the Theorem B porting chain (II)

Date: 2026-11-28. Paper level only. **Nothing here is Lean-checked.**
Source: public `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`
(read via `gh api`; line numbers refer to that commit).
Answers Codex re-review (docs/peer/CODEX-REREVIEW-2026-11-28.md, UNSURE ABOUT):
"porting list (II) names rows but gives no exact statements".

## Verdict

The composed chain (normalized sieve, then filling estimate, then main inequality) **matches
constant for constant**, but only in the "gen" normalization of F2F3-SIEVE-MARGINS §2:
every κ-dependent quantity is evaluated at κ_gen = M·rd/2π, the covolume is
ν′ = C/Λ_gen, and the A-powers cancel exactly (r′ = r_gen, P′_i = P_gen). See the GAP below.
The mixed normalizations in RP-ROUTE-B (I3) and RB2-SIEVE §1 are off by A^{2E₁} and must not be used.

## Common new data (Route B)

These are fixed by RB1-SEESAW, RB1C, RB1D, RB1G and RB2E.

| symbol | definition | source |
|---|---|---|
| ϖ′ | m√−d, with m = δq′/2 and (ϖ′) = 𝔇·𝔞 | RB1G-DELTA-N, RP-PRINCIPAL-DIFFERENT |
| δ | \|disc H̃(ζ_{q₀′})\|, with rad δ \| q₀ | RB1G-DELTA-N |
| 𝔞 | (√−3)·δ·𝔇_{E/C′}⁻¹; supp 𝔞 = {w\|3} ∪ {w\|δ : v_w(δ) > v_w(𝔇_{E/C′})}; A := N𝔞 | RB1G-DELTA-N |
| τ (= a) | finite idele with τ̄ = τ and τÔ = 𝔞Ô | RB1-SEESAW, RB1D-SCALARS |
| ϖ_loc | ϖ′/τ (local generator seen by the old machinery) | RB1D-SCALARS |
| ν | A^{1/2f} = m√d/rd ≥ 1 | RB1D-SCALARS |
| κ_gen, κ′ | κ_gen = M·rd/2π, κ′ = ν·κ_gen; new admissibility field **1 ≤ κ_gen**; window κ′ ≤ b^23 | RB1D-SCALARS, RB1G-DELTA-N |
| t | diag(a^{ϱ−i} on e_i; 1 on X₀⊕Ez; ā^{−(ϱ−i)} on e*_i) (filling torus) | RB1F-FILLING |
| T_k | string tori on every Y_k: τ^{−n_b} on the first half, τ̄^{−n_b} on the second | RB1C-FRAMES |
| LB′ | besselLatticeBasis · t | RB1F-FILLING |
| c′ | −(jMϖ′)⁻¹, with hc′: v(c′τ) = v(aā) | RB1-SEESAW, CODEX-RB1-REVIEW* |
| D | diag(a^{ϱ−i}); frameGram′ = D·Z·D̄ | RB1C-FRAMES |
| α_i | T-heads a^{2(ϱ−i)}; genIndex(α_i) = A^{2w_i}, where w_i = ϱ−i | RB2-SIEVE §2 |
| E₁, L | E₁ = Σ w_i(k+2w_i), L = Σ w_i(k−1+2w_i), so E₁ = L + Σ w_i | RB2-SIEVE §2, RB2E-COVOLUME |
| r′ | A^{−L}·r(κ′) = headDensity(α)·r(κ′) = r_gen | RB2-SIEVE §2 (gramScalar_mul_headDensity) |
| T | the finite set of sieve places, with T ⊇ supp 𝔞 (forced by hT_basis) | RB2-SIEVE §3 |
| C | (M^{2d+ϱ}/N^k)^f / volÔ^d · \|D_E\|^{ϱ/4}; ϖ-free | RB2E-COVOLUME |
| Λ_gen | frameScaleProd evaluated at κ_gen; Λ(κ′) = A^{E₁}·Λ_gen | RB2E-COVOLUME |
| ν′ | the true covolume: C·A^{E₁}/Λ(κ′) = C/Λ_gen | RB2E-COVOLUME (lintegral_classCutoff_eq_unipotentCovolume) |
| N, p₀, p₁ | from the strengthened window theorem | RB1G-DELTA-N |

---

## (i) Twisted seesaw / period interface

### Source statements

- `New/Spanning/Unfolding/SeesawIdentity.lean` l.624:
  ```
  theorem seesaw_identity {P : Parameters} {D : Data P}
      (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (g : GInf D.E (D.signsY 0)) :
      ∃ c : ℂˣ, ∀ ϑ : D.Twist, ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧
        ∀ φ : D.ramifiedSourceForms,
          lowerChain ϑ (D.poincareAt g t φ) = (c : ℂ) • compositeLift ϑ Ψ φ
  ```
  It is consumed as `seesawConst` (ShortAndEnough l.170) and in `exists_lowerChain_poincare_eq` (l.217).
- `New/Spanning/Unfolding/PoincareSeries.lean` l.82-84, the `Fits.exists_point_eq` field:
  ```
  exists_point_eq : ∃ k : intGL 𝔰.BesselIndex (Ô E),
      (∀ (i : Fin 2) (w : S.chosenPlaces i), intGL.map (reduceAt w) k = 1) ∧
      ∃ u : (𝔸f E)ˣ, V.xFin = u • (toBesselH 𝔰 ↑S.N η).1 * S.latticeBasis * k.1
  ```
- `FillingAdmissible.lean` l.58, `filling_fits`:
  `D.filling.Fits (D.spaceY 0) D.paramW D.columnCount (D.gradingY 0) (scalarFin D.shape.κ (D.latticeScale 0))⁻¹`.
  It is proved from `exists_spaceY_xFin_eq 0` and `h_lat`.
- `PoincareSeries.lean` l.734, `petersson_poincare`:
  ⟨formRep k (P_{c′,i′}), P_{c,i}⟩ = vol(stdPrincipalLevel) · amplitudeSum .full univ c s c′ (i,i′).
- `New/Spanning/Unfolding/SeriesPeriod.lean` l.143, `besselChar_eq_unipotentChar`. It carries the
  hypothesis `hj_genericConst : WeilData.j * Y.genericConst = -(S.M * S.deltaE : E)⁻¹`
  (also l.170, 258, 282).
- `SpanningTheorem.lean` l.143, `poincareScale` = √(vol stdPrincipalLevel · unipotentCovolume)⁻¹;
  l.168, `hasAmplitudeBlocks_scaledPoincare` (through `filling_fits.petersson_poincare`, blocks conj(A/ν)).

### Ported statement (i′)

Hypotheses: Data P with the generator ϖ′ and the idele τ above, the string tori T_k, the filling
torus t, LB′ = besselLatticeBasis·t, and the admissibility field 1 ≤ κ_gen.

1. **seesaw_identity′.** The statement is verbatim, with the conclusion
   ∃ c : ℂˣ, ∀ ϑ, ∃ Ψ, IsChainDatum ϑ Ψ ∧ ∀ φ, lowerChain ϑ (poincareAt′ g t φ) = c • compositeLift ϑ Ψ φ.
   The genericConst hypothesis is replaced by hc′: Y.genericConst′ = c′ = −(jMϖ′)⁻¹, with
   v(c′τ) = v(aā) at every finite v.
2. **besselChar_eq_unipotentChar′.** Replace `hj_genericConst` by j·c′ = −(Mϖ′)⁻¹. The lattice character
   becomes σ_lat = τ⁻¹·σ_std,f, and the self-dual character is selfDualChar′(x) = ψ_f(−xτ/ϖ′).
3. **Fits′.exists_point_eq.** The same statement with S.latticeBasis := LB′, the unit u ∈ (𝔸f E)ˣ absorbing
   τ, and k ∈ intGL with trivial reduction at the chosen places.
4. **filling_fits′.** The same statement, with scalarFin at κ′ (the T_k-twisted xFin).
5. **petersson_poincare′.** Verbatim: vol(stdPrincipalLevel) is unchanged because t is unitary at the
   Bessel places. The amplitudeSum is formed with LB′.
6. **poincareScale′ / hasAmplitudeBlocks′.** These take ν := ν′ = C/Λ_gen (the true covolume, see (ii)).

### Derivation chain

| hypothesis of (i′) | proved by |
|---|---|
| hc′ and the valuation identity v(c′τ) = v(aā) | RB1-SEESAW; CODEX-RB1-REVIEW* (accepted fix) |
| σ_lat = τ⁻¹σ_std,f; selfDualChar′ | RB1D-SCALARS |
| T_k frames; frameGram′ = D Z D̄ | RB1C-FRAMES |
| residual / IsChainDatum survives the twist | RB1E-RESIDUAL |
| exists_spaceY_xFin_eq′, h_lat′ ⇒ filling_fits′ (needs R-a/R-b restatements SpansLattice′, exists_spaceY_xFin_eq′) | RB1F-FILLING |
| ϖ′, δ, 𝔞, window κ′ ≤ b^23, 1 ≤ κ_gen | RB1G-DELTA-N, RP-PRINCIPAL-DIFFERENT |
| c (seesawConst) is absorbed by scaledInclusion / invGainFactor | ShortAndEnough l.170-217 (unchanged); no constant crosses to (ii) |

---

## (ii) Normalized sieve and remaining-terms estimate

### Source statements (`New/Spanning/...`)

- `EnergyEstimate.lean` l.150, `prod_poissonConst_eq`:
  ∏_{i<n} poissonConst i = normalizingConst kPred² · (volÔ^n·(dim/frameScaleProd)²/openCellConst^f).
- `EnergyEstimate.lean` l.183, `scaledSiegelConst_mul_decayConst_le`:
  … ≤ b^{n⁹f}·(dim·identitySecondMoment·unipotentCovolume²). It uses prod_abs_realM via h_kappa,
  Q = M s²/2π, and hQ from `one_le_abs_realM`.
- `EnergyEstimate.lean` l.273, `sieve_constant_le` (hk : k = kPred+1, numSieved ≤ f):
  ```
  (1 + b⁻¹^6) * scaledSiegelConst * ((∏ i ∈ range n, poissonConst i) *
    ((∏ v, (1 + b⁻¹^10)/deg v) * ((1 + b⁻¹^6)/(b^(6k))^numSieved) + b^(2403 n⁹ f) * decayConst))
  ≤ normalizingConst kPred ^ 2 * ((1 + (b^4)⁻¹) * (b^(6k))⁻¹^numSieved * mainSecondMoment * unipotentCovolume^2)
  ```
  Its `h_const` step uses `IsAdmissible.scaledSiegelConst_le`.
- `EnergyEstimate.lean` l.479, `IsFillingData.mul_sum_norm_sum_cosetAmplitude_sq_le` (h_siegel):
  r²·Σ‖Σ_p cosetAmplitude‖² ≤ (1+b⁻⁶)·scaledSiegelConst·topSum. Hypotheses: hT_basis, hT_N, h_off.
- `EnergyEstimate.lean` l.561, `sum_norm_sum_cosetAmplitude_sq_le`: combines h_siegel, `S.sieve` and
  sieve_constant_le.
- `EnergyEstimate.lean` l.631, `linkSecondMoment_isOpenElement_le`:
  ```
  linkSecondMoment {γ | S.termDisc γ ≠ 0} {s | s ∈ S.fixer Sg D ∧ S.IsOpenElement s} ≤
    .ofReal ((1 + (b^4)⁻¹) * (b^(6k))⁻¹^#Sg * mainSecondMoment * unipotentCovolume^2)
  ```
  T comes from `exists_places_integralOff S.entrySet`.
- `Sum.lean` l.682, `secondMoment_remainingTerms_le` (hw; h_linkMoment ≤ ofReal(w·ν²)):
  secondMoment(amplitudeSum .cut remainingTerms) Ω ≤ w + identitySecondMoment/b^{kf}.
- `Sum.lean` l.759, `linkSecondMoment_le_of_le_meetNorm`: ≤ ofReal((b^{2f}/z)^k·mSM·ν²).
- Setup definitions (`Setup.lean`):
  - realM l.223 = (M·Φ_v ϖ/(2πi)).re;
  - frameScaleSq l.250 = realM^{2(ϱ−a)}/N;
  - frameScaleProd l.254;
  - unipotentCovolume l.260 = (M^{2d+ϱ}/N^k)^f/volÔ^d·√√|disc|^ϱ/frameScaleProd;
  - mainSecondMoment l.477;
  - scaledSiegelConst l.486 (ϖ-free).
  - IsAdmissible l.501, field `scaledSiegelConst_le`:
    scaledSiegelConst ≤ (1+b⁻¹^9)·mSM·besselDegree·openCellConst^f/volÔ^n·(unipotentCovolume·frameScaleProd/card BesselCoord)².
- `GlobalSieve.lean`: poissonConst l.531 = volÔ/∏_v frameScaleSq v a²; decayConst l.800 =
  ∏_v scaledVolumeRatio·(|realM v|^{2ϱ+1}/(MN))^{k−n⁷}; boundsDecay_prod l.835-866.
- `FillingAdmissible.lean` l.539 (scaledSiegelConst_le instance) with h_covolume l.560:
  unipotentCovolume·frameScaleProd = unipotentOrder/(N^k)^f/volÔ^{ϱ(ϱ+k)}·√√|disc|^ϱ (ϖ-free);
  h_kappa (l.743-785): |realM v| = M·v(ϖ)/2π.

### Ported statement (ii′), gen form

Hypotheses: (i′) together with these redefinitions.
- realM_gen v := κ_gen (the same value at every place).
- frameScaleSq_gen and frameScaleProd_gen := Λ_gen.
- **unipotentCovolume′ := C/Λ_gen = ν′.** This equals the literal definition with realM′ multiplied by
  N𝔞^{E₁}.
- poissonConst′_i := genIndex(α_i)·volÔ/∏_v fs′_v² = P_gen,i.
- decayConst′ := decayConst_gen via the G1 split. BoundsDecay′ carries a flag ε ∈ {0,1}, the hypothesis
  ‖c_v‖⁻¹ ≤ ν^ε κ_gen/M, and the T-frequency twisted by a^{−(2w+ε)}. The factor √genIndex^K = A^{−eK/2}
  cancels ν^{feK} from x′ = ν^e·x_gen. The upper bound is |x′| ≤ (νκ_gen)^{2ϱ+1}/(MN) ≤ (b^23)^{2ϱ+1}.
- Sieve density r′ = r_gen. The T-local data are termDiscNorm′ = N𝔞^{ϱ(ϱ+1)}·termDiscNorm (G2), with
  minorNorm′, IsLatticeTranslate′, volume D ≥ N𝔞^{kΣ}, and the ν^{−w} sharpening.

Conclusions:
1. prod_poissonConst_eq′: ∏ P′_i = normalizingConst kPred² · volÔ^n(dim/Λ_gen)²/c_G^f. The statement is
   verbatim in the gen quantities.
2. scaledSiegelConst_le′: scaledSiegelConst ≤ (1+b⁻⁹)·mSM·besselDegree·c_G^f/volÔ^n·(ν′Λ_gen/card BesselCoord)².
   This is verbatim, because ν′Λ_gen = C (h_covolume is unchanged).
3. scaledSiegelConst_mul_decayConst_le′: … ≤ b^{n⁹f}·dim·identitySecondMoment·ν′². The hypothesis hQ needs
   1 ≤ κ_gen; prod_abs_realM is trivial.
4. sieve_constant_le′: the l.273 statement verbatim, with unipotentCovolume := ν′.
5. linkSecondMoment_isOpenElement_le′: ≤ ofReal((1+b⁻⁴)·b^{−6k#Sg}·mSM·ν′²), with T ⊇ supp 𝔞.
6. secondMoment_remainingTerms_le′ / linkSecondMoment_le_of_le_meetNorm′: verbatim with ν := ν′.

### Derivation chain

| hypothesis of (ii′) | proved by |
|---|---|
| r′ = headDensity(α)·r(κ′) = r_gen (gramScalar_mul_headDensity) | RB2-SIEVE §2 |
| P′_i = P_gen,i; genIndex(α_i) = A^{2w_i} | RB2-SIEVE §2 |
| Λ(κ′) = A^{E₁}Λ_gen; cov′ = C/Λ_gen exact (lintegral_classCutoff_eq_unipotentCovolume) | RB2E-COVOLUME |
| hT_basis ⇒ T ⊇ supp 𝔞; T-local sieve with termDiscNorm′, minorNorm′, IsLatticeTranslate′, vol D ≥ N𝔞^{kΣ}, ν^{−w} sharpening | RB2-SIEVE §3-6 |
| G1 decay split (ε flag, A^{−eK/2} cancels ν^{feK}); upper bound ≤ (b^23)^{2ϱ+1} | F2F3-SIEVE-MARGINS §2 (G1) |
| G2 termDiscNorm′ = N𝔞^{ϱ(ϱ+1)}·termDiscNorm; margins b^{2403n⁹f} absorb it | F2F3-SIEVE-MARGINS (G2), RB2-SIEVE §4 |
| 1 ≤ κ_gen; κ′ ≤ b^23 | RB1D-SCALARS, RB1G-DELTA-N |

---

## (iii) Main inequality for the new Data

### Source statements

- `New/Reduction/MainInequality.lean` l.87:
  ```
  theorem star_inequality {P : Parameters} (D : Data P) :
      D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  ```
  Inputs:
  - `D.enough_forms` (ShortAndEnough l.448, Theorem B): 0 < targetDim ∧ ∃ t, #t·finrank src ≤ 5·d_T·log(1+2b²)
    ∧ (1−4/b²)·d_T ≤ finrank ⨆ range normalizedPoincare;
  - `span_short_integralRamified_eq_top` (l.254), with bound exp(mainAmount − m·totalRemainder + f·a·log⁴ b);
  - `indexLe_normalizedPoincare` (l.373);
  - `integral_forms_long`.
  The docstring says the excesses a·log(κ̄·M·rd_E/2π) cancel against a·log N.
- The path between (ii) and (iii):
  - `SquareExpansion.lean` l.559, `sqrt_secondMoment_compl_besselS_le`;
  - `MomentBounds.lean` l.264, `secondMoment_fixer_isOpenElement_le` (≤ (1+4b⁻⁴)·b^{−6k#}·mSM);
  - `MomentBounds.lean` l.441, `sum_secondMoment_le`;
  - `Moments.lean` l.567, `HasAmplitudeBlocks.sum_hilbertSchmidtNorm_sq_le` (Σ‖P_s‖² ≤ (1+9/b⁴)·mSM);
  - `SpanningTheorem.lean` l.270, then `isSpread_goodPoincare` l.339, then enough_forms.

### Ported statement (iii′)

For the new Data D′, built from (i′) and (ii′) with ϖ′, τ, 𝔞 (N𝔞 = A), D = diag(a^{ϱ−i}), r′ = A^{−L}r,
1 ≤ κ_gen and δ as above, and with N, p₀, p₁ from the strengthened window theorem:

  **D′.m · D′.totalRemainder ≤ D′.f · D′.a · D′.logB⁵**,

with the same m, f, a, logB and the same Theorem B conclusion `enough_forms′`. The rd_E cancellation
inside it uses logLevelMin = log(M·rd/2π) = log κ_gen. This matches the window theorem, where N is
chosen against M·rd/2π = κ_gen.

### Derivation chain

| hypothesis of (iii′) | proved by |
|---|---|
| HasAmplitudeBlocks′ with ν′ (from (i′).6) | RB1F-FILLING plus (ii′) |
| Σ‖P_s‖² ≤ (1+9/b⁴)·mSM: mSM, identitySecondMoment, besselDegree and mass are ϖ-free | (ii′).5-6, then Moments l.567 verbatim |
| enough_forms′ ⇒ span/index/integral inputs | ShortAndEnough verbatim |
| N window against κ_gen; rd_E excess cancellation | RB1G-DELTA-N (strengthened window) |

---

## Composed check: sieve, then filling estimate, then main inequality

All quantities are in the gen form.

1. **Sieve.** Start from h_siegel′ (EnergyEstimate l.479): r′²·Σ‖Σ_p amp‖² ≤ (1+b⁻⁶)·sSC·topSum′.
   S.sieve′ bounds topSum′ by ∏P′_i·[main + b^{2403n⁹f}·decayConst′]. Since r′ = r_gen and
   ∏P′ = ∏P_gen = r_gen²·w_gen with w_gen = volÔ^n(dim/Λ_gen)²/c_G^f, the factor r′² cancels exactly.
   **Matches.**
2. **Filling estimate (h_const).** sSC·w_gen ≤ (1+b⁻⁹)·mSM·deg·(ν′Λ_gen/card)²·c_G^f/volÔ^n·volÔ^n(dim/Λ_gen)²/c_G^f
   = (1+b⁻⁹)·mSM·deg·ν′²·(dim/card)². The Λ_gen² cancels against Λ_gen⁻². ν′Λ_gen = C comes from
   h_covolume, unchanged. **Matches.**
3. **Error term.** sSC·decayConst′ ≤ b^{n⁹f}·dim·iSM·ν′² (l.183). The hypothesis hQ uses 1 ≤ κ_gen, and h_exp
   is unchanged. Exponent bookkeeping: 2Σw_i + 2L = 2E₁, so the A-powers from frameScaleSq(κ′) and the heads
   cancel. **Matches.**
4. **Output.** sieve_constant_le′ gives Σ‖amp‖² ≤ (1+b⁻⁴)·b^{−6k#}·mSM·ν′².
5. **Covolume consistency.** The same ν′ (the true covolume, exact by RB2E) appears in:
   - secondMoment normalization;
   - remaining terms (ν² in Sum l.682/759);
   - HasAmplitudeBlocks blocks conj(A/ν);
   - poincareScale.
   vol(stdPrincipalLevel) is unchanged. **Matches.**
6. **Downstream.** (1+9b⁻⁴)·mSM, then SpanningTheorem, isSpread_goodPoincare, enough_forms and star_inequality.
   All of these are ϖ-free, so they hold verbatim. The window uses κ_gen = M·rd/2π, and so does the main
   inequality's rd_E cancellation. **Matches.**

## GAPs and conditions

- **GAP (normalization; resolved only by the choice above).** RP-ROUTE-B (I3) states scaledSiegelConst_le
  "a fortiori with N𝔞^{2E₁}". RB2-SIEVE §1 has a main-term paragraph that keeps decayConst at κ′ unchanged in
  boundsDecay_prod. Both mix Λ(κ′) with ν_gen. Either one puts the chain off by A^{2E₁}, a k-th-power loss
  that breaks the margin. **Those two passages are superseded by this file and F2F3-SIEVE-MARGINS §2.**
- **Condition (definition).** unipotentCovolume must be redefined as C/Λ_gen, equivalently the literal
  definition multiplied by N𝔞^{E₁}. Substituting realM′ into Setup l.260 literally gives ν off by A^{−E₁}.
- **Open, not re-verified (not gaps):**
  - RB2E items 2-3: jacobi_perp_discriminant body; cosetAmplitude_eq_kloostermanSum_smul.
  - The T-local sieve body (GlobalSieve `S.sieve`) was not re-read line by line.
  - The R-a/R-b restatements (SpansLattice′, exists_spaceY_xFin_eq′) are assumed.
  - petersson_poincare′ is accepted from the statement (l.734), not re-derived.

## What was read

- grh-lean @72fead1:
  - `New/Reduction/MainInequality.lean`;
  - `New/Reduction/ShortAndEnough.lean`;
  - `New/Spanning/Unfolding/{SeesawIdentity,PoincareSeries,SeriesPeriod}.lean`;
  - `New/Spanning/SecondMoment/{SpanningTheorem,Moments,MomentBounds,SquareExpansion}.lean`;
  - `New/Spanning/Sieve/{EnergyEstimate,GlobalSieve,Sum,Setup}.lean`;
  - `FillingAdmissible.lean`.
- Method files:
  - RB1-SEESAW, RB1C, RB1D, RB1E, RB1F, RB1G, CODEX-RB1-REVIEW*;
  - RB2-SIEVE, RB2E-COVOLUME, F2F3-SIEVE-MARGINS;
  - RP-ROUTE-B, RP-PRINCIPAL-DIFFERENT.

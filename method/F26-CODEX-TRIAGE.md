# F26: triage of the five Codex hostile reviews (F15, F16, F18, F19, F20) against the current notes

Written 2026-11-28 20:30 EST. This is a paper-level triage. Nothing here is Lean-checked.

Source: the read-only clone a local copy @ 72fead102f66. It was read and
grepped only, never run. Paths are under `grh/src/New/` unless they start with `Lib/`.

Codex reviewed the **original** notes. Each objection below is checked against the current notes,
including the appended corrections sections and the later notes F21-F24.

Labels:
- **A**: already fixed, or no defect. The table cites the file and section.
- **N**: new; it needs a fix. The fix is written out in the "N fixes" block under each table, as
  text ready to append to the named note.
- **G**: a false step with no repair.

## G (real gaps)

**None.** No objection in the five reviews identifies a false step without a repair. Every N below
is one of three kinds: a wrong citation or statement in a note; an obligation that is known but not
written where it belongs; or a stale status line.

Two Codex objections are themselves wrong against the source. They are marked in the tables and
must not be adopted as written:
- **F16, σ.** The source quantifies over ring *automorphisms* ℂ ≃+* ℂ, not endomorphisms.
- **F20, the factor i.** F20:107 already carries the factor i.

## Counts

| Review | A | N | G |
|---|---|---|---|
| F15 (sieve body) | 14 | 3 | 0 |
| F16 (span / index) | 8 | 9 | 0 |
| F18 (deltaE / LevelIdeles) | 8 | 1 | 0 |
| F19 (Theorem C frames) | 6 | 2 | 0 |
| F20 (minorGauge / orbit) | 7 | 1 | 0 |

---------------------------------------------------------------------------------------------

## 1. CODEX-F15-SIEVE-BODY-REVIEW

| # | Codex objection | Class | Where it stands |
|---|---|---|---|
| 1 | STRONGEST: F21:92 (row 31) prescribes ϖ′ in SiegelTopBound `adelicFrequency`/`localFrequency`. The fix is −ϖ_loc⁻¹ and −ϖ_loc | A | F24 §1a (SiegelTopBound bullet: multiplier −τϖ′⁻¹, inverse −ϖ′τ⁻¹) and F24 §1b row 31. F21's corrections section, bullet 1, points there. Source [V] SiegelTopBound l.67-77 |
| 2 | Fold the character correction into F15 lines 11, 20 and 25 | N | F15 corr. 1 fixes l.25. F24 §1 re-reads l.11. l.20 is not covered. See N-F15-1 |
| 3 | Keep the base measure lemma (GlobalSieve 202-222) and compose it with x_T ↦ α_i x_T. The Haar factor is genIndex(α_i); the dual argument is α_i⁻¹τ_T⁻¹y_T | A | F15 §1.3 rows 199-222 and 408-481; §1.4(i). With ā = a, α_i⁻¹τ⁻¹ = a^{−(2w_i+1)}, which is F15's frequency with e = 2w_i+1 |
| 4 | The generic Poisson theorem does not depend on the different (StrongApproximation 661-692) | A | A confirmation. F15F20-REVIEW §1.5 already calls it ϖ-independent. [V] `IsDualFamily.sum_le_of_fourier` (Lib/Adelic/Adeles/StrongApproximation l.661) is stated with `stdAddChar E` and mentions no ϖ. This closes the unread item in F15 §3 and F22 corr. "Left [R]"; it is recorded in N-F15-2 |
| 5 | SieveSystem 59-85, 147 quantifies over arbitrary heads | A | F15F20-REVIEW §1.5 |
| 6 | The finite instance needs IsFillingData. The remaining caller obligation is the α-head bridge at EnergyEstimate 592-609 (RB2-SIEVE 496-512). The verdict: PAPER.md:32 must not claim closure until it is done | N | F15 §1.7 lists "hJ_T (α-twisted heads)" only generically. F15F20-REVIEW §5 and F22 corr. ("Siegel step in GlobalToLocal with α-heads", [R]) leave it at statement level. No note writes the caller lines. See N-F15-2 |
| 7 | The choice of T is covered by FillingLevel 117-136 | A | F24 §4 (supp 𝔞 ⊆ T derived from hT_basis) |
| 8 | The shifts are 2w_i+1 (620-644) and 2w_i (653-685) | A | F15 §1.3 rows 610-644 and 653-724; F15F20-REVIEW §1.3 |
| 9 | At l.773, split fs′_i = ν^{2w_i}fs_gen before bounding. Then A^{−eK/2}ν^{feK} = 1, and the Poisson constants agree entrywise | A | F15 §0 l.10, §1.4(i)-(ii); F15F20-REVIEW §1.2-1.3 |
| 10 | Head weights and packing (889-1072) follow by rescaling by ν^{2W_j}; the recurrences and the exponent 2403 survive | A | F15 §1.4(iii)-(vi); F15F20-REVIEW §1.1 |
| 11 | Use the F22 generic constants throughout EnergyEstimate, including the callers at F22:265-277 | A | F22 corrections 1-5 (Setup 531-534, EnergyEstimate 153/291, FillingAdmissible 559-570, CutoffIntegral); F24 §5. This supersedes F15 §1.6's "sieve_constant_le verbatim" |
| 12 | The weighted determinant follows from Terms 553-580 | A | F15 §2.2; F15F20-REVIEW §2 |
| 13 | For j ≤ ϱ, K is empty on the rank-j set; the comparison branch applies | A | F15 corr. 3; F20 §2.2; F15F20-REVIEW §3.3 |
| 14 | At the top the weights match | A | F15 §2.4 |
| 15 | F20's covolume input is proved at RB2-SIEVE 514-547 | A | F15 corr. 5 |
| 16 | Correct F15:96's citation to OrbitSize 67-74 | N | [V] `norm_map_termDisc_le` is OrbitSize.lean l.67-74, not Terms. See N-F15-3 |
| 17 | F16 splitting: support over 3δ, rad δ \| q₀, d ≡ −1 mod 4ℓ, d ≡ 7 mod 8, ℓ ≠ N | A | F16 corr. 1; F16-REVIEW §2. The ℓ ≠ N citation is new; it is fixed in the F16 table (N-F16-8) |

### N fixes for F15 (append to F15-SIEVE-BODY.md, "Corrections")

**N-F15-1 (Codex F15 review, change 1).** Correction 1 also governs §0 l.11 and §1.2 l.20.
- Read l.11 as follows. charOnPlaces := ψ_f(−·/ϖ_loc) ∘ adeleOfLocal, with ϖ_loc = ϖ′/a. It is
  self-dual at every place of T. On the T-part, the global character ψ_f(−y/ϖ′) equals
  charOnPlaces(a_T⁻¹y_T). That identity is the Poisson frequency, not the sieve character (F24 §1).
  It needs supp 𝔞 ⊆ T (F24 §4).
- Read l.20's "charOnPlaces′" as the unchanged self-dual charOnPlaces. The twist is carried only by
  the Poisson frequency f′y = ratPoint(2πi/(Φ_vϖ′)/r_v ; a⁻¹y) and by the α-twisted heads.
- In SiegelTopBound l.67-77, `adelicFrequency` uses −ϖ_loc⁻¹ = −τϖ′⁻¹ and `localFrequency` uses
  −ϖ_loc = −ϖ′τ⁻¹ (F24 §1a, row 31).
- The rational Fourier reindexing y ↦ y/ϖ′ (GlobalSieve l.408-481) and the archimedean factor keep
  the global ϖ′ (F24 §2 item 5).

**N-F15-2 (Codex F15 review, change 1 and verdict).** The caller obligation of (a), stated at the
source lines.
- At EnergyEstimate l.590-593 the source defines the local heads as
  `y p t := Units.map (ratToPlaces T) ∘ padTuple (fun a ↦ (p a).val) t`.
- Under Route B they become y′ p t a := α_a · ratToPlaces T (padTuple … t a).
  - α_a = (aā)^{w_a} at T. The sign is forced (corr. 2).
  - α_ϱ = 1, so the last entry t is untouched.
  - The archimedean heads `x v p t` keep the rational p; frameScaleSq changes as in §0 l.10.
- `hG.exists_intermediateGroup_sieveSystem` (FiniteSieveSystem l.280-296) is used verbatim:
  - its character is the self-dual charOnPlaces (corr. 1);
  - `IsFillingData` comes from FillingLevel l.532-552.
- The bridge `h_siegel` (`mul_sum_norm_sum_cosetAmplitude_sq_le`, EnergyEstimate l.597-604) must be
  restated with y′.
  - Its paper statement is RB2-SIEVE.md §6.1 items 11-12 (l.496-512), via t⁻¹w_p t = w_{αp}.
  - That statement rests on `cosetAmplitude_eq_kloostermanSum_smul`, which nobody has read.
  - Until it is line-checked, verdict (a) is conditional on it, and so is PAPER.md l.32's "the
    sieve body is closed on paper". PAPER.md should say so.
- `IsDualFamily.sum_le_of_fourier` (Lib/Adelic/Adeles/StrongApproximation l.661-692) is stated for
  `stdAddChar E` and contains no ϖ, so it leaves the unread list of §3.

**N-F15-3 (Codex F15 review, change 3).** The citation in §2.4 l.96, "Terms norm_map_termDisc_le",
is wrong.
- The lemma is OrbitSize.lean l.67-74: ‖Φ_v termDisc‖ ≤ ‖Φ_v leadingMinor(frameProducts) ⊤‖².
- Its consumer is OrbitSize l.82.
- termDiscNorm itself is Terms l.126.

---------------------------------------------------------------------------------------------

## 2. CODEX-F16-SPAN-INDEX-REVIEW

| # | Codex objection | Class | Where it stands |
|---|---|---|---|
| 1 | STRONGEST, with change 2: F16:120-123 charges the index to ℓ^{g_ℓ}, which can be negative. The proof uses the colength j ≤ err_ℓ·dim SourceForm, sums the error budget and applies `indexLe_card_mul` | N | Not corrected. [V] ShortAndEnough l.74-83, 343-379. See N-F16-1 |
| 2 | F16:35: quantify over all ring endomorphisms σ : ℂ →+* ℂ | N (cosmetic; Codex's wording wrong) | [V] The source is `σ : ℂ ≃+* ℂ` (ShortAndEnough l.255; TwistedLattice l.269). F16's "C ~= C" is the same object written ambiguously. See N-F16-2 |
| 3 | F16:45-46: remove c after `scaledInclusion`; l.217-225 already cancels it | N | [V] l.217-225 has no scalar. See N-F16-3 |
| 4 | Use the existing short-form span and `span_mono` at l.259 | A | F16 corr. 3 |
| 5 | The composite-lift bound, the good-projection bound and the gain cancellation at l.273-286 | A | F16 corr. 2; F16-REVIEW §3 |
| 6 | The source span needs the conductor change at ShortColumns 987-994 (inequality 990-992); F7:146 supplies it with δq₁d | N | [V] ShortColumns l.977-994. F7-PRIMES-CONDUCTOR.md l.146 has the row, but F16 never cites it. See N-F16-4 |
| 7 | The twist test quantifies only over coprime levels (IntegralTargetForms 90-93) | A | F16 corr. 5 |
| 8 | The good projection keeps integrality because its coefficients are algebraic integers and its right translates are integral (ArchimedeanSize 480-517) | N (minor) | F16 §2.3 step 1 names an incomplete mechanism. [V] l.480-517. See N-F16-5 |
| 9 | Y_m is standard globally (Rows 248-270) | A | F16 corr. 2 and 7; F16-REVIEW §1.2(a) |
| 10 | F23 supplies the twisted lattice and the evaluation steps (83-119, 123-197), including v(c′τ) = v(aā) | A | F16 corrections preamble and item 10; F23 §1.2 and §2.1-2.4 |
| 11 | Delete F16:75's claim that the change in c′ is a unit at the support. The seesaw scalar is a different scalar, cancelled by `scaledInclusion` | N | F16 §1.4 Risk 2 is not corrected. See N-F16-6 |
| 12 | The uniform size bound comes from the residue count (SeesawIdentity 634-654) | A | F16-REVIEW §1.2(g) and §3, last bullet (Cut l.212-237, SeesawIdentity l.648-654) |
| 13 | The upper-chain divisibility port uses the existing inputs RB1F 40-69, RB1G 139-150 and F4 116-149; there is no new Route B obligation | N (stale status) | F16 §2.5 item 3 still says "Open, outside F16". See N-F16-7 |
| 14 | Splitting: δ is chosen with rad δ \| q₀, and d ≡ −1 mod 4ℓ, d ≡ 7 mod 8 | A | F16 corr. 1 |
| 15 | `Existence:581` and `FieldsAndPlaces:175` exclude ℓ = N | N | F16 Claim 2 has this only as [R], and so does F16-REVIEW §2. [V] Existence l.581, FieldsAndPlaces l.175. See N-F16-8 |
| 16 | The split-prime branch of LocalDivisibility 419-436 gives zero error and zero gain | A | F16-REVIEW §4b; F16 Claim 2 |
| 17 | Unsure: PAPER.md:33 should qualify paper closure by the named field inputs and the proof corrections | N (PAPER.md, outside the five notes) | See N-F16-9 |

### N fixes for F16 (append to F16-SPAN-INDEX.md, "Corrections", as items 11-18; N-F16-9 goes to PAPER.md)

**N-F16-1 (§2.3 step 3, replaced; Codex F16 strongest objection).**
`indexLe_of_mem_image_normalizedPoincare` (ShortAndEnough l.343-368) works as follows.
1. For ι over l, `exists_colengthDvd_gaugeLe_divisibilityError` (l.74-83) gives a natural number
   j ≤ err_l·dim_ℂ SourceForm and a module S whose colength divides l^j. On S, B_ϑφ has gauge
   ≤ l^{err_l−gain_l} for every ϑ with normQ prime to l.
2. `normalizedPoincare_mem_integralVectors` (l.304-336) sends S to integral vectors. It uses
   g_l = ⌊gain_l − err_l⌋ and v_ι(c_B) = −g_l.
3. `TwistedLattice.indexLe_of_colengthDvd` applies with e(l) = dim SourceForm·err_l.
4. The budget: Σ_l e(l) log l ≤ dim SourceForm·errorUnit (`sum_divisibilityError_mul_log_le`)
   ≤ 2 dim src·errorUnit (`finrank_sourceForm_le_two_mul`).
5. `indexLe_normalizedPoincare` (l.373-379) sums over t with `TwistedLattice.indexLe_card_mul`.

The exponent g_l only normalises the gauge. It is not the colength, and it may be negative.
`log_invGainFactor_le` belongs to span_short (l.286), not to this proof. Under Route B all of this
is X-side and verbatim, given seesaw′ (F23).

**N-F16-2 (§1.1 l.35).**
- Read `(sigma : C ~= C)` as `σ : ℂ ≃+* ℂ`: all ring automorphisms of ℂ, including the
  discontinuous ones (ShortAndEnough l.255; `normSqAt`, TwistedLattice l.269).
- Codex's "ring endomorphisms ℂ →+* ℂ" does not match the source. Do not adopt it.

**N-F16-3 (§1.2 l.44-46).** Delete "c ." from the ported identity.
- exists_lowerChain_poincare_eq′ reads
  lowerChain′ ϑ (poincare′ (scaledInclusion φ)) = compositeLift ϑ Ψ′ φ, with no scalar.
- seesaw_identity′ gives c_ss·compositeLift for poincare′ φ.
- scaledInclusion = c_ss⁻¹·subtype cancels it exactly (ShortAndEnough l.170-174, 217-225).
- The c in §2.3 step 1 is the same c_ss, from seesaw_identity before scaledInclusion. The source
  step itself calls `exists_lowerChain_poincare_eq` (l.322-326).

**N-F16-4 (adds to corr. 3).** `span_isShort_ramifiedSourceForms_eq_top` rests on
`span_isShort_eq_top` (UpperBound/Size/ShortColumns l.977-994).
- That proof uses `shortBasisConst` for the natural number q₁·d, which lies in the different of E
  (l.983-987, via `P.conductor_mem_differentIdeal`).
- It also uses the inequality 4^f(6q₁d(fk)²)^{6(kf+fa)} ≤ exp(errorUnit) (l.990-992).
- In E′ the literal q₁d becomes δq₁d, and the literal at l.987 must be edited. F7-PRIMES-CONDUCTOR.md
  l.146 (row "ShortColumns l.994") shows that the inequality still holds, since log δ ≤ constantBound.
- So (a) is conditional on F7's conductor change and on δ ≤ constantBound (F14 B1/B2).

**N-F16-5 (§2.3 step 1).** Replace "preserved by lowerChain_principalRep, firstBlockLift,
stdLevel" with the source mechanism, `goodProjTranslate_mem_integralForms`
(UpperBound/Size/ArchimedeanSize l.497-517):
- The value at g of ι(|𝖦|e₀ s z) is Σ_t |𝖦|e₀(t)·(ιz)(g·firstBlockLift ϑ(ts))
  (`lowerChain_goodProjTranslate_apply`, l.480-487).
- The coefficients |𝖦|e₀(t) are algebraic integers (`isChar_card_mul_coeff.isIntegral`).
- The translates are integral (`stdLevel_le_localLevel`).
- The gauge is ultrametric.

**N-F16-6 (§1.4 Risk 2): delete.**
- c′ = −(jMϖ′)⁻¹ = 1/(Mm) is **not** a unit at the primes of N𝔞. Since 𝔞 = m·𝔇_{E/K}⁻¹ ⊇ mÔ, those
  primes divide m.
- Its valuation is fixed by hc′, v(c′τ) = v(aā) (F23 §2.3). It enters only the seesaw lattice lines
  (F23 §2.2).
- The scalar that scaledInclusion absorbs is c_ss = `seesawConst` (ShortAndEnough l.170). That is a
  different number, and it cancels exactly (l.217-225).

**N-F16-7 (§2.5 item 3).** "Open, outside F16" is superseded.
- At l | N𝔞, the case is the split branch of LocalDivisibility l.415-436 (F16-REVIEW §4b).
- That branch uses no Route B object. The Divisibility files contain no deltaE, xFin or
  latticeBasis (RB1F-FILLING.md l.40-69).
- The field inputs it reads are already on file:
  - N splits completely in E (RB1G-DELTA-N.md l.139-150);
  - the marked-prime and partner inputs (F4-PARTNER.md l.116-149);
  - the Weil-idele inputs W1-W5 (F13, checked by Codex; F18 C2).
- No new Route B obligation.

**N-F16-8 (Claim 2, l ≠ N).** l ≠ N follows from the source:
- N ≡ 1 mod q₂² (`N_modEq_one`, Reduction/Data/Existence.lean l.581);
- q₂ = (q₀d)^{s+6} (FieldsAndPlaces l.175);
- so l | q₀ ⇒ l | q₂ ⇒ N ≡ 1 mod l ⇒ l ≠ N.

This replaces the [R] in F16-REVIEW §2.

**N-F16-9 (PAPER.md l.33; outside grh/method).** After "closed on paper", add: "conditional on the
stipulation rad δ | q₀ (RB1G §1.2), the conductor change q₁d → δq₁d (F7), δ ≤ constantBound
(F14 B1/B2), and F16 corrections 1-18."

---------------------------------------------------------------------------------------------

## 3. CODEX-F18-DELTAE-LEVELIDELES-REVIEW

| # | Codex objection | Class | Where it stands |
|---|---|---|---|
| 1 | STRONGEST: F18:56-63 changes the left side of the calc; the terminal v_w(τ_w) holds only for v(jMϖ′)·v(aā) | A | F18 corr. 2 (delete the intermediate line and step 2); F18F21-REVIEW §1; F21 §4; F23 §2.3 |
| 2 | Change 1: v(ϖ′) = v(τ)exp(−d_w); v(jMϖ′)v(aā) = v(jαᾱ)v(ϖ′) = v(τ); row 12 is v(c′τ) = v(aā) | A | The same calc, F23 §2.3 and F18F21-REVIEW §1 (hc′) |
| 3 | RP-ROUTE-B:70 (row 8) is wrong for Route B: T contains supp 𝔞 | A | F18 C1 flag; F18F21-REVIEW §2; F24 §4 |
| 4 | Use the self-dual character from ϖ_loc at T and put τ⁻¹ into the Poisson frequency | A | F24 §1 (convention (L)) and §2 item 5; F15 corr. 1 |
| 5 | F18:38 has a false support equivalence. Replace it with ord_w𝔇 = ord_w ϖ′ − ord_w 𝔞 | N | Not corrected anywhere. See N-F18-1 |
| 6 | With A = N𝔞, ∏\|vϖ′\| = rd^f·A^{1/2} | A | F21 row 2; F24 §3a (ChosenPlaces row) |
| 7 | A literal unitSphereMass is off by ν^{−(l−1/2)} per place. Define the frame masses at rd, so `prod_frameMass_mul_openCellConst_eq` survives | A | F24 §3a (FrameMass); F24-REVIEW §1. Codex's total A^{−(r²−k²)/4} drops a lower-order A^{(r−k)/2}. That does not matter, since the repair removes the factor exactly |
| 8 | `prod_abs_realM` gains A^{1/2}. At EnergyEstimate:208 use κ_gen, with the F12 Poisson quotient and the decay normalisation | A | F15 §1.6; F22 §2-3 and corrections; F24 §5 |
| 9 | Unsure: F18's blanket closure of the other consumer clusters | A | F21 (line-read table) and F24 §1-3, with F24-REVIEW |

### N fix for F18 (append to F18-DELTAE-LEVELIDELES.md, "Corrections")

**N-F18-1 (C1, l.38).** The equivalence "w | D_E iff w | (ϖ′) and w ∤ 𝔞" is false.
- Counterexample: places w over 3. They divide 𝔇_E, because 3 | q₁ ramifies in K(ζ_{q₁}) ⊂ E.
  They also lie in supp 𝔞, which always has support over 3 (F16-REVIEW §2).
- Replace it by: at every finite w, ord_w 𝔇_E = ord_w(ϖ′) − ord_w 𝔞. Equivalently,
  v_w(ϖ′) = v_w(τ)·exp(−mult_w 𝔇) (F24 §4, Filling fields).
- Off supp 𝔞, w | 𝔇 iff w | ϖ′. At supp 𝔞, use ϖ_loc = ϖ′/τ, which generates 𝔇_w.

---------------------------------------------------------------------------------------------

## 4. CODEX-F19-REVIEW

| # | Codex objection | Class | Where it stands |
|---|---|---|---|
| 1 | STRONGEST: the targetDim ≠ 0 claim is specific to Theorem C. In MainInequality, filling_fits′ also enters through the Poincaré map and enough_forms′, and spansLattice_gradingY′ enters through the seesaw. Those paths need F17b, F23 and F16 | N | F19 §4 already ties targetDim > 0 to enough_forms (MainInequality l.92). But F19 §6's last paragraph is stale ("F12 §2.3 records it as an open GAP") and does not name the seesaw path. [V] MainInequality l.91-101; ShortAndEnough l.403, 448-453; SeriesPeriod l.743-751. See N-F19-1 |
| 2 | Rows 244-270 expose the choice only through standardness, the Gram identity and the finite-frame factorisation | A | F19 §2 (S1); F19-REVIEW §1 |
| 3 | The direct consumers are FillingAdmissible 58-102 and LevelIdeles 125-132 | A | F19 (S3); F19-REVIEW §1 |
| 4 | The apparent unfolding sites reduce `vacuumDatum` (Rows:378) or `gridSpace` (ChainNorms 779-789); LastPath 539-547 uses standardness at Y_m | A | F19 (S1), (S5); F19-REVIEW §1 |
| 5 | Theorem C's path is filling_fits → SpanningTheorem 307-308 → GluingMaps 1084-1088 | A | F19 §4; F19-REVIEW §2 |
| 6 | Port `latticeBasis` and the hard-coded basis in `toLatticeBasis` together (Setup 329-334) | N | [V] Setup l.333-334: `toLatticeBasis := (U.conj (besselLatticeBasis 𝔰 S.piN) gram_besselLatticeBasis …).symm` names the Bessel basis directly, not S.latticeBasis. F24 §2 assumes it follows LB′ = LB·t but does not say that it must be edited. See N-F19-2 |
| 7 | The `rfl` in `volume_targetLattice` identifies the volume with the chain determinant of the same datum. LongForms 219-242 needs neither t-invariance nor \|det t\| = 1 | A | F19 §5; F19-REVIEW §3 |
| 8 | Unsure: elaboration-only dependencies; Theorem A and the non-frame inputs remain conditions | A | F19 §7 (no compile, hostile list); F19 corr. 1 (Theorem A, DKSW, Gambheera-Popescu) |

### N fixes for F19 (append to F19-INTEGRAL-FORMS-LONG.md, "Corrections", as items 5-6)

**N-F19-1 (§6, last paragraph, replaced).** The closure argument of §2 covers Theorem C only.
- In `star_inequality` (MainInequality l.87-134), filling_fits′ also enters in two ways:
  - through enough_forms′: `targetDim_pos` (ShortAndEnough l.403) and `enough_forms`
    (l.448-453), consumed at MainInequality l.91-95;
  - through the Poincaré map: `poincare = filling_fits.poincareMap ∘ sourceFormCoords`
    (SeriesPeriod l.743-751), used by normalizedPoincare (ShortAndEnough l.170-185).
- spansLattice_gradingY′ enters through the seesaw identity, which span_short′ and indexLe′ use
  (ShortAndEnough l.217-225, 265-281, 312-336).
- Those paths are covered by F17 (b), F23 and F16 with its corrections.
- The h_index fed to Theorem C is indexLe_normalizedPoincare′, which is closed on paper in F16 + F23.
  F12 §2.3's GAP at l | N𝔞 is withdrawn (F16 §2.4, F23).
- (S3)'s "none of these files is in the import cone of LongForms" is a statement about Theorem C
  alone.

**N-F19-2 (the Filling lattice basis; adds to corr. 4).** Setup l.329-334 defines both objects
from the Bessel basis:
- `latticeBasis := besselLatticeBasis 𝔰 S.piN`;
- `toLatticeBasis := (U.conj (besselLatticeBasis 𝔰 S.piN) (gram_besselLatticeBasis …)).symm`.

The port must redefine both together, as besselLatticeBasis·t:
- toLatticeBasis uses `U.conj (besselLatticeBasis·t)`.
- The gram proof is gram_besselLatticeBasis composed with the unitarity of
  t = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}). Unitarity holds because conj(a^{ϱ−i})·ā^{−(ϱ−i)} = 1 on each
  pair (e_i, e*_i).
- Changing `latticeBasis` alone leaves toLatticeBasis, and with it `simpleRootSum_adelicToFin`
  (F24 §2), untwisted.

Other source sites name `besselLatticeBasis` directly in `simp` sets or `mulVec` statements. Each
must be checked for whether it means the twisted S.latticeBasis′:
- FiberMeasures l.145-220;
- StandardLevel l.61-97;
- GlobalToLocal l.94, 110, 159, 463;
- SiegelTopBound l.355-408;
- BorderedDeterminant l.197;
- BesselLevelStructure l.72.

F24 §3 P3 covers only the Packing site. None of these is in Theorem C's cone (F19 §2), so the
verdict of F19 is unaffected. They belong to the Spanning port (F24).

---------------------------------------------------------------------------------------------

## 5. CODEX-F20-MINORGAUGE-ORBIT-REVIEW

| # | Codex objection | Class | Where it stands |
|---|---|---|---|
| 1 | STRONGEST: F20:107 drops a factor i. The loss is A^{i w_j/2} ≤ b^{i w_j f} | A (no defect; Codex misreads) | F20:107 reads "at most A^{i·w_j/2} ≤ b^{ϱ²(ϱ+1)f}". That already carries i: it uses i ≤ ϱ, w_j ≤ ϱ(ϱ+1) and A ≤ b^{2f}. F15F20-REVIEW §3.4 gives the same budget |
| 2 | Replace h_one_le at SchurOrbit:737 by P ≥ A^{−w_j/2}; it enters h_small only | A | F20 §1.5 l.108-109; F15 corr. 6; F24 §3 S3 |
| 3 | 135n²fi + iw_jf fits Terms:484 | A | [V] Terms l.484 `pow_le_tailScale` allows e ≤ 10⁵n⁹f; F15F20-REVIEW §3.4 |
| 4 | The k-th-power cancellation at SchurOrbit 702-711 is exact | A | F20 §1.5; F24 §3 S2 |
| 5 | Gauge: index ϱ has weight 0, maxGauge′ = A^{w_j}maxGauge with the same transported row indices, and both indices are 1 at the top | A | F20 §1.2-1.3; §4 hostile check 2; F15F20-REVIEW §3.1-3.2 |
| 6 | Branch: for j ≤ ϱ, K is empty on the rank-j set. At rank ϱ+1 both sides scale equally, and F12 gives the open-cell ratio | A | F20 §2.2-2.3; F15F20-REVIEW §3.3 |
| 7 | Volume: cite RB2-SIEVE 514-547 at F20:121 and :247 | N | The fix is specified (F15F20-REVIEW B2; F15 corr. 5), but F20 itself has **no corrections section**, so F20:121-122 still reads "not proved here". See N-F20-1 |
| 8 | [L:L′] = A^{kw_j/2} by local freeness. Use L′ both for the fundamental domain and for the unfolding sum at SchurOrbit 835-845 | A | F15F20-REVIEW §0 (derivation and the consumer at l.835); F24-REVIEW §2c (F-3: hD_vol, ColumnLattice l.245, IsLatticeTranslate l.223) |

### N fix for F20 (append to F20-MINORGAUGE-ORBIT.md as a new section)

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

## 6. What this triage did not check

- Lean: nothing was compiled. Source lines marked [V] were read in the clone this session:
  - OrbitSize l.60-76;
  - ShortAndEnough l.40-100, 165-230, 250-380;
  - ArchimedeanSize l.470-520;
  - ShortColumns l.960-1000;
  - Existence l.575-585, FieldsAndPlaces l.168-180;
  - LocalDivisibility l.415-437;
  - EnergyEstimate l.585-612;
  - SiegelTopBound l.60-126;
  - Setup l.325-336;
  - Terms l.478-490;
  - MainInequality l.88-102;
  - SeriesPeriod l.733-751;
  - StrongApproximation l.655-694;
  - the sieve-system and filling lemmas at FiniteSieveSystem l.277-294 and FillingLevel l.528-554
    (grep lines only).
- I did not re-derive the "A" rows. They rest on the cited notes.
- `cosetAmplitude_eq_kloostermanSum_smul` (behind N-F15-2) and the `besselLatticeBasis` sites listed
  in N-F19-2 were not read.

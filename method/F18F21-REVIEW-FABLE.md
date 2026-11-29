VERDICT: FIXABLE. No mathematical obstruction found, but F21 as written is not CLOSED: its character convention fails at two source lines, it misses one consumer, and its "everything but the energy estimate closes" is overstated. Fixes: (1) use the self-dual character psi_f(-tau x/varpi') everywhere instead of F21's global psi_f(-x/varpi') with "twisted self-duality"; (2) add the missed consumer `simpleRootSum_adelicToFin` (BesselLevelStructure l.207-215) and restate `stdAddChar_div_deltaE` (GlobalSieve l.242-263) with tau_T^{-1}; (3) move "supp tau in T" out of the Filling structure and derive it from hT_basis; (4) replace F18 F6 by the conjugate-pair construction of tau; (5) delete F18 section 4's intermediate line and step 2, keep the final form (F23's claim is confirmed); (6) list the unipotentCovolume/frameScaleProd chain as a second non-literal consumer and add the realM window consumers to F21's table.

# F18 / F21 hostile review (Fable)

Written 2026-11-28 (US Eastern date). Source pin 72fead102f663d5c7a407964a13dc0cf9d977207 [V git rev-parse on the local clone]. The clone was read and grepped only; nothing was built, run or imported. Nothing was compiled, so every "holds" below is a paper-level reading of the Lean text.

Labels: [V] read in this review, with file:line. [R] recalled or taken from a sibling note without re-reading the source line.
Source paths are relative to grh/src/ in the clone. BLS = New/Spanning/Unfolding/BesselLevelStructure.lean.

## 1. F23's claim about F18 section 4: confirmed

Source [V New/UpperBound/Seesaw/LevelIdeles.lean l.86-114]:
- h_deltaE l.93-97: v(deltaE) = exp(-mult D), via `differentIdeal_eq_span_deltaE`.
- h_unit l.98-101: v(j alpha star alpha) * v(deltaE) = 1.
- h_genericConst l.102-106: v(c) = (v(j) * (v(M) * v(deltaE)))^{-1}.
- calc l.108-114 ends in `= 1`.
Sign conventions [V LevelIdeles l.49-55: v = exp(-multiplicity); Lib/Weil/Construction/WeilData.lean l.82-85: v(j alpha star alpha) = exp(+mult D)].

Port. With (varpi') = D a and tau O^ = a O^: v(varpi') = exp(-mult D) * v(tau), and v(tau_w) = exp(-mult_w a) <= 1. Then v(j alpha star alpha) * v(varpi') = v(tau), and running the source calc gives v(j) v(M) v(varpi') * v(ideleA star ideleA) = v(tau), i.e.

    v(c') * v(tau) = v(ideleA * star ideleA)        (hc')

This is F18's final form and F23 section 2.3. It is correct. [V against the calc]

F18 section 4's intermediate line "v(genericConst') * v(j alpha alpha-bar) = v(tau)" is false. That product equals v(tau) / (v(j) v(M) v(varpi')^2). At a place w in supp a where D, j and M are units it is v(tau)^{-1}, not v(tau). The "source identity v(genericConst) * v(j alpha alpha-bar) = 1" that F18 says it is porting does not occur in the source either: the source's h_unit pairs v(j alpha star alpha) with v(deltaE), not with v(genericConst) [V l.98-101]. F18 step 2 ("delta replaced by the W1 quantity exp(mult D_{E/K})") is also wrong as stated: the replacement for v(deltaE) in h_unit is v(varpi')/v(tau), not a relative-different quantity.

c' = -(j M varpi')^{-1} = 1/(M m) is rational, nonzero and star-fixed, which is all Grading needs [V Lib/Weil/Periods/Grading.lean l.109; New/.../EdgePairEvaluation.lean l.1151 for the source definition]. The consumer shape of hc at StandardLines l.147-173 matches F23 section 2.2 [V].

## 2. tau and a: existence, conjugation stability, support (attack point 3)

- a_B = (varpi') D^{-1} is conjugation stable: D is intrinsic and conj(varpi') = -varpi'. [V algebra]
- supp a is contained in the places over 3 delta, hence over q0, given rad(delta) | q0 [R F14]. Every prime dividing q0 splits in K: d = q0/2 - 1 mod q0 with 18480 | q0 [V New/Reduction/Data/FieldsAndPlaces.lean l.7, 16], so -d = 1 mod every odd p | q0 and d = 7 mod 8. Hence no place of supp a is fixed by complex conjugation.
- So tau exists for every a the construction uses: pick a generator tau_w at one place of each conjugate pair in supp a, set tau_{conj w} := conj(tau_w), and tau = 1 elsewhere. Then conj(tau) = tau and tau O^ = a O^.
- F18 F6 and its hostile bullet ("generators from the real subfield", "unit correction of norm 1") address a case that does not occur. FIX 4: replace F6 by the argument above. It depends on rad(delta) | q0 [R], which should be cited there.
- "supp tau in T" is a condition on T, not on tau. F21 row 11 lists it as a field of the Filling structure, but T is not in scope there [V New/Spanning/Unfolding/Setup.lean l.58-146]. T is produced later by `exists_places_integralOff` [V New/Spanning/MainTerm/FillingLevel.lean l.117-136; used at EnergyEstimate.lean l.641], which is a filter-atTop statement, so any larger T works, and `S.latticeBasis in intGL (integralOff T)` with latticeBasis' = besselLatticeBasis * t forces T to contain supp tau (the diagonal entries tau^{+-1} must be integral off T; needs rho >= 1). FIX 3: the structure carries tau with tau_w = 1 off supp a, conj(tau) = tau, tau O^ = a O^; "supp tau in T" becomes a lemma from hT_basis.
- a always has support over 3, so T meets supp a in every case. RP-ROUTE-B row 8 ("T cap supp a = empty") is wrong, as F18 C1 already says.

## 3. Main finding: F21 mixes two character conventions (attack point 4)

Two conventions are in circulation:
- (L) selfDualChar'(x) := psi_f(-tau x/varpi') = psi_f(-x/varpi_loc). O^ is its own dual. Used by F18 C4, F10 (i').2, RB1F, RB2-SIEVE section 3, the F15 corrections and F22 condition 3. [V those notes; F22 section 6 says its result is a GAP with a leftover power of A if the convention flips]
- (G) F21 rows 21, 22, 27, 28, 30, 31, 33: selfDualChar stays the global psi_f(-x/varpi'), with "twisted self-duality" (for all r in O^, chi(tau r a) = 1 iff a in O^).

Under (G), as F21 writes it, two source lines fail:

(i) FillingLevel l.400-452 [V]. `exists_integralPlace` builds `P : IntegralPlace (LocProd T)` with `P.psi = S.charOnPlaces T` (psi set at l.428) and fills `self_dual := h_dual` at l.451. The field is the untwisted statement `(forall r in O, psi (r * a) = 1) <-> a in O` [V Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean l.81]. Under (G) the dual of O_w for psi_w(-x/varpi') is tau_w O_w, which differs from O_w at every w in T cap supp a, and that set is never empty (section 2). So the field cannot be filled. F21 row 30 says "twisted self-duality at T ... holds for the parts read" and lists l.355-361 as unread; l.355-362 is exactly the reduction to `forall_selfDualChar_mul_eq_one_iff` [V], and a twisted statement does not type-check against l.81.

(ii) BLS l.263-285 [V]. `prod_wave_simpleRootSum_adelicToInf`, step h_fin l.269-275, rewrites the finite part through `simpleRootSum_adelicToFin`. F21 row 28 has sigma_std = tau sigma_lat, and row 29 says l.263-285 "holds" with the literal unipotentChar and the global psi(y/varpi'). Both cannot be true: with the twisted lattice the finite character is evaluated at tau^{-1} sigma_std, and psi_f(-tau^{-1} sigma_std/(M varpi')) is not psi_f(-sigma_std/(M varpi')).

FIX 1: adopt (L) once, in Setup l.242-243. Then the following are verbatim, with `span_deltaE` replaced by "varpi'/tau generates D locally":
- BLS l.572-592 `forall_selfDualChar_mul_eq_one_iff`, `selfDualChar_eq_one_of_mem` [V; span_deltaE used at l.585], BLS l.775-797 [V];
- Climbing l.978-1014 (lattice-level self-duality test at l.982) [V];
- FillingLevel l.355-452 [V], and l.502-521 `star_neg_inv_deltaE`, `charOnPlaces_add_star`, which need conj(varpi_loc) = -varpi_loc, i.e. conj(tau) = tau [V]. This is the one place conj(tau) = tau is used on the filling side, as F18 C4 says;
- SiegelTopBound l.67-124 [V].
Row 27's remark that "tau in O^ is needed for the forward direction" is then unnecessary.

Under (L) the tau moves to exactly two places:
- BLS l.207-215 `simpleRootSum_adelicToFin` (see section 4);
- GlobalSieve l.242-263 `stdAddChar_div_deltaE` [V, h_fin l.259-262]: the right side becomes `charOnPlaces T (tau_T^{-1} * ratToPlaces y * z_T)`, as RB2-SIEVE section 3 already writes it [R]. The archimedean factor keeps the global varpi'.

F21's hostile flag at row 22 closes under either convention: `mem_ratIntegralOff_of_transform_ne_zero` tests only a - adeleOfLocal T (evalPlaces T a), which vanishes at T, so it uses self-duality off T only, where tau = 1 [V GlobalSieve l.270-295]. F22 reaches the same conclusion.

## 4. Inventory (attack point 1)

Direct hits. deltaE: 210 hits in 18 files, matching F21's table file by file [V grep]. F21's "130 selfDualChar/charOnPlaces hits outside" is an overcount: selfDualChar has 43 hits in 9 files and charOnPlaces 55 in 6 [V grep]; the ones outside F21's rows are norm and unit facts.

Missed consumers:
1. BLS l.207-215 `simpleRootSum_adelicToFin` [V]. A `@[local simp]` lemma: "conjugation by the lattice basis does not change the entries just above the diagonal". It never mentions deltaE, so the grep cannot find it, but it is false for latticeBasis' (sigma_lat = tau^{-1} sigma_std on simple roots). It is used at Climbing l.767, BesselFormula l.273 and BLS l.269-275 [V]. FIX 2: restate with the tau^{-1} factor; with convention (L) the three call sites then close as before, because selfDualChar' carries the compensating tau. Climbing l.756-768 (F21 row 32) was checked on this basis [V].
2. realM consumers that F21 does not list: EnergyEstimate l.232, Box l.263-264, FrameCount l.269-272, OrbitSize l.173-175, SchurOrbit l.158-174, 264, 343, 640-679, Packing l.196-241, Terms l.553-557 [V grep; bodies not all read]. From the grep lines they use only `one_le_abs_realM`, `abs_realM_le` and scaling identities, so they close by the window argument. They belong in the table.
3. The unipotentCovolume / frameScaleProd / basisScale chain: Setup l.227-263, CutoffIntegral l.728-733 (`lintegral_classCutoff_eq_unipotentCovolume`, an equality), and consumers in EnergyEstimate, OrbitSize, SchurOrbit, SchurTest, Size, Sum, SpanningTheorem, AmplitudeSums, FillingAdmissible, MomentBounds, Moments, SquareExpansion [V grep counts; l.728-733 read]. With the literal kappa' = nu kappa_gen this is off by a power of A = N a [R F10], and it is not "the energy estimate". It is repaired only by the gen redefinitions that F10 and F22's corrections list (Setup 531-534, EnergyEstimate 153/291, FillingAdmissible 559-570, CutoffIntegral 494-499, 595-633, 728-745) [R F22]. FIX 6: F21's verdict line "every other consumer closes" must name this chain as a second non-literal consumer that closes only with the kappa_gen definitions.
4. towerExp: 512 hits in 45 files [V grep]. F21 does not address it. The hits sampled are of the form `P.E D.towerExp` and carry no principal-generator content, but I did not read them all, so this is "not addressed, no failure seen", not "closed".
5. genericConst: 137 hits in 11 files [V grep]. Only EdgePairEvaluation l.1151 (definition) and LevelIdeles l.86-114 touch deltaE; the others use nonzero, star-fixed and the hc hypothesis [V for Grading l.109, StandardLines l.147-173, UnfoldingStages l.1053; the rest by grep line only].
6. relDifferentGen consumers (ShortVectors, TightFrames, JetConjugatesAndBounds, WeilData) are F13 / R1-S-PRIME scope [R]; not reviewed here.

Also read in the last pass:
- Box l.145-181 `exists_isResidueDomain` [V]: uses `S.deltaE in differentIdeal` from span_deltaE (l.156) and `norm_deltaE_le` (l.171). Under Route B varpi' is still in D, since (varpi') = D a with a integral, so `exists_principal_near_of_mem_differentIdeal` applies with membership in place of generation. Closes; b^26 unchanged if norm_deltaE_le holds for m sqrt d (section 5).
- GlobalSieve l.638-639 [V]: h_scale via `abs_realM_eq`, with the literal Phi v deltaE. Holds with varpi' if realM stays literal there and BoundsDecay is stated for the same scale; this is where the literal and gen normalisations meet, so it must follow whichever definition FIX 6 fixes.
- GlobalSieve l.782-794 `prod_abs_realM` [V]: literally false for varpi' (prod |v varpi'| = (m sqrt d)^f, not rd^f; `span_deltaE` at l.786). F21 rows 25/26 already say so.

## 5. Spot-checks of "closes" verdicts (attack point 2)

Window. Source: `exists_abs_log_le_and_apply_deltaE_eq` gives v(deltaE) = A * towerDeg * sqrt d with |log A| <= constantBound; `hasLogBound_deltaE` gets the exponents 12 and 10 by `grind [D.scale_inequalities]`; `rootDisc_mem_Icc` and `hasLogBound_rootDisc` follow via `prod_deltaE_eq_rootDiscr_pow` [V New/Derivatives/Field/ChosenPlaces.lean l.354-451; PrimeDecomposition.lean l.372-383]. Port: |v varpi'| = m sqrt d = A' * towerDeg * sqrt d with A' = delta * (q0-part)/2, and rd = A_rd * towerDeg * sqrt d with A_rd between (q0-part)/(2 sqrt 3) and delta (q0-part)/(2 sqrt 3). Both have |log| <= delta + q0 <= constantBound provided delta enters constantBound raw [R F14 B1]. The same grind then gives x^10 <= rd_E <= x^12 with the same exponents. The lower side needs the two-sided |log A| bound, which holds. The route through `prod_deltaE` is gone (false for varpi'), so rd must be bounded directly as above; F21 section 3 does this. Holds, conditional on F14 B1.

| F21 row | Source [V] | Result |
|---|---|---|
| 4, 6, 7 | ChosenPlaces l.354-451 | Holds, same exponents (above) |
| 5 | ChosenPlaces l.387 `abs_log_deltaE_sub_log_rootDiscr_le` | Dead code, no consumers [V grep] |
| 16, 17 | FrameMass l.88; FillingAdmissible l.743-785 (norm_deltaE_le l.760-762, one_le_abs_realM l.763, abs_realM_le l.764) | Holds by the window |
| 18, 19, 20 | FrameMass l.113-216, 329-350; consumers only FillingAdmissible l.408-580 | Holds with unitSphereMass redefined through rd; per-place needs become (2 pi)^2 <= rd and rd * r <= x^18. l.203-216 uses prod_deltaE at l.208 and must use the redefinition |
| 21, 27, 30, 31 | GlobalSieve l.62-97; BLS l.572-592; FillingLevel l.355-452, 502-556 | Fails as written (section 3 (i)); holds under FIX 1 |
| 22 | GlobalSieve l.270-295 | Holds; flag closes |
| 25, 26 | GlobalSieve l.782-794; EnergyEstimate l.208 | Literally false, as F21 says; F22 scope |
| 28, 29 | BLS l.207-302 | Row 29 fails as written (section 3 (ii)); holds under FIX 1 + FIX 2 |
| 32 | Climbing l.756-768 | Holds under FIX 1 + FIX 2 |
| 33 | SiegelTopBound l.67-124 | Holds under FIX 1 (needs conj(tau) = tau) |
| 35, 36 | BesselFormula l.259-276 | Holds under FIX 2 (l.273) |
| 37, 38 | LevelIdeles l.86-114; EdgePairEvaluation l.1151 | Holds (section 1) |

Fourteen row groups checked. None changes a size exponent. The only verdicts that change are the convention rows.

## 6. Not read

- RB1C-FRAMES.md, and F13-R1E-DIFFERENT.md beyond grep lines.
- GlobalSieve l.369-479; GlobalToLocal l.520-545 and l.816; SeriesPeriod l.143-163, 699-702 (14 deltaE hits, F21 rows only); FillingData l.461-499 beyond grep lines 498-499.
- Bodies of the realM consumers in section 4 item 2 and of the unipotentCovolume consumers in item 3, other than CutoffIntegral l.728-733.
- The 512 towerExp hits, other than samples.
- F22 is taken as given, as instructed. FIX 1 is what makes F22's condition 3 true; F21 as written contradicts it.
- rad(delta) | q0 and "delta raw in constantBound" are [R] from F14 and carry sections 2 and 5.

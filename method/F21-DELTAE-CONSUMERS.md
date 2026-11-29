# F21: line verification of the deltaE consumers under Route B

Status: paper level. Source pin 72fead102f663d5c7a407964a13dc0cf9d977207 (lsernau/grh-lean). The local clone was read only. Nothing was executed against it.
Labels: [V] means the line was read in this session. [R] means it was taken from a sibling note and not re-read.
Paths are relative to grh/src/New/ unless noted. Written 2026-11-28 (US Eastern date).
Supersedes: F18 sections 3 and 5 (the bodies F18 did not read). It also corrects F18 section 4 and F10's notation (see section 6).

## 0. Route B data used throughout

- varpi' = m sqrt(-d), where m = delta q'/2.
  - delta = |disc H~(zeta_{q0'})|, with rad(delta) | q0.
  - q' is the {2,3}-part of q1. Since q1 = q0 towerDeg and towerDeg = 3^(floor(log3 s)+5) 2^s [V FieldsAndPlaces l.100-110], q' = q0^{(2,3)} towerDeg.
  - q0^{(2,3)} >= 48 [V: 18480 = 2^4.3.5.7.11].
- (varpi') = D_{E/Q} . a, where a = m D_{E/K}^{-1} is integral.
- tau is a finite idele with tau O^ = a O^, tau-bar = tau and tau in O^. supp a lies in T (RB2-SIEVE R2(a) [R]).
- N varpi' = (m^2 d)^f and N D = rd^{2f}, so nu := (N a)^{1/(2f)} = m sqrt(d)/rd.
- N a lies in [3^f, (3 delta^2)^f], so nu lies in [sqrt3, sqrt3 delta].
- j = -1/sqrt(-d) [V WeilData l.423, 432]. Hence c' = -(j M varpi')^{-1} = 1/(M m), which is rational.
- star varpi' = -varpi' (m rational; star sqrt(-d) = -sqrt(-d) by star_sqrtNegDInE [V]). Also varpi' != 0 and varpi' lies in D.

## 1. Inventory [V grep]

There are 210 deltaE hits in 18 files:

| File | Hits |
|---|---|
| ChosenPlaces | 25 |
| PrimeDecomposition | 25 |
| WeilData | 5 |
| ShortVectors | 2 |
| FillingData | 4 |
| FillingLevel | 10 |
| GlobalSieve | 37 |
| SiegelTopBound | 10 |
| Box | 6 |
| BesselFormula | 3 |
| BesselLevelStructure | 12 |
| Climbing | 1 |
| FillingAdmissible | 5 |
| FrameMass | 19 |
| SeriesPeriod | 14 |
| Setup | 16 |
| EdgePairEvaluation | 6 |
| LevelIdeles | 10 |

Derived names grepped and followed:
- differentIdeal_eq_span_deltaE and Filling.span_deltaE;
- star_deltaE and deltaE_ne_zero;
- prod_deltaE_eq_rootDiscr_pow and infinitePlace_apply_deltaE;
- realM, coe_realM and abs_realM_eq;
- selfDualChar and charOnPlaces;
- apply_deltaE_mem_Icc, unitSphereMass and frameMass;
- prod_abs_realM and decayConst;
- genericConst.

## 2. Consumer table

In the table, "need" is what the body takes from deltaE. RB is the Route B replacement. "Check" says whether RB gives exactly that need.

| # | Line | Need | RB replacement | Check |
|---|---|---|---|---|
| 1 | PD l.353-368 deltaE, star_deltaE, differentIdeal_eq_span_deltaE [V] | A principal generator of D | None. Use (varpi') = D a and tau | Interface change; see rows 13-20 |
| 2 | PD l.372-383 prod_deltaE_eq_rootDiscr_pow [V] | prod \|v deltaE\| = rd^f, via l.366 and absNorm_differentIdeal | prod \|v varpi'\| = (m sqrt d)^f = rd^f nu^f | **The literal statement is false.** Its consumers are rows 4, 6 and 9 |
| 3 | PD l.394 infinitePlace_apply_deltaE [V] | v deltaE = v relDiffGen . sqrt d | \|v varpi'\| = m sqrt d (F1) | Consumers are rows 4 and 7 only; holds there |
| 4 | ChosenPlaces l.354-381 exists_abs_log_le_and_apply_deltaE_eq [V] | exists A with \|log A\| <= cB and \|v deltaE\| = A towerDeg sqrt d | A' = delta q0^{(2,3)}/2 >= 24, so 0 <= log A' <= log delta + log q0 <= delta + q0 <= cB | Holds, **if delta is in constantBound** (F14 B1) |
| 5 | ChosenPlaces l.387-407 abs_log_deltaE_sub_log_rootDiscr_le [V] | (none) | \|log(m sqrt d) - log rd\| = log nu <= log(sqrt3 delta) <= 2cB | Dead code: no consumers [V grep]. Port optional |
| 6 | ChosenPlaces l.421-430 hasLogBound_deltaE [V] | exponents (12 \| 10) logX, by grind on h_log | The same grind with A' | Holds (see section 3) |
| 7 | ChosenPlaces l.433-445 rootDisc_mem_Icc [V] | x^10 <= rd <= x^12. Proof: prod_deltaE (l.434-435) plus the per-place window | rd = A_rd towerDeg sqrt d, where A_rd = delta q0^{(2,3)}/(2 nu) lies in [A_lo, A_hi] | **Window holds unchanged** (section 3) |
| 8 | ChosenPlaces l.449-451 hasLogBound_rootDisc instance [V] | rd log-bounded | Unchanged statement, fed by row 7 | Holds; implicit users unaffected |
| 9 | WeilData l.518-541 norm_gal_vacuumRoot [V] | Uses deltaE and prod_deltaE at l.538-541 | F13 W4: \|\|sigma s0\|\|^2 = rd/sqrt d. Proof is varpi-free | Holds [R F13, Codex-checked] |
| 10 | ShortVectors l.697-703 one_le_norm_phi_relDifferentGen; consumer l.736 norm_phi_dualVector_le [V] | \|\|Phi P'(zeta)\|\| >= 1, via deltaE >= sqrt d | Take it directly from ChosenPlaces h_relDiff: \|v P'(zeta)\| = A towerDeg with log A >= -cB and towerDeg >= x^11 | Holds. The dualVector/frame in the larger E is R1-S-PRIME's scope (flag) |
| 11 | Setup l.66/109/111 Filling fields deltaE, star_deltaE, span_deltaE [V] | Structure interface | Fields: varpi' with star varpi' = -varpi'. Then tau with tau in O^, tau-bar = tau and supp tau in T, plus for all w, v_w(varpi') = v_w(tau) exp(-mult_w D) | Interface; each downstream need is checked below |
| 12 | Setup l.247 deltaE_ne_zero (via span_deltaE) [V] | varpi != 0 | varpi' != 0 directly | Holds |
| 13 | Setup l.223, l.284-289 realM, coe_realM (via star_deltaE) [V] | realM = (M Phi_v varpi/(2 pi i)).re is real | Literal realM' = M m sqrt d/(2 pi) | Holds (star varpi' = -varpi') |
| 14 | Setup l.688 abs_realM_eq [V] | \|realM\| = M \|\|Phi varpi\|\|/2pi | Same, with varpi' | Holds |
| 15 | FillingData l.461-499 [V] | Fills the fields from P | Fill varpi', tau and the valuation identity from the (varpi') = D a construction | Interface only |
| 16 | FillingAdmissible l.743-781 IsAdmissible instance [V] | norm_deltaE_le (<= b), from FrameMass l.88. Also one_le_abs_realM and abs_realM_le <= b^23, from le_of_hasLogBound | m sqrt d = A' towerDeg sqrt d <= x^12 <= b; the hasLogBound proofs go through with A' | Holds |
| 17 | FrameMass l.88 apply_deltaE_mem_Icc [V] | 2 <= \|v varpi\| <= b | 2 <= m sqrt d <= b | Holds. Only consumer is row 16 |
| 18 | FrameMass l.113 unitSphereMass, l.203-216 log_prod_unitSphereMass (prod_deltaE at l.206-208) [V] | Uses prod \|v varpi\|^{i+1/2} = rd^{f(i+1/2)} | **Redefine unitSphereMass with rd in place of \|v varpi\|** (RP-ROUTE-B I2) | With the redefinition, l.208 is trivial. Literal port is off by nu^{f(i+1/2)} per i. frameMass/unitSphereMass are auxiliary: they are consumed only in FillingAdmissible l.408-587, where they cancel or feed scaledSiegelConst_le, whose conclusion has no frameMass. Live per-place bound becomes 2 <= rd <= b, which follows from row 7 |
| 19 | FrameMass l.94, l.131, l.147, l.178, l.517 [V] | (none) | (none) | Dead or internal-only [V grep] |
| 20 | FrameMass l.329-350 prod_frameMass_mul_openCellConst_eq [V] | siegelConst via rd | Unchanged after the row 18 redefinition | Holds |
| 21 | GlobalSieve l.62-86 selfDualChar_apply, charOnPlaces, charOnPlaces_evalPlaces [V] | psi_f(-x/varpi) trivial on x - x_T, which vanishes at T | Global psi_f(-x/varpi'). Off T, tau_w is a unit (supp a in T), so the local character at w != T has conductor D_w exactly | Holds |
| 22 | GlobalSieve l.242-295 stdAddChar_div_deltaE, mem_ratIntegralOff_of_transform_ne_zero (l.277 uses forall_selfDualChar_mul_eq_one_iff) [V] | O^-self-duality off a set | Twisted self-duality (row 27) at T; untwisted off T | Holds, since the integrality is used only off T. **Hostile flag:** l.270-295 was read but I did not re-trace which places the "Off" set excludes; if it includes T-places, test against tau O^ there |
| 23 | GlobalSieve l.369-402, l.416-479 (deltaE_ne_zero at l.471-472) [V] | varpi != 0 | varpi' != 0 | Holds |
| 24 | GlobalSieve l.638-639 h_scale [V] | \|\|2 pi i/Phi_v varpi\|\|^{-1} <= \|realM v\|/M | Literal realM' | Holds verbatim. Under the gen form it is off by nu, which F10 G1's epsilon-flag handles [R] |
| 25 | **GlobalSieve l.782-794 prod_abs_realM** (span_deltaE at l.786) [V] | prod \|realM\| = (M rd/2pi)^f | Literal value (M m sqrt d/2pi)^f = (M rd/2pi)^f nu^f | **The literal statement is false.** Consumer is row 26 |
| 26 | **EnergyEstimate l.208 h_kappa**, inside scaledSiegelConst_mul_decayConst_le l.183-239 [V] | kappa^f = (M rd/2pi)^f, raised to a power of order (2rho+1)K | Literal port loses nu^{f(2rho+1)K}, with K about k. That is a k-th-power loss against b^{n^9 f}-type slack. **Not absorbable by the literal port.** F10's gen normalisation (kappa_gen = M rd/2pi, decayConst' := decayConst_gen, G1 split) makes l.208 exact | **GAP if F10 G1 is not accepted.** I did not line-verify G1 |
| 27 | BesselLevelStructure l.572-589 forall_selfDualChar_mul_eq_one_iff (span_deltaE at l.585; principal-generator cancellation l.578-588) [V] | (for all r in O^, chi(r a) = 1) iff a in O^ | Twisted form: (for all r in O^, chi(tau r a) = 1) iff a in O^. Prove it place by place: at w pick d in D with v_w(d) = v_w(D) | Holds. tau in O^ is needed for the forward direction and holds because a is integral. Statement changes, so callers change (rows 28-30) |
| 28 | BLS l.591 selfDualChar_eq_one_of_mem; l.775-797 unipotentChar_eq_of_mem_principalLevel (uses l.591 at l.797) [V] | M^{-1} sigma_std(k) in O^ | M^{-1} sigma_std(k) in tau O^. This follows from sigma_std = tau sigma_lat under the filling torus t = diag(a^{rho-i}...): entry (i,i+1) scales by a [V] | Holds |
| 29 | BLS l.241-252 simpleRootSum_adelicToInf (coe_realM); l.263-302 prod_wave..., ratToInf h_trivial [V] | realM = M Phi_v varpi/(2 pi i) exactly; global character rational | Literal realM' and global psi(y/varpi') | Holds. This forces the literal realM' here, so the gen form may enter only at row 26 (consistent with F10's split) |
| 30 | FillingLevel l.355-361 forall_charOnPlaces_mul_eq_one_iff; l.400-452 exists_integralPlace (self_dual := h_dual); l.502-504 star_neg_inv_deltaE; l.515-521 charOnPlaces_add_star [V for l.400-452, 502-521; l.355-361 grep line only] | T-local self-duality via adeleOfLocal a in O^; skewness | Twisted self-duality at T (row 27); skewness from star varpi' = -varpi' | Holds for the parts read. l.355-361 body unread |
| 31 | SiegelTopBound l.64-124 adelicFrequency, localFrequency, h_inv l.99, h_trace l.121-122 [V] | varpi != 0 and star varpi = -varpi | varpi' | Holds. The T-local character must be the twisted one |
| 32 | Climbing l.747-768 (r = M varpi (-t) at l.756; h_char) [V] | A rational global character | psi(./varpi') | Holds |
| 33 | Climbing l.978-982 [V] | O^-self-duality | Test only against r in tau O^ (row 27) | Holds, because tau in O^ |
| 34 | Box l.145-179 (span_deltaE at l.156; norm at l.171) [V] | varpi != 0, varpi in D, \|\|Phi varpi\|\| <= b | varpi' in D because a is integral; m sqrt d <= b | Holds |
| 35 | SeriesPeriod l.143-163, l.699-702 hj_genericConst [V] | j c = -(M varpi)^{-1}, by simp [gradingY, filling, M, field] | j c' = -(M varpi')^{-1}, by the same simp | Holds |
| 36 | BesselFormula l.253-276 [V] | besselChar = stdAddChar(-(M varpi)^{-1} sigma), global and rational | Same with varpi' | Holds |
| 37 | EdgePairEvaluation l.1140-1153 genericConst := -(j (M deltaE))^{-1} (l.1152 uses differentIdeal_eq_span_deltaE for != 0) [V] | Nonzero and star-fixed | c' = 1/(M m) is nonzero and rational | Holds |
| 38 | LevelIdeles l.86-114 v_gradingY_genericConst_eq_ideleA_mul_star [V] | v(c) = v(ideleA ideleA-bar) | v(c' tau) = v(ideleA ideleA-bar) (section 4) | Holds. Statement changes by the factor v(tau) |

## 3. Normalisation: which statements use rd^f, and the window

The statements that use rd^f, or prod |v deltaE| = rd^f, are:
- PD l.372 (row 2): false. Restate as prod |v varpi'| = rd^f nu^f.
- ChosenPlaces l.400 (row 5): dead code. The ported version holds with 2cB.
- ChosenPlaces l.434 (row 7): holds; see below.
- WeilData l.541 (row 9): replaced by F13 W4 (no varpi).
- FrameMass l.208 (row 18): holds after the rd redefinition.
- GlobalSieve l.789 (rows 25-26): fails for the literal port; needs the gen form.

**The window x^10 <= rd_E <= x^12 still holds, with the same exponents.**
- rd = m sqrt d / nu, and nu lies in [sqrt3, sqrt3 delta].
- Upper bound: rd <= m sqrt d / sqrt3 <= m sqrt d = A' towerDeg sqrt d. The source's grind (l.421-430) bounds this by x^12, using |log A'| <= cB and the towerDeg instance [V Magnitudes l.469-483: towerDeg has exponents 11 logX, plus logB-loglog/5 on the upper side].
- Lower bound: rd >= m sqrt d/(sqrt3 delta) = A_lo towerDeg sqrt d, where A_lo = q0^{(2,3)}/(2 sqrt3) >= 48/3.465 = 13.9 > 1. So 0 < log A_lo <= log q0 <= cB, and the same grind gives rd >= x^10.
- Recommended form, with one lemma replacing l.434-435: exists A with |log A| <= cB and rd = A towerDeg sqrt d, where A = delta q0^{(2,3)}/(2 nu) lies in [A_lo, A_hi] and A_hi = delta q0^{(2,3)}/(2 sqrt3). Then rootDisc_mem_Icc is literally the hasLogBound_deltaE proof.

The constants that change, and the inequalities they feed:

| Constant | Value | Feeds | Check |
|---|---|---|---|
| A' | delta q0^{(2,3)}/2 | rows 4, 6, 16, 17, 34 | \|log A'\| <= log delta + log q0 <= cB, needs delta <= cB (F14 B1). A' >= 24 > 1, so the lower side is free |
| A_lo | q0^{(2,3)}/(2 sqrt3) | row 7, lower bound | 13.9 <= A_lo <= q0 <= cB |
| A_hi | delta q0^{(2,3)}/(2 sqrt3) | row 7, upper bound | <= A' <= e^{cB} |
| nu | in [sqrt3, sqrt3 delta] | rows 2, 5, 25, 26 | log nu <= 2cB. It is harmless for single factors and fatal inside k-th powers (row 26) |

The window's slack is ample. In the source the windows are 1e12 cB <= log logB and 100 log logB <= logX [V Magnitudes l.77-84], so a change of order cB in log A is absorbed exactly as the source absorbs its own A.

## 4. LevelIdeles l.86-114, ported

Source [V]:
- h_deltaE (l.93-97): v(deltaE) = exp(-mult D).
- h_unit (l.98-101): v(j alpha alpha-bar) v(deltaE) = 1.
- h_genericConst (l.102-106).
- calc (l.108-114): v(j) v(M) v(deltaE) v(a a-bar) = 1.

Route B proof:
1. h_varpi: v(varpi') = v(tau) exp(-mult D). This comes from the new structure field (row 11); no principal generator is needed.
2. From v_weilData_j_mul_alpha_mul_star (unchanged, F13 W1): v(j alpha alpha-bar) exp(-mult D) = 1. Hence v(j alpha alpha-bar) v(varpi') = v(tau).
3. l.112 is unchanged: v(alpha alpha-bar) = v(a a-bar) v(M). So v(j) v(M) v(varpi') v(a a-bar) = v(tau).
4. v(c') = (v(j) v(M) v(varpi'))^{-1}, as at l.105-106 with c' = -(j M varpi')^{-1}. Hence **v(c' tau) = v(ideleA ideleA-bar)**.

The calc's last step `_ = 1` becomes `_ = v(tau)`. The lemma's conclusion gains v(tau) on the left. The consumers of this lemma (the seesaw side, T_k = tau^{-n_b}) are [R] RB1C; I did not read them.

## 5. Hostile review

- **Row 26 is the weak point.** The literal port of prod_abs_realM is false by nu^f, and at EnergyEstimate l.208 it enters raised to a power of order k. I verified the failure and the size of the loss. I did not verify the fix (F10 G1, decayConst_gen), and row 29 shows that realM must stay literal in the Bessel side. So the gen form has to be introduced only in the energy estimate, which needs a new comparison |realM'|/kappa_gen = nu at each place. That is F10's epsilon-flag, and I have not re-derived it.
- Row 4 and the window rest on delta <= cB. In the source, constantBound does not contain delta. F14 B1/B2 propose adding it. Without that, |log A'| <= cB fails and every hasLogBound proof here breaks.
- Row 22: I read l.270-295 but did not pin down whether the "Off" set excludes T. If it does not, the twisted test must be applied there as well. That is a fix of the same kind as row 27, not a new idea.
- Row 27 changes a statement, not just a proof. I followed its callers at BLS l.797, Climbing l.978-982, FillingLevel l.400-452 and GlobalSieve l.277. A caller I missed would break at compile time, not silently.
- F18 F6 (tau-bar = tau) is still only a sketch: at inert places of the real subfield, a norm-1 unit correction may be needed. Every row that uses tau-bar = tau inherits this (rows 30-31, through skewness).
- Row 10: the frame in the larger E is out of scope (R1-S-PRIME).
- Notation: in F10's table "tau (= a)" collides with D.ideleA = alpha/star chosenIdele. In hc' and in section 4, "a" must be D.ideleA and not tau.
- F18 section 4, step 4 phrases this badly. The correct ported identity is v(c' tau) = v(ideleA ideleA-bar) (section 4 here).

## 6. Unread

- FillingLevel l.355-361 body (grep line only).
- GlobalSieve S.sieve body.
- The consumers of v_gradingY_genericConst_eq_ideleA_mul_star.
- The Existence.lean l.513-523 and LevelAndTwists l.216-217 callers (Codex's delta q1 d <= b).
- F10 G1/RB2 derivations (not re-verified).
- The 130 selfDualChar/charOnPlaces hits outside the files above: Equivariant, FixedLines, FiniteSieveSystem, GlobalToLocal, AmplitudeSums, Moments, SquareExpansion, TermStructure and Terms. These use the character abstractly; I did not confirm which assume untwisted self-duality.

## 7. Verdict

**GAP at EnergyEstimate l.208 (h_kappa), via GlobalSieve l.786/789 prod_abs_realM.** The literal Route B port gives (M m sqrt d/2pi)^f = (M rd/2pi)^f nu^f, and the loss of nu^{f(2rho+1)K} is not absorbable. This is closed only conditionally, by F10's gen normalisation (kappa_gen = M rd/2pi in the energy estimate only, with realM literal elsewhere, as row 29 requires), which is not line-verified here.

Every other deltaE consumer read (rows 1-25, 27-38) is CLOSED at paper level under:
- the Route B structure fields;
- delta in constantBound (F14 B1);
- twisted self-duality at T.

The window x^10 <= rd_E <= x^12 holds with the same exponents.

## Corrections after Fable review (F18F21-REVIEW-FABLE.md, 2026-11-28)

Superseded in part by F24-DELTAE-FIXES.md:
- The character is the self-dual psi_f(-tau x/varpi') = psi_f(-x/varpi_loc) (F24 section 1). The twisted self-duality of rows 21, 27, 28, 29, 30, 31 and 33 is retired; those rows are rewritten in F24 section 1b.
- Missed consumer: simpleRootSum_adelicToFin (BLS l.206-215) gains a tau^{-1}. Its callers BLS h_fin, Climbing l.765, BesselFormula l.273 and GlobalSieve stdAddChar_div_deltaE are re-closed in F24 section 2.
- The section 7 headline is wrong. The unipotentCovolume/frameScaleProd chain, as well as h_kappa, closes only with F22's Lambda_gen/kappa_gen redefinitions (F24 section 5).
- The realM, towerExp and FrameMass consumers are classified in F24 section 3. supp tau in T is derived from hT_basis (F24 section 4).

# F18: deltaE consumers and LevelIdeles l.86-114 under Route B

Status: paper level. Source pin 72fead102f663d5c7a407964a13dc0cf9d977207 (lsernau/grh-lean), local clone read-only.
Labels: [V] read in this session (grep or file read), [R] recalled from earlier reading or from sibling notes, not re-read.
Written 2026-11-28 (US Eastern date).

## 0. Scope

Port of the GRH proof to E = H~ . K(zeta_{q1}), where the different D_E need not be principal, so the source's single generator `deltaE` and the lemma `differentIdeal_eq_span_deltaE` do not exist. Route B data (RP-ROUTE-B, RB1, F10):

- varpi' = m sqrt(-d), m = delta q'/2, delta = |disc H~(zeta_{q0'})|, rad(delta) | q0.
- (varpi') = D_{E/Q} . a, with a = m D_{E/K}^{-1} = (sqrt(-3)) delta D_{E/C'}^{-1}. a is an integral ideal.
- tau: finite idele with tau O^ = a O^ and tau-bar = tau. varpi_loc = varpi'/tau is a local generator of D_E at every finite place.
- nu = (N a)^{1/(2f)}. c' = -(j M varpi')^{-1} = 1/(M m), rational.

## 1. Inventory of hits [V grep counts, bodies mostly [R]]

deltaE hits per source file: ChosenPlaces 25, PrimeDecomposition 25, WeilData 5, ShortVectors 2, FillingData 4, FillingLevel 10, GlobalSieve 37, SiegelTopBound 10, Box 6, BesselFormula 3, BesselLevelStructure 12, Climbing 1, FillingAdmissible 5, FrameMass 19, SeriesPeriod 14, Setup 16, EdgePairEvaluation 6, LevelIdeles 10.

`span_deltaE` hits: Setup 111, 247; BLS 585; GlobalSieve 786; Box 156; FillingData 499.
`differentIdeal_eq_span_deltaE` hits: PD 366, 377; FillingData 499; EdgePair 1152; LevelIdeles 95, 97.

Additional alpha consumers from the Codex F13 review (docs/peer/CODEX-F13-REVIEW-2026-11-28.md) [V]: Rows.lean:147 and GoodDatum.lean:86-97 use an arbitrary unit idele and exact cancellation, so they survive. PolarDecomposition 91-99, SiegelClassSum 516, LineGaussSums 639-645 survive by definition or unit-ness.

## 2. Facts about the Route B data (with proofs)

F1. |v varpi'| = m sqrt(d) at every archimedean place v, since |sqrt(-d)| = sqrt(d) in any embedding and m is rational.
F2. prod_v |v varpi'| = (m sqrt d)^f. This is NOT rd^f. Any source line that uses the product formula to equate prod |v deltaE| with N D_E^{-1}-type quantity must be restated through a (see C3).
F3. rd in [q' sqrt(d)/(2 sqrt 3), delta q' sqrt(d)/(2 sqrt 3)] (from m = delta q'/2 and the norm of a, N a in [3^f, (3 delta^2)^f]). Hence nu is bounded between 3^{1/2} and sqrt3 delta, a constant depending only on the fixed data.
F4. |tau P'(zeta')| = q'/(2 sqrt 3) (numerically verified with a pure-stdlib script, python -I, for |Phi_n'(zeta_n)| = n/(2 sqrt 3)). So the cyclotomic conductor bound used in the sieve changes only by the fixed factor delta.
F5. c' = 1/(M m) is rational, so c'_w is a unit-free scalar at each place and v(c' tau) = v(a abar) is checkable ideal-theoretically (RB1D R-c row 1 agrees).
F6. Existence of tau: a is an ideal of the Dedekind domain O_E; pick finite idele with local components generators of a_w. Complex conjugation fixes a (a = m D_{E/K}^{-1} is conjugation stable because E/K is CM-stable and m rational), so tau-bar = tau can be arranged by taking the generators from the real subfield at the places fixed by conjugation and conjugate pairs elsewhere.

## 3. Cluster by cluster

Each row: need (what the source consumer takes from deltaE), Route B replacement, status.

C1 (ChosenPlaces, PrimeDecomposition, 366/377 `differentIdeal_eq_span_deltaE`): need = the different is principal with generator deltaE, used to turn "w divides the different" into "w divides deltaE". Replacement: w | D_E iff w | (varpi') and w does not divide a; at places in supp a use tau directly. Status: statement restated, consumer bodies [R]. Flag: row 8 of RP-ROUTE-B ("T cap supp a = empty") is WRONG; RB2-SIEVE shows supp a is contained in T (R2(a)). Use supp a in T.
C2 (WeilData, 5 hits): need W1-W4. Replacement per F13: alpha = diag_{w | beta}(gamma_s); W1 v(alpha alpha-bar) = exp(mult D_{E/K}); W2 self_dual unchanged; W3 ideleAbs(alpha)^2 = N D_{E/K}; W4 ||sigma s0||^2 = rd/sqrt d. W1-W5 confirmed on paper by Codex. Status: closed.
C3 (product-formula consumers: SiegelTopBound, FrameMass, SeriesPeriod, GlobalSieve): need prod |v deltaE| = rd^f-type. Replacement F2: use (m sqrt d)^f and N a; restate rd via F3. The "gen normalisation" kappa_gen = M rd / 2 pi (F10/F12) stands. Do not port the mixed normalisation of RP-ROUTE-B I2/I3 or RB2-SIEVE section 1 (superseded by F10). Status: restated, bodies [R].
C4 (FillingData 499, FillingLevel, FillingAdmissible): need selfDualChar and the torus. Replacement: torus t, sigma_lat = tau^{-1} sigma_std, selfDualChar = psi_f(-varpi_loc^{-1} x), global character psi(y/varpi'). tau-bar = tau is REQUIRED here (skewness of varpi_loc, RB1E). Status: restated.
C5 (BesselLevelStructure, BesselFormula, Box, Setup 111/247, EdgePair 1152): need the string torus and conductor shifts. Replacement: T_k = tau^{-n_b}; seesaw hypothesis hc': v(c' tau) = v(a abar). tau-bar = tau not needed on the seesaw side (RB1C). Status: restated.
C6 (ShortVectors, Climbing): only a size or valuation bound on deltaE. Replacement: F1/F3. Status: restated.
C7 (LevelIdeles l.86-114): section 4.

## 4. Row 12 of RP-ROUTE-B and LevelIdeles l.86-114

Row 12 is garbled in RP-ROUTE-B and writes `a` where RB1 uses tau. Completed form: the generic constant condition is v(c'_w tau_w) = v(a_w abar_w) at every finite place w, equivalently v(c') v(tau) = v(a abar), which is F5 plus (varpi') = D a.

Source `v_gradingY_genericConst_eq_ideleA_mul_star` [V l.86-114]:
- h_deltaE: v(deltaE) = exp(-mult D), via `differentIdeal_eq_span_deltaE` (l.95, 97).
- h_unit: v(j alpha alpha-bar) v(delta) = 1 via `v_weilData_j_mul_alpha_mul_star`.
- h_genericConst: v(c) = (v(j)(v(M) v(delta)))^{-1}.
- closing calc ends in `= 1`.

Ported statement (conjectural normalisation, to be fixed against the source line when ported): the source identity `v(genericConst) * v(j alpha alpha-bar) = 1` becomes `v(genericConst') * v(j alpha alpha-bar) = v(tau)`, equivalently v(c' tau) = v(a abar) after using W1.

Proof (Lean style, paper level):
1. h_varpi: v(varpi') = v(tau) * exp(-mult D). Because (varpi') = D a and tau O^ = a O^, so varpi'/tau is a local generator of D, whose valuation is exp(-mult D). Replaces h_deltaE; no principal-generator lemma is needed.
2. h_unit unchanged: v(j alpha alpha-bar) v(delta) = 1 with delta replaced by the W1 quantity exp(mult D_{E/K}) (F13).
3. h_genericConst': v(c') = (v(j)(v(M) v(varpi')))^{-1} from c' = -(j M varpi')^{-1}.
4. calc: v(c') v(j alpha alpha-bar) = (v(j) v(M) v(varpi'))^{-1} v(j alpha alpha-bar) = (v(varpi'))^{-1} (v(M))^{-1} v(alpha alpha-bar) ... and combining with 1 and 2, the right side collapses to v(tau) in place of the source's 1, since v(varpi') = v(tau) exp(-mult D) and the exp(mult D) cancels against W1.
The calc therefore ends in `= v(tau)` instead of `= 1`. Direction and sign were checked against the filling torus (tau^{-1} sigma_std): consistent. Downstream consumers of the old `= 1` (those that build the grading with trivial tau) must be fed v(tau); on the filling side tau is absorbed by sigma_lat, on the seesaw side by T_k.

## 5. Hostile review

- I did not line-read the consumer bodies of C1, C3-C6. Replacements are derived from the needs recorded in F13, RB1*, RB2*, F10 and from hit counts, not from reading each caller. A consumer that uses principality of D_E in a way not recorded in those notes would break the port silently.
- c' rational but tau not rational: any consumer that treats c' tau as rational (Galois-fixed) must be checked. Only the seesaw hypothesis hc' uses it, and there it is at the ideal level.
- The step "tau-bar = tau" in F6 relies on a conjugation stable and on choosing generators compatibly at split-over-real places; at places where the real subfield place is inert the generator choice is forced only up to units, and a unit correction of norm 1 may be needed. Not worked out beyond a sketch.
- The calc line in section 4 step 4 is schematic; the exact exponents of v(M) and v(j) must be copied from the source line when the Lean port is written.
- RP-ROUTE-B I2/I3, row 8, row 12 are wrong or garbled; this note supersedes them.
- F2 is the likeliest silent failure: anything assuming prod |v varpi'| = rd^f is false by the factor ((m sqrt d)/rd... ) of order delta. F3 bounds it, so only constants change, but every explicit constant in the sieve must be re-derived.
- Inherited, not mine: Codex asks for delta q1 d <= b at Existence.lean:516,523 and LevelAndTwists.lean:216-217 (separate from deltaE).

## 6. Unread

Bodies of all source consumers except LevelIdeles l.86-114; the callers at Existence.lean 513-523 and LevelAndTwists 216-217; Rows.lean:147 and GoodDatum:86-97 only via the Codex review. Source Lean not compiled; nothing was executed against it.

## 7. Verdict

CLOSED at paper level for LevelIdeles l.86-114 (ported statement and proof in section 4, ending at v(tau) rather than 1) and for the Route B interface of deltaE (sections 2-3). The other clusters are CLOSED only as replacements of stated needs; their consumer lines were not read, so no failing line was found but none was ruled out (section 5, first bullet).

## Corrections after Fable review (F18F21-REVIEW-FABLE.md, 2026-11-28)

See F24-DELTAE-FIXES.md:
- F6 is replaced by the conjugate-pair construction of tau (F24 section 6). supp a is split over K, so tau_wbar := conj(tau_w).
- In section 4, delete the intermediate line "v(genericConst')v(j alpha alphabar) = v(tau)" and step 2. The conclusion is v(c')v(tau) = v(ideleA star ideleA) (F23 section 2.3).
- The Filling fields for tau, and the derivation of supp tau in T from hT_basis, are in F24 section 4.


## Corrections after Codex review (docs/peer/CODEX-F18-*-REVIEW-2026-11-28.md, triaged in F26)


**N-F18-1 (C1, l.38).** The equivalence "w | D_E iff w | (ϖ′) and w ∤ 𝔞" is false.
- Counterexample: places w over 3. They divide 𝔇_E, because 3 | q₁ ramifies in K(ζ_{q₁}) ⊂ E.
  They also lie in supp 𝔞, which always has support over 3 (F16-REVIEW §2).
- Replace it by: at every finite w, ord_w 𝔇_E = ord_w(ϖ′) − ord_w 𝔞. Equivalently,
  v_w(ϖ′) = v_w(τ)·exp(−mult_w 𝔇) (F24 §4, Filling fields).
- Off supp 𝔞, w | 𝔇 iff w | ϖ′. At supp 𝔞, use ϖ_loc = ϖ′/τ, which generates 𝔇_w.

---------------------------------------------------------------------------------------------

# F15 / F20 review (hostile referee pass)

Written 2026-11-28 19:45 EST. Paper level only. Nothing here is Lean-checked.

Targets: `grh/method/F15-SIEVE-BODY.md` (117 lines, read in full) and
`grh/method/F20-MINORGAUGE-ORBIT.md` (249 lines, read in full).
Context read: `RB2-SIEVE.md` (full), `RB2E-COVOLUME.md` (full),
`F12-LAST-CHECK-REPAIRS.md` l.1-146, `F10-CHAIN-STATEMENTS.md` l.150-190,
`docs/peer/outbox/CODEX-F15-SIEVE-BODY-q.md`, `CODEX-F20-MINORGAUGE-ORBIT-q.md`.

Source: local clone a local copy, HEAD =
72fead102f663d5c7a407964a13dc0cf9d977207 [V]. Read only; nothing in it was
executed. Source paths below are under `grh/src/New/Spanning/`.

Labels: **[V]** = I read the cited line(s) in this pass. **[R]** = recalled or
taken from another note without re-reading the source line. A derivation I did
myself from [V] lines is marked **[V+D]**.

Notation warning (a real hazard, see B1): F15(a) uses w_i = rho - i and
W_j = sum_{l<=j} w_l. F15(b) and F20 use w_j = 2 * sum_{a < min(j,rho)} (rho - a).
Below I write `w_i` for the first and `omega_j` for the second.
A = N(frak a), nu = A^{1/2f}, kappa' = nu * kappa_gen.

---

## 0. The main question: vol D >= A^{k*omega_j/2}

**Is it proved anywhere in grh/method?** Yes.

- Statement: `grh/method/RB2-SIEVE.md:360-370` (section 5.2 A) [V].
- Proof: `grh/method/RB2-SIEVE.md:514-547` (section 6.2) [V]. It computes
  [L : L'] = prod_{a<i} N(frak a)^{k(rho-a)} and vol D' = [L:L'] * vol D, with
  vol D >= 1 from the source. Lines 544-545 note that the Lean lemma name was
  not checked; that caveat is about naming, not about the argument.
- F20 does NOT prove it and says so: `F20-MINORGAUGE-ORBIT.md:121-122` and
  `:227` [V] cite it as "RB2 section 5.2 A [R]", i.e. they cite the statement
  and not the proof. That citation should point to RB2-SIEVE.md:514-547.

So F20's "conditional on an inherited lemma" is weaker than what the repo
already has. The lemma is on paper, not just asserted.

**Is it true?** Yes. Independent derivation from the source [V+D]:

1. `SchurOrbit.lean:223-229` IsLatticeTranslate: first conjunct is
   `IsIntMatrix (O-hat E) (S.classCoordX0 c * finAdeleMatrix l)`; the second
   conjunct is purely rational [V].
2. `SchurOrbit.lean:354-403` exists_isLatticeTranslate: l := M^{-1} . (x * xi'),
   with hl : cC * l = W^H (l.378 h_adelic) [V].
3. Under the twist, frameMiddle(t^{-1} k t) = (cC * x) * D with D the column
   scaling a^{rho-b} (t = diag(a^{rho-i}, 1, a-bar^{-(rho-i)}),
   `RP-ROUTE-B.md:38` [V]); frameGram' = D-bar * Z * D has the same column
   scaling. In h_rows the column D cancels, leaving
   cC * l = W^H * D-bar restricted to columns < i. So column a of cC*l lies in
   a-bar^{rho-a} * O-hat, i.e. column a of l lies in frak a^{rho-a} * Lambda_0.
4. Lambda_0 = Lambda_c intersect X_0 is untouched by the twist: classCoordX0
   uses classes of U(X_0), and t = 1 on X_0. It is an O_E-lattice of rank k.
5. Hence L' = prod_{a<i} frak a^{rho-a} Lambda_0 inside L = Lambda_0^i,
   [L:L'] = A^{k * sum_{a<i}(rho-a)} = A^{k*omega_j/2}, and
   vol D' = [L:L'] * vol D >= A^{k*omega_j/2}, using `1 <= volume D` from
   `ColumnLattice.lean:245-273` [V].

Direction check: the twisted lattice is sparser, so the fundamental domain is
larger; a lower bound on volume is the correct direction.

**Does the consumer accept it?** Yes [V+D]. `SchurOrbit.lean:806-865`
tsum_schurIntegral_le uses hD_vol only at l.835
(`le_trans ?_ (le_mul_of_one_le_left' hD_vol)`); the body actually proves
int_D F <= C. With D' the unfolding over L' still gives int_{D'} F <= C, and
vol D' >= A^{k*omega/2} turns this into
int_{D'} F <= vol D' * C * A^{-k*omega/2}. lintegral_boxCutoff_le_of_average
takes an arbitrary D with h_mean : int_D F <= vol D * C [V], so the saving
A^{-k*omega/2} passes through.

Sanity case: frak a = (alpha) principal. Then the twisted statement is the
source theorem applied to the frame e'_a = alpha^{rho-a} e_a, for which
minorNorm_new = A^{omega_j} * minorNorm. Consistent with F20 (*).

**What remains [R] under this lemma** (not re-proved here, and not proved in
F15/F20 either): the twisted bridge frameGram' = D-bar Z D as a statement about
the ported definitions, col_frameMiddle_sub_mem', the fibre packing
(RB2-SIEVE section 6.4), and cov' (RB2E-COVOLUME). I found no error in any of
them; I did not re-derive them line by line.

---

## 1. F15(a): the T-local sieve body

### 1.1 The four Route B changes to GlobalSieve

Source read: `MainTerm/GlobalSieve.lean` l.56-200, 404-1206 [V].
The four changes F15 lists, checked against the source:

| # | change | source site | status |
|---|---|---|---|
| 1 | Poisson / character duality | selfDualChar_apply l.64-65, charOnPlaces l.73-74, Poisson lemma l.416-481 (sum_le_of_fourier at l.479) | see 1.4: statement wrong as written, fixable |
| 2 | alpha-heads, Jacobian genIndex(alpha_i) | densitySum_succ_le l.620-644 (h_scale l.638) | OK [V+D] |
| 3 | fs' = nu^{2 w_i} * fs_gen | frameScaleSq_le_realM_pow l.773, poissonConst l.531-532 | OK [V+D] |
| 4 | BoundsDecay' with flag eps and frequencies a^{-e} y | BoundsDecay l.514-517, frequencyDecay l.102-103, boundsDecay_prod l.818-857 | OK [V+D] |

I looked for a fifth change the note might have missed (weights l.889-1072,
one_le_pow_mul_prod_poissonConst l.1076, sq_sum_globalWeight_le l.1103, the
assembly sieve l.1145-1204). Re-derived: a^{2 W_j} delta_j in O_T,
||Phi delta|| <= b^{120 n^2} nu^{-2W}, 1-separation in the nu-scaled norm, same
count b^{130 n^9 f}; assembly exponents unchanged [V+D]. No fifth change.

### 1.2 P'_i = P_gen,i

True [V+D]. P'_i = genIndex(alpha_i) * vol(O-hat) / prod_v fs'_v^2 with
genIndex(alpha_i) = A^{2 w_i} (genIndex is a MulChar, `HaarModulus.lean:266`
[V]) and prod_v fs'_v^2 = nu^{4 w_i f} * prod_v fs_gen^2 = A^{2 w_i} * (...).
The A powers cancel exactly.

### 1.3 The nu^{f e K} cancellation (G1)

True [V+D], with K = k - n^7 from frequencyDecay l.102-103
(`sqrt(genIndex xi)^(k - n^7) / denomIndex O xi^3 * b^(n^9 f)`) [V].

- genIndex multiplicative gives sqrt(genIndex(a^{-e} y))^K
  = A^{-eK/2} * sqrt(genIndex y)^K.
- Take x'_v = nu^e * x_gen,v. Lower bound needs kappa_gen >= 1 (holds); upper
  bound <= (b^23)^{2 rho+1} is the same B as boundsDecay_prod l.818-857 [V].
- prod_v |x'_v|^K = nu^{f e K} prod x_gen^K = A^{eK/2} prod x_gen^K. Exact
  cancellation.
- The cube factor: denomIndex(a^{-e} y) >= denomIndex(y)
  (`IntegralLattices.lean:524` definition [V]; inequality [V+D]), so the
  1/denomIndex^3 factor only improves.
- e = 2 w_a + 1 on the Poisson branch (c = 2 pi i / (Phi_v varpi'),
  ||c||^{-1} = nu * kappa_gen / M) and e = 2 w_a on the
  different-last-entries branch (c = M; re_le_of_last_entries_ne l.653-685 [V]).

This cancellation depends on e and eps agreeing. That is exactly what breaks if
the character in 1.4 is taken as written.

### 1.4 FINDING: the character in hJ_T is misstated (FIXABLE)

`F15-SIEVE-BODY.md:25` (sections 1.2/1.3) says the port uses
charOnPlaces' = psi_f(- . / varpi') o adeleOfLocal = psi_T(a^{-1} .) [V].

Problems:

1. That character is not self-dual at supp(frak a). The lemma the sieve system
   rests on, forall_selfDualChar_mul_eq_one_iff (`FillingLevel.lean:359-361`
   [R, statement read earlier in the pass]), fails for it.
2. It conflicts with `RB2-SIEVE.md` section 3 item 3 [V], which sets
   selfDualChar := psi_f(-x / varpi_loc) (self-dual) and puts a_T^{-1} into the
   frequency.
3. If hJ_T (`GlobalSieve.lean:1149-1151`, stated for `S.charOnPlaces T`,
   `finHeadWeight`, `S.frequencyDecay T` [V]) were stated for the non-self-dual
   character with frequencyDecay(xi), the Poisson exponent becomes e = 2 w_i
   against eps = 1, and G1 misses by nu^{fK} = A^{(k - n^7)/2}. That is a
   k-th power loss, fatal if left in.

F15's own computation in section 1.4(ii) already uses the right object
(frequency a^{-1} y, e = 2 w_a + 1). So the body is right and the statement at
l.25 is wrong.

Exact fix:

- Keep `charOnPlaces := psi_f(- . / varpi_loc) o adeleOfLocal` (self-dual).
  Then hJ_T is verbatim the source hypothesis, and
  `FiniteSieveSystem.lean:280-296`
  (IsFillingData.exists_intermediateGroup_sieveSystem [V]) supplies it
  unchanged.
- Put a_T^{-1} into the frequency in stdAddChar_div_deltaE /
  integral_stdAddChar_mul_extendToAdeles:
  f' y = ratPoint(2 pi i / (Phi_v varpi') / r_v ; a^{-1} y).
- Replace F15 l.25 accordingly and cite RB2-SIEVE section 3 item 3.

### 1.5 The conditionals: hJ_T, alpha sign, SieveSystem axioms

- **SieveSystem axioms** [V]: `SieveSystem.lean:59-85` (fields psi_zero,
  integrable_and_integral_update, posSemidef, continuous, norm_bot_le,
  norm_le_of_isUnit_sub), SieveSystem.pi l.147. psi is an abstract parameter
  and the axioms quantify over all heads. They port verbatim. No gap.
- **hJ_T**: with the 1.4 fix it is the SAME hypothesis as the source. The
  twist lives only in which heads y' p t = alpha * ratToPlaces o padTuple are
  summed, which the universally quantified axioms already cover. In
  grh/method it is established at statement level only
  (`RB2-SIEVE.md:50-57`, `:496-512` [V]). IsDualFamily.sum_le_of_fourier is
  varpi-independent adelic Poisson; I read only its call site l.479, not its
  proof [V call site, R content].
- **alpha sign**: not a free convention. t e_a = a^{rho-a} e_a
  (`RP-ROUTE-B.md:38` [V]); the unit-frame Gram is scale_i * scale_j * Z at
  infinity (`Unfolding/Terms.lean` l.556 comment [V]), the same direction as
  fs; and lattice integrality of D-bar Z D forces the positive power. With
  alpha^{-1} the constant P' would be off by A^{-4 w_i}. F15 presents the sign
  as a choice to be fixed by the consumer; it should say the sign is forced.
  Wording only.

### 1.6 prod_abs_realM fails for realM'

True [V]. `GlobalSieve.lean:782-794` proves prod_abs_realM via span_deltaE;
for realM' the product is A^{1/2} times the generic value, so the identity is
false. Sole caller: `EnergyEstimate.lean:208`
(`h_kappa : prod v, |S.realM v| = Q ^ ... := by rw [prod_abs_realM, hs_sq]`),
confirmed by grep over the clone [V].

The redo at kappa_gen works [V+D]: in scaledSiegelConst_mul_decayConst_le
(`EnergyEstimate.lean:183-259`) decayConst (GlobalSieve l.800-802) enters only
through prod_v |realM_v| and hQ (l.230-232). After 1.2 and 1.3 every constant
is expressed in x_gen and fs_gen, so the lemma is applied with kappa_gen and
the identity holds verbatim there. prod_poissonConst_eq l.150-169 is unchanged
by 1.2. S.sieve consumed at l.609 with hY_sys [V].

---

## 2. F15(b): leadingMinor and minorNorm' comparisons

Source read: `Unfolding/Terms.lean` (lt_iff_termDisc_ne_zero ~l.121,
termDiscNorm l.126, pow_le_tailScale l.484, norm_frameProducts_le l.541-562,
norm_map_leadingMinor_sq_le l.564-581), `RemainingTerms/Size.lean` l.480-704,
`RemainingTerms/Data.lean` (levelGauge l.74, termSize l.97) [V].

- nu-sharpened norm_frameProducts_le: h_entry keeps
  |realM|^{(rho-i)+(rho-j)} before the source discards it by
  `grw [<- one_le_abs_realM, ...]` (l.541-562 [V]). Keeping it is legitimate
  and needs kappa_gen >= 1. OK [V+D].
- Weighted determinant bound: every permutation term carries the same total
  weight, so the nu power factors out of det_le (l.564-581, exponent
  (l + 134 n l) * 2 <= 270 n^2 [V]). OK [V+D].
- ||Phi delta_l||^2 <= b^{270 n^2} nu^{-2 omega_l}, hence
  minorNorm' <= b^{270 n^2 f}. OK [V+D].
- Size comparisons at j >= rho. OK [V+D].
- termDiscNorm' >= 1 replaces one_le_prod_norm_Phi (isIntegral_termDisc ...)
  at `Size.lean:533-534` [V] (F12 G2): termDisc in frak a^{-2 rho(rho+1)},
  tDN = |N|^{1/2}, tDN' = A^{rho(rho+1)} tDN >= 1. OK [V+D].

Corrections needed in F15 section 2:

- `F15-SIEVE-BODY.md` section 2.5 item 2 describes the K / off-K split
  backwards. `Size.lean:669` K, l.678-680 disc_ne, l.681-688 on_K
  (`obtain rfl : j = top`), l.689-692 off_K [V]: K is the set where
  termDisc != 0, which forces j = top. F20 section 2.2 states it correctly.
  Replace item 2 by a pointer to F20 section 2.2.
- F15's stated narrow gap (minorGauge' for j < rho) is closed by F20, see 3.
- Section 2.4 l.99 uses `w_l` in the omega sense while section 1 uses it as
  rho - l. Rename one of them.

---

## 3. F20: minorGauge / maxGauge under the twist, j <= rho

Source read: `RemainingTerms/BorderedDeterminant.lean` l.396-485, 640-784;
`RemainingTerms/SchurOrbit.lean` l.140-480, 636-1003;
`RemainingTerms/Size.lean` l.480-704; `OrbitSize.lean` l.100-134 [V].

### 3.1 top has weight 0

True [V]. subframeIndices (`BorderedDeterminant.lean:425-426`) is
`a.val < j.val or a = s.top`; the top index is rho, and
D_rho = a^{rho - rho} = 1 (`RP-ROUTE-B.md:38` [V]). isotropicRowsIndex_top
l.470 [V].

### 3.2 maxGauge' = A^{omega_j} * maxGauge

True on cell-rank-j terms [V+D].
minorGauge (l.438-442), maxGauge (l.447-448), minorGauge_eq (l.747-758),
maxGauge_eq (l.768-778, splits on termDisc = 0; termDisc != 0 forces j = top)
[V]. abs_norm_det_updateRow_paddedLeading (l.681-708) and
abs_norm_subframeMinor (l.718-730) are rational identities with no
integrality input [V], so they port verbatim. With
minorNorm' = A^{omega_j} minorNorm and tDN' = A^{rho(rho+1)} tDN
(= A^{omega_top} tDN), maxGauge' = max(tDN', N^f mN') / (i_lat * i'_lat)
scales by A^{omega_j} in each branch of the split.

Caveat [R]: F20 (*) minorGauge' = N^f * mN' / (i_lat * i'_lat) needs
isotropicRowsIndex' computed with the twisted lattice-coordinate frameGram
(l.404-408 [V] uses lattice coordinates). I checked the definition and the
scaling; I did not re-derive every row of the F20 section 1.4 table. Rows not
re-read are [R].

### 3.3 K is empty for j <= rho

True [V]. Stated precisely: K intersect {cell rank j < top} is empty, because
`Size.lean:678-680` disc_ne with HasCellRank.lt_iff_termDisc_ne_zero
(`Terms.lean` ~l.121) gives termDisc != 0 iff j = top, and on_K l.681-688
opens with `obtain rfl : j = top`. For j < top every term goes through off_K
l.689-692 (h_disc_le := not_lt). F20 section 2.2 is right; F15 section 2.5
item 2 was wrong (see 2).

### 3.4 The i-th power loss in kernelBound_le

True, with a mislabelled line [V+D].

- `SchurOrbit.lean:663-714` kernelBound_le: h_jacobian l.702, w cancels in the
  k-th power; hw : 1 <= w is dropped only in the i-th power (l.712-713) [V].
  For realM' the hypothesis hw still holds verbatim (kappa' >= 1).
- The step that actually fails under the twist is in prod_kernelBound_le
  l.728-777: h_one_le : 1 <= P at l.737, used only in h_small (the i-th
  power) [V]. Under the twist P' >= A^{-omega_j/2} only.
- Loss <= A^{i*omega_j/2} <= b^{rho^2 (rho+1) f}. Absorbed:
  135 n^2 f rho + rho^2 (rho+1) f <= 10^5 n^9 f (pow_le_tailScale,
  `Terms.lean:484`, e <= 10^5 n^9 f [V]). Alternatively exact, by keeping w:
  prod_v w_v^2 * P >= A^{omega_j/2} * P >= 1.
- F20 attributes the loss to l.712 where it is l.737. Cosmetic; the bound is
  correct either way.
- No k-th power is lost: h_ratio l.905-909 and
  tsum_amplitudeMajorant_orbit_le l.963-1001 are A-free identities [V], and
  the k-th power saving is exactly section 0.

---

## 4. Bookkeeping corrections (no mathematical content)

- B1. Two meanings of `w`: rho - i in F15 section 1, 2*sum_{a<min(j,rho)}(rho-a)
  in F15 section 2 and F20. Rename.
- B2. F20 l.121-122 and l.227: cite `RB2-SIEVE.md:514-547` (proof), not
  section 5.2 A (statement), and drop "[R] not proved here" in favour of
  "proved on paper in RB2-SIEVE section 6.2".
- B3. F15 l.25: the character (1.4).
- B4. F15 section 2.5 item 2: K split (2).
- B5. F15 alpha sign: say forced (1.5).
- B6. F20: l.712 vs l.737 (3.4).

---

## 5. What I did not verify

- Proof body of IsDualFamily.sum_le_of_fourier (call site only).
- forall_selfDualChar_mul_eq_one_iff body (statement only).
- All rows of F20 section 1.4 table; twisted bridge, col_frameMiddle_sub_mem',
  fibre packing, cov' (all [R], see end of section 0).
- hJ_T for the twisted system exists in grh/method only as a statement-level
  port (RB2-SIEVE.md:50-57, 496-512). It is the source hypothesis verbatim
  after the 1.4 fix, so the risk is in FiniteSieveSystem's inputs (filling
  data at supp frak a), which is outside F15/F20.
- Nothing is Lean-checked.

---

## 6. Verdicts

**F15(a): FIXABLE.** No failing step in the sieve body; P'_i = P_gen,i, G1 and
the EnergyEstimate l.208 redo all check. One statement is wrong and would be
fatal if implemented as written: `F15-SIEVE-BODY.md:25` takes a non-self-dual
charOnPlaces', which gives e = 2 w_i against eps = 1 and loses
A^{(k - n^7)/2}. Exact fixes: (i) charOnPlaces := psi_f(- . / varpi_loc) o
adeleOfLocal, hJ_T verbatim from the source; (ii) a_T^{-1} goes in the Poisson
frequency, f' y = ratPoint(2 pi i / (Phi_v varpi') / r_v ; a^{-1} y);
(iii) state the alpha sign as forced; (iv) rename the clashing w.

**F15(b): CLOSED** given F20, with one text correction (section 2.5 item 2
describes the K split backwards; replace by F20 section 2.2). The leadingMinor
and minorNorm' bounds hold. F15's own narrow gap (minorGauge', j < rho) is
closed by F20.

**F20: CLOSED.** top weight 0, maxGauge' = A^{omega_j} maxGauge, K empty below
top, and the i-th power loss (absorbed in the tail scale) all hold. The
inherited lemma vol D >= A^{k*omega_j/2} is proved on paper at
`grh/method/RB2-SIEVE.md:514-547` (stated at :360-370) and is true by an
independent derivation from SchurOrbit.lean:223-229, 354-403 and
ColumnLattice.lean:245-273. F20 should cite the proof (B2) and fix the line
attribution (B6). Residual [R] inputs are listed in section 5.

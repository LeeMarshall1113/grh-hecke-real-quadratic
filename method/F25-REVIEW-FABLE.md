# F25-REVIEW-FABLE -- hostile review of F25-DELTAE-FIXES-2.md

Reviewed against the read-only clone a local copy (commit 72fead1).
Math only: nothing was built or run. Every line number below was read in the source.
Tags: [S] = read in the Lean source; [M] = checked by hand; [NV] = not verified.

**Overall verdict: FIXABLE. No real hole (GAP) found, but F25's own verdict "closed" is too
strong.** Four statements in F25 are wrong as written (one would not compile, one keeps a false
lemma, one cites a source that does not contain the bound, one mis-states which lemma changes),
and eight line citations are off. The fixes are listed per item and collected in section 8.

Notation as in F25: ϖ′ = m√−d, m = δq′/2, (ϖ′) = 𝔇_E·𝔞, A = N𝔞, ν = A^{1/2f},
κ_gen = M·rd/2π, |realM′| = ν·κ_gen, τ a finite idele with τÔ = 𝔞Ô and τ̄ = τ.

---

## 1. P3 -- exponent in Packing's downward induction: CORRECT

- Entry (a,b) of a twisted translate is τ^{a−b}γ_ab, so γ_ab ∈ 𝔞^{b−a}; the last column
  (b = ϱ, t = 1) is consistent with this. This agrees with RB2-SIEVE §6.4. [M]
- New `one_le_pow_mul_norm_basisScale_div` (source l.229-244, h_quot l.235-236 [S]):
  the claim ν^{a−b} ≤ b^{23ϱ}·(νκ_gen)^{a−b} is equivalent to 1 ≤ b^{23ϱ}·κ_gen^{a−b}. For a ≥ b
  it needs κ_gen ≥ 1; for a < b it needs κ_gen ≤ b^{23} and b−a ≤ ϱ. Both hold given
  1 ≤ ν, 1 ≤ κ_gen, νκ_gen ≤ b^{23}. Direction and exponent are right. [M]
- The calc at l.335-343 [S] closes with the rigidity lemma at exponent e = b−a.
- Each changed lemma has exactly one caller (l.316, l.337) [S].

Corrections (do not affect the verdict):
- `h_exp` is at **l.329-332**, not l.326-329 (l.326-328 is the `obtain w`).
- `h_rigid` (l.304-313) must gain the exponent e as a parameter; F25 does not say so.

## 2. P1 -- keep the ν factor; ideal rigidity lemma: CORRECT

- frameProducts entry (a,b) lies in 𝔞^{−(2ϱ−a−b)}; this uses τ̄ = τ. [M]
- |t| = (νκ_gen)^{2ϱ−a−b} ≥ ν^{2ϱ−a−b} needs κ_gen ≥ 1 only. Source: t at l.196, ht l.197-199,
  calc l.207-208 [S].
- **Rigidity lemma, norm argument** (the point I was asked to attack). Claim: x ∈ 𝔞^e and
  ‖Φ_v x‖ < ν^e at every infinite place imply x = 0, for e ∈ ℤ of either sign.
  Proof check: if x ≠ 0 then (x)·𝔞^{−e} is a nonzero integral ideal, so |N x| ≥ A^e (true for
  negative e because the fractional ideal 𝔞^e has norm A^e). All places of E are complex, so
  |N x| = ∏_v ‖Φ_v x‖² < (ν^e)^{2f} = A^e. The inequality is strict because f ≥ 1 and ν^e > 0.
  Contradiction. No use of old deltaE, no use of principality of 𝔞. [M]
- e = 0 recovers `New.eq_zero_of_forall_norm_lt_one` (SUnitsAndClassNumber **l.211-217**; F25
  says 211-218) [S]. Its five users (Packing l.311, Box l.92, FrameCount l.113, FiniteVolume
  l.487, FirstMinimumShortBases l.567) [S].

I could not break it.

## 3. The A^{kΣ} site: SchurOrbit l.821-838 vs ColumnLattice l.245: FIXABLE

Substance, checked against source, holds:
- `exists_isAddFundamentalDomain_columnLattice` (ColumnLattice l.245-273) concludes
  `1 ≤ volume D ∧ volume D ≠ ⊤` and has the single caller SchurOrbit l.821 [S]. F25 is right that
  this, not a line inside SchurOrbit's body, is where the missing factor lives.
- ∫_D F ≤ C does not depend on vol D (it comes from unfolding, h_unfold + hφ_int) [S].
- The coset count in `tsum_orbit_le_of_isLatticeTranslate` (l.413-472) is isotropicRowsIndex^k
  in lattice coordinates; with the twisted `IsLatticeTranslate` (column a in τ^{ϱ−a}Λ̂₀) it stays
  isotropicRowsIndex′^k, and `exists_isLatticeTranslate` (l.354-403) produces exactly that with
  Z′ = D·Z·D̄ [S]. F25 lists this body as "not read"; I read it and the claim holds.
- [L : L′] = A^{kΣ_{a<i}(ϱ−a)}, so vol D′ = [L:L′]·vol D ≥ A^{kΣ}. The mean-value step then
  yields a point with value ≤ C/vol D′ ≤ A^{−kΣ}·C. Direction is right. [M]
- Output minorNorm′^{−k/2} with √minorNorm′ = A^Σ·√minorNorm is consistent. [M]

What is wrong as written:

(a) **Line numbers.** `obtain D` is l.820-821; the step `le_trans ?_ (le_mul_of_one_le_left'
hD_vol)` is **l.835** (F25: "about l.838"); `kernelBound_le` is **l.663-714** (F25: 663-736);
`prod_kernelBound_le` is **l.728-777** (F25: 745-776); `h_one_le` is **l.737-738** (F25:
756-757, which is the calc that uses it).

(b) **F25 contradicts itself on kernelBound_le.** It calls `kernelBound_le` "literal" and puts
the change in `prod_kernelBound_le` ("keep ν^Σ"). But the ν factor is discarded *inside*
`kernelBound_le`, at l.712-713, by the gcongr against `1 ^ 2`. A literal `kernelBound_le` has
already lost it; nothing downstream can keep it.
**Fix:** change the *statement* of `kernelBound_le`: the first factor's denominator becomes
ν^{2Σ}·(old), per place, proved by replacing the `1 ^ 2` step with ν^Σ ≤ |realM′|^Σ (needs
κ_gen ≥ 1). The per-place power is **ν^{2Σ}, not ν^Σ**; the product over f places is then
ν^{2fΣ} = A^Σ, which is what cancels against P ≥ A^{−Σ} in `h_one_le`.

(c) **The new ColumnLattice lemma cannot keep the old shape.** The existing lemma is generic in
the index type ι [S]. The twisted lattice has column-dependent exponents, so the new lemma must
be stated for ι = Fin (min ϱ j) with the exponent function, and must re-establish
DiscreteTopology and the span/IsZLattice instances for L′. It also needs either "two fundamental
domains of the same lattice have equal measure" or an explicit union-of-cosets construction of
D′ from D. F25 states the conclusion only.

(d) C must be redefined as A^{−kΣ}·C *before* `lintegral_boxCutoff_le_of_average` is applied,
otherwise h_mean′ proves the old bound. F25 does not fix the order.

Not F25's scope but still open: the `unipotentCovolume` factor inside
`lintegral_boxCutoff_le_of_average` (RB2e).

## 4. B2 -- ReducedPoints l.308 / l.470; no lattice closure needed: CORRECT

- `Filling.existsUnique_mul_mem_box` (LatticeCovolumes l.604-613) takes
  `L : ∀ i, AddSubmonoid (V i)`, `F : ∀ i, Set (V i)`, and hypotheses hF, h_onto, h_mem,
  h_transl. It is position-indexed and has **no closure hypothesis** L_ab·L_bc ⊆ L_ac [S].
  F25 is right; the F24 review's demand for closure was unnecessary. (Closure is a consequence
  of h_mem for the group the caller supplies, not an input.)
- `existsUnique_mul_unitriangular_mem` (l.470-525) passes one L and one D via
  `(fun _ ↦ L) _ (fun _ ↦ hD)` at l.523-524 [S]; making L position-dependent is a change of
  those two arguments only, as F25 says.
- Change 2 (l.308-350, x : 𝓞 E [S]): with the untwisted classCoord row f_b, F·C·t = τ^{ϱ−b}·f_b,
  and x ∈ 𝔞^{b−a} sends it into τ^{ϱ−a}·intVectors. The dual and central Eichler entries scale
  homogeneously (checked via E(cv, c̄⁻¹λ) = E(v,λ) and entry by entry, including b = ϱ). The X₀
  part need not vanish. [M]
- Line citations in this item are correct.

## 5. towerExp classification: CORRECT where checked; per-row table NOT VERIFIED

Verified [S]:
- 512 matching lines in 45 files under `New/`.
- The 35 lines carrying both `deltaE` and `towerExp`, in 7 files (ChosenPlaces 4, ShortVectors 1,
  FillingData 1, FillingAdmissible 2, FrameMass 16, EdgePairEvaluation 4, LevelIdeles 7).
- bigOmega l.204; vacuumScale IntegralVacuum l.311; vacuumRoot WeilData l.470; periodFactor
  TightFrames l.122; jetScale l.126; deltaE def PrimeDecomposition l.353-354; dualVector
  ShortVectors l.272-274. The dependency chain periodFactor → vacuumRoot → α is as stated.
- relDifferentGen occurs in exactly 6 files (ChosenPlaces, PrimeDecomposition, WeilData,
  ShortVectors, TightFrames, JetConjugatesAndBounds), matching F25's consumer list.

Wrong:
- **§5.3 omits a sqrtNegDInE consumer.** F25 lists LocalLoss/Basic, ProductsSpan, ThetaProducts.
  The source also has **WeilData.lean, 11 lines** [S]. Since Route B keeps sqrtNegDInE this is
  very likely harmless, but "consumers [V grep]" is false as a list. Fix: add WeilData and state
  which F13 item (W0-W8) covers those lines.

Not verified [NV]: the individual row counts of the §5.1 table (50/43/42/...), which come from a
scratch script I did not run; the "no" entries in the deltaE column for partner, q₂, l₀, ζ, Φ,
placePerm; the line ranges WeilData l.173-427, TightFrames l.201-274, JetConjugatesAndBounds
l.310-327, LocalLoss/Basic l.168-305, ProductsSpan l.380/871-881, ThetaProducts l.154-158; and
`resolutionForms` at Cases l.81.

## 6. Windows: q′ = c₀·towerDeg, 1 ≤ κ_gen, direct root-discriminant bounds: FIXABLE

Holds:
- (b) q′ = {2,3}-part of q₁ = c₀·towerDeg with c₀ = (q₀)_{2,3}. 18480 ∣ q₀ (FieldsAndPlaces
  l.70) gives 48 ∣ c₀; c₀ ≤ q₀ ≤ constantBound. towerDeg = 3^{log₃ s+5}·2^s (l.103) [S].
- hasLogBound_varpi′: A′ = δc₀/2 ≥ 24, 0 ≤ log A′ ≤ 2·cB; the exponents close against the
  towerDeg instance (Magnitudes l.472-483) and give m√d ≤ x^{12} ≤ b and νκ_gen ≤ b^{23}. [M]
- (c) κ_gen = M·rd/2π ≥ b^{19}·1/(2π) ≥ 1, using `le_M` and `one_le_rootDiscr`
  (AdmissibleData l.277, exists) [S]. Needs Filling.b = D.b, which holds by construction.
- (d) |disc E| = N𝔇_{E/K}·d^f ([E:K] = f, disc K = −d). Lower bound N𝔇_{E/K} ≥ (q′²/12)^f from
  𝔇_{E/K} ⊆ 𝔇_{C′/K}𝓞_E and |Φ′_{q′}(ζ′)| = q′/(2√3) at every place; this needs
  𝓞_{C′} = 𝓞_K[ζ′], which needs gcd(d, q₁) = 1 (`coprime_q₁_d`, l.188) [S][M].
- `rootDisc_mem_Icc` l.433-445 with h_prod at l.434-435, and `hasLogBound_rootDisc` l.449-451
  [S]: these are the lines that use the false product identity, as F25 says.

Wrong as written:

(a) **The upper bound on rd is mis-derived.** F25 gets N𝔇_{E/K} ≤ δ^{2f}(q′²/12)^f and cites
RP-ROUTE-B §2. That section contains only the lower bound. From "𝔞 integral" (A ≥ 1) alone one
gets N𝔇_{E/K} ≤ N(m) = (δq′/2)^{2f}, i.e. δ^{2f}(q′²/4)^f, a factor 3^f weaker. The stated
bound is true, but it follows from **(H4): δ·P′(ζ′) ∈ 𝔇_{E/K}**, which gives
N𝔇_{E/K} ≤ |N(δP′(ζ′))| = δ^{2f}(q′²/12)^f.
**Fix:** cite (H4) (F13/F14), not RP-ROUTE-B §2. With it, q′√d/(2√3) ≤ rd ≤ δq′√d/(2√3), hence
**√3 ≤ ν ≤ √3·δ**. F25's "1 ≤ ν" is true but weaker than what is available; if any later step
wants ν ≤ δ it is false -- the right bound is ν ≤ √3·δ.

(b) Line: `rw [constantBound, ← add_assoc]` is at **l.380**, not l.385.

(c) `abs_log_deltaE_sub_log_rootDiscr_le` is at **l.387-407**, not l.388-412; see item 7 for
why this matters.

## 7. The missed dependency (F25 §5.4, ShortVectors l.697 / l.736): real; repair FIXABLE

- The dependency is real. `one_le_norm_phi_relDifferentGen` (l.697-703) uses
  `D.le_of_hasLogBound : √P.d ≤ τ (P.deltaE D.towerExp)` and `infinitePlace_apply_deltaE`; its
  only user is l.736 [S]. F24's "ShortVectors l.701 literal" was wrong; F25's correction stands.
- `exists_abs_log_le_and_apply_deltaE_eq` (l.354-381) and `hasLogBound_deltaE` (l.421-430) use
  only the cyclotomic chain rule for q₁ and `infinitePlace_apply_deltaE`, no product identity
  [S]. They remain true for the old element in the port. Keeping them is sound.

**But F25 §6(d) also proposes to keep `abs_log_deltaE_sub_log_rootDiscr_le` for the old
deltaE. That is wrong.** Its proof calls `prod_deltaE_eq_rootDiscr_pow` at l.400 [S], which is
proved (PrimeDecomposition l.372-383) from `differentIdeal_eq_span_deltaE` (l.366) [S]. In the
port E = H̃K(ζ_{q₁}) is strictly larger than K(ζ_{q₁}) and the old deltaE does **not** generate
𝔇_E, so both lemmas are false there and the kept lemma has no proof.
**Fix:** delete `abs_log_deltaE_sub_log_rootDiscr_le` (it has no user outside ChosenPlaces [S]),
and delete or restate `prod_deltaE_eq_rootDiscr_pow` and `differentIdeal_eq_span_deltaE`. Their
other users are WeilData l.541 and FrameMass l.208 [S]; F25 does not list them. WeilData l.541
must be reproved under F13 (with |N ϖ′| = A·|disc E|), FrameMass l.208 under the ϖ′ version.

Caveat F25 does not state: "the frame-side lemma then compiles unchanged" is conditional on
R1-S-PRIME. That document replaces the frame by g_s/P′(ζ′) and itself flags a missing lower
bound in its §5. If the frame element changes, the needed inequality is 1 ≤ |P′_{q′}(ζ′)|, not
1 ≤ |P′_{q₁}(ζ)|, and l.697-703 changes with it. This is an open risk outside F25, not a hole in
it, but F25 should not call §5.4 "closed".

## 8. Exact fix list

1. Item 3: change the statement of `kernelBound_le` (first factor carries ν^{2Σ} per place;
   replace the `1 ^ 2` step at l.712-713). `prod_kernelBound_le`/`h_one_le` then use A^Σ·P ≥ 1.
2. Item 3: state the twisted ColumnLattice lemma for ι = Fin (min ϱ j) with exponents; supply
   discreteness/span instances for L′ and the measure comparison vol D′ = [L:L′]·vol D.
3. Item 3: redefine C := A^{−kΣ}·C before `lintegral_boxCutoff_le_of_average`.
4. Item 6: derive the rd upper bound from (H4), not from RP-ROUTE-B §2; record √3 ≤ ν ≤ √3·δ.
5. Item 7: do not keep `abs_log_deltaE_sub_log_rootDiscr_le`; remove
   `prod_deltaE_eq_rootDiscr_pow` and `differentIdeal_eq_span_deltaE` for the old element and
   re-do WeilData l.541 and FrameMass l.208.
6. Item 5: add WeilData to the sqrtNegDInE consumers.
7. Item 1: give `h_rigid` an exponent parameter.
8. Line citations: Packing h_exp 329-332; SchurOrbit 820-821, 835, kernelBound_le 663-714,
   prod_kernelBound_le 728-777, h_one_le 737-738; ChosenPlaces 380 and 387-407;
   SUnitsAndClassNumber 211-217.

## 9. Did any step silently assume the old deltaE?

Two places, both listed above: the kept `abs_log_deltaE_sub_log_rootDiscr_le` (item 7) and the
unlisted users of `prod_deltaE_eq_rootDiscr_pow` at WeilData l.541 and FrameMass l.208. Nowhere
else in items 1-4 and 6 did I find the identity (ϖ) = 𝔇_E or ∏|ϖ|_v² = |disc E| used for the
old element.

## 10. What this review did not cover

- The per-row counts and "no deltaE" classifications of F25 §5.1, and the line ranges listed
  under [NV] in item 5.
- Whether the changed statements elaborate in Lean (nothing was built).
- R1-S-PRIME, F13 and RB2e themselves, beyond the points where F25 leans on them.

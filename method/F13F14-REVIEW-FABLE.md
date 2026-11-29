# F13 + F14: independent hostile review (Fable)

Written 2026-11-28 19:33 EST. Paper level only. **Nothing here is Lean-checked.**
Source: local clone a local copy, `git rev-parse HEAD` =
72fead102f663d5c7a407964a13dc0cf9d977207 [V]. Read as text; nothing executed from it. Paths are
relative to `grh/src/` (`New/...`, `Lib/...`).

Labels: **[V]** I read the line(s) this session. **[R]** recalled, standard, or taken from a project file.

Targets: F13-R1E-DIFFERENT.md (with its Review section) and F14-DELTA-SIZE.md.

## Verdict: **CLOSED** (no real gap in F13 + F14 taken together)

I tried five lines of attack (the five questions) and found no failing line. I found five
bookkeeping corrections (§6); none is mathematical. The closure is conditional on things that are
not in these two files and that I did not re-review: (A0) rad(cond χ · disc F) | q₀, E CM (χ totally
odd or totally even), R1-S-PRIME's frame (Lemmas G and D, sizes), Route B's deltaE chain, and
R5/R8's replacement of "E ⊂ ℚ(μ_{q₁d})".

---

## 1. α idelic; W1-W5; the single point of failure (H3)

**Source facts [V].**
- `α` (New/Derivatives/Field/WeilData.lean l.255-257) is `Units.map (diagonalAtPlaces {w | β ∈ w})`
  of one global unit; `diagonalAtPlaces_apply` (l.199-202) gives component x at w ∈ S and 1 off S.
- l.304-321: the four-way split, with case 1 excluded by β + β̄ = 1 and case 4 by
  `betaKInE_mem_or_star_mem` (l.239-250), whose only input is "the generator divides q₁, and every
  prime of q₁ divides (d+1)/4".
- l.297: `v_star_alpha_apply` is `finAdele_star_apply`, `v_conjLoc`, `v_alpha_apply`, then
  `valuation_star_relDifferentGen`.
- l.399-416: `self_dual` is h_different (generator of 𝔇_{E/ℚ}) + h_unit (l.304) + h_sqrt.

**W0-W2 hold [V + R].** With α_w a local generator of 𝔇_{E/K,w}⁻¹ at every w | β and 1 elsewhere:
- v(α_w) = exp(v_w𝔇) on β, 1 off β. v((ᾱ)_w) = v(α_{w̄}); w̄ | β iff w | β̄; v_{w̄}𝔇 = v_w𝔇 because
  conj is an automorphism of E preserving K.
- Case 4 needs supp 𝔇_{E/K} ⊂ {w | ββ̄}. It holds: δq₁ ∈ 𝔇_{E/K} (§3 below) and
  rad(δq₁) | q₀ | (d+1)/4·(power of 2). I rechecked the arithmetic: d ≡ q₀/2 − 1 mod q₀ and
  16 | q₀ give ℓ | d+1 for odd ℓ | q₀, and v₂(d+1) = v₂(q₀) − 1 ≥ 3, so 2 | (d+1)/4.
- W2 needs only 𝔇_{E/ℚ} = 𝔇_{E/K}·(√−d), the two lemmas already used at PrimeDecomposition
  l.274-275 [V].
- **Inert 2 and 3 (in F).** Nothing in W0-W2 looks at F. 2 and 3 split in K (−d ≡ 1 mod 8, d ≡ −1
  mod 3), so the β- and β̄-places over 2 and 3 are disjoint, and the argument is the same at wild
  places. No extra condition.
- **Primes of q₀, p ≥ 5, w | β.** Case 2 of W1; needs (H3) there. See below.
- **w | β over p ∤ q₀** (such p exist: (d+1)/4 has prime factors outside q₀). v_w𝔇 = 0, so (H3)
  must give a unit. See below.

**W1′ holds [V].** TightFrames l.203-217 uses the generator only to write z ∈ (P′)⁻¹; the trace step
is `differentialIdeal_le_iff` with any nonzero ideal ≤ 𝔇. With z ∈ 𝔇⁻¹ directly it is the same
lemma. h_factor (l.230-239) is idele algebra with `h_one`; removing the P′ factor is harmless.

**W5 holds, with one restatement [V].** `h_norm_gen_eq` (TightFrames l.268-274) is stated for every
u ∈ Φ and proved by `valuation_map_relDifferentGen (galOfPlaceInt u)`. For γ_s that statement is
**false off β** (γ_s has no Galois-invariant valuation there). The port must state it only when
β ∈ placeOfEmb. F13 W5 does say "when β ∈ w_u". That is enough, because `h_norm_alpha_eq`
(l.276-280) goes through `adeleExtension_alpha`, whose value is 1 off β, and membership of β does
not depend on u (h_fixed, l.278). On β: the w_u form one Gal(E/K)-orbit, and v_w𝔇/e_w is constant
on it. `norm_map_chiFin` (Lib/ClassField/HeckeCharacter/AlgebraicValues.lean l.462-469) is stated
for any `[CMType E] [WeilData E]` and any finite idele [V].

**(H3), the single point of failure.** Tested against R4 §3 with Codex's re-specification
(g_s = A g₀ + B g₆; A ≡ 0 mod 6δ₍₆₎, B ≡ 1 mod 6; A ≡ 1, B ≡ 0 mod each prime p ∤ 6 of (d+1)/4).
- *w | β, w | p, p ≥ 5 (ramified or not).* C′/K is unramified at p and E = E₀C′, so E/E₀ is
  unramified at w. Two towers give v_w𝔇_{E/C′} = v_w𝔇_{E/K} = v_{w₀}𝔇_{E₀/K}, with w₀ = w ∩ E₀ and
  e(w/w₀) = 1. So v_w(Ag₀) = v_{w₀}(g₀) = −v_w𝔇_{E/C′} (A is a unit at p). g₆ ∈ 𝔇_{E/C′}⁻¹ (it is
  an 𝓞-combination of the v_k) and v_w(B) ≥ 1, so v_w(Bg₆) ≥ 1 − v_w𝔇_{E/C′} > v_w(Ag₀). Strict
  ultrametric inequality: **v_w(g_s) = −v_w𝔇_{E/C′}**. This covers the unit case p ∤ q₀ too, because
  g₀ is a unit at the unramified places over β.
- *w | β, w | 6.* v_w(Ag₀) ≥ v_w(6) > 0 once δ₍₆₎g₀ is integral at w (true for g₀ ∈ 𝔇_{E₀/K}⁻¹,
  since δ ∈ 𝔇_{E₀/K}, §3). B is a unit at w. g₆ = Σ_{w′} ε_{w′}v_{k(w′)}: the w-term has valuation
  −v_w𝔇_{E/C′} ≤ 0, the others have valuation ≥ 1 − v_w𝔇_{E/C′}. So v_w(g_s) = v_w(g₆) =
  **−v_w𝔇_{E/C′}**. Then γ_s = g_s/P′(ζ′) generates 𝔇_{E/K,w}⁻¹, because 𝔇_{C′/K} = (P′(ζ′))
  (𝓞_{C′} = 𝓞_K[ζ′], disc K = −d prime to 6).
- *No CRT clash* after Codex's change: the modulus 6δ₍₆₎ is prime to every p ∤ 6.
- *g₀ needs one more clause than Codex wrote.* "Generates off 6 and is integral above 6" should be
  "g₀ ∈ 𝔟 := ∏_{w₀|β, w₀∤6} w₀^{−v𝔇}, generating 𝔟 at those places". That element exists in the
  Dedekind domain 𝓞_{E₀}, it is integral at every other place, and it is in 𝔇_{E₀/K}⁻¹ ⊂ δ⁻¹𝓞.
  Weak approximation alone would allow poles off β, and then g ∉ 𝔞₀ on the frame side. This is a
  wording fix; it does not touch WeilData.

**(H3) is not a failure point for WeilData at all.** An element of E with prescribed valuations at
the finitely many places over β exists by independence of valuations, with no size control. F13 §1
already notes that only valuations matter (`chiFin_congr`, Lib/Weil/Construction/FiniteMultiplier.lean
l.680-682 [V]). So `self_dual`, W3, W4, W5 need no CRT. The CRT, Lemma D and the sizes of g_s are
needed only for the **frame** vector g = ζ′β̄^Jγ_s (membership in 𝔞₀ and archimedean size), which
is R1-S-PRIME's. I did not re-review Lemma D [R].

## 2. Sign and normalisation of ideleAbs(α)²; norm_gal_vacuumRoot

- `ideleAbs` (Lib/Adelic/Adeles/IdeleModulus.lean l.66-68) [V]: ∏_{w|∞} ‖x_w‖² · ∏ᶠ_{w finite} ‖x_w‖.
  Squared at the (complex) infinite places, plain norm at finite ones. `ideleAbs_toAdele` (l.122-128)
  proves the product formula with `FinitePlace` norms, so ‖x‖_w = Nw^{−ord_w x} [V the proof line;
  R the Mathlib normalisation].
- ord_w α_w = −v_w𝔇 < 0 gives ‖α_w‖ = Nw^{+v_w𝔇}. With `ideleAbs_star` (l.133) [V]:
  ideleAbs(α)² = ideleAbs(αᾱ) = ∏_w Nw^{v_w𝔇} = **absNorm 𝔇_{E/K}, positive exponent.** F12's
  N^{−1/2} was the sign error; F13 and Codex have it right.
- Cross-check against the source's own formula (WeilData l.498-511) [V]: ideleAbs a² =
  (∏_{v∈Φ} v(P′))², and ∏_{v∈Φ} v(P′)² = |N_{E/ℚ}P′| = absNorm(P′) = absNorm 𝔇_{E/K}. Same number.
- `norm_gal_vacuumRoot` (l.518-541) [V]: l.521-535 use `exists_vacuumRoot_pow_mem`, which rests on
  `WeilData.exists_chiFin_pow_eq_prod` (AlgebraicValues l.443-457, generic in the idele [V]).
  l.536-537: (‖s₀‖²)^f = (‖chiFin α‖²)⁻¹ = ideleAbs α, from `chiAdelic x = υ(x)·√(ideleAbs x)⁻¹`
  (FiniteMultiplier l.669-676 [V]). Only l.538-541 use deltaE.
- Replacement: ideleAbs α = (absNorm 𝔇_{E/K})^{1/2}; absNorm 𝔇_{E/ℚ} = absNorm 𝔇_{E/K}·d^f
  (|N_{E/ℚ}√−d| = d^{[E:ℚ]/2} = d^f); |disc E| = rd^{2f}. So ideleAbs α = (rd/√d)^f and
  **‖σs₀‖² = rd_E/√d verbatim.** Exact, no generator, no archimedean size.

## 3. Which δ: is |disc H̃(ζ_{q₀′})| ∈ 𝔇_{E₀/E₁} for every s?

**True. Proof.** L = H̃(ζ_{q₀′}), E₀ = LK, E₁ = E₀ ∩ C′_s, δ = |disc L|.
1. δ = absNorm 𝔇_{L/ℚ} ∈ 𝔇_{L/ℚ} (the norm of an ideal lies in it).
2. 𝔇_{L/ℚ}𝓞_{E₀} ⊂ 𝔇_{E₀/K}. Two proofs. (i) d ∤ disc L, so K ⊄ L, L ∩ K = ℚ, [E₀:K] = [L:ℚ] and
   Tr_{E₀/K}|_L = Tr_{L/ℚ}. Then 𝔇_{E₀/K}⁻¹ = {x : Tr(x𝓞_{E₀}) ⊂ 𝓞_K} ⊂ {x : Tr(x𝓞_L𝓞_K) ⊂ 𝓞_K}
   = 𝔇_{L/ℚ}⁻¹𝓞_K ⊂ 𝔇_{L/ℚ}⁻¹𝓞_{E₀}; invert. (ii) RB1G's f′(α) ∈ g′(α)𝓞 argument, which needs no
   disjointness [R].
3. K ⊂ E₁ ⊂ E₀, so 𝔇_{E₀/K} = 𝔇_{E₀/E₁}·𝔇_{E₁/K}𝓞_{E₀} ⊂ 𝔇_{E₀/E₁}.

No step depends on s; E₁ enters only in step 3, for any intermediate field. ∎

**F13 with this δ, everywhere it used its own.**
- (H4) δ ∈ 𝔇_{E/C′}: 𝔇_{E/C′}⁻¹ ⊂ Λ* = 𝔇_{E₀/E₁}⁻¹R ⊂ δ⁻¹𝓞_E. Uses only δ ∈ 𝔇_{E₀/E₁}. Holds.
- δq₁ ∈ 𝔇_{E/K}, δq₁d ∈ 𝔇_{E/ℚ} (W6): unchanged proof. Holds.
- rad δ | q₀: L ramifies only above cond χ·disc F·q₀′, which divide q₀ by (A0). Holds. So
  "p ∤ q₁ ⇒ p ∤ δ" (TightFrames l.361, Divisibility l.148, PrimeDecomposition l.671) and
  "p non-split in K ⇒ p ∤ δ" (Cases l.156 `not_dvd_q₁_mul_M` [V]) hold; d ∤ δ.
- CRT (Review fix 1): δ₍₆₎ is now the 6-part of |disc L|. Any fixed multiple works. Holds.
- Frame: J₀ with δ | (ββ̄)^{J₀} is a larger constant. Not a WeilData matter.

**F14 overstates the alternative.** F14 §1/§5.1/Verdict say F13's δ_s = absNorm 𝔇_{E₀/E₁} "cannot be
placed under constantBound" without a new uniform bound. But E₁ ranges over the finitely many fields
between K and E₀, so max_s δ_s is already a constant of (χ, q₀, d), and `constantBound` already
depends on d. F13's δ was therefore not a gap; what it breaks is only F2F3 §4's order (δ before d).
F14's δ is still the right choice: d-free, s-free, and it divides nothing new into the argument.

## 4. F14's size argument

All source lines below [V].
- **Attribution.** AdmissibleData l.341 `h_conductor_le`, used once at l.351 through
  `rootDiscr_mem_Icc … P.conductor_mem_differentIdeal` (l.345-346). So F14 is right and F13 Review
  fix 2 / Codex item 3 are wrong about the name: these are `conductor_mem_differentIdeal`
  consumers. grep confirms `q₁_mul_alpha_mem` has exactly five users (Cases l.180, Divisibility
  l.148, TightFrames l.360, SpanningForms l.123, ProductsSpan l.139), and `logLevelMin_mem_Icc` has
  exactly two callers (Existence l.523, LevelAndTwists l.216).
- **Existence l.705-709.** `grw [q₁_mul_d_le hs, ← hL, ← pow_mul_exp_le_exp_pow_six …,
  ← one_le_exp hW, mul_one]`: q₁d ≤ Wⁿ = Wⁿ·1 ≤ Wⁿ·exp W ≤ exp(W⁶) ≤ exp L. The factor exp W is
  introduced and then bounded below by 1. F14's replacement δq₁d ≤ W·Wⁿ ≤ exp W·Wⁿ needs δ ≤ W,
  from δ ≤ cB ≤ 10¹²cB ≤ log W ≤ W (`const_le`, l.626; cB ≥ 0 as a sum of nonnegative terms,
  AdmissibleData l.50-52). Correct. n is fixed at l.651 before the filter and does not involve δ.
  The filter line l.661 needs no new entry. Existence imports AdmissibleData, not Magnitudes
  (l.1-2), so δ ≤ cB must be proved in AdmissibleData, as F14 says.
- **LevelAndTwists l.216-217.** The last `D.le_of_hasLogBound` proves ↑(q₁·d) ≤ exp logB. `q₁` is
  an `abbrev` for `P.q₀ * towerDeg s` (FieldsAndPlaces l.110), so instance search sees
  ↑((q₀·towerDeg)·d): Magnitudes l.313 (cast of a product), l.261 (product), l.215-224 (natCast
  fallback, exponent A, needs `NeZero`), l.472-485 (towerDeg, 11·logX + log logB/5), l.233 (exp).
  With δ: δ + q₀ + d + 11·logX + log logB/5 < logB, closed from `le_constantBound` (a `grind!`
  lemma, l.164) and `scale_inequalities` (l.77-84). The default `h_exp` does `clear * - D` (l.390-
  396), so the δ fact must be global: (B2) is necessary and sufficient. Margin about 10¹¹. Correct.
- **constantBound and the four scripts.** grep for every unfolding of `constantBound` finds exactly
  four: Magnitudes l.70, ChosenPlaces l.380, BoundAttained l.342, LevelAndTwists l.188. F14's table
  is complete. I checked the term shapes: the definition parses as
  (vBC + (2d+6)) + ((q₀ + |cS|) + Σ); with δ first in the last parenthesis the root is still
  X + (Y + Σ), so `← add_assoc`/`le_add_of_nonneg_left` (ChosenPlaces) and
  `add_assoc`/`le_add_of_nonneg_right` (BoundAttained) keep their shape, and `positivity` handles a
  Nat cast. Magnitudes l.70 needs δ ≥ 0 as a linarith hint. [R: that the tactics close.]
- **Monotonicity.** Every upper use of cB goes through `constantBound_le`/`const_le` (hypotheses
  discharged eventually at Existence l.661/669 for any fixed value). Raw δ instead of log δ is
  wasteful but harmless: the threshold in x moves and nothing else does.
- **Two omissions in F14 §4, both harmless.** (i) Sizes.lean l.148-149 and l.184 use
  `(le_constantBound).1`. Append the δ conjunct **last**, or these projections shift. (ii) F7 and
  F2F3 §0 say "log δ ≤ constantBound"; F14 says raw δ. With the natCast fallback the exponent of ↑δ
  is δ, so at F7's sites "adds 2 log δ" becomes "adds 2δ ≤ 2cB". Still negligible, but the three
  files should say the same thing.

## 5. Consumers of WeilData.α

Greps run over all of `grh/src` [V]: `P.α s`, `WeilData.α`, `alpha_apply`, `inv_alpha_mem`,
`q₁_mul_alpha_mem`, `v_alpha_mul_star_mul_relDifferentGen`, `ideleAbs_alpha_eq_prod`,
`adeleExtension_alpha`, `v_weilData_j_mul_alpha_mul_star`, `norm_gal_vacuumRoot`,
`norm_iota_vacuumRoot`, `vacuumRoot`, `relDifferentGen*`, `conductor_mem_differentIdeal`,
`self_dual`.

- **Parameters-specific users:** Cases, Divisibility, IntegralVacuum, Scale, ShortVectors,
  TightFrames, SpanningForms, ProductsSpan, JetConjugatesAndBounds, LevelIdeles. All are in F13 §3
  or §5. I read Cases l.150-190, SpanningForms l.104-190, ProductsSpan l.120-158, TightFrames
  l.150-370, ShortVectors l.520-580, LevelIdeles l.55-116 and found F13's account accurate.
- **Generic users (any `WeilData E`):** Rows l.147, GoodDatum l.90-93, LevelIdeles l.63-65,
  PolarDecomposition l.92, SiegelClassSum l.516, LineGaussSums l.641, FiniteMultiplier l.189,
  ShortIsotropicVectors l.414-422, Grunwald l.633-718. They see α only through the class fields.
  The first six are in the Review's item 3. **Not listed anywhere, harmless:** FiniteMultiplier
  l.189, ShortIsotropicVectors l.414-422 and Grunwald l.633-718 (generic; covered by `self_dual`).
- **`υ_inert`, which F13 §7 left unread.** `Cohomology.upsilon_atUniformizer_eq_neg_one`
  (Lib/ClassField/Global/CMSplittingCharacters.lean l.583 [V]) is stated for any `[SplittingChar E]`.
  `WeilData` extends `HasPrimitiveRoot5040 E` (Lib/Weil/Construction/WeilData.lean l.73 [V]);
  5040 = 2⁴·3²·5·7 divides q₁ (18480 | q₀ and 3⁵ | towerDeg), and ζ_{q₁} ∈ E. So the field ports
  with no change. The splitting character's existence is R4 §5's (not re-reviewed).
- **Statement-level changes that propagate (already in F13, repeated so they are not lost):**
  `norm_mul_det_flipScalar_zpow_le_one` (SpanningForms l.132) has `M^natB·q₁` in its statement;
  ProductsSpan l.149 has `6·D.cyclotomicConductor` as the element of 𝔇. `cyclotomicConductor` is an
  `abbrev` for q₁d (AdmissibleData l.194) and plays two roles: an element of 𝔇_E (DeepLevelVanishing
  l.138-647 `cuspConst … D.cyclotomicConductor`, ProductsSpan l.149) and the level of the cyclotomic
  field containing E (Congruences/*). The port must split it: F7's `differentNat := δq₁d` for the
  first role. F7 says this; F13/F14 only say "keep cyclotomicConductor".
- **Not α, but next to it:** `exists_isThetaProduct` (IntegralVacuum l.166-171 [V]) uses
  `isTightFrame_zeta_pow` and `vacuumBoundConst` comes from it. That is the base frame, R1's scope.
  `hasLogBound_rootDisc` goes through deltaE (F14 §5.6); the port can prove it directly from
  rd = √d·(N𝔇_{E/K})^{1/2f} ∈ [q′√d/(2√3), δq′√d/(2√3)] (R4 §2, F2F3 §5 [R]).

**Nothing substantive is missing** from F13, its Review section and Codex item 4.

## 6. Corrections to make (none is a gap)

1. **F13 (H4) and §4** still define δ = absNorm 𝔇_{E₀/E₁}. Replace by δ := |disc H̃(ζ_{q₀′})| with
   the three-step proof of §3 above (or cite RB1G §1.2). The rest of F13 is unchanged.
2. **F13 Review fix 2** (and Codex item 3): rename the sites to `conductor_mem_differentIdeal`
   consumers via AdmissibleData l.341/346, and mark the size argument as written (F14 §3).
3. **F13 Review fix 1:** specify g₀ ∈ ∏_{w₀|β, w₀∤6} w₀^{−v𝔇_{E₀/K}}, generating it at those
   places (so g₀ is integral off β). Add the sentence that WeilData itself needs no CRT.
4. **F14 §1/§5.1/Verdict:** drop "GAP only if δ is kept s-dependent". max over the finitely many E₁
   is a constant; the reason to prefer |disc L| is the frozen order, not existence.
5. **F14 (B2):** append the δ conjunct last in `le_constantBound` (Sizes.lean l.149, l.184 use
   `.1`). Align F7/F2F3 ("log δ") with F14 ("raw δ").

## 7. Not read

- R1-S-PRIME Lemma D's proof and the sizes of g_s, v_k; R1-PROOF beyond the g₀ line.
- Route B files; RP-ROUTE-B; RB1G beyond l.80-100.
- The Mathlib definition of the `FinitePlace` norm (I relied on the source's product-formula proof).
- How `grind` elaborates at LevelAndTwists l.217 and whether the four scripts still close.
- The bodies of Grunwald l.633-718, ShortIsotropicVectors l.414-422, CMSplittingCharacters before
  l.574, and `nonempty_splittingChar`.
- DeepLevelVanishing, FirstFactors, ExchangeData, Estimates, ShortColumns (F7 owns them).

## Final verdict: **CLOSED**

W1-W5 hold at every finite place, including inert 2 and 3, the primes of q₀, and unramified w | β.
ideleAbs(α)² = absNorm 𝔇_{E/K} has the positive exponent and `norm_gal_vacuumRoot` is verbatim.
|disc H̃(ζ_{q₀′})| ∈ 𝔇_{E₀/E₁} for every s, and F13 holds with it. F14's inequality
(δ·q₁·d : ℕ) ≤ exp L is correct at both suppliers. The consumer inventory is complete up to three
generic, harmless Lib sites. Apply the five corrections of §6.

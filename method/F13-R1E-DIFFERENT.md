# F13: R1-E, the non-principal relative different in WeilData

Written 2026-11-28 19:03 EST. Paper level only. **Nothing here is Lean-checked.**
Source: local clone of `lsernau/grh-lean` @72fead1 at a local copy,
read as text only. Paths below are relative to `grh/src/New/`. Line numbers refer to that clone.

Labels:
- **[V]**: I read the source line(s) this session.
- **[R]**: recalled, or taken from a project file (R1-S-PRIME, R4, RP, RP-ROUTE-B) without re-deriving it.

This file repairs F12 §5 ("GAP, narrowed"). Option (a) works, so option (b) is not used.

---

## 0. The gap, restated precisely

The definition of α is not the problem. `α` (`Field/WeilData.lean` l.255-257) [V] is
`diagonalAtPlaces {w | β ∈ w}` of one global element. Its component is 1 at every w ∤ β, whatever
that element does elsewhere. R1-S-PRIME §2 already ports it as α = diag_{w|β}(γ_s), with
γ_s := g_s/P′(ζ′).

What fails in R1-E is every statement that reads **𝔇_{E/K} = (P′(ζ))** off a global generator.
The grep for the three names [V] gives this list:

| source | statement | status in R1-E |
|---|---|---|
| `PrimeDecomposition` l.261-263 | 𝔇_{E/K} = (relDifferentGen) | false (𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)), and 𝔇_{E/C′} need not be principal) |
| `PrimeDecomposition` l.271-276 (`_mul`) | 𝔇_{E/ℚ} = (P′(ζ)·√−d) | false |
| `PrimeDecomposition` l.278-281 `conductor_mem_differentIdeal` | q₁d ∈ 𝔇_{E/ℚ} | **not known** (§3.6). F12 did not list it |
| `PrimeDecomposition` l.366-368 `differentIdeal_eq_span_deltaE` | 𝔇_{E/ℚ} = (ϖ) | false. This is Route B's object, see §5 |
| `WeilData` l.213-235 `valuation_map/star_relDifferentGen` | valuations of the generator are Galois-invariant | moot (replaced by invariance of the ideal) |
| `WeilData` l.304-321 `v_alpha_mul_star_mul_relDifferentGen` | αᾱP′(ζ) is a unit at every w | false as stated |
| `WeilData` l.326-338 `q₁_mul_alpha_mem` | q₁α ∈ Ô | **not known** (§3.6). F12 did not list it |
| `WeilData` l.399-416 `self_dual` proof | via `_mul` | proof breaks, statement survives (W2) |
| `WeilData` l.498-511 `ideleAbs_alpha_eq_prod` | \|α\|_𝔸 = ∏_v\|vP′(ζ)\| | false as stated, replaced by W3 |
| `TightFrames` l.229, `JetConjugatesAndBounds` l.317 | h_gen from l.304 | proofs break (W1′) |
| `TightFrames` l.203-217 `exists_coe_eq_trace_of_isIntegral` | zP′ integral ⇒ Tr z ∈ 𝓞_K | hypothesis must change (W1′) |
| `TightFrames` l.251-258 `adeleExtension_alpha`, l.268-274 `h_norm_gen_eq` | p-adic size of α via P′(ζ) | replaced by W5 |

**Sign correction to the task statement.** α_w generates 𝔇_w⁻¹, so ord_w α_w = −v_w𝔇 and
|α_w|_w = Nw^{+v_w𝔇}. The correct identity is therefore **|α|_𝔸 = N(𝔇_{E/K})^{+1/2}**, not
N(𝔇)^{−1/2}. This agrees with the source, where |α| = ∏_{v∈Φ}|vP′(ζ)| = |N_{E/ℚ}P′(ζ)|^{1/2}.

---

## 1. Data and hypotheses

Notation as in R1-S-PRIME: C′ = K(ζ′), ζ′ of order q′ (the {2,3}-part of q₁), and E = E₀C′.
f = #infinite places = [E:K], since E is totally complex.

- **(H1) Ramification sits over ββ̄.** Every prime of E ramified over K lies over a rational
  ℓ | q₀, and ℓ = 𝔩𝔩̄ with 𝔩 | β.
  - [R] This is the standing assumption of R1-S-PRIME (header): primes of cond χ·disc F divide q₀.
  - [V] For primes of q₁: `dvd_d_add_one_div_four_of_dvd_q₁`, used at WeilData l.241-246.
  - d ∤ q₀, because d ≡ q₀/2 − 1 mod q₀ and d is prime. So E/K is unramified above d.
- **(H2) Invariance.** E/K is Galois and conj ∈ Aut(E) preserves K, so 𝔇_{E/K} is stable under
  Gal(E/K) and under conj [R: standard; R1-S-PRIME §5 states it for E CM].
- **(H3) γ_s.** γ_s ∈ E generates 𝔇_{E/K}⁻¹ ⊗ 𝓞_w at **every** w | β. At w | β with v_w𝔇 = 0
  this means γ_s is a unit.
  - [R] This is R1-S-PRIME §2 ("α and g") with the CRT repair of R4 §3: g_s = A g₀ + B g₆.
  - 𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)), and P′(ζ′) is a unit off 6.
  - Off the places over β, γ_s may have any valuation. Nothing below reads it there.
- **(H4) δ.** δ ∈ ℕ with δ ∈ 𝔇_{E/C′}, and every prime factor of δ divides q₀.
  - Proof. R1-S-PRIME §1 gives 𝔇_{E/C′}⁻¹ ⊂ Λ\* = 𝔇_{E₀/E₁}⁻¹R ⊂ δ⁻¹Λ ⊂ δ⁻¹𝓞_E. Inverting
    in the Dedekind domain 𝓞_E gives δ𝓞_E ⊂ 𝔇_{E/C′}.
  - Take δ = absNorm 𝔇_{E₀/E₁}, a constant. Its primes ramify in E₀/E₁, so they divide q₀ by (H1).
  - Then 𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)) ∋ δP′(ζ′). Also P′(ζ′) | q′ | q₁, so
    **δq₁ ∈ 𝔇_{E/K}**, and **δq₁d ∈ 𝔇_{E/ℚ}** by the tower.
  - Tower: `differentIdeal_eq_differentIdeal_mul_differentIdeal` and
    `map_differentIdeal_eq_span_sqrtNegDInE`, both used at PD l.274-275 [V].
  - 𝔇_{C′/K} = (P′(ζ′)) by `differentIdeal_eq_span_derivative_cyclotomic` (PD l.263 [V]) applied
    to C′.

**Definition (option (a)).** α := `diagonalAtPlaces {w | β ∈ w}` γ_s. Its component is γ_s at
w | β and 1 elsewhere.

Any finite idele with these valuations would serve: α_w is any local generator of 𝔇_w⁻¹ at w | β,
and 1 elsewhere. Everything in §2-§3 uses only valuations, plus one norm equality in W5. The choice
does not even change s₀:
- `chiFin_congr` (`Lib/Weil/Construction/FiniteMultiplier.lean` l.678-682) [V] says that chiFin
  depends only on the valuations of its argument;
- so vacuumRoot = (chiFin α)⁻¹^{1/f} (WeilData l.470-471 [V]) depends only on the ideal 𝔞₀.

The global form is kept because it changes the least code: `diagonalAtPlaces_apply`, `alpha_apply`
and `adeleExtension_alpha` keep their proofs, with relDifferentGen⁻¹ replaced by γ_s.

---

## 2. Replacement lemmas

Multiplicative valuations are written as in the source, so `exp m` means order −m.

**W0 (`v_alpha_apply`, `v_star_alpha_apply`, l.284-298).**
- v(α_w) = exp(v_w𝔇) if β ∈ w, and 1 otherwise. This is (H3).
- v((star α)_w) = exp(v_w𝔇) if β̄ ∈ w, and 1 otherwise.
- The source proof of the second (l.297) is `finAdele_star_apply`, `v_conjLoc`, `v_alpha_apply`,
  and then `valuation_star_relDifferentGen`. Only the last step changes: it becomes
  v_{w̄}𝔇 = v_w𝔇, which is (H2) for conj.

**W1 (replaces l.304, `v_alpha_mul_star_mul_relDifferentGen`).**
For every finite w: **v((αᾱ)_w) = exp(mult_w 𝔇_{E/K})**.

The proof is the four-way split of l.315-321 [V], with t := exp(−mult_w 𝔇):
1. β ∈ w and β̄ ∈ w is impossible, since β + β̄ = 1 (l.316-317 verbatim).
2. β ∈ w only: t⁻¹·1.
3. β̄ ∈ w only: 1·t⁻¹.
4. Neither: 1·1. Here v_w𝔇 = 0 by (H1). This replaces l.321, which used
   `betaKInE_mem_or_star_mem`: a place dividing P′(ζ) divides β or β̄. That lemma becomes
   "w ∣ 𝔇_{E/K} ⇒ β ∈ w ∨ β̄ ∈ w". The proof of l.239-250 [V] goes through with 𝔇 ∋ δq₁ (H4) in
   place of P′(ζ) | q₁, because every prime of δq₁ divides (d+1)/4.

**W1′ (replaces the pair `h_gen` + `exists_coe_eq_trace_of_isIntegral`).**
If z ∈ E and algebraMap z ∈ αᾱ·Ô, then Tr_{E/K} z ∈ 𝓞_K.
- *Proof.* By W1, v_w(z) ≥ −v_w𝔇 for every w. For x ∈ 𝔇_{E/K}, v_w(x) ≥ v_w𝔇, so zx has
  v_w ≥ 0 at every w. Hence zx ∈ 𝓞_E, by `algebraMap_mem_Ô` (used at TightFrames l.241 [V]).
- So z𝔇 ⊂ 𝓞_E, that is z ∈ 𝔇⁻¹ (Dedekind).
- The trace step is the source's: `differentialIdeal_le_iff` (TightFrames l.216-217 [V]), applied
  with 𝔇 itself in place of span{P′}.
- About 20 lines. The ideal-valuation lemmas are standard Mathlib [R: exact names unchecked].

**W2 (`self_dual`, l.399-416).** The statement is unchanged: v(ȷαᾱ)_w = exp(mult_w 𝔇_{E/ℚ}).
- The proof replaces h_different (l.404-409) by mult_w𝔇_{E/ℚ} = mult_w𝔇_{E/K} + mult_w(√−d).
  This is the tower of (H4), without a generator.
- h_unit (l.410-412) becomes W1. h_sqrt (l.413-414) is unchanged.
- The **`instWeilDataE` field `self_dual` holds**, so every generic consumer of `WeilData.α`
  through `self_dual` is unaffected.

**W3 (replaces l.498 `ideleAbs_alpha_eq_prod`).**
**ideleAbs(α)² = absNorm 𝔇_{E/K}**, equivalently |α|_𝔸 = N(𝔇_{E/K})^{1/2}.
- l.508-509 [V] gives ideleAbs a² = ideleAbs(a·ā) through `ideleAbs_star`. Drop the factor
  y = P′(ζ).
- a·ā has infinite components 1 and finite valuations exp(mult_w𝔇) (W1). So
  ideleAbs(aā) = ∏_w Nw^{mult_w𝔇} = absNorm 𝔇_{E/K}.
- This needs a lemma computing ideleAbs of a finite idele from its valuations. The source has
  `ideleAbs_eq_prod_of_v_eq_one` (l.510), and `chiFin_congr` (FiniteMultiplier l.682) uses
  `ideleAbs`/`FinitePlace.norm_def` to the same effect [V: names; R: exact form].

**W4 (`norm_gal_vacuumRoot`, l.518-541).** **The statement is verbatim: ‖σs₀‖² = rd_E/√d.**
- l.521-535 is unchanged [V]. It uses `exists_vacuumRoot_pow_mem` → `exists_chiFin_alpha_pow_mem`
  → `WeilData.exists_chiFin_pow_eq_prod`, which is generic for any finite idele (AlgebraicValues
  l.443-457 [V]).
- l.536-537 is unchanged: (‖s₀‖²)^f = ideleAbs α.
- l.538-541 is replaced as follows:
  - |disc E| = absNorm 𝔇_{E/ℚ}, by `absNorm_differentIdeal` (PD l.377 [V]);
  - absNorm 𝔇_{E/ℚ} = absNorm 𝔇_{E/K}·d^f, by the tower and N_{E/ℚ}(√−d) = d^{[E:K]} = d^f;
  - |disc E| = rd^{2f}, by `abs_discr_eq_rootDiscr_pow` (PD l.383 [V]).
- Hence ideleAbs α = absNorm(𝔇_{E/K})^{1/2} = (rd^{2f}/d^f)^{1/2} = (rd/√d)^f. **Exact; no
  generator and no archimedean size is used.** This agrees with R4 §2 and RP-ROUTE-B (I4) [R].

**W5 (replaces `adeleExtension_alpha`, TightFrames l.251-258, and `h_norm_gen_eq`, l.268-274).**
For φ : E → ℂ_p, adeleExtension φ α = φ(γ_s) if β ∈ placeOfEmb φ, and 1 otherwise.
- This is l.254-258 verbatim, with (φ P′)⁻¹ ↦ φ γ_s, since α is still `diagonalAtPlaces` of a
  global element.
- **Independence of u (the new h_norm_gen_eq).** For u ∈ Φ, let w_u = placeOfEmb(weightEmbedding
  ιₚ u).
  - Whether β ∈ w_u does not depend on u, since β ∈ K (h_fixed, l.278 [V]).
  - When β ∈ w_u, ‖φ_u γ_s‖ is the w_u-adic size of a generator of 𝔇⁻¹_{w_u}, by (H3) and
    `isEquiv_placeOfEmb` (as at l.272 [V]).
  - That size is p^{v_{w_u}𝔇/e_{w_u}}. It does not depend on u, because the w_u are Gal(E/K)-conjugate,
    𝔇 is Gal(E/K)-stable (H2), and e is constant on a Galois orbit.
- So h_norm_alpha_eq (l.276-280) holds. h_chi (l.283-285) uses the generic `norm_map_chiFin`
  (AlgebraicValues l.462-469 [V]), and h_pow is unchanged.
- **`norm_iota_vacuumRoot` (l.265) holds verbatim:** ‖ιₚ s₀‖ = ‖adeleExtension φ_τ α‖⁻¹, that is
  p^{−v_w𝔇/e_w} on the β side and 1 otherwise. The source gave p^{−ord P′(ζ)}, which is the same
  thing in the principal case.

**W6 (replaces `q₁_mul_alpha_mem`, l.326-338, and `conductor_mem_differentIdeal`, PD l.278-281).**
- **(δq₁)·α ∈ Ô.** The proof is l.329-338 with relDifferentGen_dvd_q₁ replaced by δq₁ ∈ 𝔇_{E/K}
  (H4). At w | β the component is δq₁γ_s, and v ≥ v_w𝔇 − v_w𝔇 = 0. Elsewhere it is δq₁, which
  is integral.
- **δq₁d ∈ 𝔇_{E/ℚ}**, by (H4).

**W7 (`inv_alpha_mem`, l.276-279).** This holds unchanged in substance: α⁻¹_w = γ_s⁻¹ generates
𝔇_w ⊂ 𝓞_w.

**W8 (`finiteImage_mem_iff`, ShortVectors l.171-176 [V]).** Restate with γ_s⁻¹ in place of
relDifferentGen: y ∈ 𝔞₀ ⟺ v_w(γ_s⁻¹y) ≤ 1 at w | β, and v_w(y) ≤ 1 elsewhere. The proof is
`simp [finiteImage, α]`, as before. Its consumers are on the frame side, which is R1-S-PRIME's
scope.

---

## 3. Consumers, line by line

### 3.1 The Hermitian integrality consumers (W1′)

- **TightFrames l.223-244 `sum_mul_conj_mem_quadInt`** [V].
  - h_factor (l.230-239) is pure idele algebra. Remove the P′ factor from both sides:
    algebraMap(xȳ) = αᾱ·(α⁻¹x)·conj(α⁻¹y). The `h_one` trick is unchanged.
  - h_int becomes "algebraMap(xȳ) ∈ αᾱÔ", and W1′ gives Tr(xȳ) ∈ 𝓞_K. l.244 is unchanged.
  - **Output unchanged:** Σ_τ Φ_τ x·conj Φ_τ y ∈ quadInt d. There are no constants.
- **JetConjugatesAndBounds l.305-337 `exists_intCast_eq_norm_archCoords_sq`** [V].
  - The same edit in h_factor (l.318-322) and h_int (l.323-327). Sum membership is unchanged.
  - l.328-337 is unchanged. **Output unchanged:** ‖archCoords γ‖² ∈ ℤ.
  - The downstream `one_le_norm_archCoords_sub` (l.344) is therefore unchanged.

### 3.2 The idele norm and the period (W3, W4)

- l.498 has exactly one consumer, l.539 (grep [V]).
- `norm_gal_vacuumRoot` has these consumers:
  - IntegralVacuum l.459-460 (`jetScale_ne_zero`: needs rd/√d ≠ 0) [V];
  - IntegralVacuum l.475-482 (`norm_gal_periodFactor_div_mul_areaScale_sq`: rewrites with the
    exact value rd/√d against Chowla–Selberg) [V].
- **Both receive the identical statement.** The Chowla–Selberg side (`area_mul_norm_chowlaSelbergUnit_sq`)
  does not involve α, and is outside this file.

### 3.3 p-adic sizes of s₀ (W5)

All of these are in TightFrames [V]:
- `norm_iota_vacuumRoot` l.265: holds (W5).
- `span_vacuumRoot_eq` l.293-319 uses norm_iota_vacuumRoot, `exists_norm_adeleExtension_alpha_mul_eq_one`
  (l.159-184) and `norm_adeleExtension_le_one`.
  - l.159-184 uses only density of E in 𝔸_f and that α is a unit idele. It is valid for any α.
  - **Holds verbatim.**
- `norm_iota_periodFactor` l.324-327: verbatim.
- `norm_periodFactor_mul_conj_le_one` l.332-336, and Scale l.113-135
  `norm_periodFactor_mul_daggerForms_le_one` [V]: these use only α⁻¹y and norm_iota_periodFactor.
  **Verbatim.**
- `norm_iota_periodFactor_eq_one` l.341-368 (p ∤ q₁):
  - l.347-357 uses `inv_alpha_mem` (W7).
  - l.358-360 needs an element of 𝔞₀⁻¹ that is a p-adic unit. The source uses q₁ via
    `q₁_mul_alpha_mem`; use δq₁ (W6).
  - l.361-362 needs ‖δq₁‖_p = 1. This holds, because the primes of δ divide q₀ | q₁ and p ∤ q₁.
  - **Output unchanged.**
- **`exists_hasUnitLinearForm`** (ShortVectors l.557-579 [V]):
  - Case y = 1 (l.565-571): α is 1 at every place of the CM type above 𝔭. Verbatim.
  - Case 𝔭 | β (l.572-579): h_factor becomes ‖ιₚ periodFactor‖ = ‖φγ_s‖⁻¹ (W5).
  - The vector is y = ζ′β̄^J γ_s, R1-S-PRIME's g. Then ‖φy‖ = ‖φγ_s‖, because ζ′ is a root of unity
    and β̄ is a unit at a β-place (l.537-540 argument [V]).
  - So the product is 1. This is F12 §5 item 4, now with α as defined here.
  - That g ∈ 𝔞₀ (that is, integral off the β-places, using β̄^J to absorb δ⁻¹) is R1-S-PRIME's
    frame claim [R], not a WeilData consumer.

### 3.4 Integrality consumers of q₁α (W6, δq₁ in place of q₁)

- **Divisibility l.140-154** [V]: needs v(α_w) ≤ 1 at w | p, p ∤ q₁.
  - From δq₁α ∈ Ô and ‖δq₁‖_w = 1, since the primes of δ divide q₁.
  - Even more directly: α is a unit off the places over q₀. **Output unchanged.**
- **Sharpness/Cases l.171-189** [V]: δq₁·w_i is integral (l.177-182, with δq₁ in place of q₁).
  - Then `isIntegralAbove_of_isIntegral_mul` needs ¬p | δq₁M.
  - `not_dvd_q₁_mul_M` (l.156) uses that p is non-split in K, while every prime of δ divides q₀
    and so splits in K (F12 §5.1; R1-PROOF §0). So p ∤ δ. **Output unchanged.**
- **SpanningForms l.111-123, l.132-152, l.180-187** [V]: the multiplier becomes
  N_τ = (M^natB·δq₁)^{m|L_τ|}.
  - h_log (l.181-187) gains Σ_τ m|L_τ|·log δ, next to the existing log q₀ term.
  - It is closed by `D.le_of_hasLogBound` (l.187) against x⁹⁸b². The p-adic step (l.150) needs p ∤ δ
    for p prime to normQ … see §4(c).
- **ProductsSpan l.126-155** [V]: c = δq₁/piM², and ‖Φc‖ = δq₁/M.
  - h_sep (l.142-155) and h_hom (l.149-153, through `conductor_mem_differentIdeal`, now δq₁d) are
    closed by `D.le_of_hasLogBound` (l.155).

### 3.5 Consumers of `conductor_mem_differentIdeal` (now δq₁d)

Each takes some N ∈ 𝔇_{E/ℚ} as an argument, with sizes through `shortBasisConst` or log bounds:
- PD l.665-671 `natCast_notMem_sq` [V]: needs ¬p | δq₁d, and this follows from ¬p | q₁d. The
  statement is unchanged.
- AdmissibleData l.338-350 [V]: rd ≤ δq₁d. The hypothesis h_conductor_le becomes δq₁d ≤ exp L.
  The caller was not read; see §6.
- Estimates l.270-282 [V]: c = 1 + 2(6δq₁d(fr)²)³. h_log_c is closed by `le_of_hasLogBound`
  against x²⁹.
- ShortColumns l.988-996 [V]: 6δq₁d(fk)² inside `errorUnit`. Closed by `le_of_hasLogBound`.
- SpanningForms l.744-756 [V], ProductsSpan l.151 [V], DeepLevelVanishing l.325 [V: call only],
  ExchangeData l.198 [V: call only], FirstFactors l.292, 409 [R: grep line only].

### 3.6 Why W6 is needed: the literal statements are not known to hold

Take w | p, p ∈ {2,3}, a = v_p(q₁), and normalise ord_p(p) = 1. Then:
- ord_p 𝔇_{C/K} = a − 1/(p−1), since C_w ⊇ ℚ_p(ζ_{p^a}) and K_𝔭 = ℚ_p;
- q₁α ∈ Ô is therefore equivalent to **ord_p 𝔇_{E_w/C_w} ≤ 1/(p−1)**.

The Hensel bound allows more whenever E/C is wildly ramified at w, and that is exactly R1-E's
non-absorbed case.

Tate's theorem says that differents tend to 0 in the cyclotomic ℤ_p-tower [R]. That would give
the literal statement for s ≥ s₁. I do not rely on it: W6 with the constant δ is unconditional.
The same remark applies at p ≥ 5 and to R1-PROOF §2b. The absorbed case also never checked
q₁_mul_alpha_mem, so **the δq₁ replacement should be adopted in every R1 case.**

---

## 4. Constants

- Exact identities, with no constants: W1, W2, W3 (|α|² = N𝔇_{E/K}), W4 (‖σs₀‖² = rd/√d) and
  W5 (‖ιₚs₀‖ = p^{−v_w𝔇/e_w} on the β side).
- The only new number is **δ = absNorm 𝔇_{E₀/E₁}**. It is a constant of (q₀, d, F, χ), and all its
  primes divide q₀.
  - It enters as log δ added to log q₁ (or to log(q₁d)) in about 9 log-bound sites (§3.4-3.5).
  - Every such site is closed by `D.le_of_hasLogBound` against b- or x-powers [V: the call lines].
  - b = q₁^{≈10¹¹}, and 10¹²·`constantBound` ≤ log log B (R1-PROOF §0 [R]). So log δ ≤
    constantBound is absorbed, provided δ is put under `P.constantBound`. R1-PROOF §2b says
    constants of a field fixed by (q₀, d, F, χ) may be [R].
- **No archimedean size of γ_s enters any WeilData consumer.** l.660/697 are frame-side (F12 §5.3),
  and ideleAbs is now exact. R1-S-PRIME §5's request for a lower bound on |τ(P′/g_s)| is therefore
  void for WeilData, as R4 §2 already said [R].

---

## 5. What this does not cover

- **The deltaE chain.** `differentIdeal_eq_span_deltaE` (PD l.366) is a transitive consumer of
  `_mul`, and it is false in R1-E.
  - Its consumers are Filling/`span_deltaE`, LevelIdeles l.93-114, EdgePair l.1152, FrameMass l.208,
    GlobalSieve l.786, Box l.156, BLS l.585 and ChosenPlaces l.365-435.
  - These are Route B's rows 1-14, with ϖ′ = m√−d, m = δq′/2 and 𝔞 = m𝔇_{E/K}⁻¹ (RP-ROUTE-B §0-1)
    [R].
  - Route B's one input from here is 𝔇_{E/K} | δP′(ζ′), which is (H4), and it holds in R1-E.
  - LevelIdeles l.98-100 [V] combines `v_weilData_j_mul_alpha_mul_star` (= self_dual, true by W2)
    with deltaE. Only its deltaE half is Route B's row 12.
  - **Route B's own open items (R1 seesaw, R2 sieve) are unchanged by this file.**
- The frame (R1-S-PRIME Lemmas G and D, g ∈ 𝔞₀, the sizes of v_k and g_s) is not covered.
- The splitting character for the new E (R4 §5) and `υ_inert` are not covered.

---

## 6. Hostile review of this argument

1. *"g_s has uncontrolled valuations off β, so αᾱ is wrong there."* No. diagonalAtPlaces puts 1
   off the β-places [V l.199-202]. ᾱ at w | β̄ is conj(α_{w̄}) with w̄ | β, where (H3) controls it.
   This is the point F12 §5 missed. F12 was right that the *lemmas* fail, but wrong that α does.
2. *(H3) at every w | β, not just at w | 6.* This is needed for W1 case 2 at p ≥ 5 with p | q₀, and
   for unit-ness at unramified w | β. It is R4 §3's version of g_s [R]. If (H3) failed at one w,
   W1 would fail there and self_dual with it. That is the single point of failure, and it lies in
   R1-S-PRIME's construction, not in WeilData.
3. *Galois invariance in W5.* It needs Gal(E/K) to act transitively on the places over 𝔭 with
   constant e (true for Galois E/K), and 𝔇 to be stable (H2). It does not need Γ abelian.
4. *W3 and the ideleAbs normalisation.* The source's l.510 already turns ideleAbs of an idele with
   unit finite part into archimedean data. My W3 needs the converse: the finite part's contribution
   ∏Nw^{−ord}. If `ideleAbs` used a different normalisation at complex places, W4's exponent would
   be off by 2. Check: the source's l.510-511 equates ideleAbs a² with ∏_{v∈Φ}|vP′|², and the
   standard |N_{E/ℚ}P′| = ∏_Φ|vP′|² then gives ideleAbs a = N(𝔇)^{1/2}, which is W3. **Consistent.**
5. *δ and p-adic units (§4).* Every δ-site needs only "p ∤ q₁ ⇒ p ∤ δ" (true: rad δ | q₀ | q₁) or
   "p non-split in K ⇒ p ∤ δ" (true: the primes of q₀ split in K). SpanningForms l.150 uses
   `hp.norm_natCast_eq_one` with hp : p coprime to normQ. That gives the unit-ness of normQ, not of
   δq₁: the δq₁ factor sits inside the integral adele a there, not in the unit part. **(c) Holds.**
6. *What if `le_of_hasLogBound` does not absorb log δ?* I did not read the automation. A failure
   would be a constant inside a bound with polynomial-in-b slack. That is a script repair, not a
   mathematical gap.

---

## 7. Not read

- The `le_of_hasLogBound` automation and the caller of `logLevelMin_mem_Icc` (h_conductor_le).
- FirstFactors l.292/409, beyond the grep line.
- The internals of `ideleAbs_eq_prod_of_v_eq_one`, `ideleAbs_star` and the ideleAbs definition.
- The Lib/Weil generic consumers of `WeilData.α`. They are covered by self_dual being true, not
  read one by one.
- `υ_inert` and the Cohomology lemma.
- IntegralVacuum l.76-145 and StandardDataProducts, which use α only through α⁻¹y.
- The Mathlib names for fractional-ideal membership via valuations (W1′).
- Route B's deltaE files.

---

## Verdict: **CLOSED** (paper level, conditional on (H1)-(H4) from R1-S-PRIME/R4)

Option (a), with α = diag_{w|β}(γ_s) or any local generators of 𝔇_{E/K}⁻¹, repairs every WeilData
consumer:
- l.304 becomes W1: v(αᾱ) = exp(mult 𝔇_{E/K}).
- l.498 becomes W3: ideleAbs(α)² = absNorm 𝔇_{E/K}.
- `self_dual`, `norm_gal_vacuumRoot` (‖σs₀‖² = rd/√d), `norm_iota_vacuumRoot`,
  `norm_iota_periodFactor(_eq_one)`, `exists_hasUnitLinearForm`, `sum_mul_conj_mem_quadInt` and
  `exists_intCast_eq_norm_archCoords_sq` keep their statements exactly.

One correction F12 did not list: `q₁_mul_alpha_mem` (WeilData l.326) and
`conductor_mem_differentIdeal` (PD l.278) are not known to hold in R1-E. They are replaced by
δq₁α ∈ Ô and δq₁d ∈ 𝔇_{E/ℚ}, with δ = absNorm 𝔇_{E₀/E₁}. Their roughly 13 consumers (§3.4-3.5)
absorb the constant δ through log bounds.

The deltaE chain is Route B's (§5), not this gap. The FALLBACK of R1-S-PRIME §4 is not needed for
WeilData.

---

## Review (Codex hostile review, 2026-11-28 7:11 PM EST): FIXABLE

Verdict: W1-W5 hold on paper under H1-H3. Review text: docs/peer/CODEX-F13-REVIEW-2026-11-28.md. The fixes it requires, adopted here:

1. **CRT specification (H3).** At p ≥ 5, C′/K and E₁/K are unramified, so the relative different is the unramified base change of 𝔇_{E₀/K}. Choose the fixed g₀ to generate its inverse at every relevant place off 6, and make it integral above 6 by a fixed power of 6. R4's congruences then select g₆ above 6 and g₀ at every other place above β. In R1-S-PRIME, A ≡ 0 mod 6δ is replaced by **A ≡ 0 mod 6δ₍₆₎**. Its l.83 identity α⁻¹g = ζ′β̄^J is local at w ∣ β; integrality off β is argued separately (W1).
2. **δq₁ size callers.** Besides F7's `conductor_mem_differentIdeal` sites, the `q₁_mul_alpha_mem` consumers need **δq₁d ≤ b** at `Existence.lean` l.516, 523 and `LevelAndTwists.lean` l.216-217. δ is fixed, and q₁d is bounded by the existing hypothesis; the eventual bound for δq₁d is a short size argument, **still to be written out**. `cyclotomicConductor` is unchanged.
3. **Consumer inventory.** Added: `Rows.lean` l.147 and `GoodDatum.lean` l.86-97 (arbitrary unit idele, exact cancellation); `PolarDecomposition.lean` l.91-99, `SiegelClassSum.lean` l.516 and `LineGaussSums.lean` l.639-645 survive by definition or unit-ness. `ideleAbs_alpha_eq_prod` has one direct caller, `WeilData.lean` l.539, covered by W4. The `deltaE` half of `LevelIdeles.lean` l.86-114 stays with Route B (row 12), as already stated.

Status after review: a proposed proof that has passed one hostile review, with fix 2's size argument still to be written. Not Lean-checked.

---

## Second review (Fable, F13F14-REVIEW-FABLE.md): CLOSED; corrections adopted

No real gap in F13 + F14. Corrections, adopted here and superseding the text above where they differ:
1. **δ.** (H4) and §4 use δ := |disc H̃(ζ_{q₀′})| (F2F3 §0), not absNorm 𝔇_{E₀/E₁}. Proof that δ ∈ 𝔇_{E₀/E₁} for every s: δ = absNorm 𝔇_{L/ℚ} ∈ 𝔇_{L/ℚ}; 𝔇_{L/ℚ}𝒪_{E₀} ⊂ 𝔇_{E₀/K} by codifferent comparison (L ∩ K = ℚ, as d ∤ disc L); 𝔇_{E₀/K} ⊂ 𝔇_{E₀/E₁} by the tower.
2. **Site names.** Review fix 2: Existence l.516/523 and LevelAndTwists l.216-217 are `conductor_mem_differentIdeal` consumers (via AdmissibleData l.341/346/351), not `q₁_mul_alpha_mem` consumers. The size argument is written in F14.
3. **g₀.** Review fix 1: take g₀ generating ∏_{w₀|β, w₀∤6} w₀^{−v𝔇} there and integral off β (weak approximation alone could leave poles that break g ∈ 𝔞₀ on the frame side).
4. **`h_norm_gen_eq`** (TightFrames l.268) holds only for places over β; W5 is stated conditionally, as above.
5. **`cyclotomicConductor`** has two roles (element of 𝔇_E, and the cyclotomic level); the port splits it, as F7's `differentNat` does.

Status: **closed on paper**, after two hostile reviews (Codex: FIXABLE, fixes adopted; Fable: CLOSED). Conditional on items reviewed elsewhere: (A0), R1-S-PRIME's frame, Route B's deltaE chain (F18, F21), R5/R8. Not Lean-checked.

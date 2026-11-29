# F11: paper sweep for commutativity of Φ = Gal(E/K) when E = H̃·K(ζ_{q₁})

Written 2026-11-28 18:40 EST. This is a paper sweep. Nothing here is Lean-checked, and it does not
replace the CommGroup → Group rebuild. It goes as far as reading can.

**Method.** I ran `gh api` blob reads of all 803 `.lean` files under `grh/src` at lsernau/grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207. The files were piped through `grep` and not saved. There
were five passes:
1. `CommGroup|CommMonoid|mul_comm|mul_left_comm|mul_right_comm|Commute|ac_rfl|abel|group|prod_comm|
   QuotientGroup|Normal|IsCyclic|MulChar|IsAbelianGalois|.commGroup|galOfPlace|placeClass|phi_mul`
   over all 803 files.
2. The Φ markers (`P.Φ`, `D.Φ`, `placeOfInt`, `inducedPlace`, `aPlaces`, `bPlaces`, `partner`,
   `placePerm`, `frobElem`, `galOfPlace`, `placeClass`, `placeMulEquiv`, `phi_mul`) over the 306 New
   files. These pick out **78 Φ-files**. No Lib file touches Φ, because Lib does not import New.
3. Every consumer of every generic `[CommGroup _]`/`[CommMonoid _]` declaration in Lib or New.
4. Over the 78 Φ-files: comm-only Mathlib names (`mul_div_cancel`, `mul_div_mul_left_eq_div`,
   `div_eq_div_iff_mul_eq_mul`, `mul_pow`, `div_pow`, `div_div`, `mul_inv`, `inv_mul_cancel_comm`,
   …), and lines that multiply or divide places (`σ / τ`, `* τ`, `⁻¹`, `mulLeft/Right`, `orderOf`,
   `zpowers`).
5. Group structure on `InfinitePlace`, `IsAbelianGalois`, and `CommGroup Gal(..)` over all files.

I read the proof bodies in full at FieldsAndPlaces l.190-372, Existence l.136-237,
LocalLoss/Basic l.150-345, NearPairs l.88-200, MarkedPrimes l.200-265, 345-365 and 530-550,
SetupAtLevel l.40-66, JetExponent l.118-137 and 340-366, WeilData l.95-165, PrimeDecomposition
l.488-575, ThetaProducts l.100-176, MarkOperator l.244-262, InvariantAverage l.195-220 and
ShortColumns l.466-480. Everywhere else I read only the hit lines.

## Where the instance comes from

- `FieldsAndPlaces` l.264-274 declares `instance : CommGroup (P.Φ s)`.
  - It is `(Equiv.ofBijective (g ↦ mk(lift ∘ g)) …).symm.commGroup`.
  - That needs `CommGroup Gal(E/K)`, which is inferred from `IsAbelianGalois P.K (P.E s)` (l.246).
  - l.246 is `.tower_top` of `IsAbelianGalois ℚ E` (l.244), which comes via `toCycloField`.
- The bijection proof uses only that E/K is Galois and that K has one complex place
  (`algHom_eq_of_mk_eq`, `exists_smul_eq_of_comap_eq`). So `.symm.group` works for any Galois E/K.
- This is the **only** group structure on places anywhere in `grh/src`.
- `IsAbelianGalois` occurs only at l.244 and l.246.
- `galOfPlace` (l.278) is `Equiv.mulEquiv`, and `phi_mul` (l.377) is
  Φ(vv′)x = Φv(galOfPlace v′ x). Both hold in any group.

## Class (A): harmless, 43 occurrences

- **Lib: 22 files, 30 lines.** Every generic lemma is instantiated at a target group or at an
  unrelated group:
  - `exists_monoidHom_extend` at ideles and U(1);
  - `index_range_pow_eq` at S-units;
  - `exists_eigencharacter` at Hecke algebras;
  - `exists_character_of_eigenvalues`, `exists_char_trivial_of_prime_dvd_index`,
    `exists_lagrangian` and `eventually_unramified`.

  None is called from New at Φ (pass 3).
- **New: 11 files, 13 lines.**
  - `OnePrime` l.532 and l.722, `AuxiliaryPrimes` l.190, `GeneralTheorem` l.106, `SelmerData` l.498
    and `StickelbergerSystems` l.49 and l.144: the commutative group is the target of a map from a
    Galois group or idele group.
  - `PathData` l.557 and `TestedForms` l.429: torsion of ℂ.
  - `ExchangeData` l.785: the target M.
  - `InvariantAverage` l.198: used at Oˣ (l.217).
  - `ShortColumns` l.472: used at the central scalars U(1)(𝔸_f E) (l.760).
  - `Existence` l.154 `modEq_orderOf_of_div_pow_eq`: used at (ZMod 2^{s+v})ˣ (l.228).
- **AddCommGroup.** It appears in 44 New files. That count, and not multiplicative `CommGroup`, is
  what lies behind REREVIEW's "48 files". Φ has no additive structure, so none of these can touch it.
- **Φ used only as an index type.** About 50 of the 78 Φ-files use Φ only to index sums or products
  with values in ℝ or ℂ, or to reindex by `Equiv.mulLeft`. Examples: Spanning, OneLift, Determinant,
  `Count`, `Couplings`, `FrameMass`, `FillingAdmissible`. That works in any group.

## Class (B): explicit commutation on Φ, 9 items

| # | site | what is commuted | verdict |
|---|---|---|---|
| B1 | ThetaProducts l.172 `mul_comm τ` | Φ(gτ) = Φτ∘g | **needs change** (proof). Apply the 𝔓₁ congruence to τα; c central (ASSEMBLY row 15) |
| B2 | MarkOperator l.257 `mul_comm _ σ, phi_mul` | Φσ∘g = Φ(gσ) | **needs change**. Use g′ = σ⁻¹gσ, the Frobenius at 𝔓_σ; statement verbatim (row 27) |
| B3 | MarkedPrimes l.221 `rw [mul_comm, inducedPlace_mul]` | iP(gσ) = g • iP σ | **needs change**. iP(gσ) = σ • (g • 𝔓₁) = σ • 𝔓̄₁ = star(iP σ), using **c central**; the stabiliser lemma is used at 𝔓₁ only (N3) |
| B4 | MarkedPrimes l.261 `mul_div_cancel` (a·(b/a) = b is CommGroup) and `grind [div_eq_iff_eq_mul]` l.264 | iP σ = (σ/τ) • iP τ | **needs change**. Use τ⁻¹σ: iP σ = (τ⁻¹σ) • iP τ, which lies in Stab ⇔ τ(τ⁻¹σ)τ⁻¹ ∈ ⟨g⟩, so the conclusion σ = gⁱτ is verbatim |
| B5 | SetupAtLevel l.51-54 `simpa [← inducedPlace_mul]` on `(σ / τ) • iP τ` | needs τ·(σ/τ) = σ, which simp gets only from the CommGroup simp lemma `mul_div_cancel` | **needs change; silent use, found**. Use τ⁻¹σ; N splits completely in E (R4) |
| B6 | Existence l.227 `simp only [place, mul_div_mul_left_eq_div, …]` | (c·gᵃ)/(c·gᵇ) = gᵃ/gᵇ in Φ | **needs change** (2 lines). Push through ψ = placeClass first (`map_div`, `map_mul`); the target is abelian |
| B7 | **LocalLoss/Basic l.269, 273, 336** `mul_div_cancel (place g′) (place g)` | σ′·(σ/σ′) = σ | **needs change; new, outside the ASSEMBLY scope**. Pass y = σ′⁻¹σ to `placeClass_eq_cmSign_mul_pow` (true in any group by `phi_mul`); then placeClass(σ′⁻¹σ) = placeClass(σ/σ′), because placeClass lands in an abelian group |
| B8 | WeilData l.117-118 `(u⁻¹ * v) • u • w = v • w` by `simp [smul_smul]` | the action law | **fits**. • is the pullback, a right action (x • (y • w) = (yx) • w), so the identity holds in any group; the simp script may need adjusting |
| B9 | PrimeDecomposition l.684-720 `exists_smul_eq_or_star` (Gal(E/ℚ) is commutative via `IsAbelianGalois ℚ E`) | σ ∈ Gal(E/ℚ) is gᵥ or gᵥ∘c | **fits** by c central. The coset decomposition needs no other commutativity |

## Class (C): definitions whose type needs abelian, and their consumers

- **C1. `instance : CommGroup (P.Φ s)`.** **Fits** as `Group` (see above).
- **C2. `placeMulEquiv : P.Φ s ≃* (ZMod q₁)ˣ`** (l.282). **BREAKS as stated.**
  - Γ is not isomorphic to (ℤ/q₁)ˣ. This already fails for abelian E ⊋ K(ζ).
  - It must become the surjective restriction hom Γ → Gal(K(ζ)/K).
  - Consumers that only use the hom fit: `placeClass`, `galOfPlace_zeta`, `placeClass_placeOfInt`.
  - Consumers that use the inverse or the bijection:
    - `placeOfInt` (l.288, `.symm`) needs a chosen section. Use g_p from N1, and restrict
      `placeOfInt_pow` to powers of −p.
    - `numInfPlaces_E` (l.357) and `finrank` (l.498) change: f = h·φ(q₁) (N5).
    - `card_placeClass_eq_one_eq_towerDeg` (l.360) changes: h·towerDeg (N5).
- **C3. Characters must separate points: one place.** `map_galOfPlaceInt_zetaInt_inj`
  (PrimeDecomposition l.541-560) concludes v = u from equal ζ-values, which needs `placeMulEquiv`
  injective. **BREAKS as stated.**
  - Abelian data see only the image of Γ in (ℤ/q₁)ˣ.
  - Its consumers are `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow`, `frobElem` and the stabiliser
    lemmas (ASSEMBLY rows 6-8).
  - Those must be recharacterised by the Frobenius at 𝔓₁ (N1). This is the known redesign, not a
    new obstruction.
  - No other argument separates places by characters.
- **C4. `SMul (P.Φ s) (FinPlace E)`** (PrimeDecomposition l.436) is a `comap`, so it is a right
  action. It is declared as `SMul` only, so no instance assumes `mul_smul`. `inducedPlace_mul`
  holds in any group. **Fits.**
- **C5. Nothing else requires an abelian Φ.**
  - No `Φ →* ℂˣ`, `MulChar` on Φ, dual group, `QuotientGroup` of Φ, `IsCyclic Φ`, `Subgroup.Normal`
    on Φ, or `Finset.prod` valued in Φ.
  - Every hom out of Φ goes to (ZMod m)ˣ and sees only Γ_ab. That suffices for `IsSparse`,
    a/b-places, `o₀` and the 2-adic LTE.

## Automation that only the rebuild can settle

These are `simp_all` or `grind` steps on goals in Φ:
- JetExponent l.128 and l.135;
- MarkOperator l.168;
- MarkedPrimes l.264, l.355 and l.545;
- NearPairs l.105;
- WeilData l.118.

Each goal is pushed through `placeClass` into an abelian target, so each statement is true in any
group. The scripts may still fail. B5 shows that this risk is real.

**Verdict.** No BREAK comes from Γ being non-abelian. Nine proof changes are needed, one of them new
(B7). The two statement-level BREAKs (C2, C3) are the known E ≠ K(ζ) redesign (N1, N5). All of this
is unverified until the rebuild.

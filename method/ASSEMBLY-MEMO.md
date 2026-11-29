# Assembly memo: porting the place layer from E = K(ζ_{q₁}) to E = H̃·K(ζ_{q₁}) (2026-11-28)

Scope. This was a read-only `gh api` pass over lsernau/grh-lean `grh/src`. It downloaded 201 files
(127,858 lines) under `New/Derivatives` (excluding `Vacuum/ShortVectors`), `New/Spanning`,
`New/UpperBound` and `New/Determinant`. The pass grepped them for `zeta|ζ|IsPrimitiveRoot|cyclotomic|ZMod|(ZMod q)ˣ|galOfPlace|phi_mul|placeClass|placeOfInt|
DirichletCharacter|totient|CommGroup|IsCyclic|mul_comm|mul_div|div_eq|σ / τ` and read the proof
body at every hit that touches places, Frobenius elements or field invariants. Not redone: R1–R5,
step 9, zero detection.

Set-up assumed:
- H̃ is a Galois CM field, abelian over a real quadratic F.
- E = H̃·K(ζ_{q₁}) with K = ℚ(√−d), so E/ℚ is Galois and CM, and complex conjugation c is
  **central** in Gal(E/ℚ).
- Gal(E/K) is non-abelian in general.
- Φ = InfinitePlace E is a Gal(E/K)-torsor; `phi_mul` gives Φ(στ) = Φσ ∘ galOfPlace τ.

## Verdict: NEW ITEMS (no BREAKS)

None of the four directories contains a declaration whose **statement** needs Gal(E/K) abelian.
Five things are new relative to R1–R5:

1. **N1. The Frobenius at p is a single global element of (ℤ/q₁)ˣ.**
   - `placeOfInt (−pᵉ)` and `frobElem` are defined as residue classes. They are certified by
     comparing values on the generators ζ and √−d of 𝓞_E, which only works for 𝓞_E = ℤ[β_K, ζ].
   - `natCast_dvd_pow_sub_galOfPlaceInt_star` (PrimeDecomposition l.755) states yᵖⁿ ≡ τ(ȳ)
     **mod p𝓞_E** for one τ. For non-abelian E this is **false**: Frob_𝔓 depends on 𝔓 | p.
   - Every consumer uses the congruence only after composing with one p-adic embedding, so it can
     be weakened to a congruence modulo one prime.
   - Replacement: g_p := Frob_{𝔓₁}·c ∈ Gal(E/K), where 𝔓₁ is the prime of E under ιₚ∘Φ₁ (the
     `PadicPlace p` choice). Define `placeOfInt (−pᵉ)` := g_pᵉ for e odd.
   - The cyclotomic projection `placeClass g_p` is still −p mod q₁, so all (ℤ/q₀)ˣ and 2-adic
     arithmetic is unchanged.
2. **N2. Six proof sites commute two places.** Four use `mul_comm`, two use `σ / τ` with
   `mul_div_cancel`. Each has a direct rewrite (table rows 9–14) that keeps the statement verbatim.
   - The key identity is inducedPlace(g_p σ) = σ • (g_p • 𝔓₁) together with σ • w̄ = conj(σ • w),
     which holds because c is central.
   - Two places induce the same prime or conjugate primes iff σ = g_pⁱ τ. This is left
     multiplication by the **base-point** Frobenius, so the orbit statements survive unchanged.
3. **N3. Stabiliser lemmas are stated for every prime w above p with one fixed `frobElem`.**
   - For non-abelian E the stabiliser of w = τ • 𝔓₁ is τ⁻¹⟨g_p⟩τ. The lemmas are true at w = 𝔓₁
     and must be restated there, or conjugated for other w.
   - Residue degrees port: all w above p have the same degree, and ord(g_p c) = lcm(ord g_p, 2)
     because c is central and c ∉ Gal(E/K).
4. **N4. Roots of unity of E.** `exists_zeta_pow_eq_of_isIntegral` (ChosenPlaces l.201) assumes
   μ(E) = μ_{q₁}. H̃ can add roots of unity.
   - Replacement: either impose μ(E) = μ_{q₁} as a condition on H̃, or replace q₁ by w_E = #μ(E)
     in the data hypothesis `q₁_dvd_weight`.
   - N_{E/K}(ζ) = 1 still holds.
5. **N5. Degree and conductor constants.**
   - Uses: f = φ(q₁) ≤ q₁ (`numInfPlaces_E, Nat.totient_le`), q₁·d ∈ 𝔇_E
     (`conductor_mem_differentIdeal`), `cyclotomicConductor`, and bounds of the form exp(C·q₁²).
   - Replacement: f = h·φ(q₁) with h = [E : K(ζ)] ≤ [H̃:ℚ], and q₁·d·disc(H̃) ∈ 𝔇_E.
   - The extra factors do not depend on s, so they go into `constantBound`. The scale inequalities
     (x²⁹, x¹⁰–x¹²) have room as s grows.

**Confirmed nothing:**
- `New/Spanning` and `New/Determinant` contain no cyclotomic or abelian Galois content.
- Their ζ are local variable names: Gram rows, measures, Weyl vectors, ideal zeta sums ζ_R(m),
  Dedekind ζ_E(2), and unit scalars ζζ̄ = 1.
- Their only field inputs are the size of the different generator `deltaE` (FrameMass, FillingData,
  FillingAdmissible), the idele α with q₁α integral (SpanningForms; R4's α) and
  `cyclotomicConductor`. All of these are N5 or R4.
- The `CommGroup`/`IsCyclic` hits in scope are all on other groups: AddCommGroup modules, the central
  scalars U(1)(𝔸_f E), units of a commutative ring, and residue-field unit groups.

**Strongest single check left:** make `instance : CommGroup (P.Φ s)` (FieldsAndPlaces l.264) a plain
`Group` and rebuild.
- The grep cannot see commutativity that `grind` or `simp` use silently through the instance:
  JetExponent l.135 and l.357–361, MarkedPrimes l.264 and l.545.
- The rebuild lists every remaining site exactly. That needs a Lean build, so it needs a lease and
  the project lead's call.

## Table

"Ports" = statement survives verbatim. "Proof" = statement survives, proof changes. "Restate" =
statement changes.

| # | file | declaration | line | fact used | ports? | replacement |
|---|---|---|---|---|---|---|
| 1 | Derivatives/Field/PrimeDecomposition | `placePerm` | 47 | σ∈Aut(ℂ/K) acts by `Equiv.mulLeft` on Φ | yes | any group |
| 2 | " | `isPrimitiveRoot_zetaInt`, `HasPrimitiveRoot5040` | 89, 138 | ζ_{q₁} ∈ E | yes | ζ_{q₁} ∈ K(ζ) ⊂ E |
| 3 | " | `eval_derivative_cyclotomic_dvd_q₁` … `relDifferent_spec`, `relDifferentGen`, `deltaE`, `differentIdeal_eq_span_deltaE`, `relDifferentGen_eq_prod_sub` | 149–372 | 𝓞_E = 𝓞_K[ζ]; different = P′(ζ)·√−d, principal | no | known (stage 1, R4): different of the compositum; principal only if 𝔇_{H̃K/K} is; consumers need sizes only (row 22) |
| 4 | " | `conductor_mem_differentIdeal` | 278 | q₁d ∈ 𝔇_E | proof | q₁·d·disc(H̃) ∈ 𝔇_E (N5) |
| 5 | " | `ringHom_ext_zetaInt_betaKInE`, `adjoin_betaKInE_zetaInt_eq_top` | 468, 232 | 𝓞_E = ℤ[β_K, ζ] | no | drop; certify Frobenius by decomposition-group existence (Mathlib `IsArithFrobAt` type), not by generators (N1) |
| 6 | " | `forall_map_galOfPlaceInt_eq_pow_iff`, `map_galOfPlaceInt_zetaInt_inj`, `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` | 495, 541, 562 | place determined by its ζ-value via `placeMulEquiv` to ZMod q₁ | no | ζ-values do not separate places (R1 phenomenon). Characterise g_p as the element of Gal(E/K) with g_p∘c ≡ Frobᵉ at 𝔓₁ (N1) |
| 7 | " | `frobElem` | 450 | Frob_p = class of χ_K(p)p in (ℤ/q₁)ˣ, the same at every 𝔓 | restate | g_p = Frob_{𝔓₁}·c^{[χ_K(p)=−1]}; projection to (ℤ/q₁)ˣ is still χ_K(p)p (N1) |
| 8 | " | `smul_eq_iff_exists_frobElem_pow`, `smul_eq_self_iff_…`, `smul_eq_star_iff_…`, `smul_eq_self/star_iff_of_inert`, `q_eq_pow_orderOf_frobElem`, `q_eq_pow_lcm_of_inert`, `smul_ne_star` | 618–867 | Stab(w) = ⟨frobElem⟩ for **every** w above p | restate | state at w = 𝔓₁; Stab(τ•𝔓₁) = τ⁻¹⟨g_p⟩τ; degree lemmas port (N3). `smul_ne_star` becomes "p splits completely in E" (R4) |
| 9 | " | `natCast_dvd_pow_sub_galOfPlaceInt_star` | 755 | yᵖⁿ ≡ τ(ȳ) mod p𝓞_E, one τ | **false** | weaken to mod 𝔓₁ (after ιₚ∘Φ₁); both consumers (rows 15, 18) only need this |
| 10 | " | `exists_smul_eq_or_star`, `exists_gal_smul_mem_iff` | 698, 685 | Gal(E/ℚ) transitive on primes above p | yes | any Galois E (uses `phi_mul` only) |
| 11 | " | `natCast_eq_neg_one_of_star_eq` | 798 | w̄ = w ⇒ p ≡ −1 mod 2^{s+1} via `placeClass` | proof | w̄ = w ⇒ c ∈ D_w ⇒ c ≡ Frob_wⁿ; project to K(ζ_{2^{s+1}}); not used in scope |
| 12 | Derivatives/Field/ChosenPlaces | `exists_zeta_pow_eq_of_isIntegral`, `exists_char_hasWeight` | 201, 230 | μ(E) = μ_{q₁} (Kronecker + `exists_zeta_pow_eq`) | conditional | impose μ(E) = μ_{q₁} or use w_E in `q₁_dvd_weight` (N4) |
| 13 | " | `prod_phi_zeta_pow_pow_liftWeight_zero_eq_one` | 212 | N_{E/K}(ζ)=1, q₁ ∣ weights | yes | norm is still 1 |
| 14 | " | `exists_abs_log_le_and_apply_deltaE_eq`, `abs_log_deltaE_sub_log_rootDiscr_le`, `hasLogBound_deltaE`, `rootDisc_mem_Icc` | 354–433 | cyclotomic P₀(X^{towerDeg}) chain rule; equal-size different generator | no | known (different). Need δ ∈ 𝔇_E with balanced \|δ\|_v at all v, losing O(log disc H̃); Minkowski choice (N5) |
| 15 | Derivatives/FormalGroup/ThetaProducts | `norm_pow_sub_conj_partner_le` (→ `norm_conj_pow_sub_partner_le`) | 138–176 (`mul_comm τ` l.172) | Φ(τ·g) = Φ(g·τ): **commutativity**; global congruence row 9 | proof | Φ(gτ) = Φ₁∘g∘τ; apply the 𝔓₁ congruence to τα; c central. For p = d: d unramified in H̃, take g in the Frobenius coset of inertia (N1, N2) |
| 16 | Derivatives/FormalGroup/ThetaProducts | `partner` | 107 | partner τ = placeOfInt(−pᵉ)·τ | yes | g_pᵉ·τ |
| 17 | Derivatives/Sharpness/NearPairs | `notMem_bPlaces_of_two_partners` | 94–112 | `placeClass` mod ordCompl[p] q₁ of (−p)ⁿσ/σ | yes | (gσ)σ⁻¹ = g in any group; projection is still ±pⁿ |
| 18 | Derivatives/Sharpness/Cases | `partner_bijective`; `not_dvd_q₁_mul_M` | 496; 156–160 | `mulLeft`; level primes ≡ 1 mod q₁d ⇒ split in K | yes | `mulLeft`; split completely in E ⇒ split in K (R4) |
| 19 | Derivatives/Vacuum/TightFrames | `isTightFrame_pow`, `eq_of_phi_eq_of_isPrimitiveRoot`, `coe_trace_eq_sum`, `norm_iota_vacuumRoot`, `exists_coe_eq_trace_of_isIntegral` | 378–409, 190, 265, 203 | ζ-powers separate places; different = P′(ζ) | covered | R1 + different |
| 20 | Derivatives/Vacuum/IntegralVacuum, StandardDataProducts | `exists_isThetaProduct`, `exists_mul_vacElem_integral_bounded`, `isResolution_resolutionVectors_zeta_pow`; `sq_q₁_pow_card_infinitePlace_le` | 165, 228; 95; 214 | ζ-frame (R1); f ≤ q₁ via totient | covered / proof | R1; f ≤ h·q₁ (N5) |
| 21 | Derivatives/Vacuum/{Divisibility,Scale,JetIntegrality}, BoundAttained | docstrings, `isIntegralAbove_of_finiteImage_mem`; `exp(12·C·q₁²)` | 140; 340–364 | p ∤ q₁ ⇒ q₁α unit; q₁² constants | proof | p ∤ q₁·disc(H̃); q₁ → h·q₁ (N5) |
| 22 | Spanning/Unfolding/FrameMass, FillingAdmissible; Spanning/Bessel/FillingData | `apply_deltaE_mem_Icc` …, l.750; `deltaE :=`, l.439 | 88–206; 465, 439 | sizes of `deltaE`; level prime ≡ 1 mod q₁d | proof | row 14; R4 split-prime hypothesis |
| 23 | Spanning (all other files) | ζ, `idealZeta`, `zeta_le_and_le_card`, `IsPrimitiveRoot` over 𝔽_q (BadTypes 107), `scalarIsometry` (SquareExpansion 39) | — | none (local names, ideal zeta sums, unit scalars) | yes | — |
| 24 | Determinant/AuxiliaryForms/DeepLevelVanishing | `cuspConst … cyclotomicConductor` | 125–647 | an integer in 𝔇_E | proof | q₁·d·disc(H̃) (N5) |
| 25 | Determinant/AuxiliaryForms/SpanningForms | l.105–183 | 114 | q₁α integral (R4's α); log towerDeg | proof | R4; constants |
| 26 | Determinant (all other files) | ζ = Weyl vectors and idele infinite parts | — | none | yes | — |
| 27 | UpperBound/Divisibility/MarkOperator | `dvd_letterEmbedding_sub_pow` | 230–276 (`mul_comm _ σ, phi_mul` l.257; row 9 at l.247) | **commutativity**; global mod-p congruence | proof | ιₚΦσ(σ⁻¹gσ·a) ≡ …: use g′ = σ⁻¹g_pσ (Frobenius at 𝔓_σ); Φσ∘g′ = Φ(gσ). Statement verbatim (N1, N2) |
| 28 | " | `exists_orbit_of_mem_aPlaces`, `IsExceptional.card_residueField`, `IsMarked.exists_frobeniusCycle`, `isOntoUpToColength_scaledHeckeOperator` | 147, 282, 301, 345 | orbits ⟨g⟩τ by left multiplication; a-places = kernel; orderOf | yes | g_p; kernel of the projection is normal; degree via N3 |
| 29 | UpperBound/Divisibility/MarkedPrimes | `inducedPlace_mul` | 213 | `phi_mul` | yes | — |
| 30 | " | `inducedPlace_neg_pow_mul_of_odd` | 219–223 (`mul_comm`) | **commutativity**; Stab at inducedPlace σ | proof | inducedPlace(g_pᵉσ) = σ•(g_pᵉ•𝔓₁) = σ•𝔓̄₁ = conj(inducedPlace σ) (N2) |
| 31 | " | `inducedPlace_eq_or_star_iff` | 255–264 (`σ / τ`, `mul_div_cancel`, `div_eq_iff_eq_mul` in `grind`) | **commutativity** | proof | σ = xτ ⇒ inducedPlace σ = τ•(x•𝔓₁); x ∈ ⟨g_p⟩; conclusion σ = g_pⁱτ verbatim |
| 32 | " | `IsExceptional.m_dvd_orderOf`, `q_eq_pow_orderOf`, `star_ne`, `exists_isFullMark`, `HasExceptionalOrbits`, l.357–363, `sum_equiv (.mulLeft …)` l.386 | 152–420 | 2-adic LTE on `placeClass` in ZMod 2^{s+1}; (ZMod q₀)ˣ | yes | projection unchanged (R2); ord g_p is a multiple of the projected order |
| 33 | UpperBound/Divisibility/SetupAtLevel | `isSplitLevel_nonInducedPlaces` | 47–64 (`(σ / τ) •` + `← inducedPlace_mul`) | **commutativity**; N ≡ 1 mod q₁d | proof | use τ⁻¹σ; "N splits completely in E" (R4) |
| 34 | UpperBound/Divisibility/{ValuationAtLevel, ValuationAtNonSplitPrimes, ColengthAtLevel} | l.110/120; l.149, 456–462; l.212 | — | N ≡ 1; ord(−p) even; `inducedPlace_neg_pow_mul_of_odd` | yes | after rows 30 and 33 |
| 35 | UpperBound/Divisibility/JetExponent | `placeOfInt_mul_mem_aPlaces_iff`, `IsCollision.ne_and_odd_and_dvd`, l.357–361 | 124–136, 357 | a-places = ker(placeClass mod q₀) | yes* | *`grind`/`simp_all` may use CommGroup; check by rebuild |
| 36 | UpperBound/Size/ShortColumns | `localPrimeSum`, `o₀`, `IsCollision`, `collisionSum` | 72–131 | weight(placeOfInt(−pᵉ)·σ); orderOf of the projection | yes | g_p (R2) |
| 37 | " | `iInf_ker_sum_pow_eq_range` [CommGroup G], `exists_isScalingAt…` (`IsCyclic`) | 472, 606–614 | central scalars commute; 𝔽_w^× cyclic | yes | holds for any E |
| 38 | UpperBound/Size/Estimates | l.62–110; `card_stdClasses_le` with `conductor_mem_differentIdeal` | 62–110; 272–275 | placeOfInt(−ν) for prime powers ν; q₁d ∈ 𝔇_E | covered / proof | zero detection; N5 |
| 39 | UpperBound/Kernels/JetConjugatesAndBounds, DefiniteKernelSize | `h_dim` (`numInfPlaces_E, Nat.totient_le`), bounds exp(C(q₁n+1)²) | 428–430; 257–310 | f = φ(q₁) ≤ q₁ | proof | f ≤ h·q₁; constants (N5) |
| 40 | " | `map_apply_finVec`, `exists_map_schrodingerOp`, `exists_algEquiv_norm_eq` (IntegralVacuum 386) | 238, 260 | σ∈Aut(ℂ/K) and `placePerm`; K has one infinite place | yes | — |
| 41 | UpperBound/Objects/{Columns, LiftChains} | l.603–626; 379/392 | — | `nonempty_infinitePlace_equiv_finPlace`, ≡ 1 mod q₁d | covered | R4 |
| 42 | UpperBound/Objects/LabelsAndIndexTypes; ElementaryDivisors/* | `IsPrimitiveRoot` in \bar𝔽_q; `prod_zpow_eq_zpow_sum`; ZMod p, ZMod N | 56–115; 198 | finite fields, units of commutative rings | yes | — |

## What this means for assembly

- **Effort.** Six proof rewrites (rows 15, 27, 30, 31, 33 and the restatement in 8) plus one new
  definition (g_p as 𝔓₁-Frobenius). That is about 8 declarations in PrimeDecomposition and about
  6 downstream. This is medium, not new mathematics.
  - The design choice that matters is to define the Frobenius at the base prime 𝔓₁ and act by
    **left** multiplication. With that choice every orbit statement in MarkedPrimes, MarkOperator,
    ShortColumns and JetExponent keeps its exact form.
  - Defining it per prime and acting by right multiplication would instead force fibre-dependent
    restatements.
- **Hypotheses on H̃.** Four conditions are added to the data:
  - H̃ is Galois over ℚ, so c is central.
  - d and the primes dividing q₁ are unramified in H̃.
  - μ(E) = μ_{q₁}, or w_E replaces q₁.
  - N and the level primes split completely in E (R4).
- **Remaining risk.**
  - Hidden commutativity in automation (rows 31, 35). The CommGroup→Group rebuild closes this.
  - The balanced-different element (row 14), which is new only if R4 assumed a principal different.
  - Everything else in these four directories ports or rides on R1/R4/zero detection.

# R8: `PrimeDecomposition.lean` against E′ = H̃·K(ζ_{q₁}) (2026-11-28)

## Verdict: PORT WITH CHANGES. Nothing in the file BREAKS.

There are eight changes. P1–P7 are inside the file. P8 is downstream, and it corrects R7 D9.

- **P1.** The relative-different block is restated on C = K(ζ_{q₁}) ⊂ E′.
- **P2.** `differentIdeal_eq_span_deltaE` and its parent are false. This is exactly gap (P). Nothing else in the file depends on it.
- **P3.** `conductor_mem_differentIdeal` becomes q₁·d·disc(H̃) ∈ 𝔇_{E′} (D6). Under (A0) the hypothesis ¬p ∣ q₁d of the unramifiedness lemmas is unchanged.
- **P4.** The integer-named `frobElem` becomes `frobAt w` ∈ Γ × ⟨c⟩ for each prime w. It is certified by decomposition and inertia, not by the generators ζ, β_K.
- **P5.** `natCast_dvd_pow_sub_galOfPlaceInt_star` holds modulo w, not modulo p (N1).
- **P6.** The inert-prime lemmas use g_w = Γ-part of `frobAt w`. The degree lemmas keep their form, because orders are conjugation-invariant.
- **P7.** `frobElem_eq_one` and `smul_ne_star` need "every prime of E′ above p has norm p" (D4). This flows through WeilData's `SplitPrimes` section into all four consumers unchanged.
- **P8 (new). `o₀` must be the order of cls₀(u(p)) in Γ₀ = Gal(E₀/K), not the order of −p mod q₀.** Three proofs use the converse "o₀ ∣ e ⇒ u^e·τ ∈ aPlaces", with aPlaces = N₀ = ker cls₀: `exists_isFullMark` (MarkedPrimes l.242), `exists_orbit_of_mem_aPlaces` (MarkOperator l.166) and MarkedPrimes l.545. With the mod-q₀ order the converse fails whenever the order of Frob_p|_{H̃} does not divide o₀. The Γ₀-order does not depend on ι_p, so D9's choice-free aim survives. All other uses of o₀ port.

Question (1) in short: **nothing in the file factors Φ_{q₁} mod p or uses Kummer–Dedekind.** The monogenic structure enters only through (a) comparing ring maps on the generators β_K, ζ (`ringHom_ext_zetaInt_betaKInE`) and (b) ζ-values separating places (`map_galOfPlaceInt_zetaInt_inj`). Unramifiedness goes through the different. So every statement can be restated with "p ∤ q₁d ⇒ unramified" (true under (A0)) plus a Frobenius at w ∣ p.

Method: read-only `gh api` reads. Read in full: PrimeDecomposition, JetExponent, MarkedPrimes, WeilData l.40-262. Consumer windows: SetupAtLevel, ValuationAtLevel, Columns, ShortColumns, MarkOperator. All 55 `UpperBound` files grepped. No Lean build.

**Correction to R7 D4.** Only SetupAtLevel calls PrimeDecomposition directly (l.52, l.60). Columns, ValuationAtLevel and ShortColumns go through the six lemmas of `Derivatives/Field/WeilData.lean` l.44-170 (`SplitPrimes`), which take `p ≡ 1 [MOD q₁d]` and call `frobElem_eq_one`, `smul_ne_star`, `q_eq_pow_orderOf_frobElem`, `natCast_notMem_sq`, `intValuation_natCast_eq_exp_neg_one` and `exists_smul_eq_or_star`.

## Table

Key: **V** = statement and proof verbatim. **Pf** = statement verbatim, proof changes. **R** = restate. **F** = false, replace. Costs are in Lean lines.

| Declaration | Line | Fact used | Ports? | Replacement and cost |
|---|---|---|---|---|
| `placePerm`, `placePerm_apply`, `apply_Phi_eq_Phi_placePerm` | 47-64 | `phi_mul`, `mulLeft` | V | any group |
| `zetaInt`, `coe_zetaInt`, `isPrimitiveRoot_zetaInt`, `star_zetaInt_pow_mul…` | 83-113 | ζ ∈ E | V | ζ ∈ C ⊂ E′ |
| `betaKInE`, `sqrtNegDInE` and lemmas, `map_differentIdeal_eq_span_sqrtNegDInE`, `betaKInE_mul_one_sub`, `star_betaKInE` | 93-135 | K only; 𝔇_K = (√−d) | V | — |
| `HasPrimitiveRoot5040` | 138 | 5040 ∣ q₁ | V | — |
| `eval_derivative_cyclotomic_dvd_q₁` | 149 | P′(z) ∣ q₁ | V | — |
| `map_differentIdeal_adjoin_eq_span` | 165 | ℚ(z) monogenic | V | it is about ℚ(z) ⊂ E′ |
| `span_derivative_cyclotomic_dvd_differentIdeal` | 188 | 𝔇_{ℚ(z)} coprime to 𝔇_K ⇒ (P′(z)) ∣ 𝔇_{E/K} | V (statement true) | (P′(z)) = 𝔇_{C/K}𝓞 ∣ 𝔇_{E′/K}. Check that Mathlib's `map_differentIdeal_dvd_differentIdeal` does not require E = compositum. 0-20 |
| `differentIdeal_eq_span_and_adjoin_eq_top`, `…_derivative_cyclotomic`, `adjoin_eq_top_of_isPrimitiveRoot`, `relDifferent_spec` | 206-249 | 𝓞_E = 𝓞_K[z], 𝔇_{E/K} = (P′(z)) | **F** | **P1**: same statements for C: 𝓞_C = 𝓞_K[z] and 𝔇_{C/K} = (P′(z)), extended to 𝓞_{E′}, for every primitive z (all lie in C). Uses C ∩ H̃ ⊂ K(ζ_{q₀}) only through degrees. ~60-100 (IntermediateField plumbing) |
| `adjoin_betaKInE_zetaInt_eq_top` | 232 | 𝓞_E = ℤ[β_K, ζ] | **F** | 𝓞_C = ℤ[β_K, ζ]. Its only consumer, `ringHom_ext…`, is deleted (P4) |
| `relDifferentGen`, `relDifferentGen_dvd_q₁`, `_ne_zero` | 255-267 | — | V | — |
| `differentIdeal_eq_span_relDifferentGen` | 261 | as above | **F** | P1: `span {relDifferentGen} = 𝔇_{C/K}·𝓞_{E′}`. This keeps WeilData `valuation_map_relDifferentGen` (l.213: f(ζ) is again primitive and in C) and `betaKInE_mem_or_star_mem`, and so R4's α and JetConjugatesAndBounds l.316. 10 |
| `differentIdeal_eq_span_relDifferentGen_mul` | 271 | tower ℚ ⊂ K ⊂ E | **F** | 𝔇_{E′/ℚ} = 𝔇_{E′/C}·(P′(ζ)√−d). **P2** |
| `conductor_mem_differentIdeal` | 278 | q₁d ∈ 𝔇_E | **R** (may fail at wild primes of H̃) | **P3** = D6: q₁·d·disc(H̃) ∈ 𝔇_{E′}. Consumers: `natCast_notMem_sq` (below); ShortColumns l.994, a constant in `shortBasisConst`; AdmissibleData, Estimates (D6). 40-80 (compositum different) |
| `relDifferentGen_eq_prod_sub`, `exists_unit_mul_zetaInt_sub_real`, `exists_unit_mul_relDifferentGen_real`, `differentGenPhase` and its 3 lemmas | 288-348 | ζ-algebra and i ∈ E | V | still true, but no longer gives a generator of 𝔇_{E′} |
| `deltaE`, `deltaE_def`, `star_deltaE` | 353-364 | — | V (as definitions) | true; ϖ is no longer a generator |
| `differentIdeal_eq_span_deltaE` | 366 | 𝔇_E principal, generator ϖ | **F** | **P2 = gap (P)** (RP: Route A or B) |
| `prod_deltaE_eq_rootDiscr_pow` | 372 | uses 366 | **F** | RP §5: ∏_v\|vϖ′\| = rd^f·N𝔞^{1/2} |
| `norm_Φ_differentGenPhase`, `infinitePlace_apply_deltaE` | 387-400 | — | V | — |
| `galOfPlaceInt`, `coe_…`, `SMul` instance, `mem_asIdeal_smul_iff` | 427-442 | pullback action | V | must stay a bare `SMul` (N1 §2) |
| `frobElem` | 450 | Frob = class of χ(p)p in (ℤ/q₁)ˣ, the same for all w | **R** | **P4**: `frobAt w : Φ × ℤ`, Frob_w ∈ Gal(E′/ℚ) = Γ × ⟨c⟩ (a direct product, because c is central and c ∉ Γ). Its projections are π = χ(p)p and sign χ(p); both are choice-free. ~150-250 (the largest item) |
| `IsIdOrConjWithSign` and 3 lemmas | 454-464 | — | V | — |
| `ringHom_ext_zetaInt_betaKInE` | 468 | generators of 𝓞_E | **F** | delete |
| `ne_two_of_not_dvd_q₁`, `isCoprime_q₀_of_not_dvd`, `chiK_pow_eq_one_or_neg_one` | 477-534 | integers | V | — |
| `forall_map_galOfPlaceInt_eq_pow_iff` | 495 | two-generator criterion | **F** | Keep only the forward ζ-half: "if ∀x, φ(σ_v x) = φ(c x)^{pⁿ}, then π(v) = e·pⁿ". The converse is P4's iff at ker φ. Consumers: ThetaProducts (N1 row 15), l.771, l.812. 20 |
| `map_galOfPlaceInt_zetaInt_inj` | 541 | ζ-values separate places | **F** | φ(σ_vζ) = φ(σ_uζ) ↔ π(v) = π(u). 10 |
| `map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow` | 562 | 495 + 541 | **R** | "↔ (v, e) = frobAt(ker φ)ⁿ". ker φ is a prime w above p, since 𝓞/ker φ is a finite domain. Proof: existence from 594; uniqueness because inertia at w is trivial (p ∤ q₁d, (A0)). 40 |
| `exists_mk_galOfPlaceInt_eq_pow_of_smul_eq` | 594 | residue field Frobenius | V | fully general already |
| `smul_eq_iff_exists_frobElem_pow`, `smul_eq_self_iff_…`, `smul_eq_star_iff_…` | 618-645 | Stab(w) = ⟨frobElem⟩ for every w | **R** | the same with `frobAt w`. True for **every** w; frobAt(x•w) is a conjugate (N3). 20 |
| `q_eq_pow_orderOf_frobElem` | 649 | — | **R** | w.q = p^{ord frobAt w}; the order does not depend on w. 5 |
| `natCast_notMem_sq`, `intValuation_natCast_eq_exp_neg_one` | 667-681 | p ∤ q₁d ⇒ unramified, via the different | Pf | P3's element. By (A0) rad disc H̃ ∣ q₀, so the hypothesis is unchanged. 5 |
| `exists_gal_smul_mem_iff`, `exists_smul_eq_or_star` | 685-721 | Gal(E/ℚ) transitive; `phi_mul` | V | any Galois E′ |
| `not_dvd_q₁_mul_d_of_inert` | 727 | χ_K = 1 on q₁ | V | — |
| `smul_eq_self_iff_of_inert`, `smul_eq_star_iff_of_inert` | 737-750 | Stab(w) = ⟨placeOfInt(−p)⟩, even/odd | **R** | **P6**: v•w = w ↔ v = g_w^{2n}; v•w = w̄ ↔ v = g_w^{odd}. Here g_w = (frobAt w).1, and g_{𝔓₁} = u(p) = c·φ_p. 15 |
| `natCast_dvd_pow_sub_galOfPlaceInt_star` | 755 | y^{pⁿ} ≡ τȳ mod p𝓞_E | **F** | **P5**: y^{pⁿ} − σ_{g_wⁿ}(ȳ) ∈ w, for each w. Consumers MarkOperator l.247 and ThetaProducts (N1). 20 |
| `betaKInE_mul_star_notMem_of_star_eq`, `not_dvd_q₁_of_star_eq` | 778-794 | K only | V | — |
| `natCast_eq_neg_one_of_star_eq` | 798 | ζ-injectivity (p = d); frobElem (split, inert) | Pf | p = d: only the ζ-half of 495 is used, so −dⁿ ≡ 1 via π. Split case: c ∈ D_w = ⟨Frob_w⟩ ⊂ Γ, a contradiction. Inert case: π_{2^{s+1}}(g_w) = −p. All choice-free. No consumer in UpperBound. 20 |
| `q_eq_pow_lcm_of_inert` | 844 | ord(c·g) = lcm(ord g, 2) | Pf | holds verbatim, because c is central and c ∉ Γ; the order does not depend on w. 5 |
| `chiK_eq_one_of_modEq_one`, `not_dvd_q₁_mul_d_of_modEq_one` | 852-858 | integers | V | — |
| `frobElem_eq_one` | 861 | p ≡ 1 mod q₁d ⇒ trivial Frobenius | **F** | **P7**: also assume `∀ w ∣ p, w.q = p`. Then D_w ≅ Gal(κ_w/𝔽_p) = 1, so frobAt w = 1 for every w. 10 |
| `smul_ne_star` | 867 | 861 | Pf + hyp | same proof, for every w. 5 |

Total: about 450-650 Lean lines of change in this file. The cost is dominated by P4 and P1.

## (1) Monogenic uses, and how P4 is built

The generators are used only in l.468-586. The rest of the decomposition section is general:

- the forward Frobenius lemma (594);
- transitivity (685-721);
- unramifiedness through the different (667).

**P4.** For w ∣ p, p ∤ q₁d, E′ is unramified at p (A0), so D_w ⊂ Gal(E′/ℚ) maps isomorphically onto Gal(κ_w/𝔽_p): surjective by Mathlib's `Ideal.Quotient.stabilizerHom_surjective`, injective by trivial inertia. frobAt w is the preimage of x ↦ x^p, read in Gal(E′/ℚ) ≅ Φ × {±1}. The Mathlib name for the inertia/unramified link is unchecked (`IsArithFrobAt` is a candidate).

**Use `frobAt w`, not one frobElem at a base prime.** Then the stabiliser lemmas stay true at **every** w (N3) with no `PadicPlace` in Derivatives/Field. Consumers that need the base point take w = `inducedPlace 1` = 𝔓₁ in MarkedPrimes, and the N1/N2 rewrites use only that instance.

**Hypothesis on H̃.** This needs p ∤ q₁d ⇒ p unramified in E′, inert p included. (A0) gives it (rad disc H̃ ∣ q₀), so N1's change 1 needs no new hypothesis.

## (2) The different, and gap (P)

**The decomposition section uses only P3.** `natCast_notMem_sq` needs an integer of 𝔇_{E′} prime to p, not a generator. So **the Frobenius and splitting statements are independent of (P).**

**The generator statements (l.271-372) are the Lean form of (P).** Their consumers outside Spanning:

- Seesaw/LevelIdeles l.84-111 needs v_w(ϖ) = v_w(𝔇), RP row 2 (under Route B it takes the idele a);
- Seesaw/EdgePairEvaluation l.1151-1153 needs only ϖ ≠ 0 and ϖ̄ = −ϖ (unchanged with ϖ′ = m√−d).

Under Route A the file keeps `deltaE := √−d·u·(q′/q″)`, and P1 is still needed. P1 also keeps R4's α. l.288-348 stay true but become dead code unless Route A reuses them.

## (3) The consumers still get what they need

The four sites need, for N: every w ∣ N has norm N and e = 1, no v·w = w̄, and transitivity. All three are conjugation-invariant, so `frobAt w = 1` at one w gives it at all (P7).

| Site | Calls | After the port |
|---|---|---|
| SetupAtLevel l.49-53 | `smul_ne_star` at `inducedPlace τ`, `(σ/τ)•` + `← inducedPlace_mul` | statement verbatim; use τ⁻¹σ (N2 row 33) |
| SetupAtLevel l.54-63 | `q_eq_of_modEq_one`, `v_N_eq_exp_neg_one`, `exists_smul_eq_or_star` | verbatim |
| Columns l.603-626 | `star_mem_iff_notMem`, `q_eq_of_modEq_one`, `nonempty_infinitePlace_equiv_finPlace` | verbatim; WeilData l.111-120 uses `smul_smul` (`(u⁻¹v)•u•w`), which holds for the right action in any group |
| ValuationAtLevel l.110-120 | `q_eq_of_modEq_one`, `not_dvd_q₁_mul_d_of_modEq_one` | verbatim |
| ShortColumns l.553, l.994 | `q_eq_of_modEq_one`; `conductor_mem_differentIdeal` | verbatim; a constant (P3) |

The change is mechanical. In the six WeilData `SplitPrimes` lemmas, add `(hp_split : ∀ w ∣ p, w.q = p)` next to `hp_mod`. In Data, add the field `N_split` (D4). Cost ~30 lines.

## JetExponent and MarkedPrimes proof bodies (first full read)

**JetExponent.** No commutativity of Φ is used: the `grind`/`simp_all` calls at l.128, 135, 357 and 361 unfold `aPlaces`/`bPlaces` through `placeClass` as a homomorphism, so ASSEMBLY row 35 clears for this file, pending a rebuild. They need c ∉ N₀ and cls₀(cτ) ≠ c₀ when cls₀ τ = c₀; both are true. `placeOfInt_mul_mem_aPlaces_iff` (l.126) is an **iff**: true with P8's o₀, only ⇒ with the mod-q₀ o₀. The collision lemmas need only ⇒. The file also needs u(p^e) = (cφ_p)^e for odd e, which holds since c is central with c² = 1. The rest is combinatorics over Φ and ports with partner = u(p^e)·τ.

**MarkedPrimes.**

- V: l.150 (2-adic projection only), l.386 (`mulLeft`), l.452-503 (no field content).
- l.174, l.182: P6, by conjugation invariance.
- l.221, l.260: the N2 rewrites, at 𝔓₁.
- **l.242, l.545: need P8.**
- l.346: project cls₀(u)^i = c₀ to (ℤ/q₀)ˣ. P8's o₀ is odd and a multiple of the mod-q₀ order, so `d_pow_ne_neg_one` closes it (~5 lines).
- l.440: P3.

**P8 does not harm the non-exceptional branch.** A collision forces e to be an odd multiple of the Γ₀-order, so a non-exceptional p (order even or > 𝔯) still has no collision with e ≤ 𝔯. The mod-q₀ order divides the Γ₀-order, so the old bounds stay valid. `IsExceptional` and `o₀` (ShortColumns l.109-119) are redefined. Their docstring claim "for e = o₀, −p^e is an a-place" becomes true only after this change.

## Open

- No Lean build. The Mathlib API for D_w ≅ Gal(κ_w/𝔽_p) is unchecked.
- P3 needs the different of a compositum, which is not in Mathlib (the same lemma as R5 C2 and R7 D6).
- P8: `Estimates` and `Count` were not swept for non-order uses of o₀.
- Consumers of `natCast_eq_neg_one_of_star_eq` outside UpperBound were not searched (code-search rate limit).

# F12: repairs for the Codex last check (CODEX-LAST-CHECK-2026-11-28, verdict FIXABLE)

Written 2026-11-28 18:51 EST. Paper level only. **Nothing here is Lean-checked.**
Source: public `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`, read with
`gh api` into context only (nothing saved). Line numbers refer to that commit.

Labels:
- **[V]** means I read the source lines this session.
- **[V-web]** means I read a WebFetch summary of the ar5iv page this session. I did not read the PDF myself.
- **[R]** means recalled, or taken from a project file without re-reading the source.

**Path correction to F10.** F10 cites `New/Spanning/Sieve/{EnergyEstimate,GlobalSieve,Setup}.lean`.
That directory does not exist. The files are:
- `grh/src/New/Spanning/MainTerm/{EnergyEstimate,GlobalSieve}.lean`;
- `grh/src/New/Spanning/Unfolding/{Setup,FillingAdmissible,PoincareSeries}.lean`;
- `grh/src/New/Spanning/RemainingTerms/{Size,OrbitSize}.lean`.

The line numbers F10 gives for EnergyEstimate (l.150, 183, 273) are correct [V].

| item | verdict |
|---|---|
| 1. w_gen in the composed check; G2 | **CLOSED** (constant check redone, agrees with the source and with RB2E). G2 is exact, and the "margin absorbs G2" claim is withdrawn. Residual items are listed. |
| 2. F10 interfaces | **CLOSED as statements; GAP as proofs** (A(b)′ at l ∣ N𝔞 and integral_forms_long′ have no ported proof) |
| 3. F9(a.2) conductor and disc | **CLOSED** |
| 4. F11 consumer account | **CLOSED** (corrections stated) |
| 5. R1-E | **GAP**, narrowed to the WeilData idele α when 𝔇_{E/C′} is not principal |

---

## 1. The Poisson quotient w_gen, and G2

### 1.1 Source statement [V]

`EnergyEstimate.lean` l.183-187:
```
lemma scaledSiegelConst_mul_decayConst_le [S.IsAdmissible] :
    S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
        𝔰.openCellConst ^ Core.numInfPlaces E) * S.decayConst ≤
      S.b ^ (𝔰.n ^ 9 * Core.numInfPlaces E) *
        (Fintype.card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2)
```
The middle factor is w := volÔ^n(dim/Λ)²/c_G^f. It is the same w that `sieve_constant_le` sets at
l.291 and that `prod_poissonConst_eq` (l.150-154) splits off: ∏_{i<n} poissonConst i = r²·w, with
r = normalizingConst kPred.

The proof (l.188-259) works as follows [V]:
- h_left: LHS = c·A_pl^f, with c = #reducedImage·#Classes·(dim/Λ)².
- h_right: dim·iSM·cov² = c·B^f. The Λ⁻² inside cov² (Setup l.260-263) matches the Λ⁻² in c.
- So Λ cancels between the two sides, and only cov·Λ enters. The rest is a per-place comparison.
- The data enter only through:
  - h_kappa (l.208): ∏_v |realM v| = Q^f with Q = M·rd/2π, via `prod_abs_realM`;
  - hQ (l.230): 1 ≤ Q, from `one_le_abs_realM`;
  - the IsAdmissible size fields (M ≤ b-power, N_le, pow_le_k, ϱ ≥ 10⁵).

### 1.2 F10 step 3, corrected

F10 step 3 wrote "sSC·decayConst′ ≤ b^{n⁹f}·dim·iSM·ν′²". That omits w_gen, so it is not the source
statement. The corrected chain follows, with every quantity in the gen normalization. Write
realM_gen ≡ κ_gen = M·rd/2π, Λ_gen = frameScaleProd at κ_gen, and ν′ = C/Λ_gen.

1. **h_siegel′** (l.479): r′²·Σ‖Σ_p amp‖² ≤ (1+b⁻⁶)·sSC·topSum′.
2. **S.sieve′:** topSum′ ≤ ∏_i P′_i·[(∏_v(1+b⁻¹⁰)/deg v)·m_T + b^{2403n⁹f}·decayConst′]. The T-local
   body is still unread (see §1.4).
3. **∏P′ = r_gen²·w_gen.** Each P′_i = genIndex(α_i)·P_i(κ′), with genIndex(α_i) = A^{2w_i}, so
   ∏P′ = A^{2Σw}·r(κ′)²·w(κ′). From the definitions [V: Setup l.250-255, EnergyEstimate l.140-143] and
   fs_v,a(κ′) = ν^{2(ϱ−a)}·fs_v,a(κ_gen), with ν^{2f} = A:
   - r(κ′) = A^{Σw(k−1+2w)}·r_gen = A^L·r_gen;
   - Λ(κ′) = A^{Σw(k+2w)}·Λ_gen = A^{E₁}·Λ_gen, hence w(κ′) = A^{−2E₁}·w_gen;
   - ∏P′ = A^{2Σw+2L−2E₁}·r_gen²·w_gen = r_gen²·w_gen, because E₁ = L + Σw.

   (F10 put this "2Σw + 2L = 2E₁" bookkeeping under step 3. It belongs here, in step 1 of the sieve.)
4. **Divide by r′² = r_gen²** (r′ = A^{−L}r(κ′), RB2-SIEVE §2):
   Σ‖Σ_p amp‖² ≤ (1+b⁻⁶)·sSC·w_gen·[main + b^{2403n⁹f}·decayConst_gen].
   This is the left side of `sieve_constant_le` (l.275-279) divided by r², in gen quantities.
5. **Main part (h_const, l.294-301):** sSC·w_gen ≤ (1+b⁻⁹)·mSM·deg·ν′². It uses
   `scaledSiegelConst_le` with (ν′Λ_gen/dim)², and ν′Λ_gen = C (h_covolume, ϖ-free).
6. **Error part (l.183′):** **sSC·w_gen·decayConst_gen ≤ b^{n⁹f}·dim·iSM·ν′².**
   - The proof is l.188-259 verbatim with realM := κ_gen at every place.
   - h_kappa becomes ∏_v κ_gen = Q^f with Q = M·rd/2π: true by definition. `prod_abs_realM` and
     `span_deltaE` are not used.
   - hQ becomes 1 ≤ κ_gen (RB1D, RB2-SIEVE §6.3).
   - In h_right, cov := ν′ = C/Λ_gen equals the literal Setup l.260 expression with frameScaleProd :=
     Λ_gen, so the source algebra applies unchanged.
   - decayConst_gen is what the G1 split gives (RB2E G1, F2F3 §2) [R].
7. **h_error (l.312-332):** card_besselCoord_le and mul_identitySecondMoment_le are ϖ-free fields
   [V: Setup l.515, 521], and h_exp is unchanged. This gives ≤ b⁻¹⁰·b^{−6k·#Sg}·mSM·ν′².
8. **Output:** Σ ≤ (1+b⁻⁴)·b^{−6k·#Sg}·mSM·ν′², as F10 step 4 states.

**Agreement with RB2E.** cov′ = C·A^{E₁}/Λ(κ′) = C·A^{E₁}/(A^{E₁}Λ_gen) = C/Λ_gen, using the Λ(κ′)
identity from step 3. The source lemma needs exactly this ν′ on its right side. **Agrees.**

**Condition (not a gap, but it must be stated).** The gen object is not a literal `Filling`.
- Setup l.223 defines realM from `deltaE`, and no different generator has |Φ_v ϖ| = rd at every v.
- So the port must make realM′ := κ_gen an abstract field, or restate l.183 over the values.
- The l.183 proof uses realM only through h_kappa and hQ, so this restatement is mechanical.
- The true Data's sSC (Setup l.486, ϖ-free), w and decayConst are equal to the gen values after
  steps 3-4.

### 1.3 G2, exact

**Pairing bound [V: OrbitSize l.140-158, 328-390].** pairingBoundConst is
∏_v (R^{9n}/(∏_a fs_v,a)²)^{10⁵n⁴}·(card Index_v)²/(deg_v·c_G·((∏_a fs_v,a)²/2)^{k−1}).
- R = frameBoxRadius is a power of b, κ-free (l.206).
- So pBC ∝ ∏_v(∏_a fs_v,a)^{−2e}, with e = 10⁵n⁴ + (k−1). This is the exponent of termDiscNorm in
  `prod_pairingBoundSq_eq` (l.149-153).

**Discriminant ratio.**
- Σ_{a=0}^{ϱ} 2(ϱ−a) = ϱ(ϱ+1), so ∏_a fs_v,a(κ′) = ν^{ϱ(ϱ+1)}·∏_a fs_v,a(κ_gen).
- Over the f places: ∏_v(∏_a fs(κ′))² = A^{ϱ(ϱ+1)}·(gen).
- Hence **pBC(κ′) = A^{−e·ϱ(ϱ+1)}·pBC_gen**, and

  **pBC(κ′)/tDN^e = pBC_gen/tDN′^e, with tDN′ := A^{ϱ(ϱ+1)}·tDN.** This is an identity, not a bound.

**Lower bound.**
- termDisc = |D_{ϱ+1}|² − N²|D_ϱ|² (OrbitSize l.25) [V].
- Both minors carry weight Σw = ϱ(ϱ+1)/2 in 𝔞 and in 𝔞̄, because the dropped index ϱ has w = 0.
- So termDisc ∈ (𝔞𝔞̄)^{−ϱ(ϱ+1)} (RB2E G2; RB2-SIEVE l.100) [R: frame-entry convention from RB1F].
- tDN = ∏_v|termDisc|_v = |N_{E/ℚ} termDisc|^{1/2} ≥ A^{−ϱ(ϱ+1)}, that is, **1 ≤ tDN′**.
- This replaces `one_le_prod_norm_Φ (isIntegral_termDisc …)`, the only lower-bound use, at Size
  l.533-534 [V].

**prod_pairingBoundSq_le′.** The statement is l.368-372 with termDiscNorm := tDN′ and
unipotentCovolume := ν′. The proof is l.373-390 verbatim: pairingBoundConst_le at gen, then 1 ≤ tDN′ and
e ≥ k.

**Upper bound, the one place where slack is used.**
- `IsNear.inv_pow_le_orbitBound` (l.115-134) needs tDN ≤ b^{270n²f} (l.79-83) in its h_den.
- With tDN′ that bound becomes A^{ϱ(ϱ+1)}·b^{270n²f} ≤ b^{(270n²+2ϱ(ϱ+1))f}, using N𝔞 ≤ b^{2f}
  (RB2-SIEVE §5.3) [R].
- h_exponent (l.121-125) then needs 46ϱfk + (270n²+2ϱ(ϱ+1))fk ≤ 2k³f.
- This holds with enormous room, since k ≥ 1000(2ϱ+2)⁹ (l.123) [V].
- This is the only G2 site that uses slack, and the slack is polynomial (k³ against n²k). It is
  **not** the sieve margin b^{2403n⁹f}.
- I did not read `IsNear.norm_map_leadingMinor_sq_le`. Whether the archimedean bound l.79 holds at κ′
  as stated is assumed [R].

**Withdrawn.** F10 l.186 says "margins b^{2403n⁹f} absorb it". termDisc does not occur in the
MainTerm sieve at all. That sentence is wrong and is superseded by this section.

### 1.4 Still open under item 1 (not gaps)

- The S.sieve′ body (GlobalSieve) was not re-read line by line.
- `IsNear.norm_map_leadingMinor_sq_le` at κ′ was not read.
- The minorNorm′ comparisons (Size l.588-691) rest on RB2-SIEVE §4.2's weight match [R].

---

## 2. F10 interfaces in full

### 2.1 logLevelMin [V: AdmissibleData l.64-69, 159-161, 338-358]

```
logLevelMin P s m κ M logB = m·((Σ_τ log κ τ)/f) + (m − 1)·log(M·rootDiscr E/(2π)) − 15/2·logB
```
- κ here is the weight function on places, and its mean is log κ̄. It is not the real scale κ_gen.
- **logLevelMin = m·log κ̄ + (m−1)·log κ_gen − (15/2)·log b.** Only the (m−1) term is root-discriminant,
  and it is exactly log κ_gen.
- F10 (iii′) wrote "logLevelMin = log(M·rd/2π) = log κ_gen". That is wrong and is replaced by the line
  above.
- The field `log_N_mem` (l.160) keeps log N ∈ [logLevelMin, logLevelMin + √log b] verbatim.
- `logLevelMin_mem_Icc` uses log(M·rd/2π) ∈ [19L, 23L] (l.350). That is the window for κ_gen, not for
  κ′. Under Route B nothing in logLevelMin changes. The cancellation of a·log(κ̄·M·rd/2π) against
  a·log N (MainInequality l.49-52, `mul_jetSize_sub_mainPrimeSum_sub_le`) is in the same quantity.

### 2.2 Fits′ [V: PoincareSeries l.69-86; FillingAdmissible l.58-101]

**Source.**
- `filling_fits` proves Fits with η = (scalarFin κ (latticeScale 0))⁻¹ (κ is the index set) and
  u = toUnits(latticeScale 0).
- The proof takes (spaceY 0).xFin = gradedLatticeBasis(…, latticeScale 0)·γ from
  `exists_spaceY_xFin_eq 0`, with γ integral and ≡ 1 at the chosen places.
- It then rewrites gradedLatticeBasis = u•toBesselH(N, η)·latticeBasis (h_lat).

**Ported statement.**
```
Fits′.exists_point_eq : ∃ k′ : intGL 𝔰.BesselIndex (Ô E),
    (∀ i w, intGL.map (reduceAt w) k′ = 1) ∧
    V′.xFin = toUnits(D.latticeScale 0) • (toBesselH 𝔰 N η).1 * LB′ * k′.1,
  η = (scalarFin κ (D.latticeScale 0))⁻¹,  LB′ = besselLatticeBasis · t.
```
- The finite scalar is still the one given by `D.latticeScale 0`, exactly as in the source.
- It is obtained from **exists_spaceY_xFin_eq′**: V′.xFin = gradedLatticeBasis(…, latticeScale 0)·t·γ′,
  with γ′ integral and ≡ 1 at the chosen places.
- h_lat multiplied on the right by t then gives k′ = γ′.
- This needs t_w = 1 at the chosen places, which holds because supp 𝔞 is disjoint from the places
  above M (RB2-SIEVE §4.5) [R].

**F10 (i′).3-4 are wrong as written.**
- "u absorbing τ" is impossible. t = diag(a^{ϱ−i}; 1; ā^{−(ϱ−i)}) has different weights on different
  coordinates, weight 0 on X₀⊕Ez included, so it is not a scalar idele unless 𝔞 = 1.
- "scalarFin at κ′" confuses the index set κ with the real scale κ′.

The twist lives in LB′ and is carried into k′ by exists_spaceY_xFin_eq′. That statement is
RB1F's R-a/R-b restatement and is still **assumed**, not proved.

### 2.3 Independent inputs of star_inequality [V: MainInequality l.29-38, 87-140; ShortAndEnough l.168-453]

star_inequality consumes:
- enough_forms (Theorem B);
- span_short_integralRamified_eq_top (A(a));
- indexLe_normalizedPoincare (A(b));
- integral_forms_long (C);
- covolumeLe_of_normSqAt_le and mainAmount_nonneg (generic).

The three independent inputs, ported:

| ported input | statement | depends on Route B data through | covered by |
|---|---|---|---|
| **span_short′** (A(a)) | l.254-257 verbatim for D′ | seesaw (`exists_lowerChain_poincare_eq`, l.217-225) via seesaw_identity′ of F10 (i′).1, absorbed in scaledInclusion. `weylNormSq_compositeLift_le` and `log_invGainFactor_le` are X-side or gain-only | RB1E-RESIDUAL §2, §4 (seesaw, and X-side consumers at grep level); R2-CHECK (b) (gains cancel; small primes upper bounds only). **No method file gives the ported proof.** |
| **indexLe′** (A(b)) | l.373-375 verbatim | `normalizedPoincare_mem_integralVectors` (l.304-336): integrality of Θ_ϑ at ι from compositeLift divisibility through the seesaw, then `goodProjTranslate_mem_integralForms` on Y_m | F4-PARTNER (gain exponents), RB1E §4 (grep). **None covers integrality at l ∣ N𝔞 (l = 3, l ∣ δ), where the string tori T_k twist the Y_k lattices. GAP (open).** |
| **integral_forms_long′** (C) | MainInequality l.132-134 verbatim (statement as used) | targetLattice and the chain determinants; LongForms showed no frame or generator identifier in RB1E's grep | RB1E §4 (grep only); F11 sweep (commutativity only). **No method file. GAP (open).** |

enough_forms′ (Theorem B) is the (i′)-(iii′) chain of F10, as corrected here.

---

## 3. F9(a.2): conductor bound and disc estimate

### 3.1 Conductor

- 𝔮_Q = 𝔣(H̃/F)·Q·∞₁∞₂ (F9 a.1), and F is quadratic, so N(Q·𝒪_F) = Q².
- With Q ≤ X^{2A}: **log N𝔮_{Q,fin} = log N𝔣(H̃/F) + 2 log Q ≤ 4A log X + O(1).**
- F9 a.2 l.115 and a.4 l.172 ("2A") are corrected to 4A.
- Zaman's denominator ℒ := log d_F + ¾ log N𝔮_Q + 2ν(2) ≤ 3A log X + O(1), as F8 §3 has.
- The main-term step of F9 a.3 uses |G_Q| ≤ n_H·Q and is unaffected.

### 3.2 Disc estimate via the explicit formula at 2 minus at s

**Inputs [V-web, Zaman arXiv:1502.05679 §2].**
- **Lemma 2.2.** For χ primitive mod 𝔣_χ:
  −L′/L(s,χ) = E₀/(s−1) + E₀/s + ½log(d_K N𝔣_χ) + L′_∞/L_∞(s,χ) − B(χ) − Σ_ρ(1/(s−ρ) + 1/ρ),
  with Re B(χ) = −Σ_ρ Re(1/ρ).
- **Lemma 2.3.** L′_∞/L_∞(s,χ) ≪ n_K log(2+|s|) for Re s ≥ 1/8.
- Characters are narrow ray class characters, extended by 0.

Let λ be non-real, λ* its primitive character, ℒ_f := log(d_F N𝔣_{λ*}) ≤ log d_F + log N𝔮_Q, and
|s−1| ≤ 1/X. E₀ = 0.

1. **At s₀ = 2, real parts.** Re(−L′/L(2,λ*)) = ½ℒ_f + O(1) − Σ_ρ Re 1/(2−ρ). The B and 1/ρ terms
   cancel by Re B = −Σ Re 1/ρ.
   - |L′/L(2)| ≤ n_F|ζ′/ζ(2)| = O(1), and Lemma 2.3 bounds the gamma term by O(1).
   - Since Re 1/(2−ρ) = (2−β)/((2−β)²+γ²) ≥ 1/(4(1+γ²)):

     **Σ_ρ (1+γ²)⁻¹ ≤ 2ℒ_f + O(1).** In particular #{ρ : |γ| ≤ 2} ≤ 5(2ℒ_f + O(1)).
2. **Subtract.** −L′/L(s) + L′/L(2) = [L′_∞/L_∞(s) − L′_∞/L_∞(2)] − Σ_ρ (2−s)/((s−ρ)(2−ρ)).
   The constants ½ℒ_f and B cancel.
3. **Zeros with |γ| ≤ 1.** By Zaman Thm 1.1 (F8 §1) [V-web via F8], no zero of a non-real λ has
   β ≥ 1 − c/ℒ (c = 0.0875). The extra Euler factors of the imprimitive L have no zeros in σ > 0. So
   |s−ρ| ≥ c/ℒ − 1/X ≥ c/(2ℒ) for large X, and each term is ≤ 2ℒ/c + 1.
4. **Zeros with 1 < |γ| ≤ 2.** |s−ρ| ≥ 1/2, so each term is ≤ 3.
5. **Zeros with |γ| > 2.** |s−ρ| ≥ |γ|/2, |2−ρ| ≥ |γ| and |2−s| ≤ 2, so each term is
   ≤ 4/γ² ≤ 8/(1+γ²). The sum is ≤ 8(2ℒ_f + O(1)) by step 1.
6. **Total.** |L′/L(s,λ*)| ≤ O(1) + O(ℒ_f+1)·(2ℒ/c + 3) + O(ℒ_f+1) = **O((1 + A log X)²)**.
   - L(s,λ*) ≠ 0 on the disc by step 3.
   - Adding c(S₀) (F9 a.2) gives |logDeriv ℰ_λ| ≤ X for large X, which is `h_disc`.

This uses neither F8's thin-shell argument nor the Thorner–Zaman count (F8 §2-§3, which it replaces).
IK Prop 5.7 is no longer needed.

### 3.3 Input I.5 in the form used (replacement text)

> (I)5. For the fixed real quadratic F and every narrow ray class character χ of F mod 𝔮 with
> d_F N𝔮 sufficiently large: ∏_{χ mod 𝔮} L(s,χ) has at most one zero in σ ≥ 1 − 0.0875/(log d_F +
> ¾ log N𝔮 + 2ν(2)), |t| ≤ 1, and such a zero is real and belongs to a real χ (Zaman 2016, Thm 1.1).
> Also used: Zaman's explicit formula (Lemma 2.2) and the gamma bound (Lemma 2.3). Only the
> low-height region |t| ≤ 1 is used, on the disc |s−1| ≤ 1/X with log N𝔮_{Q,fin} ≤ 4A log X + O(1).
> The finitely many fixed real characters λ₀ (through G_{(q₀d)²}) have ℰ_{λ₀} zero-free **on the
> eventual disc**: ℰ_{λ₀}(1) ≠ 0 gives a fixed r₀ > 0 with ℰ_{λ₀} ≠ 0 on |s−1| ≤ r₀, and 1/X ≤ r₀
> for X ≥ X₀.

The PAPER's current wording (conductor-uniform region in log(N𝔣_λ(|t|+3)), and the Thorner–Zaman
count) states more than is used.

---

## 4. F11 consumer account, corrected

**(a) Two class maps, two fibres [V: FieldsAndPlaces l.264-293, 353-369; R7 D2 R].**
- The cyclotomic residue map π_{q₀} : Γ → (ℤ/q₀)ˣ has identity fibre of size
  towerDeg·[E₀ : K(ζ_{q₀})]. This is F11's "h·towerDeg".
- Restriction cls₀ : Γ → Γ₀ = Gal(E₀/K), with E₀ = H̃·K(ζ_{q₀}), has identity fibre N₀ = Gal(E′/E₀) of
  size **towerDeg** exactly under (★). There is no factor h.
- Γ₀ can be non-abelian.
- The source's `card_placeClass_eq_one_eq_towerDeg` counts the a-places. Under R7 D2 these are
  ker cls₀, so the ported count is still towerDeg. F11 C2's "changes: h·towerDeg" applies to the
  cyclotomic fibre, which is not the a-place set.
- Keep π for IsSparse, LocalLoss and NearPairs, and cls₀ for aPlaces, bPlaces and o₀ (R8 P8).

**(b) The p = d branch of `natCast_eq_neg_one_of_star_eq` (PrimeDecomposition l.798-820) [V].**
- The source goes from h_frob, π(x) = π(x̄)^{d^n} for all x, to h_zeta, and then uses
  `map_galOfPlaceInt_zetaInt_inj` (the C3 BREAK) to get the place equality 1 = placeOfInt(−d^n).
- The direct route skips the place equality. Apply h_frob at ζ: π(ζ) = π(ζ)^{−d^n}.
- Since d ∤ q₁ (l.803), the q₁-th roots of unity inject into the residue field, so q₁ ∣ 1 + d^n and
  d^n ≡ −1 mod q₀. That contradicts `d_pow_ne_neg_one` (l.820).
- The Frobenius congruence in h_frob holds for any Galois E/K: star ∈ D_w maps to a power of the
  residue Frobenius.
- So this branch is a **direct C3 consumer that needs no place equality**. It ports with a 4-line
  proof, independently of N1.

**(c) The eight automation sites, classified [V: each site read with context].**

| site | goal | identity needed |
|---|---|---|
| JetExponent l.128 `simp_all` | u(−p^e)·τ ∈ aPlaces ⇔ o₀ ∣ e | kernel of a hom (cls₀, possibly non-abelian target) is a subgroup; group-generic |
| JetExponent l.135 `grind` | collision ⇒ p ≠ d, odd, o₀ ∣ e | same as l.128 |
| MarkOperator l.168 `simp_all` | x^i·τ ∈ aPlaces ⇔ o ∣ i | same (kernel) |
| NearPairs l.105 `simp` | placeClass(x^n σ / σ) = (±p)^n | x^nσσ⁻¹ = x^n; abelian target π. This is the only site where "pushed to an abelian target" is accurate |
| MarkedPrimes l.264 `grind` | iP σ = iP τ or star ⇔ σ = x^i τ | **stabilizer**: Stab(g•𝔓) is a conjugate of Stab(𝔓) (B4's τ⁻¹σ form), plus div_eq_iff_eq_mul |
| MarkedPrimes l.355 (consumer of l.255) | orbit of σ under −p | **stabilizer**, inherited from l.264 |
| MarkedPrimes l.545 `grind` | σ ∈ aPlaces from the orbit | **stabilizer** (l.255) and kernel |
| WeilData l.118 `simp [smul_smul]` | (u⁻¹v) • (u • w) = v • w | **pullback-action**: • is a right action, x•(y•w) = (yx)•w, so the goal is (u·u⁻¹v)•w. `smul_smul` is the left law and gives ((u⁻¹v)u)•w, which differs in a non-abelian group. l.119 then needs trivial stabilizers for completely split p (R7 D4) |

The F11 sentence "each goal is pushed through placeClass into an abelian target" is replaced by this
table. Four sites are group-generic through a hom or kernel (one of them with an abelian target),
three are stabilizer sites, and one is a pullback-action site. All statements remain true for
non-abelian Γ. Only the rebuild can settle the scripts.

---

## 5. R1-E (R1 when 2 or 3 ramifies in F): **GAP, narrowed**

Checked against `Derivatives/Vacuum/ShortVectors.lean` [V: l.262-276, 370-397, 540-579, 656-703]
and `Derivatives/Field/WeilData.lean` [V: l.252-257, 495-510].

There is no "Exception" in the source. The "Exception" is R1-PROOF §2b l.144-147 (the absorbed case).
R1-E is the non-absorbed case, which R1-S-PRIME §2 claims to cover in general.

**Closed on paper.**
1. **2 and 3 split in K.** d ≡ 7 mod 8 gives −d ≡ 1 mod 8. 3 ∣ 18480 ∣ q₀ and d ≡ q₀/2 − 1 give
   d ≡ −1 mod 3 (MainInequality l.84) [V]. So K_𝔩 = ℚ_ℓ for ℓ ∈ {2, 3}, as R1-S-PRIME §3 uses.
2. **Λ ⊂ 𝒪_E ⊂ Λ\* = 𝔇_{E₀/E₁}⁻¹R ⊂ δ⁻¹Λ** (R1-S-PRIME §1).
   - C′/E₁ is Galois, so E₀ and C′ are linearly disjoint over E₁ = E₀ ∩ C′.
   - Duality commutes with the base change of the projective 𝒪_{E₁}-module 𝒪_{E₀}.
   - Nothing here depends on tame or wild ramification at 6.
   - E₁ stabilises because it lies in the fixed field E₀.
3. **The frame needs no archimedean lower bound.**
   - The source divides by P′(ζ) and needs 1 ≤ |τ(relDifferentGen)| (`norm_phi_dualVector_le` l.660,
     supplied by l.697 from the deltaE bound).
   - R1-S-PRIME's e_{k,i} = β̄^Jγ·v_k·z_i\* gets its upper bound from Lemma D directly.
   - z_i\* divides only by the cyclotomic P′(ζ′), and ζ′Φ′_{q′}(ζ′) = q′/∏_{p∣q′}(1 − ζ′^{q′/p}), so
     |τ P′(ζ′)| ≥ q′/4 ≥ 1 [R: standard identity].
   - The l.660/697 hypothesis is therefore not needed for the frame.
4. **HasUnitLinearForm (l.549-579) ports.**
   - With α_w = g_s/P′(ζ′) at w ∣ β and y = ζ′β̄^J g_s/P′(ζ′), h_factor gives
     |ι_p periodFactor| = |φ(P′(ζ′)/g_s)|.
   - β̄ is a unit at φ's place, so the product is 1.
   - Only the finite-adic generation of g_s at w ∣ β is used.

**Open (the GAP).** WeilData uses the different generator as a **global** element:
- `differentIdeal_eq_span_relDifferentGen`;
- `v_alpha_mul_star_mul_relDifferentGen` (l.173): αᾱP′(ζ) is a unit at every finite place;
- `ideleAbs_alpha_eq_prod` (l.498-510): |α|_𝔸 = ∏_v |v(P′(ζ))|, by the product formula.

In R1-E, 𝔇_{E/C′} need not be principal. g_s generates it only at w ∣ β and has uncontrolled
valuations elsewhere, so both statements fail as stated.

A repair would have one of these shapes:
- define α idelically from local generators and replace l.498 by |α|_𝔸 = N(𝔇_{E/K})^{−1/2}, then
  re-trace the consumers of `ideleAbs_alpha_eq_prod` (chiFin α, vacuumRoot);
- route the different through Route B's 𝔞, as ϖ′ already is.

Neither has been done. R1-S-PRIME §5 flagged this item, and it remains open. The fallback
(R1-S-PRIME §4: χ_v factors through the norm at non-split v ∣ 6) avoids it.

---

## Changes this implies elsewhere (not made here; this file edits nothing else)

- F10 step 3 and l.186: superseded by §1.2-1.3.
- F10 (i′).3-4 and the (iii′) logLevelMin line: superseded by §2.1-2.2.
- F10 file paths: see the correction at the top.
- F9 a.2 l.115 and a.4 l.172: 2A becomes 4A. F8 §3 steps 2-3 are superseded by §3.2. PAPER (I)5
  becomes §3.3.
- F11 C2 (fibre size) and the "Automation" paragraph: superseded by §4.
- PAPER row 93 ("F10: chain statements exact, composed check matches") holds only with §1's
  corrections. A(b)′ at l ∣ N𝔞, integral_forms_long′ and R1-E stay among the open items.

# F25 -- closing the six review fixes of F24 (Route B, deltaE chain)

Written 2026-11-28 20:34 EST. Paper only; nothing compiled or run against the source.
Source: read-only clone of lsernau/grh-lean @ 72fead102f66, paths below relative to
`grh/src/New/`. Labels: [V] = read this session, with file:line; [R] = recalled or derived
without a line to point at.

**Verdict: CLOSED.** No GAP. All six fixes of F24-REVIEW-FABLE close on paper. One new
dependency surfaced (§5.4, ShortVectors l.697) and is closed by keeping the old deltaE lemmas
instead of deleting them.

Notation (RP-ROUTE-B §0-3, F14, F22): ϖ′ = m√−d, m = δq′/2, (ϖ′) = 𝔇𝔞 with
𝔞 = m𝔇_{E/K}⁻¹ integral and conjugation-stable; A = N𝔞, ν = A^{1/2f} (so ν^{2f} = A);
|ϖ′|_v = m√d = ν·rd; κ_gen = M·rd/2π, so |realM′ v| = νκ_gen; τ a finite idele with
τÔ = 𝔞Ô, τ̄ = τ; torus t = diag(τ^{ϱ−i} on e_i; 1 on X₀ ⊕ Ez; τ̄^{−(ϱ−i)} on e*_i);
latticeBasis′ = LB·t, classCoord′ = t⁻¹·classCoord.

---

## 1. Fix P3 -- the exponent in Packing's downward induction

**Exponent.** A frame entry γ_ab in the twisted basis is τ^{−(ϱ−a)}·γ_ab·τ^{ϱ−b} =
τ^{a−b}γ_ab, and integrality of that is γ_ab ∈ 𝔞^{b−a} [R, RB2 §6.4]. So the exponent is
e = b−a ∈ [−(ϱ−1), ϱ], and the factor is ν^{b−a}. F24 cited RB2 §6.3; the right section is
§6.4.

**Changed lemma: Packing l.229-245** (`one_le_pow_mul_norm_basisScale_div`) [V]. The old
statement is 1 ≤ b^{23ϱ}·‖basisScale b / basisScale a‖, with h_quot = |realM|^{ϱ−b}/|realM|^{ϱ−a}
= |realM|^{a−b} [V l.229-245]. The new statement is

    ν^{a−b} ≤ b^{23ϱ} · (νκ_gen)^{a−b},

which is equivalent to 1 ≤ b^{23ϱ}·κ_gen^{a−b}:
- for a ≥ b, from 1 ≤ κ_gen (§6c);
- for a < b, from κ_gen ≤ νκ_gen ≤ b^{23} (§6, window) and b−a ≤ ϱ.

**Packing closes exactly.** In `frameImage_eq_frameImage_one_of_close`
(l.286-345) [V], the downward induction (l.323-345) runs the calc
ε ≤ ε·(b^{23ϱ}·ratio) ≤ b^{23ϱ}·b^{6n+2}Rδ ≤ Nρδ. With the new lemma the first step reads
ε·ν^{a−b} ≤ ε·b^{23ϱ}·ratio, and the rest of the calc (l.335-343) is verbatim. So
ε·ν^{a−b} ≤ Nρδ < 1, i.e. the e_a coordinate difference has ‖·‖ < ν^{b−a} at every place.
Ideal rigidity (§2) with e = b−a then gives zero. The comparison point f(1) = δ_ab lies in
𝔞^{b−a}: off the diagonal it is 0, and on it a = b, e = 0, and 1 ∈ 𝓞.
h_exp (l.326-329) is unchanged. The exponent never involves k. The statements of
frameImage_eq_frameImage_one_of_close, encard_image_frameImage_le and
tsum_le_of_le_classCutoff_mul are unchanged; each lemma has a single caller in Packing [V grep].

## 2. Fix P1 -- norm_Φ_frameProducts_sub_le and the ideal rigidity lemma

**Packing l.190-212** [V]: t = realM^{ϱ−b}·realM^{ϱ−a}, `ht : 1 ≤ |t|` from one_le_abs_realM,
h_inner via realFrameGram_ratToInf gives (t/N)·Φ(frameProducts), and the calc opens with
`le_mul_of_one_le_left (norm_nonneg _) ht`. Discarding |t| ≥ 1 throws away the ν-power
that h_gram (l.314-316) needs.

**New statement.** frameProducts entries lie in 𝔞^{−(2ϱ−a−b)} [R, same torus computation as §1].
Then

    ν^{2ϱ−a−b} · ‖Φ_v(diff)‖ ≤ N · ‖fv y b‖ · ‖F γ − F γ′‖,

proved verbatim except that `ht` becomes |t| = (νκ_gen)^{2ϱ−a−b} ≥ ν^{2ϱ−a−b}, using
1 ≤ κ_gen (§6c) and 2ϱ−a−b ≥ 0. h_gram's `grw [norm_Φ_frameProducts_sub_le g 1 (z v), h_box v b,
← mul_assoc]` then gives ‖Φ_v(diff)‖ < ν^{−(2ϱ−a−b)}, and rigidity with e = −(2ϱ−a−b) closes
h_rigid (l.305-312).

**Ideal version of eq_zero_of_forall_norm_lt_one.** The old lemma is
`New.eq_zero_of_forall_norm_lt_one (hx_int : IsIntegral ℤ x) (h_small : ∀ v, ‖Φ v x‖ < 1) : x = 0`,
via house and one_le_house_of_isIntegral [V Lib/General/NumberTheory/SUnitsAndClassNumber.lean
l.211-218].

> **Lemma (eq_zero_of_mem_zpow_of_forall_norm_lt).** Let E be CM (all places complex),
> 𝔞 a nonzero integral ideal with A = N𝔞, ν > 0 with ν^{2f} = A, e ∈ ℤ, and x ∈ 𝔞^e
> (fractional ideal). If ‖Φ_v x‖ < ν^e for every infinite place v, then x = 0.
>
> *Proof.* Suppose x ≠ 0. Then (x)·𝔞^{−e} is an integral ideal, so
> |N_{E/ℚ} x| = N(𝔞^e)·N((x)𝔞^{−e}) ≥ A^e. On the other hand
> |N_{E/ℚ} x| = ∏_v ‖Φ_v x‖² < (ν^e)^{2f} = A^e, since there are f complex places, each
> counted twice. Contradiction. ∎

Mathlib inputs [R]: FractionalIdeal.absNorm (multiplicative), Ideal.absNorm_span_singleton,
Algebra.norm_eq_prod_embeddings. An adelic form is also needed for the call sites:
algebraMap x ∈ τ^e·Ô ⇔ x ∈ 𝔞^e [R, τÔ = 𝔞Ô]. e = 0 recovers the old lemma.

Users of the old lemma [V grep]: Packing h_rigid (switch), Box l.92 and FrameCount l.113 (RB2
sites, switch by the same pattern), Lib FiniteVolume l.487 and FirstMinimumShortBases l.567
(library, keep the old lemma).

## 3. Fix: the k-th-power site (SchurOrbit, ColumnLattice, IsLatticeTranslate)

**Where k enters.** kernelBound_le (SchurOrbit l.663-736) [V] is literal under the twist: the
archimedean weight w := |realM v|^{Σ_{a:Fin j}(ϱ−a)} with hw : 1 ≤ w (l.679) appears as w^{2k}
and cancels in h_jacobian (l.702); w^{−2i} is dropped via `1 ^ 2` in a gcongr. That handles the
archimedean factor only. The finite factor A^{kΣ} is not settled there. It enters in
tsum_schurIntegral_le (l.795-850) [V]:
- l.821-822 `obtain ⟨D, -, hD, hD_vol, hD_finite⟩ := S.exists_isAddFundamentalDomain_columnLattice (Fin (min ϱ j)) c`;
- h_mean via `le_trans ?_ (le_mul_of_one_le_left' hD_vol)` (about l.838);
- h_pos is `(zero_lt_one.trans_le hD_vol).ne'`.

**IsLatticeTranslate′ (l.220-229) [V].** The first conjunct
`IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l)` becomes
`IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l * diag(τ^{−(ϱ−a)}))`, i.e. column a of l
lies in 𝔞^{ϱ−a}(Λ ∩ X₀). integralColumns (ColumnLattice l.75-79) and columnLattice (l.83-85)
change to match [V].

**ColumnLattice l.245′ [V for the old statement l.245-273].** The old conclusion is
`… ∧ 1 ≤ volume D ∧ volume D ≠ ⊤`. The new one is

    N𝔞^{k·Σ_{a<j}(ϱ−a)} ≤ volume D′.

Proof (RB2 §5.2 item A, §6.2) [R]: L′ ⊆ L, where L is the old (integral) column lattice; since
Λ₀ is projective of rank k, the index is [L : L′] = ∏_a A^{k(ϱ−a)} = A^{kΣ}. Then
vol D′ = [L : L′]·vol D ≥ A^{kΣ}·1. The old proof (integral lattice, exists_isAddFundamentalDomain_of_integral,
isIntegral_conjTranspose_mul, exists_int_eq_sum_re) supplies vol D ≥ 1 unchanged. Single caller,
SchurOrbit l.821 [V grep].

**SchurOrbit h_mean′.** ∫_D F ≤ C = A^{kΣ}·(A^{−kΣ}C) ≤ vol D′·(A^{−kΣ}C), and h_pos uses
A^{kΣ} > 0. The output factor is A^{−k·w_j/2}·minorNorm^{−k/2} = minorNorm′^{−k/2}, with
w_j = 2Σ. So nothing grows with k.

**Row S2, corrected.** "kernelBound_le is literal" is right for the archimedean w^{2k}, but the
k-th power of A is not settled at l.702. It enters at hD_vol (l.821-838) and is matched only by
item A (the bound above). Without item A the leftover is A^{k·w_j/2}, which does grow with k.

**The i-th power (row S3).** Keep ν^Σ in prod_kernelBound_le (l.745-776) [V]: h_one_le : 1 ≤ P
(from one_le_prod_norm_Φ of the frame determinant, l.756-757) becomes P′ = A^Σ·P ≥ 1 by §2's
rigidity. If one drops it instead the loss is A^{iΣ}, bounded independently of k and absorbable.

## 4. Fix B2 -- e = b−a and the two ReducedPoints changes

**Name.** e := b−a; for a < b, e ≥ 1.

**Change 1: existsUnique_mul_unitriangular_mem (ReducedPoints l.465-525) [V].** It takes a
single `L : AddSubmonoid R` and `{D}`, and at l.522-524 calls
`existsUnique_mul_mem_box deg entry entry_injective Γ (fun _ ↦ L) _ (fun _ ↦ hD) …`.
Entry-indexed version: L : Fin n → Fin n → AddSubmonoid R, D : Fin n → Fin n → Set R, with
hD / h_onto / h_mem per (a,b); the proof is verbatim, passing `fun p ↦ L p.1 p.2`. The
abstract lemma `Filling.existsUnique_mul_mem_box` (Lib/General/NumberTheory/LatticeCovolumes.lean
l.604-613) [V] already takes position-indexed families L : ∀ i, AddSubmonoid (V i) and
F : ∀ i, Set (V i). So **no closure property L_ab·L_bc ⊆ L_ac is needed**; the review's
closure claim is unnecessary for this lemma. Downstream: levelMultiples e = {φ(Mx) : x ∈ 𝔞^e};
IsResidueDomain′ and reducedPoints′ become entry-indexed; the caller
IsResidueDomain.exists_mul_mem_reducedPoints_iff_rightCoset (l.556-626) [V] passes
S.levelMultiples (b−a).

**Change 2: exists_classUnipotent_frameMatrix_eq (l.308-352) [V].** The hypothesis
`(x : 𝓞 E)` becomes x ∈ 𝔞^{b−a}; conclusion ∃ u, frameMatrix u = 1 + single a b (M x).
Proof change, via exists_integral_form_besselFrame′ (l.267-302) [V]:
- the target becomes l ᵥ* classBasis′ ∈ τ^{ϱ−b}·intVectors;
- the open set U′ contains the adelic point F = (untwisted classCoord row f_b), since
  F ᵥ* (classBasis·t) = τ^{ϱ−b}·single f_b (h_dual, verbatim); density gives a rational l;
- then row a in lattice coordinates is M x τ^{−(ϱ−a)}τ^{ϱ−b}·(integral) ∈ M·Ô for x ∈ 𝔞^{b−a}.
The X₀ part need not vanish, so the review's X₀ split is optional. exists_eichler_classUnipotent′
takes "∈ τ^{ϱ−a}·intVectors"; the e*_a entries stay homogeneous because t is J-unitary [R, derived,
body not read].

**Companion: l.355-375 (exists_frameMatrix_classUnipotent_eq_mul, h_level) [V].** Conclusion
frameMatrix u a b = M x with x ∈ 𝔞^{b−a} in place of x ∈ 𝓞; h_cong / h_entry via
classCoord′ = t⁻¹·classCoord.

## 5. Fix towerExp -- classifying the other hits

### 5.1 Count
`towerExp` occurs on 512 lines in 45 files [V, local search script]. Each line is
keyed by the function whose argument is `towerExp` (lines can carry several keys):

| hits | feeds | files | deltaE? |
|---|---|---|---|
| 50 | partner | 4 | no (Galois: placeOfInt(−p^e)·τ, ThetaProducts l.107) |
| 43 | comment/doc | 20 | -- |
| 42 | q₂ | 10 | no |
| 42 | raw exponent / data fields / size lemmas | 10 | no |
| 39 | bigOmega | 10 | via rd only (§5.2) |
| 35 | deltaE | 7 | yes: F24 §3a |
| 32 | l₀ | 7 | no |
| 31 | vacuumScale | 9 | no |
| 27 | jetScale | 11 | via relDifferentGen: F13 |
| 26 | q₁ | 12 | no |
| 24 | ζ | 4 | no |
| 24 | resolutionForms | 2 | via relDifferentGen: F13 |
| 23 | E | 14 | no |
| 21 | towerDeg | 10 | no |
| 13 | Φ | 4 | no |
| 8 | placePerm | 1 | no |
| 6 | α | 2 | via relDifferentGen: F13 |
| 5 | ceilLogQ₁ | 1 | no |
| 4 | periodFactor | 2 | via relDifferentGen: F13 |
| 3 each | sqrtNegDInE, dualVector, placeOfInt, logLevelMin, HasUnitLinearForm, mul_lt_l₀ | | see §5.3 |
| 2 | relDifferentGen | | F13 / frame side |

The 35 deltaE hits are exactly F24 §3a's.

### 5.2 The four named functions
- **bigOmega** = exp(chowlaSelbergConst d)·(2π/rootDiscr E) [V FieldsAndPlaces l.204]: no
  deltaE. Its size needs the rd window, which today comes from hasLogBound_rootDisc and so from
  the false product identity; §6d repairs it.
- **vacuumScale** [V IntegralVacuum l.311]: a choice from exists_mul_vacElem_integral_bounded; no
  deltaE or relDifferentGen anywhere in IntegralVacuum [V grep]. Unaffected.
- **periodFactor** = vacuumRoot/chowlaSelbergUnit [V TightFrames l.122], and
  vacuumRoot = (chiFin α)⁻¹^{1/f} [V WeilData l.470], so it depends on α, hence on
  relDifferentGen. That is F13 scope (W3/W4: ‖σs₀‖² = rd/√d verbatim; W5).
- **jetScale** = periodFactor·areaScale/cmPeriod [V TightFrames l.126]: F13 via periodFactor.
  resolutionForms = ιₚ(periodFactor·conj Φ(w i)) [V Cases l.81]: likewise F13.

### 5.3 relDifferentGen and sqrtNegDInE
deltaE = differentGenPhase·(relDifferentGen·sqrtNegDInE) [V PrimeDecomposition l.353-356].
Consumers [V grep]:
- relDifferentGen: WeilData l.173-427 (F13 W0-W8); ShortVectors l.169-204 finiteImage_mem_iff
  (F13 W8); TightFrames l.201-274 (F13 §3.1, §3.3, W1′, W5); JetConjugatesAndBounds l.310-327
  (F13 §3.1); ChosenPlaces l.365-373 (§6, replaced). **Not F13:** ShortVectors l.268-391
  dualVector = star β^j·coeff/relDifferentGen [V l.272] and l.657-701
  (norm_phi_dualVector_le, one_le_norm_phi_relDifferentGen) are frame side, R1-S-PRIME / F12 §5.3.
- sqrtNegDInE: LocalLoss/Basic l.168-305 (cmSign values of √−d), ProductsSpan l.380, 871-881,
  ThetaProducts l.154-158. Route B keeps sqrtNegDInE (ϖ′ = m·sqrtNegDInE), so these need nothing.
  They are not F13's and need not be.

So F13 covers every relDifferentGen consumer except the frame-side ones, which stay with
R1-S-PRIME; and sqrtNegDInE consumers are untouched.

### 5.4 One dependency F24 missed (closed)
`one_le_norm_phi_relDifferentGen` [V ShortVectors l.697-702] proves 1 ≤ ‖Φ τ relDifferentGen‖
from `D.le_of_hasLogBound : √P.d ≤ τ (P.deltaE D.towerExp)` and infinitePlace_apply_deltaE. Its
one user is ShortVectors l.736 (`grw [norm_phi_dualVector_le (D.one_le_norm_phi_relDifferentGen _)]`)
[V grep]. If hasLogBound_deltaE were deleted when deltaE is replaced by ϖ′, this breaks.
**Repair:** do not delete; keep `exists_abs_log_le_and_apply_deltaE_eq` (l.349-385) and
`hasLogBound_deltaE` (l.421-430) as statements about the *old* element P.deltaE, which remain
true (they never used the product identity), and add the ϖ′ versions beside them (§6). The
frame-side lemma then compiles unchanged.

## 6. Fix: the windows m√d ≤ b and νκ_gen ≤ b^{23}

**Template.** hasLogBound_deltaE [V ChosenPlaces l.421-430]:
`obtain ⟨A,hA,h_log,h_eq⟩ := …; rw [h_eq, ← exp_log hA]; exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])`,
exponents (if u then 12 else 10)·logX, from v(deltaE) = A·towerDeg·√d with |log A| ≤ cB
(l.349-385). Instances [V Magnitudes]: towerDeg 11·logX lower and 11·logX + log logB/5 upper (l.469-485); M ∈ [b^{20}, b^{22}] (l.508-517); π (l.416); natCast fallback
(l.215-224); scale_inequalities (l.77-84): 1e12·cB ≤ log logB, 100·log logB ≤ logX, …

### (b) q′ against towerDeg at constantBound scale
q₁ = q₀·towerDeg s, towerDeg s = 3^{log₃s+5}·2^s [V FieldsAndPlaces l.103, 110], and
18480 | q₀ [V l.70], 18480 = 2⁴·3·5·7·11. So the {2,3}-part of q₁ is q′ = c₀·towerDeg with
c₀ := (q₀)_{2,3}, 48 | c₀ | q₀, hence 48 ≤ c₀ ≤ q₀ ≤ cB [V Magnitudes l.56-72]. This is the
needed bound q′/towerDeg = c₀ ∈ [48, cB].

### (a) the F14 δ bound
δ := |disc H̃(ζ_{q₀′})| is uniform (independent of s) per F14 §1 and F13's second review, with
B1 (δ raw in constantBound), B2 (δ ≤ cB appended last in le_constantBound, so l.385's
`rw [constantBound, ← add_assoc]` still closes), B3 (NeZero δ) [R F14, verdict CLOSED]. The
facts ϖ′ ∈ 𝔇 and A ≥ 1 rest on δ·P′(ζ′) ∈ 𝔇_{E/K} (H4) and P′(ζ′) | q′/2 [R RP-ROUTE-B §1].

### hasLogBound_varpi′
m√d = A′·towerDeg·√d with A′ = δc₀/2 ≥ 24, and 0 ≤ log A′ ≤ log δ + log q₀ ≤ 2cB (by B2 and
le_constantBound). The instance is the copy of l.421-430 with h_log : |log A′| ≤ 2cB:
- lower: 10·logX ≤ 11·logX ≤ log towerDeg ≤ log(m√d);
- upper: 11·logX + 0.2·log logB + 2cB + (log d)/2 ≤ 12·logX, by scale_inequalities.
Consequences: 2 ≤ m√d ≤ x^{12} ≤ b, so norm_deltaE_le (FillingAdmissible l.743-785) and
apply_deltaE_mem_Icc (FrameMass l.88-89) hold for ϖ′; and
νκ_gen = M·m√d/2π ≤ b^{22}·x^{12} ≤ b^{23}, which is abs_realM_le; one_le_abs_realM likewise.
All go through `D.le_of_hasLogBound` [V], so they are discharged by this one instance.

### (c) the new field 1 ≤ κ_gen
κ_gen = M·rd/2π ≥ b^{20}·1/(2π) ≥ 1, from le_M [V FillingData l.504-519] and one_le_rootDiscr.
It needs only the lower rd bound. It is a new IsAdmissible field (F22 §2), proved in
FillingAdmissible next to h_kappa by D.le_of_hasLogBound.

### (d) a direct hasLogBound_rootDisc
rootDisc_mem_Icc (ChosenPlaces l.433-445) [V] uses
`h_prod : D.rootDisc ^ D.f = ∏ v, v (P.deltaE …) := prod_deltaE_eq_rootDiscr_pow.symm`, false
for ϖ′ (∏_v |ϖ′|_v = (ν·rd)^f). Direct proof: |disc E| = N𝔇_{E/K}·d^f (F13 W4 tower) [R], and
(q′²/12)^f ≤ N𝔇_{E/K} ≤ δ^{2f}(q′²/12)^f [R RP-ROUTE-B §2], so

    q′√d/(2√3) ≤ rd ≤ δ·q′√d/(2√3) = m√d/√3.

Hence rd ≥ (c₀/(2√3))·towerDeg·√d ≥ towerDeg ≥ x^{11}, and rd ≤ m√d ≤ x^{12}; equivalently
rd = m√d/ν with 1 ≤ ν ≤ √3δ. rootDisc_mem_Icc′ and hasLogBound_rootDisc′ (l.449-451) follow with
no product identity. They feed FillingData rootDiscr_le_b, mul_rootDiscr_pow_le, le_M
(l.504-519) [V], the FrameMass windows, and bigOmega. abs_log_deltaE_sub_log_rootDiscr_le
(l.388-412) has no external user [V grep]: keep it for the old deltaE (§5.4) or reprove its ϖ′
analogue as |log ν| ≤ 2cB.

---

## Not read / [R] items
- Bodies of exists_eichler_classUnipotent, realFrameGram_ratToInf, and the coset count in
  tsum_orbit_le_of_isLatticeTranslate.
- RB2 §5.2/§6.2 index computation [L : L′] = A^{kΣ} (paper, recalled; not re-derived line by line).
- Mathlib lemma names in §2.
- The norm bounds on N𝔇_{E/K} and |disc E| = N𝔇_{E/K}·d^f (RP-ROUTE-B, F13).
- Nothing was compiled or executed against the source.

---

## Corrections after Fable review (F28)

Written 2026-11-28 20:50 EST. Paper only; nothing compiled or run. Source: the same read-only
clone @ 72fead1. Labels: [V] = read this session at the given line; [M] = derived here by hand;
[R] = recalled, no line to point at. This section answers every fix in F25-REVIEW-FABLE §8. It
**replaces** F25 §5.4's "closed" and F25 §6(d)'s "keep abs_log_deltaE_sub_log_rootDiscr_le";
where it contradicts the text above, this section wins.

**Revised verdict: CLOSED, with one stated outside condition (RS, item 7.4).** No GAP.

New filling-level names used below (the fields F22 §2 and F25 §6 already propose):
`S.nu : ℝ` (ν), `S.kappaGen : ℝ` (κ_gen), `S.aIdeal : FractionalIdeal` (𝔞, integral, conj-stable),
`S.normA = absNorm 𝔞` (A), with
`abs_realM_eq : |S.realM v| = ν·κ_gen`, `one_le_kappaGen : 1 ≤ κ_gen`,
`nu_pow : ν ^ (2 * numInfPlaces E) = A`, `sqrt_three_le_nu : √3 ≤ ν` (so 0 < ν and 1 ≤ ν),
`abs_realM_le : |S.realM v| ≤ b^23` (unchanged statement, F25 §6). f = numInfPlaces E.

### F28.0 Two ideal-norm lemmas used by items 1 and 3

> **Lemma N (pow_le_abs_norm_of_mem_zpow).** E a number field, 𝔞 a nonzero integral ideal,
> A = absNorm 𝔞, e ∈ ℤ, x ∈ 𝔞^e (fractional ideal), x ≠ 0. Then A^e ≤ |N_{E/ℚ} x|.
>
> *Proof.* (x) ≤ 𝔞^e, so I := (x)·𝔞^{−e} ≤ 𝔞^e𝔞^{−e} = 1 (𝔞 invertible, Dedekind). I is a nonzero
> integral ideal, so absNorm I ≥ 1. absNorm is multiplicative on fractional ideals and
> absNorm (x) = |N x|, absNorm 𝔞^{−e} = A^{−e}. So |N x|·A^{−e} ≥ 1. ∎ [M; Mathlib names
> FractionalIdeal.absNorm, absNorm_span_singleton: R]

> **Lemma R (eq_zero_of_mem_zpow_of_forall_norm_lt)** is F25 §2's rigidity lemma. With Lemma N
> its proof is one line: if x ≠ 0, A^e ≤ |N x| = ∏_v ‖Φ_v x‖² < (ν^e)^{2f} = A^e (E CM, all f
> places complex; the product is `abs_norm_eq_prod_norm_sq`, used at SchurOrbit l.740 [V]). ∎

---

### Item 1 (Packing). CLOSED

**Cite.** `h_exp` is Packing **l.329-332** [V] (l.326-328 is the `obtain ⟨w, hw, hw_norm⟩`).
It is unchanged.

**h_rigid with an exponent** (replaces l.304-313 [V]):

    have h_rigid {f : S.G E → E} (e : ℤ)
        (h_mem : ∀ {c : S.Classes} {s : S.ResidueGL} {c' : S.Classes} {γ : S.G E},
          γ ∈ S.termsOver c s c' → f γ ∈ S.aIdeal ^ e)
        (a : Fin (𝔰.ϱ + 1))
        (h_le : ∀ v, S.nu ^ (-e) * ‖Φ v (f g - f 1)‖ ≤ S.N * (S.frameBoxRadius * R) * δ v a) :
        f g = f 1 := by
      have h_sub : f g - f 1 ∈ S.aIdeal ^ e :=
        sub_mem (h_mem hg) (h_mem (S.classUnipotent d).one_mem.2)
      refine sub_eq_zero.1 (eq_zero_of_mem_zpow_of_forall_norm_lt h_sub fun v ↦ ?_)
      have h_one : S.nu ^ (-e) * ‖Φ v (f g - f 1)‖ < 1 := (h_le v).trans_lt (by
        rw [← lt_div_iff₀' hNρ]; simpa [δ] using h_close v a)
      rwa [zpow_neg, inv_mul_lt_iff₀ (zpow_pos S.nu_pos e), mul_one] at h_one

The inner `rw [← lt_div_iff₀' hNρ]; simpa [δ] using h_close v a` is l.312-313 verbatim.

**Changed lemma l.229-245.**

    lemma nu_zpow_le_pow_mul_norm_basisScale_div (v) (a b : Fin (𝔰.ϱ + 1)) :
        S.nu ^ ((a : ℤ) - b) ≤ S.b ^ (23 * 𝔰.ϱ) *
          ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖

*Proof* [M]. h_quot (l.235-238 [V], unchanged) gives ratio = r^{ϱ−b}/r^{ϱ−a} with r = |realM v| =
νκ (abs_realM_eq). As a, b ≤ ϱ the ℕ-subtractions are exact, so ratio = r^{(a:ℤ)−b} = ν^{a−b}κ^{a−b}
(`mul_zpow`). Cancel ν^{a−b} > 0; the goal is 1 ≤ B·κ^{a−b}, B := b^{23ϱ} ≥ 1.
- a ≥ b: κ^{a−b} ≥ 1 (`one_le_zpow₀`, 1 ≤ κ); and B ≥ 1.
- a < b, n := b − a ∈ [1, ϱ]: κ^n ≤ (νκ)^n ≤ (b^23)^n ≤ b^{23ϱ} = B, using 1 ≤ ν, abs_realM_le,
  1 ≤ b, n ≤ ϱ. So B·κ^{−n} ≥ 1.

**Callers.**
- h_gram (l.314-316): `refine h_rigid (-((2 * 𝔰.ϱ - a - b : ℕ) : ℤ)) (fun hγ ↦ mem_frameProducts hγ b a) a fun v ↦ ?_`,
  then `rw [neg_neg, zpow_natCast]; grw [norm_Φ_frameProducts_sub_le' g 1 (z v), h_box v b, ← mul_assoc]`.
  Here `mem_frameProducts : frameProducts γ b a ∈ 𝔞^{−(2ϱ−a−b)}` (F25 §2, review [M]) and
  `norm_Φ_frameProducts_sub_le'` is l.190-212 with conclusion
  ν^{2ϱ−a−b}·‖Φ v (diff)‖ ≤ N·(‖fv y b‖·‖F γ − F γ′‖). Its proof replaces the first calc step
  (l.207-208) by `mul_le_mul_of_nonneg_right ht' (norm_nonneg _)`, with
  ht′ : ν^{2ϱ−a−b} ≤ |t|, because |t| = (νκ)^{(ϱ−b)+(ϱ−a)} and ν ≤ νκ.
- Downward induction (l.324-343): `refine h_rigid (f := …) ((b : ℤ) - a) (fun hγ ↦ termsOver.mem_inl_besselFrame hγ a b) b fun v ↦ ?_`.
  Here `termsOver.mem_inl_besselFrame` replaces l.216-224 with γ(inl a, f_b) ∈ 𝔞^{b−a} (F25 §1).
  After `rw [neg_sub]` the goal is ν^{a−b}·ε ≤ N ρ δ. The first calc step becomes
  `ν^{a−b}·ε ≤ ε·(b^{23ϱ}·ratio) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (nu_zpow_le_pow_mul_norm_basisScale_div v _ b) (norm_nonneg _)`.
  l.338-343 and h_exp are verbatim.

Uses of ν here: ν > 0 and 1 ≤ ν. Both hold on √3 ≤ ν (item 6).

---

### Item 3 (SchurOrbit, ColumnLattice). CLOSED

#### 3.1 Line cites, corrected [V]

| object | F25 said | source |
|---|---|---|
| `obtain ⟨D, -, hD, hD_vol, hD_finite⟩` | l.821-822 | **l.820-821** |
| `le_trans ?_ (le_mul_of_one_le_left' hD_vol)` | "about l.838" | **l.835** |
| `kernelBound_le` | l.663-736 | **l.663-714** |
| `prod_kernelBound_le` | l.745-776 | **l.728-777** |
| `h_one_le` | l.756-757 | **l.737-738** (l.756-757 is the calc that uses it) |

Further [V]: the `1 ^ 2` gcongr is l.712-713, hw l.679, h_jacobian l.702-703, h_pos l.848, and
`lintegral_boxCutoff_le_of_average` is SchurTest l.251-263.

#### 3.2 kernelBound_le, restated (keeps ν^{2Σ} per place)

Let Σ := ∑ a : Fin j, (𝔰.ϱ − a), and i := min ϱ j.

    lemma kernelBound_le (h_rank : S.HasCellRank j γ) (hj : j ≠ 0) (v) :
        S.kernelBound j γ v ≤
          ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 /
              (S.nu ^ (2 * Σ) * ‖Φ v (leadingMinor (S.frameProducts γ) j)‖)) ^ i *
            ((S.b ^ 13 / S.M ^ 2) ^ i * S.N ^ (j - 𝔰.ϱ) /
              ‖Φ v (leadingMinor (S.frameProducts γ) j)‖) ^ 𝔰.k

*Proof.* l.669-711 are verbatim, including the first calc equality (l.704-711), whose middle line
has w²·δ in the first denominator, w = |realM v|^Σ. Add one fact:

    have h_nu_w : S.nu ^ Σ ≤ w := by
      rw [abs_realM_eq]; exact pow_le_pow_left₀ S.nu_pos.le (le_mul_of_one_le_right S.nu_pos.le S.one_le_kappaGen) _

The step at l.712-713 becomes

    _ ≤ ((2 * S.frameBoxRadius ^ 2) ^ (i + 1) * S.N ^ j.1 / ((S.nu ^ Σ) ^ 2 * δ)) ^ i *
        ((S.b ^ 13) ^ i * S.N ^ (j - 𝔰.ϱ) / ((S.M ^ 2) ^ i * δ)) ^ 𝔰.k := by gcongr

gcongr's first side goal is (ν^Σ)² ≤ w², from h_nu_w and 0 ≤ ν^Σ. The second is h_last,
unchanged. The closing `_ = _` is `rw [← pow_mul, mul_comm Σ 2]; ring`.

The old proof kept only 1 ≤ w (hw) and so dropped ν. Now only κ ≥ 1 is dropped, which is free.

#### 3.3 prod_kernelBound_le: unchanged statement; h_one_le becomes 1 ≤ A^Σ·P

The statement of l.728-732 is unchanged. In the proof:

    have h_one_le : 1 ≤ S.normA ^ Σ * P

*Proof* [M]. Let x = leadingMinor (frameProducts γ) j. Then x ≠ 0 (`h_rank.leadingMinor_ne_zero`).
Each entry x_{ab} (a, b < j) lies in 𝔞^{−(2ϱ−a−b)} (mem_frameProducts). Expand
det = Σ_σ sgn σ·∏_a x_{a,σa}. Each product lies in 𝔞^{−Σ_a(2ϱ−a−σa)} (`FractionalIdeal.mul_mem_mul`),
and Σ_a σa = Σ_a a, so the exponent is −2Σ for every σ; sums and signs stay in the ideal. So
x ∈ 𝔞^{−2Σ}, and Lemma N gives |N x| ≥ A^{−2Σ}. Also P² = |N x| (as in h_sqrt, l.739-741). So
(A^Σ·P)² ≥ 1, and A^Σ·P ≥ 1 since both factors are ≥ 0. ∎

The product step (l.762-772) now meets ∏_v ν^{2Σ}·δ_v = ν^{2Σf}·P = (ν^{2f})^Σ·P = A^Σ·P
(`prod_mul_distrib, prod_const, card_univ, ← pow_mul, nu_pow`). So the first factor is
(X^f/(A^Σ·P))^i, and h_small closes by `grw [← h_one_le, div_one, h_base]` (l.757 with the new
h_one_le). The k-th factor and h_sqrt are unchanged. This is where F25 §3's "P′ = A^Σ·P ≥ 1"
lives. The per-place power is ν^{2Σ}, not ν^Σ.

#### 3.4 The twisted ColumnLattice lemma, with the covolume comparison

The old lemma is generic in ι [V l.245-252]. The twisted one carries an exponent function
ε : ι → ℕ and is applied at ι = Fin i with ε l = ϱ − l, via initialIsotropicIndex. With this ε,
Σ_l ε l = Σ (by h_exp in `norm_det_shiftScaling`, l.642-647 [V]), so the power below is A^{kΣ}.

**Definitions** (beside l.75-85):

    def integralColumns' (ε : ι → ℕ) : AddSubgroup (Matrix 𝔰.κ ι E) :=
      {q | IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q * diagonal (fun l ↦ (τ ^ ε l)⁻¹))}
    def columnLattice' (ε) := (S.integralColumns' ι c ε).map (conjColumnsAtInfinity E 𝔰 ι)

Here τ is the finite idele with τÔ = 𝔞Ô. Membership is a subgroup by the proof of l.75-79.

> **Theorem (exists_isAddFundamentalDomain_columnLattice').** Under the hypotheses of l.245-247:
> ∃ D′, MeasurableSet D′ ∧ IsAddFundamentalDomain (S.columnLattice' ι c ε) D′ volume ∧
> (A ^ (k·Σ_l ε l) : ℝ≥0∞) ≤ volume D′ ∧ volume D′ ≠ ⊤, where k = 𝔰.k = card 𝔰.κ.

*Proof* [M]. Write L = columnLattice ι c, L′ = columnLattice′ ι c ε, and C = classCoordX₀ c.

(a) **L′ ≤ L.** τ ∈ Ô (𝔞 integral) and ε ≥ 0, so Cq·diag(τ^{−ε}) ∈ Ô implies Cq ∈ Ô.

(b) **Λ̂₀ is free.** C = middleInclusionMatrix·c.out⁻¹ (Terms l.102-103 [V]), and
middleInclusionMatrix = fromRows (scaleAt p̄ k₀) (row −p⁻¹ at k₀) (Bessel/Basic l.605-606 [V]).
So Λ̂₀ := {y ∈ 𝔸f^κ : Cy ∈ Ô^{κ⊕1}} = c.out·{y : y_i ∈ Ô for i ≠ k₀, y_{k₀} ∈ p̄⁻¹Ô ∩ pÔ}.
Locally an intersection of two principal fractional ideals of a DVR is the smaller one, so
p̄⁻¹Ô ∩ pÔ = πÔ for a finite idele π. Hence Λ̂₀ = h·Ô^κ with h := c.out·scaleAt π k₀ ∈ GL_κ(𝔸f).
Column l of q is in integralColumns iff q_l ∈ Λ̂₀, and in integralColumns′ iff
q_l ∈ τ^{ε l}Λ̂₀ (τ is a scalar, so it commutes with C).

(c) **Index.** For each column, the map Λ₀ := E^κ ∩ Λ̂₀ → Λ̂₀/τ^{ε l}Λ̂₀ has kernel
E^κ ∩ τ^{ε l}Λ̂₀. It is onto: τ^{ε l}Λ̂₀ = h·τ^{ε l}Ô^κ is open, so for any T ∈ Λ̂₀ the coset
T + τ^{ε l}Λ̂₀ is open and contains some q ∈ E^κ, because E is dense in 𝔸f. This is the density
step used at ReducedPoints l.267-302 (F25 §4) [R]. Then q ∈ Λ̂₀ by (a). Columns are independent,
so
  [integralColumns : integralColumns′] = ∏_l [Λ̂₀ : τ^{ε l}Λ̂₀] = ∏_l [Ô^κ : τ^{ε l}Ô^κ] (via h)
    = ∏_l genIndex(τ^{ε l})^k
by `submoduleIndex_smul_intVectors` (ReducedPoints l.434-440 [V]; needs τ^{ε l} ∈ Ô). Then
genIndex(τ^e) = [Ô : 𝔞^eÔ] = absNorm 𝔞^e = A^e [R: CRT Ô/𝔞^eÔ ≅ 𝓞/𝔞^e]. So the index is A^{kΣε}.
`conjColumnsAtInfinity` is an injective additive map (l.51-55 [V]), so [L : L′] equals this
index (`AddSubgroup.relindex_map_of_injective` [R name]). In particular it is finite.

(d) **Instances for L′.**
- Countable: copy l.96-98.
- DiscreteTopology: L′ ⊆ L and L is discrete (l.122-143), so `DiscreteTopology.of_subset`.
- Span: A ∈ 𝔞 (`Ideal.absNorm_mem`), so A^{max ε}·L ⊆ L′, because A^{max ε} ∈ τ^{ε l}Ô for
  every l. Then span_ℝ L′ ⊇ A^{max ε}·span_ℝ L = ⊤ (`span_columnLattice`, l.152-179). So
  IsZLattice ℝ L′.

(e) **D′ by cosets.** Let D be the domain of the old lemma (vol D ≥ 1, finite). Let R ⊆ L be a
set of coset representatives of L/L′, with |R| = A^{kΣε} by (c). Put D′ := ⋃_{r∈R} (r +ᵥ D).
- Measurable: a finite union of translates.
- Covering, a.e.: for a.e. x there is ℓ ∈ L with ℓ + x ∈ D (hD.ae_covers). Let r ∈ R represent
  the coset −ℓ + L′, and put g := ℓ + r ∈ L′. Then g + x = r + (ℓ + x) ∈ r +ᵥ D ⊆ D′.
- Disjointness, a.e.: let 0 ≠ g ∈ L′. (g +ᵥ D′) ∩ D′ is the union over r, r′ of
  ((g + r) +ᵥ D) ∩ (r′ +ᵥ D). If g + r = r′ then r ≡ r′ mod L′, so r = r′ and g = 0, which is
  excluded. So each piece is an intersection of two distinct L-translates of D, which is null
  (hD.aedisjoint plus translation invariance). A finite union of null sets is null.
- Volume: the pieces r +ᵥ D are pairwise a.e.-disjoint by the same argument, so
  vol D′ = Σ_r vol(r +ᵥ D) = |R|·vol D (`measure_biUnion_finset₀`, `measure_vadd`;
  volume is add-Haar, as at SchurOrbit l.826-827). Hence vol D′ ≥ A^{kΣε}·1 and vol D′ ≠ ⊤. ∎

This route does not need Mathlib's ZLattice covolume/relindex lemma; the construction is explicit.

**Twisted IsLatticeTranslate** (l.223-229): the first conjunct becomes
`IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix l * diagonal (fun l ↦ (τ ^ (𝔰.ϱ - l))⁻¹))`,
so the `point` map (l.619-620) lands in L′. `exists_isLatticeTranslate` produces this form
(review §3 [S]).

#### 3.5 Rescale C before lintegral_boxCutoff_le_of_average

In `tsum_schurIntegral_le` (l.806-865), with Σ as in 3.2:

    obtain ⟨D, -, hD, hD_vol, hD_finite⟩ :=
      S.exists_isAddFundamentalDomain_columnLattice' (Fin (min 𝔰.ϱ j)) c (fun l ↦ 𝔰.ϱ - l)
    -- hD_vol : ENNReal.ofReal ((S.normA ^ Σ) ^ 𝔰.k) ≤ volume D
    set C₀ : ℝ≥0∞ := .ofReal (index' ^ 𝔰.k) * (.ofReal S.tailScale * ∏ v, .ofReal (S.kernelBound j γ v))
    set C : ℝ≥0∞ := .ofReal (((S.normA : ℝ) ^ Σ)⁻¹ ^ 𝔰.k) * C₀ with hC

Here index′ is isotropicRowsIndex in lattice coordinates (review §3 [S]).

h_mean (l.832-845) must prove `∫⁻ x in D, F (…) ≤ volume D * C` with **this** C. The
implicit `{C}` of `lintegral_boxCutoff_le_of_average` (SchurTest l.258) is read off h_mean. If
h_mean were proved for C₀, the conclusion would be C₀·(V·card), and the A^{−kΣ} would be lost.
That is why the order matters. Proof of the new h_mean:

    refine le_trans ?_ (mul_le_mul_right' hD_vol C)
    rw [hC, ← mul_assoc, ← ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, ofReal_one, one_mul]
    -- goal: ∫⁻ x in D, F … ≤ C₀ : l.836-845 verbatim, with columnLattice' in h_unfold

`h_pos : volume D ≠ 0` comes from `(ofReal_pos.2 (by positivity)).trans_le hD_vol |>.ne'`, using A ≥ 1.

**The constant downstream.**
- C is a local `set` inside the proof. No other declaration sees it [V: l.830-861 is its whole
  scope].
- The final calc (l.856-865) gains the factor ((A^Σ)⁻¹)^k. With minorNorm′ := A^{2Σ}·minorNorm
  (F20's minorNorm′_j = A^{w_j}·minorNorm_j, w_j = 2Σ), √minorNorm′ = A^Σ·√minorNorm
  (`sqrt_mul`, `sqrt_sq`). So ((A^Σ)⁻¹)^k·(√minorNorm)⁻¹^k = (√minorNorm′)⁻¹^k, and `field_simp`
  closes the last line as before. The new conclusion is l.810-812 with
  (index′/√minorNorm′)^k.
- This is exactly the form F20 row "SchurOrbit sq_tsum…" asks for: "closes **if**
  tsum_schurIntegral_le′ gives (i_lat/√mN′)^k". In sq_tsum (l.905-912), minorNorm_inv holds
  for minorNorm′, since the factor A^{2Σ} is the same for γ and γ⁻¹. h_ratio holds with
  minorGauge′ = N^f·minorNorm′/(i i′), which is F20 (∗).
- Monotonicity: A ≥ 1, so C ≤ C₀. Any consumer that only wanted the old shape still gets it.
  The rescaling cannot hurt.

---

### Item 5 (sqrtNegDInE in WeilData). CLOSED

WeilData has 11 lines with sqrtNegDInE [V grep]: l.399, 400, 405, 413, 414, 423, 427, 428, 432,
436, 443.

| lines | declaration | covered by | needs |
|---|---|---|---|
| 399-400, 405, 413-414 | `v_neg_inv_sqrtNegDInE_mul_alpha_mul_star` (l.399-416) = self_dual | **F13 W2**. The statement is unchanged. h_different (l.404-409, contains l.405) is replaced by the tower mult_w𝔇_{E/ℚ} = mult_w𝔇_{E/K} + mult_w(√−d). h_sqrt (l.413-414) is unchanged | `map_differentIdeal_eq_span_sqrtNegDInE` (PD l.122-124 [V]) |
| 423, 427, 428 | `instWeilDataE` fields j, self_dual, isIntegral_traceOne | j unchanged; self_dual by W2; traceOne = (1+√−d)/2 ∈ 𝓞_K, unchanged | `sqrtNegDInE` def, `map_ofNat` |
| 432 | `weilData_j_eq` (rfl) | unchanged | -- |
| 436 | `phi_weilData_j` | unchanged | Φ τ(√−d) = i√d for every τ ∈ P.Φ s |
| 443 | `traceOne_eq_betaKInE` | unchanged | `sqrtNegDInE` def |

What the lines need from the port [V PD l.96-124]:
- sqrtNegDInE = algebraMap 𝓞_K → 𝓞_E of √−d. This needs only the K-algebra structure on the
  bigger E.
- `star_sqrtNegDInE` needs conj on E to restrict to conj on K (`map_star_CM`).
- `sqrtNegDInE_sq` needs nothing more.
- `map_differentIdeal_eq_span_sqrtNegDInE` needs 𝔇_{K/ℚ} = (√−d), which is a fact about K alone.
- l.436 needs the CM type P.Φ s of the bigger E to restrict on K to the embedding with
  √−d ↦ i√d. That is how the type must be chosen in any case [R].

All of these survive Route B, which keeps sqrtNegDInE (ϖ′ = m·sqrtNegDInE). So the full
sqrtNegDInE consumer list is LocalLoss/Basic, ProductsSpan, ThetaProducts **and WeilData**.

---

### Item 6 (windows; ν range). CLOSED

**Lemma B (norm bounds for 𝔇_{E/K})** [M]. Let P′ := Φ′_{q′}, with 6 | q′ (48 | c₀).

    (q′²/12)^f ≤ absNorm 𝔇_{E/K} ≤ δ^{2f}·(q′²/12)^f.

*Proof.*
- |σP′(ζ′)| = q′/(2√3) for every embedding σ. Φ_{q′}(X) = Φ₆(X^{q′/6}), so
  P′(ζ′) = Φ₆′(ξ)·(q′/6)·ζ′^{q′/6−1}, with ξ a primitive 6th root of unity, and
  |Φ₆′(ξ)| = |2ξ−1| = √3. Hence |N_{E/ℚ}P′(ζ′)| = (q′/(2√3))^{2f} = (q′²/12)^f.
- **Upper, from (H4)** (F13 §1: δ ∈ 𝔇_{E/C′} and 𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)), so
  δP′(ζ′) ∈ 𝔇_{E/K}): (δP′(ζ′)) ⊆ 𝔇_{E/K}, so
  absNorm 𝔇_{E/K} ≤ |N(δP′(ζ′))| = δ^{2f}(q′²/12)^f.
- **Lower:** 𝔇_{E/K} = 𝔇_{E/C′}·𝔇_{C′/K}𝓞_E ⊆ (P′(ζ′)), using 𝔇_{C′/K} = (P′(ζ′)) from
  𝓞_{C′} = 𝓞_K[ζ′] (gcd(d, q₁) = 1, `coprime_q₁_d`, review §6(d)). So
  absNorm 𝔇_{E/K} ≥ (q′²/12)^f. ∎

RP-ROUTE-B §2 contains only the lower bound. From "𝔞 integral" alone the upper bound is
(δq′/2)^{2f}, which is 3^f weaker. The cite for the upper bound is **(H4)**, not RP-ROUTE-B §2.

**Consequences** [M]. m = δq′/2. 𝔞 = m𝔇_{E/K}⁻¹, so A = m^{2f}/absNorm 𝔇_{E/K} ∈ [3^f, 3^fδ^{2f}],
and

    √3 ≤ ν ≤ √3·δ.

Also |disc E| = absNorm 𝔇_{E/K}·d^f (tower; N_{E/ℚ}√−d = d^f), so

    q′√d/(2√3) ≤ rd ≤ δq′√d/(2√3) = m√d/√3,

and (m²d)^f = |N ϖ′| = A·|disc E| = A·rd^{2f}, that is rd = m√d/ν. The last identity uses
absNorm(ϖ′) = absNorm 𝔇_E·absNorm 𝔞, from span_varpi′ in item 7.

**rd window, replacing l.433-451** [M]. rd = A₁·towerDeg·√d with A₁ := δc₀/(2ν). By the range,
A₁ ∈ [c₀/(2√3), δc₀/(2√3)]. c₀ ≥ 48 gives A₁ ≥ 13.8 > 1, so log A₁ > 0; and
log A₁ ≤ log δ + log c₀ ≤ 2cB (F14 B2, le_constantBound).
- `hasLogBound_rootDisc'` is the l.421-430 template with h_log : |log A₁| ≤ 2cB and the same
  exponents: lower 10·logX ≤ log towerDeg ≤ log rd; upper 11·logX + 0.2·log logB + 2cB +
  (log d)/2 ≤ 12·logX. This is identical to hasLogBound_varpi′ (F25 §6, accepted in review).
- `rootDisc_mem_Icc'` then follows from the instance by `hasLogLower_iff`/`hasLogUpper_iff`, as at
  l.436-439, with no product identity.
- Its consumers (FillingData l.504-519, bigOmega, FrameMass) see the same statement.

**Downstream windows that use ν, checked against [√3, √3δ]** [M; sources as cited]:

| site | needs | holds? |
|---|---|---|
| item 1, Packing lemma and h_rigid | 0 < ν, 1 ≤ ν | yes |
| Lemma R, item 3.3 | ν^{2f} = A | identity |
| item 3.2 kernelBound_le | 0 ≤ ν (with 1 ≤ κ) | yes |
| item 1, norm_Φ_frameProducts_sub_le′ | 0 ≤ ν | yes |
| F20 l.168, l.270: A ≤ b^{2f} | ν ≤ b | ν ≤ √3δ ≤ 2cB ≤ b (cB ≤ log logB/10¹²) |
| F20 l.187: ν^{−2w} ≤ 1 | 1 ≤ ν | yes |
| F24-REVIEW l.106: κ_gen ≥ b^{20}x^{10}/(2π√3δ) | ν ≤ √3δ | yes; F25 §6(c) also gets κ_gen ≥ 1 from rd ≥ 1 alone |
| ϖ′ analogue of the deleted l.387-407: \|log ν\| ≤ 2cB | √3 ≤ ν ≤ √3δ | 0 < log ν ≤ ½ log 3 + log δ ≤ 2cB |
| rd lower window rd ≥ x^{10} | ν ≤ √3δ (equivalent to Lemma B lower) | yes |
| rd upper window rd ≤ x^{12} | ν ≥ 1 | yes (√3 is not needed) |
| m√d ≤ b, νκ_gen ≤ b^{23} (F25 §6) | none (direct in m√d) | yes |
| F22 cancellations ν^{feK}A^{−eK/2} = 1 | ν^{2f} = A | identity |

No site uses ν ≤ δ. F25's "1 ≤ ν" is replaced by √3 ≤ ν; every window above holds with it.

`rw [constantBound, ← add_assoc]` is at **l.380** [V] (F25 said l.385). With δ appended last
(F14 B2) it still closes.

---

### Item 7 (old deltaE lemmas, unlisted users, R1-S-PRIME). CLOSED, with condition (RS)

**7.1 Kept, unchanged, for the old element P.deltaE.**
- `exists_abs_log_le_and_apply_deltaE_eq` (ChosenPlaces l.354-381 [V]) and `hasLogBound_deltaE`
  (l.421-430 [V]).
- Their inputs:
  - h_chain: the cyclotomic chain rule for q₁ = q₀·towerDeg.
  - `infinitePlace_apply_deltaE` (PD l.394-399), via `norm_Φ_differentGenPhase` (l.387-390) from
    star c·c = 1 (`exists_unit_mul_relDifferentGen_real`, l.319-330, which uses only
    roots-of-unity algebra).
  - `relDifferentGen_ne_zero` (l.266-267, via relDifferentGen | q₁).
  - None of these uses a differentIdeal statement [V]. All are true in the bigger E.
- Instance search does not confuse this instance with hasLogBound_varpi′, because the terms
  v(P.deltaE …) and v(ϖ′) differ syntactically.
- The docstrings that call deltaE "the generator of the different" (PD l.350-352, ChosenPlaces
  l.349, l.383, FrameMass l.86-112) become false and must be reworded.

**7.2 Deleted.**
- `abs_log_deltaE_sub_log_rootDiscr_le` (ChosenPlaces l.383-407, with its docstring). Its proof
  calls `prod_deltaE_eq_rootDiscr_pow` at l.400, which is false in the port. It has no user
  [V grep: only its definition].
- `prod_deltaE_eq_rootDiscr_pow` (PD l.370-383). Its four users:
  - ChosenPlaces l.400 is deleted with the lemma above.
  - ChosenPlaces l.434-435 is replaced by item 6.
  - WeilData l.541 is reproved in 7.3a.
  - FrameMass l.208 is reproved in 7.3b.
  After that it has no user.
- `differentIdeal_eq_span_deltaE` (PD l.366-368) is restated as
  `span_varpi' : span {ϖ′} = differentIdeal ℤ 𝓞_E * 𝔞`.
  - *Proof:* span{m√−d} = (m)·(√−d). 𝔇_E = 𝔇_{E/K}·(√−d) by
    `differentIdeal_eq_differentIdeal_mul_differentIdeal` and
    `map_differentIdeal_eq_span_sqrtNegDInE` (PD l.274-275 pattern). 𝔞 = (m)·𝔇_{E/K}⁻¹ is
    integral since m ∈ 𝔇_{E/K} (item 6). So 𝔇_E·𝔞 = (m)(√−d). ∎
  - Its three users, FillingData l.499 (`span_deltaE` field), EdgePairEvaluation l.1152 and
    LevelIdeles l.95-97 [V grep], are Route B rows already (F13 l.302, F18). They take span_varpi′
    and are not re-proved here.
- Also false in the port and already covered by F13 (listed for completeness):
  `differentIdeal_eq_span_relDifferentGen(_mul)` (PD l.261-276) and `conductor_mem_differentIdeal`
  (l.278-281), used at WeilData l.225 and l.407-408 (W1/W2) and replaced by W6.

**7.3a WeilData l.536-541 (`norm_gal_vacuumRoot`).** The statement is verbatim:
‖σ s₀‖² = rd/√d. l.518-535 are unchanged [V]. Replace l.536-541 by:

    _ = ideleAbs (finIdeleIncl (P.α s)) := (l.536-537 verbatim)
    _ = √(absNorm (differentIdeal (𝓞 P.K) (𝓞 (P.E s))) : ℝ) := by
        rw [← ideleAbs_alpha_sq (P := P), sqrt_sq ideleAbs_nonneg]        -- F13 W3
    _ = (rootDiscr (P.E s) / √P.d) ^ f := h_rd

where h_rd [M]:
- (rd/√d)^{2f} = rd^{2f}/d^f = |disc E|/d^f, by `abs_discr_eq_rootDiscr_pow` (PD l.383).
- |disc E| = absNorm 𝔇_{E/ℚ}, by `absNorm_differentIdeal` (PD l.377).
- absNorm 𝔇_{E/ℚ} = absNorm 𝔇_{E/K}·absNorm(√−d) = absNorm 𝔇_{E/K}·d^f, by the tower above and
  N_{E/ℚ}(√−d) = N_{K/ℚ}(√−d)^{[E:K]} = d^f, with [E:K] = f.
- So (rd/√d)^{2f} = absNorm 𝔇_{E/K}. Both sides are ≥ 0; take square roots. ∎

This uses neither a generator of 𝔇_E nor ϖ′. The review's suggested |N ϖ′| = A·|disc E| is true
(item 6), but this route does not need it, because F13 W3 already removes the generator from
ideleAbs α. The old l.538 step also used `ideleAbs_alpha_eq_prod`, which is false under F13, so
replacing l.536-541 as a block is required anyway. Consumers IntegralVacuum l.460 and l.482
[V grep] get the identical statement.

**7.3b FrameMass l.206-208 (`log_prod_unitSphereMass`).** The repair is F24's, which
F24-REVIEW §1 accepted: redefine

    def unitSphereMass (l : ℕ) (v : D.Φ) : ℝ :=
      (2 * π) ^ l / (D.rootDisc ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

(v is now a dummy argument; rd = |ϖ′|_v/ν). Then

    have h_different : ∏ v : D.Φ, D.rootDisc ^ ((i + 1 : ℕ) - 1 / 2 : ℝ) =
        (D.rootDisc ^ D.f) ^ ((i + 1 : ℕ) - 1 / 2 : ℝ) := by
      rw [Real.finsetProd_rpow _ _ fun _ _ ↦ (rootDiscr_pos D.E).le, prod_const, card_univ]

l.209-216 are verbatim, since h_prod's `simp only [… h_different, prod_const, card_univ …]`
already uses card_univ for D.f. Side edits:
- `unitSphereMass_pos` (l.121-124): hϖ becomes `rootDiscr_pos D.E`.
- The per-place windows l.133-134 ((2π)² ≤ rd) and l.150-151 (rd·r ≤ x^{18}) are
  `D.le_of_hasLogBound` with hasLogBound_rootDisc′ (item 6). They hold since rd ≤ x^{12} and
  r ≤ 3x⁵ ≤ x⁶ (R4).
- l.88-89 (`apply_deltaE_mem_Icc`) stays as the ϖ′ statement 2 ≤ m√d ≤ b for its one consumer,
  norm_deltaE_le (F25 §6).
- Consumers of frameMass/unitSphereMass are FillingAdmissible l.408-587 only [V grep].
  prod_frameMass_mul_openCellConst_eq holds verbatim (F24-REVIEW §1).

A literal ϖ′ version (keeping v(ϖ′) in unitSphereMass) would give
∏_v v(ϖ′)^{l−½} = A^{(l−½)/2}·rd^{f(l−½)}, which is off by a power of A that grows with l. The rd
redefinition removes it exactly, so that is the version adopted.

**7.4 ShortVectors l.697-703 and the R1-S-PRIME condition.**

The sentence "the frame-side lemma then compiles unchanged" (F25 §5.4) is withdrawn as
unconditional. Precisely:

- *If the frame is the old one* (dualVector = conj β^j·coeff/P′_{q₁}(ζ), ShortVectors l.656-670 [V]),
  then l.697-703 compiles unchanged on the kept hasLogBound_deltaE (7.1). But that frame lives in
  K(ζ), and R1-S-PRIME §1-2 says it does not span in the bigger E. So this branch is not the port.
- **Condition (RS).** The frame at ShortVectors l.720-746 is R1-S-PRIME §2's pairs,
  e_{k,i} = β̄^J·γ·v_k·z_i\*, where:
  - z_i\* = c_i(ζ′)/P′_{q′}(ζ′) is the trace-dual basis of C′/K (Euler; 𝓞_{C′} = 𝓞_K[ζ′]);
  - |τ v_k| ≤ c(E₀)φ(q′)² (Lemma D);
  - |τγ| has R1-PROOF 2b's upper bound;
  - **no factor g_s⁻¹, α-generator or P′(ζ′)/g_s sits in a denominator.**
- Under (RS), l.697 is replaced by

      lemma one_le_norm_phi_derivative_cyclotomic_q' (τ : D.Φ) : 1 ≤ ‖Φ τ (Φ_{q′}′(ζ′))‖

  *Proof* [M]: ‖Φ τ Φ_{q′}′(ζ′)‖ = q′/(2√3) (Lemma B, first bullet) ≥ 48/(2√3) > 13. ∎ This
  needs no window and no deltaE. Its use at l.736 bounds |τ z_i\*| ≤ |τ c_i(ζ′)|, as
  norm_phi_dualVector_le (l.660-670) does today.
- If (RS) fails because the port divides by g_s/P′(ζ′), then the lower bound
  |τ(P′(ζ′)/g_s)| ≥ 1 is needed. That is R1-S-PRIME §5's open item: it is not shown, and it lies
  outside F25. It does not touch Route B's deltaE chain.

---

### Summary of F28

| review item | fix | status |
|---|---|---|
| 1 | h_exp l.329-332; h_rigid takes e : ℤ; Packing lemma ν^{a−b} proved | CLOSED |
| 3 | kernelBound_le keeps ν^{2Σ} (proved); h_one_le → 1 ≤ A^Σ·P (proved via Lemma N); twisted ColumnLattice with ε, instances, index A^{kΣ} via ReducedPoints l.434, coset D′; C rescaled before SchurTest l.251, local only, output (index′/√minorNorm′)^k; five cites fixed | CLOSED |
| 5 | WeilData's 11 lines classified; W2 covers l.399-416; the rest need only the sqrtNegDInE facts of PD l.96-124 | CLOSED |
| 6 | rd upper bound from (H4); √3 ≤ ν ≤ √3δ; 12 ν-sites checked; l.380 | CLOSED |
| 7 | keep exists_abs_log…/hasLogBound_deltaE; delete l.383-407 and PD l.370-383; span_varpi′; WeilData l.536-541 via W3/W4; FrameMass l.206-208 via rd; (RS) stated, l.697 replacement proved under it | CLOSED, conditional on (RS) |

Line cites also fixed: SUnitsAndClassNumber `eq_zero_of_forall_norm_lt_one` is **l.211-217**
[V]; ChosenPlaces `abs_log_deltaE_sub_log_rootDiscr_le` is **l.387-407** [V].

Not verified: Mathlib lemma names marked [R]; the CRT identity genIndex(τ^e) = A^e; the
density lemma's exact name; whether any of this elaborates. Nothing was compiled.

---

## Corrections after the F28 review (F28-REVIEW-FABLE.md, adopted)

The review found no gap in Part A. Its five cosmetic repairs (§A.7) are adopted as listed there.

**Condition (RS) is withdrawn.** As stated it is FALSE: the frame also contains the unpaired member g = ζ′β̄^J·g_s/P′(ζ′), and ν(g) enters h_sum at ShortVectors l.734-736.

The lower bound |τ(P′(ζ′)/g_s)| ≥ 1 is not needed. l.736 only uses an upper bound on |τg|, and that follows from the review's Lemma B.4:
- |τP′(ζ′)| = q′/(2√3) ≥ 1;
- |τg_s| ≤ |A|G₀ + |B|n₆E₆c(E₀)φ(q′)² (R1-S-PRIME Lemma D).

The extra term ν(g) ≤ f·d^{2J}·G² fits the R4 §2 budget. Item 7 is therefore CLOSED **unconditionally**. The fallback sentence in F28 ("If (RS) fails…") is superseded by Lemma B.4.

Two things rest on R1-S-PRIME and were not re-reviewed here: the existence part of Lemma G, and the claim that places over 6 stop splitting from a fixed level.

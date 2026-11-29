# F28-REVIEW-FABLE -- hostile review of "Corrections after Fable review (F28)"

Written 2026-11-28 21:02 EST. Reviewed: F25-DELTAE-FIXES-2.md l.288-768 (the F28 section), against
the read-only clone a local copy @ 72fead1. Maths only. Nothing was
downloaded, built or run. Tags: [S] = read in the Lean source this session; [M] = checked by hand
here; [N] = read in a project note, not re-derived; [NV] = not verified.

**Overall verdict: CLOSED on paper. No GAP.** Part A: all six groups CORRECT, with five cosmetic
repairs (§A.7). Part B: **(RS) is FALSE as stated**, but the bound that l.697/l.736 actually need
is an upper bound and is proved (§B). F28's own fallback sentence (l.748-750) is wrong and should
be replaced by §B.4.

---

## Part A

### A.1 kernelBound_le with ν^{2Σ} per place: CORRECT

- [S] SchurOrbit l.704-711: the middle calc line has `(w ^ 2 * δ)` in the first denominator and no
  w in the second (h_jacobian l.702-703 cancels it in the k-th power). l.712-713 drops w² against
  `1 ^ 2` using hw (l.679). So the only place ν is lost is l.712-713, as F28 says.
- [M] h_nu_w: w = |realM v|^Σ = (νκ)^Σ ≥ ν^Σ needs 0 ≤ ν and 1 ≤ κ only. Then (ν^Σ)²·δ ≤ w²·δ and the
  gcongr step is monotone in the right direction (the denominator shrinks, the bound grows).
- [M] Product over the f places: ∏_v ν^{2Σ}δ_v = ν^{2Σf}·P = A^Σ·P. This is the factor that 3.3
  needs. Σ = Σ_{a<j}(ϱ−a) uses truncated subtraction, which is exact because a ≤ ϱ for a < j ≤ ϱ+1.
- **h_one_le: 1 ≤ A^Σ·P.** [M] Each Leibniz term ∏_a x_{a,σa} lies in 𝔞^{−Σ_a(2ϱ−a−σa)} = 𝔞^{−2Σ}
  for every σ, so the minor x is in 𝔞^{−2Σ}; Lemma N gives |N x| ≥ A^{−2Σ}; P² = |N x| (h_sqrt
  l.739-741 [S]). Correct. `grw [← h_one_le, div_one, h_base]` (l.757 [S]) still closes h_small.
- The k-th factor and the statement of `prod_kernelBound_le` are unchanged, and P^{−k} ≤ A^{kΣ} is
  exactly what the covolume A^{−kΣ} of A.4 cancels. The books balance.

### A.2 Lemma N (x ∈ 𝔞^e ⇒ A^e ≤ |N x|) and Lemma R: CORRECT

- [M] (x) ⊆ 𝔞^e gives I = (x)𝔞^{−e} ⊆ 𝓞, nonzero, so absNorm I ≥ 1; absNorm is multiplicative on
  fractional ideals; absNorm 𝔞^{−e} = A^{−e}. Valid for e of either sign. No principality of 𝔞.
- Lemma R: ∏_v‖Φ_v x‖² < (ν^e)^{2f} = A^e is strict because f ≥ 1, every factor is ≥ 0 and
  ν^e > 0. Contradiction with Lemma N. I could not break it.
- Item 1's uses (h_rigid with e, the two callers, the Packing lemma for a ≥ b and a < b) are
  consistent with it [M]; `rwa [zpow_neg, inv_mul_lt_iff₀ …]` turns ν^{−e}‖x‖ < 1 into ‖x‖ < ν^e.

### A.3 Twisted ColumnLattice, index A^{kΣ}, coset domain: CORRECT

- [S] ColumnLattice l.245-252 is generic in ι and proves `1 ≤ volume D`; l.75-79, l.96-98,
  l.122-143, l.152-179 are as cited. [S] Terms l.102-103: classCoordX₀ = middleInclusionMatrix ·
  c.out⁻¹, a (κ⊕1)×κ matrix. [S] Bessel/Basic l.605-606: fromRows (scaleAt p̄ k₀) (−p⁻¹ at k₀).
- (b) [M] Cy integral ⟺ y′ = c.out⁻¹y has y′_i ∈ Ô (i ≠ k₀) and y′_{k₀} ∈ p̄⁻¹Ô ∩ pÔ. Componentwise
  the intersection is the ideal of larger valuation; both are units at almost all places, so π is
  an idele and Λ̂₀ = h·Ô^κ. Correct.
- (c) [M] E is dense in 𝔸f and τ^eΛ̂₀ is open, so Λ₀ → Λ̂₀/τ^eΛ̂₀ is onto. Index per column is
  [Ô^κ : τ^eÔ^κ] = genIndex(τ^e)^k ([S] ReducedPoints l.434-440, needs τ^e ∈ Ô, true). Total
  A^{kΣ_l ε_l}, and Σ_l ε_l = Σ by h_exp ([S] l.642-647). genIndex(τ^e) = A^e is [NV] in Lean but
  true (Ô/𝔞^eÔ ≅ 𝓞/𝔞^e).
- (d) [M] Discreteness by restriction; span because A ∈ 𝔞 gives A^{max ε}·L ⊆ L′. Correct.
- (e) [M] D′ = ⋃_{r∈R}(r + D). Covering: for ℓ + x ∈ D choose r ≡ −ℓ mod L′, g = ℓ + r ∈ L′,
  g + x ∈ r + D. Disjointness: g + r = r′ forces r = r′ and g = 0. Volume |R|·vol D ≥ A^{kΣ}.
  All three checked; correct. R is finite by (c).
- The twisted `IsLatticeTranslate` is needed so that `point` ([S] l.619-620) lands in L′ and the
  inner sum of `exists_tsum_schurWeight_le` runs over L′; with it h_unfold ([S] l.841-843) holds
  for D′. That the X₀-shift of f_a lies in τ^{ϱ−a}Λ̂₀ (smaller lattice, right direction) [M].

### A.4 Rescaling C before SchurTest l.251, C ≤ C₀: CORRECT

- [S] SchurTest l.258-261: `{C}` is implicit and is read off `h_bound : … ≤ m B * C`; the
  conclusion is C·(V·card). So the order matters exactly as F28 says.
- [M] New h_mean: `mul_le_mul_right' hD_vol C` gives ofReal((A^Σ)^k)·C ≤ vol D′·C, and
  ofReal((A^Σ)^k)·C = C₀. The remaining goal ∫_{D′} F ≤ C₀ does not involve vol D′ ([S] l.836-845).
- [S] C is `set` at l.830 and used only to l.861. The final calc gains ((A^Σ)⁻¹)^k, and
  √(A^{2Σ}·minorNorm) = A^Σ√minorNorm, so the output is (index′/√minorNorm′)^k. A ≥ 1 ⇒ C ≤ C₀.
- h_pos from A ≥ 1. sq_tsum: γ and γ⁻¹ carry the same j and Σ, so minorNorm′ is inversion-invariant.

### A.5 rd upper bound from (H4); √3 ≤ ν ≤ √3·δ; the twelve ν uses: CORRECT

- [M] Φ_{q′}(X) = Φ₆(X^{q′/6}) for q′ = 2^a3^b, a, b ≥ 1 (48 | q′ since 18480 | q₀). So
  |σP′(ζ′)| = (q′/6)·√3 = q′/(2√3) at every σ, and |N P′(ζ′)| = (q′²/12)^f.
- [N] (H4), F13 l.63-68 with the second-review δ (l.390): δ ∈ 𝔇_{E/C′}, so δP′(ζ′) ∈ 𝔇_{E/K}.
  [M] Containment gives absNorm 𝔇_{E/K} ≤ δ^{2f}(q′²/12)^f. Lower bound from 𝔇_{E/K} ⊆ (P′(ζ′)).
- [M] A = m^{2f}/absNorm 𝔇_{E/K} ∈ [3^f, 3^fδ^{2f}], so √3 ≤ ν ≤ √3δ. rd = m√d/ν,
  q′√d/(2√3) ≤ rd ≤ δq′√d/(2√3). A₁ = δc₀/(2ν) ∈ [c₀/(2√3), δc₀/(2√3)], A₁ ≥ 13.8.
- Window: [S] Magnitudes l.77-84 and l.472-483. Upper: 11·logX + log logB/5 + 2cB + (log d)/2
  ≤ 12·logX since logX ≥ 100·log logB and cB ≤ 10⁻¹²·log logB. Lower: log A₁ > 0. Correct.
- The twelve rows: each needs one of 0 < ν, 1 ≤ ν, ν ≤ √3δ, ν^{2f} = A, or nothing. I recomputed
  every row. "ν ≤ √3δ ≤ 2cB ≤ b" is right because F14 (B2) bounds δ itself, not log δ, by cB [N].
  [N] F20 l.168, l.187, l.270 and F24-REVIEW l.106 say what the table says. No row uses ν ≤ δ.
- [S] `rw [constantBound, ← add_assoc]` is at ChosenPlaces l.380.

### A.6 WeilData l.536-541 and FrameMass l.206-208: CORRECT

- **7.3a.** [S] WeilData l.534-541: only the last two calc steps use `ideleAbs_alpha_eq_prod` and
  `prod_deltaE_eq_rootDiscr_pow`. [M] With W3 (ideleAbs α² = absNorm 𝔇_{E/K}), the chain
  ideleAbs α = √absNorm 𝔇_{E/K} = (rd/√d)^f holds because (rd/√d)^{2f} = |disc E|/d^f =
  absNorm 𝔇_{E/K}. [S] `absNorm_differentIdeal` and `abs_discr_eq_rootDiscr_pow` are the Mathlib
  lemmas used at PD l.377 and l.383; they survive the deletion of PD l.370-383. The statement
  ‖σs₀‖² = rd/√d is verbatim. Consistent with A.5 (absNorm 𝔇_{E/K} = (rd/√d)^{2f}).
- **7.3b.** [S] FrameMass l.113-114: unitSphereMass is a bare real number. [S] l.329-350:
  `prod_frameMass_mul_openCellConst_eq` compares it with siegelConst, which is defined from disc E
  and volÔ only (Setup l.265-269), through `log_prod_unitSphereMass`. So the rd-defined version is
  the one that makes this identity true; the literal ϖ′ version would be off by A^{(l−½)/2} per
  l [M]. New h_different is `finsetProd_rpow` + `prod_const` + `card_univ`. Windows l.133-134,
  l.150-151 hold for rd ∈ [x¹⁰, x¹²]. Correct.

### A.7 Repairs (none changes a verdict)

1. 3.2: the closing `rw [← pow_mul, mul_comm Σ 2]; ring` may rewrite another `(_ ^ _) ^ _` first.
   Use `ring` alone. Likewise h_nu_w must unfold the `set w` before `rw [abs_realM_eq]`.
2. 3.4 states the volume bound as `(A ^ (k·Σ_l ε l) : ℝ≥0∞)` with Σ over Fin (min ϱ j); 3.5 uses
   `ofReal ((normA ^ Σ) ^ k)` with Σ over Fin j. Bridge with h_exp (l.642-647) and `ofReal_pow`.
3. 3.4(c): "q ∈ Λ̂₀ by (a)" should read "because T + τ^{ε l}Λ̂₀ ⊆ Λ̂₀".
4. 7.2 uses m ∈ 𝔇_{E/K} "by item 6", which never states it. One line: q′/2 = −(q′/6)(√−3)² and
   P′(ζ′) = (q′/6)·unit·(±√−3), so P′(ζ′) | q′/2 and m = δq′/2 ∈ δP′(ζ′)𝓞 ⊆ 𝔇_{E/K}.
5. 7.3b: `apply_deltaE_mem_Icc` has a second consumer, FrameMass l.97
   (`two_div_and_inv_sqrt_deltaE_mem_Icc`, no user outside the file [S grep]). It stays true for ϖ′.

---

## Part B. Condition (RS)

### B.1 What the frame is

- [S] Source, ShortVectors l.272-274: dualVector i = β̄^j·coeff_i/P′(ζ). l.441-443:
  h = q₁(1 + Σ_iΣ_τ|τ e_i|²) + β^j + β̄^j. l.494-496, l.772: the member ζ·e(φ−1) = ζβ̄^j/P′(ζ) is in
  the orbit of a paired e, so its size is covered by l.660. l.697-703 supplies 1 ≤ |τP′(ζ)| to
  l.736, and that is its only use.
- [N] Port: R1-PROOF Step 4 (l.80-85), R1-S-PRIME §2 (l.61-84), F1 §3 (l.73-75) and §3b (l.148),
  R4 §2 (l.55-59). The h-frame is the join of Orb(ḡ_k), Orb(e_{k,i}) and **Orb(g)**, with
  - e_{k,i} = β̄^J·γ·v_k·c_i(ζ′)/P′(ζ′),
  - **g = ζ′·β̄^J·g_s/P′(ζ′)**, unpaired, needed for `HasUnitLinearForm` at 𝔭 | β,
  - h = L·X + Tr(β̄^Jγ), **X = ν(g) + Σ_kν(ḡ_k) + Σ_{k,i}ν(e_{k,i})**, ν(y) = Σ_τ|τy|².
  RB1G §1.4 only changes the congruence on A (6^e in place of 6δ); it does not change g.

### B.2 Verdict on (RS): FALSE as stated

F28 l.735-740 lists the frame as "R1-S-PRIME §2's pairs" and asserts that no g_s⁻¹, α-generator or
P′(ζ′)/g_s sits in a denominator. It omits Orb(g). Precisely:

- g_s is never inverted. True.
- The α-generator γ_s = g_s/P′(ζ′) is never inverted. True: it is a numerator factor of g.
- **P′(ζ′)/g_s = γ_s⁻¹ is in a denominator: g = ζ′β̄^J / (P′(ζ′)/g_s).** γ_s⁻¹ is what F13 W8 puts in
  place of relDifferentGen, so a port that keeps the source's shape `… / relDifferentGen` and its
  hypothesis `1 ≤ ‖Φ τ relDifferentGen‖` meets exactly the bound R1-S-PRIME §5 could not prove.
- ν(g) enters h, hence the h_sum of l.734-736. So g cannot be left out of the size estimate.

### B.3 Is |τ(P′(ζ′)/g_s)| ≥ 1 provable? No, and it is not needed

- It is equivalent to |τg_s| ≤ q′/(2√3). The available bound is quadratic in q′ (B.4), and the
  freedom in A, B does not help: B ≡ 1 mod 6 forces B ≠ 0, and g₆ = Σ_wε_wv_{k(w)} has only the
  Lemma D bound c(E₀)φ(q′)². Codex 4a (adding a multiple of rad N(β)) makes |τg_s| larger, not
  smaller. I do not claim the inequality is false, only that nothing in the project proves it.
- l.736 uses the lower bound for one purpose: to turn a quotient into an **upper** bound for |τ e|.
  For g the same purpose is served by an upper bound on |τg_s| and the exact value of |τP′(ζ′)|.

### B.4 The bound actually needed, with proof

> **Lemma B.4.** For every τ ∈ Φ:
> (i) ‖Φ_τ P′_{q′}(ζ′)‖ = q′/(2√3) ≥ 1;
> (ii) ‖Φ_τ g_s‖ ≤ G(q′) := |A|·G₀ + |B|·n₆·E₆·c(E₀)·φ(q′)²;
> (iii) ‖Φ_τ g‖ ≤ d^J·G(q′), so ν(g) ≤ f·d^{2J}·G(q′)²;
> (iv) ‖Φ_τ e_{k,i}‖ ≤ d^J·|γ|·c(E₀)φ(q′)²·‖Φ_τ c_i(ζ′)‖.
> Here G₀ = max_τ|τg₀|, n₆ = number of places of E over 6, E₆ = max_{w,τ}|τε_w|; all three are
> constants of (E₀, s₁), and A, B are the CRT integers of F1 §3b.

*Proof.* (i) is A.5, first bullet. (ii) g_s = A·g₀ + B·Σ_{w|6}ε_w·v_{k(w)}; triangle inequality and
Lemma D's |τv_k| ≤ c(E₀)φ(q′)². (iii) |τg| = |β̄|^J·|τg_s|/|τP′(ζ′)| ≤ d^J·G·(2√3/q′) ≤ d^J·G, using
‖quadGen‖ ≤ d ([S] l.646) and (i). (iv) is the same division by (i), with Lemma D. ∎

- I re-checked Lemma D's size claim at paper level [M]: σ′ = σ₀ + t′, σ₀ has constant
  components; t′ = (δD₀)⁻¹Σκ′_{jm}y_j^♯⊗r_m with κ′ reduced mod δ²D₀R (size ≤ δ²D₀φ(q′)(1+√d)) and
  |r_m| ≤ δφ(q′)(1+√d); the reduction keeps integrality because δΛ\*⊗R′ ⊆ Hom(P, ker π). So
  |τv_k| ≪ φ(q′)² holds.
- Budget: ν(g) ≤ f·d^{2J}G², log G ≤ 2 log q′ + log|A| + log|B| + const. With d^J ≤ b^{1/100}
  ([S] l.708-718) and log q′ ≪ log x, this sits inside R4 §2's budget (log h ≤ 0.02 log b + O(log x)).
  log|A|, log|B|, log G₀, log E₆, log n₆ go under constantBound, as F1 §3b already says.

**Replacement for F28 l.741-750.** Replace l.697 by (i) (F28's lemma, correct). Add (ii)-(iii) as
`norm_phi_unitVector_le` and add the term ν(g) to h_sum at l.734-735. Delete the sentence "If (RS)
fails … the lower bound |τ(P′(ζ′)/g_s)| ≥ 1 is needed": no lower bound on any archimedean size of
g_s is needed anywhere in the frame. This agrees with R4 §2, F12 §5.3 item 3, F13 l.292 and
FINAL-REVIEW-FABLE l.130, which F28 should have cited instead of leaving (RS) open.

### B.5 What this rests on

- R1-S-PRIME Lemma G and Lemma D (existence and sizes), the stabilisation level s₁ and the ε_w,
  and g ∈ 𝔞₀ (integral off β: g₀ integral off β by F13 second review item 3, g₆ ∈ δ⁻¹𝓞_E,
  δP′(ζ′) | (ββ̄)^J). I checked the sizes and the membership [M]; I did not re-review the existence
  proof of Lemma G or "the places over 6 stop splitting" [NV].

---

## Summary table

| item | verdict |
|---|---|
| A.1 kernelBound_le, ν^{2Σ} per place; h_one_le | CORRECT |
| A.2 Lemma N, Lemma R | CORRECT |
| A.3 twisted ColumnLattice, index A^{kΣ}, coset D′ | CORRECT (genIndex(τ^e) = A^e true, [NV] in Lean) |
| A.4 rescaling C, C ≤ C₀ | CORRECT |
| A.5 rd from (H4), √3 ≤ ν ≤ √3δ, twelve uses | CORRECT |
| A.6 WeilData l.536-541, FrameMass l.206-208 | CORRECT |
| B (RS) | FALSE as stated; needed bound PROVED (Lemma B.4); no GAP |

## Not covered

- Whether anything elaborates in Lean; Mathlib names marked [R] in F28.
- Item 1 (Packing) and item 5 (sqrtNegDInE table) beyond the consistency checks in A.2.
- The true covolume of the twisted unipotent lattice (`unipotentCovolume`, RB2e), which F28 does
  not claim.
- The existence parts of R1-S-PRIME Lemma G and the s₁ stabilisation (B.5).

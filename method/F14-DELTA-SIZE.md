# F14: the size of δq₁d at the level-window sites (F13 Review, fix 2)

Written 2026-11-28 19:24 EST. Paper level only. **Nothing here is Lean-checked.**
Source: local clone of `lsernau/grh-lean` at a local copy. `git rev-parse HEAD`
gives 72fead102f663d5c7a407964a13dc0cf9d977207, the pinned commit. I read it as text and executed
nothing from it. Paths are relative to `grh/src/New/`.

Labels:
- **[V]**: I read the line(s) this session.
- **[R]**: recalled, taken from a project file, or standard algebraic number theory that I did not check
  against a source.

---

## 0. What the sites actually consume (a correction to the attribution)

F13's Review fix 2 and Codex item 3 call Existence l.516/523 and LevelAndTwists l.216-217
"`q₁_mul_alpha_mem` consumers". **They are not.**
- A grep for `q₁_mul_alpha_mem` [V] finds exactly five uses: Cases l.180, Divisibility l.148,
  TightFrames l.360, SpanningForms l.123 and ProductsSpan l.139. F13 §3.4 and F2F3 §1 cover these.
- The three lines here are the callers of `Parameters.logLevelMin_mem_Icc`
  (AdmissibleData l.338-358 [V]), through its hypothesis `h_conductor_le : (q₁ s · d : ℕ) ≤ exp L`
  (l.341 [V]).
- That hypothesis is consumed at l.351 [V] by `Icc_subset_Icc_right h_conductor_le h_rootDiscr`.
- `h_rootDiscr` (l.345-346 [V]) is `rootDiscr_mem_Icc … P.conductor_mem_differentIdeal`, that is,
  rd_E ∈ [1, q₁d], from q₁d ∈ 𝔇_{E/ℚ}.

So the chain is a **`conductor_mem_differentIdeal`** chain. It is the AdmissibleData l.346 site that
F2F3 §1.3 marked "fine" and F13 §3.5 left with "the caller was not read". The obligation itself is
the one Codex states:
- in the port, W6 gives only δq₁d ∈ 𝔇_{E/ℚ}, so `rootDiscr_mem_Icc` (l.284-295 [V], which takes any
  nonzero c ∈ 𝔇) gives rd_E ∈ [1, δq₁d];
- `log_mul_div_two_pi_mem_Icc` (l.316 [V]) needs R = rd_E ∈ [1, exp L];
- so **h_conductor_le must become (δ·q₁ s·d : ℕ) ≤ exp L.**

That one hypothesis has two suppliers.

| site | supplies | how it is closed in the source |
|---|---|---|
| Existence l.516 (hypothesis), l.523 (call) | `exists_prime_log_mem_Icc_mul_star_eq` forwards `h_cond` | `h_scale.q₁_mul_d_le_exp hs hL.1` at l.876 [V] |
| LevelAndTwists l.216-217 | `logLevelTarget_mem_Icc` (inside `Data`) | the last `D.le_of_hasLogBound` at l.217 [V] |

grep [V] confirms these are the only callers:
- `logLevelMin_mem_Icc`: Existence l.523 and LevelAndTwists l.216.
- `exists_prime_log_mem_Icc_mul_star_eq`: Existence l.875.
- `q₁_mul_d_le_exp`: Existence l.876.
- `rootDiscr_mem_Icc`: AdmissibleData l.346.

---

## 1. Which δ (hostile point first)

The task fixes δ = absNorm 𝔇_{E₀/E₁}, as F13 (H4) does. Taken literally, that is not a parameter
fixed before x:
- **It depends on s.** In R1-S-PRIME's notation [V, l.8-10], E₁ = E₀ ∩ C′ with C′ = K(ζ′), and ζ′
  has order the {2,3}-part of q₁. R1-S-PRIME itself says E₁ "stabilises in s; finitely many".
  s = 22·log₂ m grows with x (Existence l.559 `two_pow_eq` [V]).
- **It depends on d.** E₀ = H·K(ζ_{q₀′}) contains K = ℚ(√−d). That breaks the frozen order
  χ → H̃ → q₀ → δ → d.

Both problems are removed by taking the uniform multiple of F2F3 §0 [V: the project file]:

> **δ := |disc L|, with L = H̃(ζ_{q₀′}).**

Its properties:
- **δ ∈ 𝔇_{E₀/E₁} for every s** [R: standard]. Here |disc L| = absNorm 𝔇_{L/ℚ} ∈ 𝔇_{L/ℚ}.
  - L ∩ K = ℚ, because d is unramified in L. So 𝔇_{L/ℚ}𝓞_{E₀} ⊆ 𝔇_{E₀/K}: the codifferent of the
    larger order is contained in that of 𝓞_L ⊗ 𝓞_K.
  - The tower 𝔇_{E₀/K} = 𝔇_{E₀/E₁}·𝔇_{E₁/K} gives 𝔇_{E₀/K} ⊆ 𝔇_{E₀/E₁}.
  - So F13 (H4)'s proof (δ𝔇_{E₀/E₁}⁻¹ ⊂ 𝓞_{E₀}, hence δ𝓞_E ⊂ 𝔇_{E/C′}) runs verbatim.
- **rad δ | q₀** [R: the standing assumption that L ramifies only above cond χ·disc F·q₀′, all of
  which divide q₀]. Every valuative δ-site needs this ("p ∤ q₁ ⇒ p ∤ δ", and "p non-split in
  K ⇒ p ∤ δ"; F13 §6.5). d ∤ δ, because d is unramified in L.
- **It is a function of (χ, H̃, q₀) only.** So it is a field-level constant of the port's
  `Parameters`, fixed before d and before x. It also bounds the literal choice:
  absNorm 𝔇_{E₀/E₁} divides |disc L|^{[E₀:ℚ]} for every s.

**Everything below uses this δ, written P.δ.** A uniform bound P.δ ≥ δ_s for every s would also do.
Without one, an s-dependent δ_s cannot be placed under `P.constantBound`, and §3 fails.

---

## 2. The bookkeeping: put δ under `constantBound`

**What the source does [V].**
- `P.constantBound` (AdmissibleData l.50-52) is
  `vacuumBoundConst + (2d+6) + (q₀ + |chowlaSelbergConst d| + Σ_w |log‖Φ′(w)‖|)`. It is a sum of
  nonnegative terms and includes **the raw integers q₀ and d**, not their logarithms.
- `le_constantBound` (Magnitudes l.56-72) proves 64, q₀, d, φ(q₀) ≤ constantBound. It is tagged
  `grind!` at l.164.
- The only upper information on constantBound is the hypothesis `1e12·constantBound ≤ log W`
  (Existence l.626, the `IsLargeScale.const_le` field). It passes into the Data field
  `constantBound_le : 1e12·constantBound ≤ log logB` (AdmissibleData l.98; supplied at
  Existence l.780).
- `const_le` is produced by the filter `hW.eventually_ge_atTop (exp (1e12 * P.constantBound))`
  (Existence l.661, l.669). For any **fixed** value of constantBound, this is an eventual statement
  in x.

**The edit.**
- (B1) Add P.δ as a summand inside the last parenthesis:
  `… + (P.δ + P.q₀ + |chowlaSelbergConst P.d| + Σ …)`.
- (B2) Add the conjunct `P.δ ≤ P.constantBound` to `le_constantBound` (Magnitudes l.56). It is
  `grind!`-tagged at l.164, so every `le_of_hasLogBound` sees it.
- (B3) Provide `NeZero P.δ` (δ ≥ 1). The fallback instance `hasLogBound_natCast` (Magnitudes
  l.215-224 [V]) needs it, and gives ↑δ the upper exponent δ and the lower exponent 0.

**Why the raw δ and not log δ.**
- The natCast instance gives ↑δ the exponent δ itself. With (B1)+(B2), grind closes the δ term
  exactly as it closes the q₀ and d terms, with no new instance.
- F2F3 §0 wrote "log δ under constantBound". That also works, but then a dedicated instance is
  needed: `HasLogBound D u (P.δ : ℝ) (if u then P.constantBound else 0)`, from
  δ = exp(log δ) ≤ exp(constantBound). Otherwise the natCast fallback would hand grind the exponent
  δ, with no fact bounding it.
- Raw δ is a larger but still fixed constant. Nothing in the source cares how large a fixed
  constant is (§4).

**Why grind needs a global lemma.** The default `h_exp` of `lt_of_hasLogBound` (Magnitudes
l.390-405 [V]) runs `clear * - D` before `grind (splits := 99) [D.scale_inequalities]`. A *local*
hypothesis δ ≤ … is therefore invisible to it. The δ fact must be a global `grind!` lemma, which is
(B2).

---

## 3. The proofs

Notation: y = log x, W = x^{ε/6}, L = log b, cB = P.constantBound after (B1), with 64 ≤ cB.

### 3.1 Existence l.516/523: the supplier at l.876

**Replacement for `q₁_mul_d_le_exp` (l.705-709).** Under `h_scale : P.IsLargeScale n y W`,
hs : s ≤ 32y and hL : W⁶ ≤ L,

  **(δ·q₁ s·d : ℕ) ≤ exp L.**

*Proof.*
1. **δ ≤ W.**
   - δ ≤ cB, by (B1). Prove this in AdmissibleData, because Existence imports AdmissibleData and
     not Magnitudes (Existence l.1-2 [V]).
   - cB ≤ 1e12·cB, since cB ≥ 0.
   - 1e12·cB ≤ log W is `h_scale.const_le` (l.626).
   - log W ≤ W − 1 < W.
2. **q₁d ≤ Wⁿ.** This is `h_scale.q₁_mul_d_le hs` (l.694-696 [V], through q₁d | q₂² ≤ Wⁿ),
   unchanged.
3. **δq₁d ≤ W·Wⁿ ≤ exp W·Wⁿ**, by step 1 and W ≤ exp W.
4. **Wⁿ·exp W ≤ exp(W⁶).** This is `pow_mul_exp_le_exp_pow_six` (l.457 [V]), with 1 ≤ W
   (`IsLargeScale.one_le`, l.681) and n+1 ≤ W (`add_one_le`, l.634).
5. **exp(W⁶) ≤ exp L**, by hL. ∎

**Where the slack is.** The source's proof (l.708-709 [V]) ends with `← one_le_exp hW, mul_one`:
it uses the factor exp W of step 4 only as ≥ 1. **The source has a discarded factor exp W at
exactly this step, so its slack is not zero.** δ ≤ W ≤ exp W fits inside that factor.

**Margin in logarithms.**
log(δq₁d) ≤ log δ + n·log W ≤ 10⁻¹²·log W + n·log W, against L ≥ W⁶. Here n is fixed by
(q₀, d, ε) (l.651-652 [V]) and W → ∞.

**The eventual threshold.**
- **No new filter condition.** The threshold is the existing one of
  `exists_eventually_isLargeScale` (l.660-665 [V]), with the new cB at l.661:
  W ≥ exp(10¹²·cB), that is, **x ≥ exp(6·10¹²·cB/ε)**, together with the other five conditions
  already there.
- n is chosen before the filter, from 99q₀d < n·ε/6 (l.651), and does not involve δ.
- If one prefers to leave constantBound alone for this site, the alternative is to add
  `hW.eventually_ge_atTop P.δ` to the filter at l.660-663 and a field `δ_le : P.δ ≤ W` to
  `IsLargeScale` (l.621-640). The threshold is then x ≥ δ^{6/ε}. Either way it is eventual in x
  only, because δ is fixed by P.

**The edits.**
- l.516: `h_cond : (P.δ * P.q₁ s * P.d : ℕ) ≤ exp L`.
- l.523: unchanged in form; it passes h_cond to the modified `logLevelMin_mem_Icc`.
- l.876: call the new lemma.
- l.524-527 (`h_four`) uses only q₁d | q₂² [V] and is untouched.
- The docstrings at l.510 and AdmissibleData l.337 ("q₁ d ≤ b") change to δq₁d.

### 3.2 LevelAndTwists l.216-217 (inside `Data`)

The goal closed by the last `D.le_of_hasLogBound` (l.217 [V]) becomes
**((δ·q₁ s·d : ℕ) : ℝ) ≤ exp(logB)**, with s = D.towerExp.

What instance search supplies [V: instance lines; R: exact elaboration path]:
- `↑(A*B)` → `↑A * ↑B` (Magnitudes l.313);
- products add exponents (`hasLogBound_mul`, l.261);
- the lower exponent of exp(logB) is logB (l.233);
- ↑δ, ↑q₀, ↑d use the natCast fallback (l.215-224), with upper exponents δ, q₀, d;
- `towerDeg D.towerExp` has upper exponent 11·logX + (log logB)/5 (l.472-485).

grind must then show

  δ + q₀ + d + 11·logX + (log logB)/5 < logB.

*Proof.* Use (B2) together with the q₀ and d conjuncts of `le_constantBound`, and
`scale_inequalities` (Magnitudes l.77-84 [V]):
- 1e12·cB ≤ log logB;
- 100·log logB ≤ logX;
- 1e6·logX ≤ logX₁ ≤ 10⁻⁶·logB.

So the left side is at most

  3cB + 11·logX + 0.2·log logB ≤ (3·10⁻¹² + 0.2)·log logB + 11·logX ≤ 11.01·logX ≤ 1.2·10⁻¹¹·logB,

and logB > 0. **The margin is a factor of about 10¹¹.** δ adds at most cB to an exponent that is
already O(logX). ∎

This is exactly how the source closes the q₀ and d factors at the same line. The only new input is
(B2).

### 3.3 `logLevelMin_mem_Icc` itself (AdmissibleData l.338-358)

- l.341: `h_conductor_le : (P.δ * P.q₁ s * P.d : ℕ) ≤ exp L`.
- l.345-346: `rootDiscr_mem_Icc (c := δq₁d)`, with hc from δ, q₁, d ≠ 0 and the W6 membership
  δq₁d ∈ 𝔇_{E/ℚ} in place of `conductor_mem_differentIdeal`.
- l.351 and the conclusion `∈ Icc (m L) (24 m L)` are unchanged. The bound R ≤ exp L is all that
  l.316-330 uses [V].

---

## 4. Does raising constantBound break anything?

constantBound is a `def`. Every statement about it is either:
- (a) a **lower** bound X ≤ cB proved by unfolding, which is preserved because the new summand
  δ ≥ 0 is added; or
- (b) an **upper** bound, which can only come from `constantBound_le` / `const_le`, and those are
  hypotheses discharged eventually for any fixed value.

So the change is mathematically monotone-safe. Proofs that unfold the definition need at most a
script touch [V: the lines; R: that the tactic still closes]:

| line | proof | effect of (B1) with δ placed first inside the last parenthesis |
|---|---|---|
| Magnitudes l.65-71 | `rw [constantBound]; linarith` | needs `P.δ.cast_nonneg` among the hints |
| ChosenPlaces l.380-381 | `rw [constantBound, ← add_assoc]; exact le_add_of_nonneg_left (by positivity)` | shape preserved (the Σ term is still the last summand); positivity covers δ |
| BoundAttained l.342-343 | `rw [constantBound, add_assoc]; exact le_add_of_nonneg_right (by positivity)` | shape preserved |
| LevelAndTwists l.188 | `grind [constantBound, …]` | needs 0 ≤ δ, which is automatic for a Nat cast [R] |

The upper-side users grep'd [V: grep lines only] all scale out through `constantBound_le` against
b- or x-powers, so a larger fixed cB is absorbed:
- BoundAttained l.340/364;
- AlgebraicPartSize l.55/146;
- DefiniteKernelSize l.257-310;
- JetConjugatesAndBounds l.452-750;
- ArchimedeanSize l.234;
- MarkOperator l.83;
- ChosenPlaces l.388-407.

**Callers of the changed lemmas.** These are exactly the ones listed in §0 (grep [V]); none other
exists. `q₁_mul_d_le` (l.694), `two_pow_le` (l.699) and `exists_isLeast_dvd_log_log_mem_Icc`
(l.715) are not changed. b stays the least multiple of q₁·x₁ (l.716; `dvd_natB`, AdmissibleData
l.124). I found no δ-site that needs δq₁ | b:
- the weight-divisibility user ChosenPlaces l.216 [V] concerns roots of unity, not α;
- `cyclotomicConductor` (AdmissibleData l.194) stays q₁d, as F7 and Codex require.

---

## 5. Hostile review of this argument

1. *"δ is fixed" was false as stated.* absNorm 𝔇_{E₀/E₁} varies with s (through E₁) and with d
   (through K ⊂ E₀). §1 replaces it by |disc H̃(ζ_{q₀′})|, which is uniform and d-free. If the
   project insists on the literal δ_s, it must also supply the uniform bound δ_s ≤ P.δ̄ (§1 gives
   δ_s | |disc L|^{[E₀:ℚ]}). Otherwise (B1) cannot be written. This is a consistency fix
   **between F13 (H4) and F2F3 §0**, which chose different δ's; F13 should adopt F2F3's.
2. *Is the δ ∈ 𝔇_{E₀/E₁} inclusion via base change sound?* It needs L and K linearly disjoint (true:
   L ∩ K = ℚ, both Galois) and the integral basis comparison 𝓞_L ⊗ 𝓞_K ⊆ 𝓞_{E₀} [R: standard;
   not in the source]. If it failed, the fallback is δ := q₀-part of |disc E₀|, which is uniform in
   s but depends on d. That is still fine for "eventually in x", but it breaks the frozen order.
3. *The grind call might not find the decomposition.* At l.217 the same mechanism already handles
   ↑(q₁ s·d) with the raw q₀ and d. Adding a third natural factor uses the same instances. The risk
   is elaboration (the instance at l.313 fires once per product node). That is a script issue, not
   mathematics: the inequality has slack of about 10¹¹.
4. *Existence runs before Data exists, so le_of_hasLogBound is unavailable there.* Correct. §3.1
   uses only `IsLargeScale` fields, and the fact δ ≤ cB is proved in AdmissibleData.
5. *Is the slack really there, or did I misread l.709?* The rewrite chain
   `grw [q₁_mul_d_le, ← hL, ← pow_mul_exp_le_exp_pow_six …, ← one_le_exp hW, mul_one]` proves
   q₁d ≤ Wⁿ = Wⁿ·1 ≤ Wⁿ·exp W ≤ exp(W⁶) ≤ exp L. The factor exp W is introduced only to be bounded
   below by 1 [V]. Even without it, Wⁿ⁺¹ ≤ exp(W⁶) holds with enormous room.
6. *Other consumers of rd_E's size.* The instance `hasLogBound_rootDisc` (x¹⁰ ≤ rd_E ≤ x¹²,
   ChosenPlaces l.421-452 [V]) does **not** go through `rootDiscr_mem_Icc`. It goes through
   `deltaE`, which is Route B's chain (F13 §5). It is out of scope here and not repaired by this
   file.
7. *An unrelated port issue seen in passing, not assessed.* DenominatorBound l.74-77 [V: grep
   lines] uses that "E lies in the cyclotomic field of level cyclotomicConductor". That fails for
   E = H̃K(ζ_{q₁}) unless H̃ is abelian over ℚ. It is not a δ question.

---

## 6. Not read

- The bodies of the five `q₁_mul_alpha_mem` consumers (F13 §3.4 / F2F3 §1 own them).
- The full bodies of the upper-side constantBound users listed in §4 (grep lines only).
- How `grind` actually elaborates at LevelAndTwists l.217. I verified the instances, not the run.
- `vacuumBoundConst`, and the Mathlib names for the base-change different inclusion of §1.
- R1-S-PRIME beyond l.1-80, and RB1G-DELTA-N, which F2F3 cites for δ = |disc L|.

---

## Verdict: **CLOSED** (paper level), conditional on taking δ := |disc H̃(ζ_{q₀′})| (or any P-level uniform bound on δ_s)

- **The required inequality is (δ·q₁ s·d : ℕ) ≤ exp L**, at AdmissibleData l.341 and its two
  callers.
  - At Existence l.516/523/876 it holds whenever `IsLargeScale` holds, through
    δ ≤ cB ≤ log W ≤ W ≤ exp W, inside the factor exp W that the source discards at l.709.
    **No new eventual condition**; the threshold is x ≥ exp(6·10¹²·cB/ε) with the enlarged cB.
  - At LevelAndTwists l.216-217 it is closed by the same `le_of_hasLogBound`, once
    `P.δ ≤ P.constantBound` is a `grind!` conjunct of `le_constantBound` (Magnitudes l.56/164). The
    margin is a factor of about 10¹¹ in the exponent.
- **The edits:**
  - (B1) δ joins constantBound (AdmissibleData l.50);
  - (B2) its conjunct joins le_constantBound;
  - (B3) `NeZero P.δ`;
  - a δ-version of `q₁_mul_d_le_exp`;
  - three hypothesis/literal edits (AdmissibleData l.341/346, Existence l.516/876);
  - four proof scripts touched (§4).
- **Correction to F13 fix 2 / Codex item 3:** these sites are `conductor_mem_differentIdeal`
  consumers (via `rootDiscr_mem_Icc`, AdmissibleData l.346), not `q₁_mul_alpha_mem` consumers.
- **GAP only if** δ is kept as the s-dependent absNorm 𝔇_{E₀/E₁} with no uniform bound. Then
  AdmissibleData l.50 (constantBound) cannot contain it, and Existence l.661 has no fixed threshold
  for it.

---

## After the Fable review (F13F14-REVIEW-FABLE.md): CLOSED

- The "GAP only if δ is s-dependent" remark is dropped: max_s δ_s would also be a constant. |disc H̃(ζ_{q₀′})| is preferred because of the frozen order (δ before d).
- (B2): append the δ conjunct **last** in `le_constantBound`, since Sizes.lean l.149 and l.184 use `.1`.
- δ enters `constantBound` raw (as here); F7/F2F3's "log δ" wording is aligned to this.

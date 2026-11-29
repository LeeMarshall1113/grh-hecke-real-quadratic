# Re-review of the F1–F7 repairs (Fable, hostile, fresh)

2026-11-28, about 6:25 pm EST. Paper-level only; nothing compiled. Source: lsernau/grh-lean at
72fead102f663d5c7a407964a13dc0cf9d977207 (which is also the current default-branch HEAD), read
with `gh api`. I formed the verdict before reading docs/peer/CODEX-REREVIEW-2026-11-28.md, which
was committed while I was working; §7 says where we overlap. PAPER.md changed under me (commits
4301ea7, 8bd8511); I re-read the changed lines and F8.

## VERDICT: FIXABLE

**No F-repair is broken, and I found no circular constant in the frozen parameter order.** Each of
F1–F7 closes the objection it answers, at paper level, with the slips listed below. I could not
break F7's fixed-level argument or its |L′/L| ≤ X bound.

It is not SOUND, for one reason that the repairs do not touch: **Theorem B is stated as a theorem
but is a conditional reduction, and the condition is not a list of statements.** See the strongest
objection.

## STRONGEST OBJECTION

**Input (I)7 ("every step not listed in (II) is used unchanged") is the load-bearing claim, and
no note establishes it.**

- grh/src has 803 Lean files (306 under New/, 495 under Lib/), about 30 MB. The notes are honest
  that they sampled it: RB2-SIEVE lists unread bodies (Cut, Gain, LinkLattice, LinkVectors,
  FrameCount, FrameParts, SchurTest after l.300, `lintegral_classCutoff_mul_sq_le`,
  `jacobi_perp_discriminant`, …); RB1F did not read ThetaLiftGauge, IntegralVacuum, MarkOperator;
  F1 did not read ShortVectors l.1–420 or IntegralVacuum l.320–500; F4 lists five `grind`/`simp`
  sites where commutativity of Φ may be used silently.
- Γ = Gal(E/K) is now non-abelian. GitHub code search finds `CommGroup` in 48 files under
  grh/src/New. A paper audit cannot see instance-driven uses. Only the CommGroup → Group rebuild
  can, and that has not been run.
- (II) is a list of row names ("R4 via Route B (RB1, RB2)", "R7", "R8", …), not of statements.
  Several rows it points to are, by their own status line, not closed: R4 "REDUCED to (P)"; RB1
  "the last filling files are being read"; R1-E "likely covered … final review to confirm";
  R7 "PORT WITH CHANGES D1–D10"; N1 "FIX NEEDS CHANGES".
- So what is proved on paper is: *if* the unread proof bodies use nothing cyclotomic or abelian
  beyond what the sweeps found, *and* the (II) rows hold as their files describe, then RH for
  ζ_{L₀}. That is a reduction with an incomplete audit. The abstract says "reduce"; §1 says
  "Theorem B … every zero … has Re s = 1/2".

This is a claim-discipline gap, not a mathematical counterexample. It is the one thing a referee
will not let pass, because the statement is GRH for a new family.

## Per-F verdicts

### F1 (R1 coprimality): CLOSES. Three slips, none fatal.

Source lines checked:
- StandardDataProducts l.217–219: the statement is `∃ b, p.Coprime b ∧ … IsTightFrame w 1 (b*b)`,
  with no q₁. The split is l.225 `by_cases hp : p ∣ P.q₁ s`; the fallback l.228–229 is the
  ζ-power frame. F1's reading is right.
- ShortVectors l.584–589 (`exists_isTightFrame_of_coprime`: coin problem on q₁ and h), l.754–762
  (`h.Coprime D.q₁`, `h ≤ D.b`, unit-form vector among the ζ-powers and v), l.787–800 (threshold
  `q₁·h + ⌈6fb⌉(q₁+h) ≤ M`), l.708–712 (d^{ceilLogQ₁} ≤ b^{1/100}).
- IntegralVacuum l.104–105 (`zetaCoord = −Tr_{E/K}(y·star ζ^k)/q₁`), l.165–173 (frame = ζ-powers
  repeated q₁ times, δ = q₁e), l.205 (card Γ = (q₁²)^{f·n}), l.228–234 (∃ C ∀ s, bound
  exp(C q₁²)), l.516–530 (`map_zetaLinearSeries` re-indexes places by `placePerm`, never the
  frame index k).

What I verified by hand:
- The three-case γ-CRT. Case 1 needs p | L, which holds in (a) for every p | q₀ and in (b) only
  for 2, 3 and p | m₀; in (b) the other p | q₀′ go to the base frame. Case 2: β̄^J ∉ p𝓞_K for
  inert and for split p (β + β̄ = 1). Case 3: d ∤ q₀ because d ≡ −1 mod q₀/2.
- The product frame identity Σ_{k,i} σ(u_kζ′^{−i})·conj τ(u_kζ′^{−i}) = m₀q′·δ(σ,τ) needs only
  E = E_fix(ζ′).
- The IntegralVacuum swap is legitimate: the coordinate Tr_{E/K}(y·ū)/L is still in K for any
  u ∈ E (E is CM), Tr_{E/K}(𝔞₀·𝓞_E) ⊂ 𝓞_K, and the Galois step permutes places, not frame
  vectors, so the frame need not be Galois-stable. This was F1's unread stretch (l.500–580 read
  only); l.516–530 is the one place where ζ-stability could have been used, and it is not.

Slips:
1. **"q₁ ≤ log b" is false** (§3, "Weights and sizes"). Existence l.906 has
   log b ∈ [x^ε, x^ε+1] with ε < 1/100, and AdmissibleData l.111–118 has 2^s = m^{22}, m ≥ √x,
   so q₁ ≥ x^{11} ≫ log b. The true bound q₁ ≤ x^{12} ≤ b^{12·10⁻¹²} is all that is used:
   h ≤ q₀′·d^{2J}(q′)^9·c ≤ b and L·h + 14fb² ≤ b^{2.02} ≤ M both survive. (Codex found this
   too; PAPER now says it is "being re-derived in F9". There is nothing to re-derive.)
2. **The torsion count is not L².** IntegralVacuum l.250–264 takes one torsion value per frame
   vector per repetition. For the new frame that is (#𝒰)·L = N·q′·L values, not L². N = #𝒰₀ is a
   constant of E_fix, so the shape exp(C′q₁²) and "C′ independent of s" survive.
3. **PAPER adopts form (a); F1's verdict recommends form (b).** They are both valid but they give
   different Lean statements (l.756 `h.Coprime D.q₁` survives in (a) and becomes
   `h.Coprime (m₀q′)` in (b); the l.225 split is p | m₀q₁ in (a), p | m₀q′ in (b)). Pick one in
   F1 itself.

Not re-reviewed: Lemma A, and Lemmas G and D of R1-S-PRIME, on which F1 rests.

### F2/F3 (denominator, sieve normalisation, order, margins): CLOSES on everything I could check.

Verified by hand:
- δ := |disc H̃(ζ_{q₀′})| ∈ 𝔇_{L/ℚ} ⊂ 𝔇_{E_fix/K} ⊂ 𝔇_{E_fix/E₁} (RB1G §1.2; the f′(α) = g′(α)h(α)
  step is right).
- δq₁ ∈ 𝔇_{E/K}, and more sharply δq′/2 ∈ 𝔇_{E/K}: 𝔇_{ℚ(ζ′)} = (q′/(2√−3)) ∋ q′/2. Hence
  δq₁α ∈ Ô and δq₁d ∈ 𝔇_E. Matches PrimeDecomposition l.278–281 with one more factor.
- ν = m√d/rd_E ∈ [√3, √3·δ] (rd_E ≥ rd_{C′} = √d·q′/(2√3)).
- The §2 table is internally consistent: E₁ = L + Σw_i; ∏P′/r′² = A^{2Σw+2L}·w(κ′) = w_gen;
  cov′² = cov_gen². F2c's cancellation ν^{−feK}·ν^{+feK} is exact given ν^{2f} = A.
- Order: no condition on q₀ depends on δ; δ, C(H̃), Θ are fixed before d; m₀, h_K, E_fix, γ,
  A, B after d and before x. Non-circular.

Not verified by me: the exponent L of `normalizingConst` against EnergyEstimate; that `genIndex`
is exactly multiplicative on y·a^{−e}; the T-local sieve with α-heads (F2F3 itself takes it from
RB2-SIEVE unread). These are the k-th-power sites, where F2F3 correctly says no slack exists.

Stale inside F2F3: §1.3 "8 unchecked" (F7 checked them; the count is 10 uses), and "Mitsui 1968"
in §6 (withdrawn in PAPER).

### F4 (partner): CLOSES.

P5′ re-derived: Gal(E′/ℚ) = Γ × ⟨κ⟩ since K ∩ L₁ = ℚ; c = c_L·κ with c_L central of order 2;
u·c = κ·φ_p^e; Frob_{𝔓₁}^e = κ^e·φ_p^e, equal for e odd only; at d inertia is ⟨κ⟩ and every e
works modulo √−d. The source lemma is PrimeDecomposition l.752–757 (`hn : Odd n`, divisibility by
p at all primes at once); F4's two corrections to the record are right. The class-function
argument in §3 needs only that N₀ and c_L·N₀ are central, which holds in the fibre product.

Residual (F4 says so): silent commutativity in `grind`/`simp`. See the strongest objection.

### F5 (R3 repair): CLOSES.

Route B checked line by line: k ≤ N₀^{1/2} ≤ (C_Θ X)^{(1+η)/2} < X^{0.6} < d for η < 1/10;
n = 2^e n″k² is unique; the per-k application of HB Thm 1 and the coefficient sum give
X^{O(ε)}·T^η·(X log N₀ + N₀); the count gives X^{1−3δ/2+O(ε)}. The Dedekind identity at ramified
primes and at d (§3.2 item 4) is right, given rad(disc H̃) | q₀ and K ⊄ L₀.
Source: PrimeSums l.175–182 (two remainders, R_{q₀} and R₁); FieldsAndPlaces l.119–133, l.144.

Two points:
- The Claim in §2 is stated for all primes d ≤ X; the proof gives it for X^{0.6} < d ≤ X with
  d ≡ 7 mod 8. State it that way.
- HB Thm 1 as quoted, Σ*_{m≤M}|Σ*_{n≤N} a_n(n/m)|² ≪ (MN)^ε(M+N)Σ|a_n|², agrees with my
  recollection of the 1995 paper. That is recall, not a reading. Still to be checked in print.

### F6 (R3 residual): CLOSES under (★).

Source: AdmissibleData l.126–134 (b-places ≡ −1 mod q₀; `towerDeg ≤ #Φ_b·logB`). The lift of
g = 1 + 3l₀q₀ to N₀ needs L₀ ∩ ℚ(ζ_{q₁}) = ℚ(ζ_{q₀}), which is (★). The ℚ(ζ₉)⁺ counterexample to
"rad(disc H̃) | q₀ suffices" is correct. d^n ≢ −1 mod q₀ for all n: checked.
`IsSparse` (AdmissibleData l.58–60) is restated through π_ℓ in R7 D1; I accept that a relation in
Γ projects to one in (ℤ/q₁)ˣ, so projected sparsity is the stronger property.

### F7 (prime windows, δ-sites): CLOSES. The fibre-product argument is correct.

**Fixed level for real characters.** What is needed is less than F7 writes. Let
N_m = Gal(H̃(μ_Q)/H̃(μ_m)) ⊂ G_Q. Restriction to ℚ(μ_Q) embeds N_m in {u ≡ 1 mod m}; the image
is everything fixing H̃ ∩ ℚ(μ_Q). That intersection is abelian over ℚ, so it lies in
M_ab ⊂ ℚ(μ_{q₀}) by (★). Take u ≡ 1 mod (q₀d)². Primes.lean l.87–108 gives u = v² with
v = 1 + 2c, and v ≡ 1 mod (q₀d)²/2, so v ≡ 1 mod q₀; hence v lifts to an element of N_{q₀} ⊂ G_Q
(it fixes H̃ ⊇ F), and λ(u) = λ(v)² = 1 for real λ. **Non-abelian Gal(H̃/ℚ) never enters**: the
squaring happens inside Gal(H̃(μ_Q)/H̃), which is abelian. The commutator computation in F7 is
correct ([G ×_C A, G ×_C A] = [G,G] × 1 because A → C is onto) but only its corollary
H̃ ∩ ℚ(μ_Q) ⊂ ℚ(μ_{q₀}) is used. The real λ form a set fixed by (H̃, q₀, d), before x.

**The disc bound.** Follows from the classical region. N𝔣_λ ≤ N𝔣(H̃/F)·Q² ≤ C·X^{4A}; zeros
within 1 of s number O(A log X); for non-real λ each is at distance ≥ c/(2ℒ) with ℒ ≪ A log X;
so |L′/L| ≪ (A log X)² ≤ X uniformly. Real λ: finitely many fixed functions, L(1,λ) ≠ 0, one
fixed disc each. Bounded-conductor non-real λ: same. Primes.lean l.138–172 does the same over ℚ
(it feeds `h_not_small` for χ² = 1 into one lemma). Newman's argument (l.253–451) uses only the
disc |z| ≤ 1/X, ‖F‖ ≤ 2 there, a ≥ 0, and a majorant series convergent at 3/4. I read all of it.

Corrections F7 needs (the first is Codex's strongest objection; I agree it is fixable, not open):
1. Orthogonality must use one fixed set S₀ of omitted primes (those above q₀d) for every λ, and
   (s−1)L_{S₀}(s,1) for the trivial character. The omitted factors are finitely many, fixed, and
   their logarithmic derivatives are bounded near s = 1 uniformly in λ.
2. The majorant b(n) is Σ_{N𝔞=n} Λ_F(𝔞) on non-prime n (prime squares from inert primes and from
   squares of degree-1 primes, higher powers), not "Λ_F on prime-ideal powers and degree-2
   primes"; it converges at 3/4 either way.
3. F8's source (Zaman 2016 Thm 1.1; Thorner–Zaman Lemma 2.5) fits: per-character, uniform in N𝔮
   for fixed F, exceptional zero real with real character, |t| ≤ 1 is enough. I did not read
   Zaman myself.

**δ-sites.** Code search finds `conductor_mem_differentIdeal` in 9 files; with two uses in
FirstFactors that is the definition (PrimeDecomposition l.278) plus 10 uses. F7's count is right.
I did not re-read the 7 sites; the constants are linear in N and δ is fixed, so I see no way for
them to fail.

## Interactions and parameter order (scope 2)

- **F1 length m₀q₁ against F2/F3 margins.** Unrelated quantities. The frame length enters only the
  coin threshold L·h + R(L+h) ≤ M ≥ b^{20} and h ≤ b. κ′ = M·m√d/2π involves m = δq′/2, not m₀.
  No conflict.
- **δ in constantBound.** AdmissibleData l.46–52 defines constantBound from P = (q₀, d) only, and
  l.98 asks 10¹²·constantBound ≤ log log b. Adding log δ, log|disc H̃|, n_H, m₀, N, |γ|, log|A|,
  log|B|, C′ keeps it a function of (H̃, q₀, d). So log δ ≤ 10⁻¹² log log b is "x large", as F2F3
  says. No repair chooses δ after d or lets it depend on s.
- **d ≡ q₀/2 − 1 mod q₀ against F6.** Consistent with 2·cond(M_ab) | q₀: then d ≡ −1 mod cond(M_ab).
  F5's χ_K(p) = 1 for p | q₀ and RB1G's rad δ | (d+1)/4 both come from the same class. F6 and F7
  both need (★) and F5 needs rad(disc H̃) | q₀; PAPER's standing hypothesis has all three.
- **F7 against F3.** The real-character level (q₀d)² depends on d; the threshold in W therefore
  depends on (H̃, q₀, d). That is the source's own shape (Existence l.907–911: n, then W).
- **One constant another repair treats as fixed:** none found.

## Unlisted uses (scope 4)

1. **Corollary B's size substitution** (P ≤ x^{399} for the actual E). THEOREM-A §8 l.532–536 says
   no reviewer had checked it, and it is in neither (I) nor (II). Rough check: t = 5r ≤ 15x⁵,
   [E:ℚ] ≤ 2n_H q₁ ≤ x^{12}, log D_E ≤ [E:ℚ]·log(δq₁d), log h_E ≪ log D_E + [E:ℚ] log log D_E.
   So P ≤ x^{14} eventually. It holds; list it.
2. **The δ-site restatement** `conductor_mem_differentIdeal` → δq₁d (F7 item 2) is a porting
   lemma and is not in (II). Only `q₁_mul_alpha_mem` is.
3. **N2–N5** of the "U" row (place commutations, stabiliser lemmas, μ(E), constants) are not in
   (II). Only N1 is.
4. **(PW-H̃) itself** is a new theorem (Newman over F), not a citation. (I)5 gives its analytic
   input; (II) names it only through "R5, R7". Name it.
5. **Class field theory** (ζ_{L₀} = ∏_θ L(s,θ) for L₀/F abelian) is used by zero detection and is
   not in (I). (I)6 now covers Hecke's functional equation and the prime ideal theorem; note that
   F5 §3.2 item 3 needs the prime ideal theorem *with a log-power remainder* for L₀ and L₀K, which
   needs a zero-free region. So (I)5's "used only through (PW-H̃)" is not accurate.
6. (I)3 lists GP Prop. 7.17, which FINAL-REVIEW §4 and Codex say is avoided.

## CHANGES

1. State Theorem B as conditional, in the theorem itself: "Assume (II)-1 … (II)-n. Then …".
   Write each (II) item as a displayed statement, not a row name.
2. Replace (I)7's "used unchanged" by what was done: which files were read in full, which by
   grep, which not. Or run the CommGroup → Group rebuild and report what breaks.
3. Add to (II): Corollary B size substitution; δq₁d ∈ 𝔇_E; N2–N5; (PW-H̃) as a statement. Add
   class field theory and "PIT with remainder" to (I). Drop GP 7.17.
4. F1: delete "q₁ ≤ log b" (use q₁ ≤ x^{12}); fix the torsion count to (#𝒰)·L; choose (a) or (b).
   Drop the "F9" pointer in PAPER unless F9 exists.
5. F5: restrict the Claim to X^{0.6} < d ≤ X, d ≡ 7 mod 8.
6. F7: fixed omitted set S₀ and pole-removed trivial character; correct the majorant sentence;
   say that only H̃ ∩ ℚ(μ_Q) ⊂ ℚ(μ_{q₀}) is used.
7. Stale text: PAPER §4 (no Zaman, no Hecke; GP status); PAPER rows R1-E ("likely covered", but
   R1-S-PRIME's verdict is REMOVED), R4, RB1; F2F3 §1.3 and §6; F5 §4 risk 2; R6's "(S′) … still
   not written out".

## UNSURE ABOUT

- Everything at the k-th-power sieve sites beyond the table's internal arithmetic (see F2/F3).
- R1's Lemma A and R1-S-PRIME Lemmas G, D: not reviewed here; F1 and F2 both stand on them.
- Whether `HasUnitLinearForm` at every p is met by y = 1 or the unpaired g for the new frame
  (ShortVectors l.760–778); taken from R1-S-PRIME.
- R3 §3 (zero ⇒ J_d(T) > T^{2δ}) and the Hecke functional-equation bookkeeping with T = C_Θ X.
- Zaman Thm 1.1 and Heath-Brown Thm 1: I rely on F8's reading and on recall.
- Theorem A: not reviewed.

## What I read

**In full:** PAPER.md (and its diff to HEAD); FINAL-REVIEW-FABLE.md; CODEX-FINAL-REVIEW;
F1, F2F3, F4, F5, F6, F7; RB1G-DELTA-N; R6-F-IN-CYCLOTOMIC; Lib/Analytic/Primes.lean l.15–453.

**In part:** F8-ZERO-FREE-SOURCE (first 600 columns of each line); THEOREM-A §8;
ZERO-DETECTION l.85–112; R7 l.100–135; R1-S-PRIME l.1–60; CODEX-REREVIEW (after my verdict).
Lean: StandardDataProducts l.212–240; ShortVectors l.580–592, 700–712, 750–800;
IntegralVacuum l.150–290 and a declaration scan of l.290–656; PrimeDecomposition l.272–282,
750–760; FieldsAndPlaces l.60–76, 117–146, 168–180; AdmissibleData l.38–60, 96–134;
PrimeSums l.168–182; Existence l.852–880, 896–914.

**Search only:** code search for `conductor_mem_differentIdeal`, `q₁_mul_alpha_mem`,
`partnerExponents`, `CommGroup`; the tree listing for file counts.

**Not read:** RB2-SIEVE, RB2E, RB1*, RP-*, R1-PROOF, R3-ZERO-DENSITY, R4, R5, R8, N1, O0,
ASSEMBLY-MEMO, THEOREM-A §1–§7; EnergyEstimate, GlobalSieve, WeilData, the five
`q₁_mul_alpha_mem` consumers, the seven δ-sites, MarkedPrimes, ThetaProducts; Zaman,
Thorner–Zaman, Heath-Brown, Liu.

Process note: one `gh api` call wrote IntegralVacuum.lean to the temp directory by mistake; I
deleted it at once and streamed the file instead. Nothing else was saved or committed.

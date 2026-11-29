# F9: repairs for the Codex re-review (CODEX-REREVIEW-2026-11-28, verdict FIXABLE)

Written 2026-11-28 18:23 EST. These are paper repairs only. Nothing here is Lean-checked.

**What "source line read" means here.** I read these files this session with `gh api`, at
lsernau/grh-lean commit 72fead102f663d5c7a407964a13dc0cf9d977207:
- `Lib/Analytic/Primes.lean`, all 453 lines;
- `New/Derivatives/Vacuum/IntegralVacuum.lean` l.1-300;
- `New/Derivatives/Vacuum/TightFrames.lean` l.140-158, 386-425 and 640-932;
- `New/Derivatives/Vacuum/ShortVectors.lean` l.78-117, 436-525 and 704-809;
- `New/Derivatives/Vacuum/StandardDataProducts.lean` l.190-230.

I also read Kai arXiv:2209.11816 (HTML), but only through WebFetch's model summary. I did not see
the verbatim text, so I count it as *secondhand*. Anything I label "recalled" I did not read.

| Item | Status |
|---|---|
| (a) PW-H̃ with a common omitted set S₀ | **CLOSED** on paper |
| (b) q₁ size; IntegralVacuum statements with L | **CLOSED**; nothing breaks |
| (c) F5 mean-square range | **CLOSED** (restatement) |
| (d) Theorem A wording | **CLOSED** (replacement sentences) |

---

## (a) PW-H̃: the corrected orthogonality step

### a.0 What the source does (source lines read)

- **Characters are imprimitive mod q.** In `hasSum_residueClass_one` (Primes l.201-216),
  - the sum is over `DirichletCharacter ℂ q`, that is, all χ mod q = M^k;
  - χ(n) = 0 whenever gcd(n, q) > 1, so every χ, the principal one included, omits the *same* Euler
    factors, those at p | M;
  - orthogonality (l.206-209) is therefore exact for every n.
- **The pole is removed by entireL.** `entireL χ` is L(s,χ) for non-principal χ, and the
  continuation of (s−1)L(s,χ) for principal χ (l.134-136).
  - Since −L′/L(s,1) = 1/(s−1) − logDeriv(entireL 1)(s), the Dirichlet series equals
    (1 − zΣ_χ logDeriv(entireL χ)(1+z))/φ(q)/z (l.203, l.210-214).
  - So F(0) = 1/φ(q).
- **The disc bound is for entireL.** `eventually_norm_logDeriv_entireL_le_near_one`
  (l.138-140) bounds entireL. The real χ are handled through `exists_regularL_eq_of_sq_eq_one`
  (l.113-131), which uses `h_primes` (l.118-119): M^k and M² have the same prime factors, so
  changing the level adds no Euler factor (l.120-123).

F7 §1.3 used primitive L-functions together with the raw −L′/L of the trivial character. Codex is
right that this fails in two ways:
- at a prime ramified in H̃(μ_Q)/F, the coefficient a(𝔭^m) is 0 but the trivial character keeps its
  Euler factor;
- −L′/L(s,1) has a pole at 1.

### a.1 The common omitted set

Let S₀ be the set of primes of F above q₀d. It is fixed: it depends on (q₀, d), not on k, Q or x.

**Every prime ramified in H̃(μ_Q)/F lies in S₀.**
- F(μ_Q)/F ramifies only above primes dividing Q = (q₀d)^k.
- H̃/F ramifies only above primes dividing disc H̃. This uses d_{H̃} = d_F^{[H̃:F]}·N(𝔡_{H̃/F}),
  which I recall rather than read.
- rad(disc H̃) | q₀ is the standing hypothesis, (A0) / F5 l.24, l.245, R5 l.8-11. It covers
  disc F too, since F ⊆ H̃.
- A compositum ramifies only where one of its factors does.

The infinite places do ramify, because H̃(μ_Q) is totally complex. So the class-field modulus must
be the **narrow** one:
- 𝔮_Q := 𝔣(H̃/F)·Q·∞₁∞₂, and supp(𝔮_Q)_fin = S₀.
- S₀ ⊆ supp holds because k ≥ 1. supp ⊆ S₀ holds by the paragraph above.

**Definitions.**
- G_Q := Gal(H̃(μ_Q)/F). It is abelian, a quotient of the narrow ray class group mod 𝔮_Q.
- For λ ∈ Ĝ_Q, put L_{S₀}(s,λ) := ∏_{𝔭∉S₀}(1 − λ(Frob_𝔭)N𝔭^{−s})^{−1}. This is exactly the
  imprimitive Hecke L-function of λ mod 𝔮_Q.
- Put ℰ_λ := L_{S₀}(·,λ) for λ ≠ 1, and ℰ_1 := (s−1)L_{S₀}(s,1).
- Put a(𝔞) := Λ_F(𝔞)·1[𝔞 prime to S₀]·1[Frob_𝔞 = 1 in G_Q], and a_ℚ(n) := Σ_{N𝔞=n} a(𝔞) ≥ 0.

**Orthogonality (corrected).** For Re z > 0:

  Σ_n a_ℚ(n) n^{−1−z} = |G_Q|^{−1} Σ_λ (−L′_{S₀}/L_{S₀})(1+z, λ)
                     = (1 − z Σ_λ logDeriv ℰ_λ(1+z)) / |G_Q| / z =: F(z)/z.

The proof is the source's:
- every 𝔭 ∉ S₀ is unramified, so λ(Frob_𝔭^m) is defined;
- Σ_λ λ(g) = |G_Q|·1[g = 1] holds for g = Frob_𝔭^m;
- both sides vanish at 𝔭 ∈ S₀;
- the pole term 1/z comes only from ℰ_1.

Hence F(0) = 1/|G_Q|, and the number of characters is |G_Q| ≤ [H̃:F]·φ(Q).

**Real λ.** By F7 §1.3, which Codex confirms in item 4, every real λ factors through
G_{(q₀d)²} = Gal(H̃(μ_{(q₀d)²})/F), say λ = λ₀∘π.
- The *same* S₀ is used at both levels, and Frob_𝔭 maps to Frob_𝔭 for 𝔭 ∉ S₀. So
  L_{S₀}(s,λ) = L_{S₀}(s,λ₀) identically, and ℰ_λ = ℰ_{λ₀}.
- This is the analogue of l.118-123, and it is now a tautology: no "same prime support" lemma is
  needed.
- The λ₀ form a finite fixed set. Each ℰ_{λ₀} is entire and non-zero at s = 1. For λ₀ ≠ 1 this is
  L(1,λ₀*) ≠ 0 (recalled, classical). For λ₀ = 1 it is the residue of ζ_F. In both cases the Euler
  factors over S₀ are non-zero at 1.
- So there are r₀ > 0 and C₀ with ℰ_{λ₀} ≠ 0 and |logDeriv ℰ_{λ₀}| ≤ C₀ on |s−1| ≤ r₀. This is
  the analogue of l.150-151.

### a.2 The zero-free input applies to the S₀-omitted functions

For λ non-real, let λ* be the primitive character. Then

  L_{S₀}(s,λ) = L(s,λ*) · ∏_{𝔭∈S₀, λ* unramified at 𝔭} (1 − λ*(𝔭)N𝔭^{−s}).

- The product has finitely many factors, at most 2ω(q₀d), and they do not depend on Q.
- Each factor is entire and non-zero on σ > 0, because |λ*(𝔭)N𝔭^{−s}| = N𝔭^{−σ} < 1.
- On σ ≥ 1/2 the log-derivative of the product is at most
  c(S₀) := Σ_{𝔭∈S₀} log N𝔭/(N𝔭^{1/2} − 1), a constant.

So ℰ_λ = L_{S₀}(·,λ) has the same zeros as L(s,λ*) near s = 1, and
|logDeriv ℰ_λ| ≤ |L′/L(s,λ*)| + c(S₀).

**Zaman, JNT 162 (2016), Thm 1.1** (as recorded in F8 §1, which reads it as narrow ray class
characters mod 𝔮) applies with K = F and 𝔮 = 𝔮_Q.
- log N𝔮_Q ≤ 2A log X + O(1).
- At most one zero lies in σ ≥ 1 − c/ℒ, |t| ≤ 1, and if it exists it belongs to a real χ. Non-real
  λ are therefore zero-free on |s−1| ≤ 1/X.
- F8 §3 gives |L′/L(s,λ*)| ≪ (A log X)² there. The conductor of λ* divides 𝔮_Q, so the same ℒ
  serves.
- Adding c(S₀): |logDeriv ℰ_λ| ≤ C(A log X)² + c(S₀) ≤ X for large X.
- For real λ, use a.1 together with 1/X ≤ r₀ and C₀ ≤ X.

So the source's hypothesis `h_disc` (l.417-419) holds for every λ ∈ Ĝ_Q, uniformly in k with
Q ≤ X^{2A}.

### a.3 The rest of Newman's argument (checked against l.389-451)

- **‖F‖ ≤ 2 on ‖z‖ ≤ 1/X.** `norm_one_sub_mul_sum_div_totient_le` (l.220-229) uses only
  #characters = the denominator, with |z·c_λ| ≤ 1. Here #Ĝ_Q = |G_Q|, and |z·logDeriv ℰ_λ| ≤ 1
  holds by a.2.
- **Analyticity (l.369-384).**
  - Each ℰ_λ is entire. For λ ≠ 1 it is a nontrivial Hecke L-function times finitely many entire
    factors. ℰ_1 = (s−1)ζ_F(s) times finitely many entire factors.
  - Each ℰ_λ is non-zero on the disc.
  - P(z) is a finite sum.
- **Main term (l.433-441).**
  - ‖G(0)‖ = e^{X/4−2}/|G_Q|.
  - We need 3U|G_Q|e² < e^{X/4}. Since U ≤ X^{2A} and |G_Q| ≤ [H̃:F]·Q ≤ n_H·X^{2A}, the left side
    is ≤ 3e²n_H X^{4A}. That is below e^{X/4} for large X, with n_H fixed. **Goes through.**
- **Majorant (l.396-397 and l.447-451).**
  - For n = p^j, Σ_{N𝔞=n} Λ_F(𝔞) = Σ_{𝔭|p, f_𝔭|j} f_𝔭 log p ≤ 2 log p. So 0 ≤ a_ℚ(n) ≤ 2Λ(n).
  - Take b_F(n) := 2·1[n not prime]·Λ(n). This is twice the source's b, so it is summable at 3/4 by
    `summable_vonMangoldt_not_prime` (l.189) itself, and C_F = 2C ≤ X eventually.
  - This is simpler than F7's "degree-2 primes plus ramified primes" majorant.
- **Window step.** Suppose no prime p ≡ 1 mod Q that splits completely in H̃ has log p in
  [U, U+X²].
  - At a rational prime p in the window, a_ℚ(p) counts the degree-1 𝔭 | p, 𝔭 ∉ S₀, with
    Frob_𝔭 = 1.
  - Such a 𝔭 forces p to split completely in H̃(μ_Q), because H̃(μ_Q)/ℚ is Galois and f(𝔓|p) = 1.
    Hence p ≡ 1 mod Q and p splits in H̃, against the assumption.
  - So a_ℚ(p) = 0 ≤ b_F(p). At non-primes, a_ℚ ≤ b_F always.
  - The rest of l.443-451 is verbatim.

**(PW-H̃) follows**, with the hypotheses of F7 §1.3 plus rad(disc H̃) | q₀ stated explicitly.

### a.4 Codex's alternative via Kai, arXiv:2209.11816 (secondhand: WebFetch summary)

As summarised to me:
- **Thm 2.3.1.** For all but possibly one Hecke character ψ mod 𝔮, not necessarily primitive,
  L(s,ψ) has no zeros in σ > 1 − c_K/log(N𝔮(|t|+4)). The exception is real and has at most one
  zero β, which is real.
- **Thm 2.3.2.** For N𝔮 < exp(√log N / O_K(1)):

    Σ_{N𝔭<N, 𝔭∤𝔮} ψ(𝔭) log N𝔭 = N·1_{ψ=1} − (N^β/β)·1_{ψ=ψ_Siegel} + O_K(N e^{−√log N/O_K(1)}).

- Kai's L(s,ψ) is the imprimitive one mod 𝔮.
- **Not seen:** whether "Hecke character mod 𝔮" in Kai is narrow. That must be checked before
  citing it.

**Route via Thm 2.3.2.** Apply it with 𝔮 = 𝔮_Q at Y₂ = e^{U+W} and Y₁ = e^U, and average over
λ ∈ Ĝ_Q.
- **Range.** log N𝔮_Q ≤ 2A log W + O(1) ≪ √U/O(1), since U ≥ W.
- **Siegel term.** If ψ_Siegel ∈ Ĝ_Q, then by a.1 its L equals one of the finitely many fixed
  ℰ_{λ₀}, so β ≤ β₀ < 1 with β₀ fixed. Its contribution is O(Y₂^{β₀}) = o(Y₂/|G_Q|), because
  |G_Q| ≤ n_H W^A.
- **Error term.** O(Y₂ e^{−√W/C}) = o(Y₂/|G_Q|).
- **Degree-2 primes.** These contribute O(√Y₂).
- **Main term.** (Y₂ − Y₁)/|G_Q| ≥ Y₂/(2|G_Q|).
- So a degree-1 𝔭 with Frob_𝔭 = 1 and log N𝔭 ∈ [U, U+W] exists, which gives p as in a.3.

**Is it cleaner?**
- **On paper, yes.** It is about ten lines, with no contour integral and no L′/L disc bound.
  Thm 2.3.1 is also a drop-in alternative to Zaman: it is stated for imprimitive characters with no
  restriction to |t| ≤ 1.
- **For the port, no.** It replaces the source's Newman proof (Primes l.389-451) with a prime ideal
  theorem in progressions over F, which neither the source nor Mathlib has.
- **Recommendation.**
  - Keep a.1-a.3 as the proof that follows the source.
  - Cite Kai Thm 2.3.2 as an independent cross-check, after the verbatim statement and the narrow
    convention are checked.
  - Zaman (F8) and Kai Thm 2.3.1 are interchangeable as the a.2 input.

---

## (b) F1: the size of q₁ and the IntegralVacuum statements

### b.1 The false bound and what it was used for

F1 l.107 says "q₁ ≤ log b (from log b ≥ 10¹² log x and q₁ ≪ x^{11} log x)". This is false. By F7
l.47, log b ∈ [x^ε, x^ε + 1], while q₁ ≍ x^{11} log x. The true facts are:

  log q₁ = 11 log x + O(log log x),  log b ≥ x^ε,  so log q₁ = o(log b), i.e. q₁ ≤ b^{o(1)}.

The bound was used in three places (F1 l.106-111).
1. **h ≤ b.**
   - Source (ShortVectors l.726-746): h ≤ q₁(1 + q₁·f·(d^j·q₁·2^{q₀})²) + 2d^j, closed by
     `le_of_hasLogBound` (l.746). That is a comparison of logarithmic sizes, not q₁ ≤ log b.
   - d^j ≤ b^{1/100} (l.705-718) needs only (q₀ + 3s + 10)·d ≤ log b/100. Here s ≈ 11 log₂ x
     (F7 l.45), so this holds.
   - Extension: log h_(a) ≤ log q₀′ + 2J log d + 9 log q′ + log c(E_fix) + O(1).
   - J = clog₂ q′ + J₀ + O(1) with J₀ fixed, so 2J log d ≤ log b/50 + O(1).
   - Hence log h ≤ log b/50 + O(log x) < log b. **Holds.**
2. **L = m₀q₁ ≤ b.** log L = O(log x) = o(log b). **Holds.**
3. **Coin threshold (ShortVectors l.794).**
   - The threshold is L·h + ⌈6fb⌉(L + h) ≤ M, with f ≤ n_H·q₁ = b^{o(1)} (see b.2) and
     M ≥ b^{20} (level primes in [b^{10}, b^{11}], l.782-783).
   - The left side is ≤ b^{1+o(1)} + 7b^{1+o(1)}·2b^{1+o(1)} ≤ b^{2.1} ≤ M. **Holds.**

**Replacement for F1 l.106-108:** "With d^J ≤ b^{1/100}·d^{J₀+O(1)} and log q₁ = O(log x) = o(log b)
(log b ≥ x^ε), we get log h ≤ log b/50 + O(log x) < log b, so h ≤ b. The constants c(E_fix), m₀, q₀′,
N and |γ| go under `constantBound`." In l.110-111, replace "L = m₀q₁ ≤ b … f ≤ c·q₁ ≤ b^{0.01}" with
"L = m₀q₁ = b^{o(1)} and f ≤ n_H q₁ = b^{o(1)}". **Nothing breaks.**

### b.2 IntegralVacuum with base length L (source l.130-276 read)

Let 𝒰_L be the multiplicity-one base frame: 𝒰^{(q₀′)} in form (a), with L = m₀q₁, or 𝒰 in form (b),
with L = m₀q′.
- It satisfies `IsTightFrame 𝒰_L 1 L`.
- Its `finiteImage_mem` part, 𝒰 ⊂ 𝔞₀, is F1 l.100. It is needed because
  `exists_isResolutionProduct_of_isTightFrame` uses `hw.finiteImage_mem` (TightFrames l.902).

For u ∈ 𝒰_L, put

  coord_u(y) := −Tr_{E/K}(y·ū)/L ∈ K.

This replaces `zetaCoord`, l.104-105. h_coord (l.175-178) uses only `coe_trace_eq_sum`. I did not
re-check that lemma for the new E.

**IsThetaProduct_L V C Ω e F** (replaces l.135-156):
- `mem_finitePart`: F ∈ V.finitePart.
- `theta_translate`: for every γ,
  V.θ(ϱ(finVec(finiteImage γ))F) = ∏_{u∈𝒰_L} ∏_j twistedTranslate_C(1, coord_u(γ_j)·Ω, θ_C)(0)^L.
- `jetSeries_translate`: for every γ and c,
  V.jetSeries c (ϱ(…)F) = ∏_{u,j} (taylorAtZero(twistedTranslate_C(1, coord_u(γ_j)Ω, θ_C))).subst(ℓ_{u,j})^L,
  where ℓ_{u,j} := linearSeries(y ↦ [y.2 = j]·(Ω/L/areaScale)·c·conj Φ_{y.1}(u)).
- `norm_le_one`: integral values at every p.
- `isThetaFunction`: for star(L·e)·𝔞₀ⁿ.

**Construction** (replaces l.168-173). Apply `exists_isResolutionProduct_of_isTightFrame` with:
- δ := L·e ∈ 𝒪_K, so N = (Le)²;
- the frame (𝒰_L.mul_left L).repeat_vectors, of length L² with multiplicity one;
- the monomial (1,0,0) of degree 1;
- a := Ω·e ∈ C.Λ.

The area hypothesis (TightFrames l.864) is |a|²/N·M·√d/2 = |Ω|²e²/(L²e²)·L²·√d/2 = |Ω|²√d/2. This is
the source's `h_area`, unchanged. The scale is b = a/δ̄ = Ω/L, so `resolutionShift` (l.650-651) is
Ω·coord_u(γ_j). This replaces h_scale (l.174). θ_C(0) = 1 still gives `theta_eq_one` at γ = 0.

**Torsion count** (replaces l.199-208 and l.212-276).
- `exists_smul_vacElem_eq_sum` gives card Γ = (L²)^{f·n}.
- In rank one, a value of F is a product of |𝒰_L|·L = L² torsion values of θ at points of KΩ₀.
  Each is ≤ e^M, by `exists_norm_gal_torsion_value_le`, l.61, whose M depends only on P.
- The source's `sq_q₁_pow_card_infinitePlace_le` (l.214-223) used f ≤ q₁ via `numInfPlaces_E`. It
  is replaced by f = [E:ℚ]/2 ≤ n_H·q₁, since [E:ℚ] ≤ [H̃:ℚ]·2φ(q₁).
- So (L²)^f = e^{2f log L} ≤ e^{2n_H q₁ L} ≤ e^{2n_H m₀ q₁²}.
- The values contribute e^{⌈M⌉L²} ≤ e^{⌈M⌉m₀² q₁²}.
- Total: **exp(C′q₁²), with C′ = ⌈M⌉m₀² + 2n_H m₀**, independent of s. The bound for form (b) is
  the same, since L ≤ m₀q₁.

The ∃C ∀s shape of l.228 and `vacuumBoundConst` survive. Consumers of `zetaLinearSeries`, the
jet maps at l.300 and later, were not re-read here. F1 §4 read them to l.580.

### b.3 Repetition precedes pair replacements (source lines read)

The source shows why the order matters.
- `exists_isTightFrame_factor_eq_add` (ShortVectors l.467-498) first builds base ⊕ orbits as one
  multiplicity-one frame (l.448-458, `sumElim` + `join_family`). It then applies `replace_pairs`
  once.
- `replace_pairs` (l.93-101) *requires* `IsTightFrame w 1 M`, and adds the cross-term integer t
  exactly once (l.99). That is how h = q₁(1+Σν) + t arises (l.441-443).

In form (a), the q₀′-repetition must therefore be applied to 𝒰 itself, by `mul_left q₀′` then
`repeat_vectors` (pattern of StandardDataProducts l.224, TightFrames l.147), *before* the orbits are
built and the pairs replaced.
- If the order is reversed, repeating the finished h_(b)-frame q₀′ times gives length
  q₀′·h_(b) ≡ 0 mod q₀′. Coprimality then fails at exactly the primes p | q₀′ that form (a) was
  meant to fix.
- With the right order, h = m₀q₁X + Tr(β̄^Jγ), and the trace term occurs once. **Confirmed.**

Two parts are not read in this session: `isTightFrame_orbit` and `orbit` (ShortVectors before
l.436), both taken from F1.

Not in my scope, since I may edit only this file: Codex's "delete 'the ζ fallback is restored' from
PAPER.md".

---

## (c) F5: the mean-square claim, restated

**Replacement for F5 l.101-102:**

> **Claim.** Let 𝒟(X) := {d prime : X^{0.6} < d ≤ X, d ≡ 7 mod 8}. Uniformly in u ∈ [1/T, 1]:
> Σ_{d∈𝒟(X)} |θ_d(u)|² ≪_{η,ε,F,Θ} X^{1+2η+O(ε)}.

Why this range:
- Route B (F5 l.129-154) uses (2/d) = 1, which needs d ≡ ±1 mod 8, so d ≡ 7 mod 8 given d ≡ 3 mod 4.
- It also uses k ≤ N₀^{1/2} ≤ (C_ΘX)^{(1+η)/2} < X^{0.6} < d, so that (k²/d) = 1 identically. That
  needs d > X^{0.6}.
- So Route B proves exactly this range. Route A (Cor 2) covers a larger range, which is harmless.
- The exponent 2η is what both routes give (l.127, l.154). The old "3η + 4ε" was weaker and
  inconsistent with them.

**The uses, re-checked.**
- *Count step 1 (l.162).* This is Cauchy–Schwarz over d ∈ 𝒟(X):
  Σ_{𝒟(X)} |θ_d(u)| ≤ (#𝒟(X)·X^{1+2η+O(ε)})^{1/2} ≤ X^{1+η+O(ε)}. Same range.
- *Steps 2-3.* These are pointwise in d, so they are summed over 𝒟(X).
- *Step 4 (l.167-170).*
  - The d ≤ X^{0.6} are counted as bad trivially, and the bad d ∈ 𝒟(X) come from J_d. So
    #bad(X) ≤ X^{0.6} + |Θ|·X^{1−2δ+η+O(ε)} log X ≪ X^{1−δ}. Unchanged.
  - The criterion's class is d ≡ q₀/2 − 1 mod q₀ with 16 | q₀, so d ≡ 7 mod 8 automatically. Every
    d the criterion sums over lies in 𝒟(X) or is ≤ X^{0.6}.
  - The divergence-minus-convergent-bad argument (l.174-178) is unaffected.
- *Truncation (l.104-107).* The tail bound is per d, so summing over 𝒟(X) gives O(1).
- *Route A text (l.118).* Replace "∑_d" with "∑_{d∈𝒟(X)}". By positivity it is still bounded by the
  sum over S(X).

---

## (d) Theorem A: exact replacement sentences (grh/paper/THEOREM-A.md)

**d1. The narrow ray class tower.** DR's 𝒢_𝔣 is the narrow group (recalled from DR §0, not re-read).
E_k is CM, hence ramified at every real place of F.

- **Replace l.155-156 with:** "Let 𝒢_𝔣 := lim_j Cl⁺_F(𝔣p^j) be the *narrow* ray class group mod
  𝔣p^∞, with the moduli 𝔣p^j·∞₁⋯∞_{r_F} including every real place. The Artin map identifies it
  with the Galois group of the maximal abelian extension of F unramified outside the primes above
  𝔣p, with ramification allowed at every real place."
- **Replace the sentence at l.274-275 with:** "Every E_k is CM, so it is ramified at all real places
  of F, and it lies in the narrow ray class field of F of modulus 𝔣2^j·∞₁⋯∞_{r_F} for some j. Hence
  G_∞ is a quotient of 𝒢_𝔣."

**d2. "T-units" means ≡ 1 at T.**

- **Replace l.46-47 ("For every such extension H, … gives integrality.") with:** "For every such
  extension H, it also makes the group O_H^{×,T} := {u ∈ O_H^× : u ≡ 1 mod 𝔔 for every prime 𝔔 of H
  above T} torsion-free. A root of unity ζ ≠ 1 with ζ ≡ 1 mod 𝔔 has order a power of the residue
  characteristic of 𝔔, and q₁ ≠ q₂. That torsion-freeness is the hypothesis under which [GP, (2.4)]
  gives integrality. (This is not the group of units of O_H[1/T], which contains μ(H).)"
- **In (Int), l.176,** replace "the T-units of H are torsion-free" with "O_H^{×,T} (units ≡ 1 modulo
  every prime above T) is torsion-free".
- **In §6, l.416,** replace "The T-units of E are torsion-free by (T1)" with "O_E^{×,T} is
  torsion-free by (T1)".

**d3. GP Prop 7.17 is unused.** It is not used: §5(e) proves H¹_tors ⊆ e_m-part directly, at
l.373-374. The quadratic projection and smoothing (§5(e)-(f)) use only Thm 7.16. Codex agrees.

- **Replace the parenthesis at l.374-375 with:** "(GP also state this as [GP, Prop 7.17(2)]. We do
  not use that proposition.)"
- **Reference [GP], l.557:** replace "Used, with arXiv v1 numbering: Thm 7.16, Prop 7.17(2), §2
  (2.2)–(2.4)." with "Used, with arXiv v1 numbering: Thm 7.16 and §2 (2.2)–(2.4). Prop 7.17(2) is
  mentioned in §5(e) for comparison only."
- **l.494:** replace "the GP Prop 7.17(2) hypotheses," with "the GP Prop 7.17(2) hypotheses (the
  proposition is no longer used),".

Codex's further (I) items, citing Hecke's functional equation and the fixed-field prime ideal
theorem used in zero detection, are outside items (a)-(d) and are not addressed here.

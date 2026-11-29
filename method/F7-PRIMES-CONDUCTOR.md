# F7: the prime-window theorem and the δ-site of `conductor_mem_differentIdeal`

Paper check against lsernau/grh-lean at commit 72fead102f66 (read-only, `gh api`), 2026-11-28.
E = H̃·K(ζ_{q₁}), H̃/F abelian, F real quadratic, K = ℚ(√−d). Nothing is Lean-checked.
Notation clash: in `Lib/Analytic/Primes.lean`, `M` means q₀d. Here M_ab is the maximal abelian
subfield of H̃, and Q = (q₀d)^k.

## Verdict

- **Item 1 (prime windows): REDUCED, no gap.** The modulus is in the polylog range, with
  Q ≤ (log p)^{n+7} and n fixed. The source's own device ports to H̃: Newman's contour argument,
  plus "real characters come from the fixed modulus (q₀d)²". So no Siegel zero, Deuring–Heilbronn or
  Stark input is needed. One piece is left open: **the Hecke-character version of
  `eventually_norm_logDeriv_entireL_le_near_one` over the fixed field F**. That is a zero-free disc
  of radius 1/X about s = 1, together with |L′/L| ≤ X, for every finite-order λ on
  Gal(H̃(μ_Q)/F) with Q ≤ X^{2A}. It is classical (the standard zero-free region for Hecke
  L-functions of a fixed field, conductor-uniform), but I did not check it against a source.
- **Item 2 (δq₁d ∈ 𝔇_E): CLOSED on paper.** All 7 unchecked uses accept the fixed factor δ, with
  large room. The count is wrong in F2F3: the name occurs 11 times, but one occurrence is the
  definition (PrimeDecomposition l.278). So there are **10 uses: 3 already checked and 7 checked
  here**, not 8.

## Item 1

### 1.1 What the original does over ℚ (verified, source lines)

- **The theorem.** `New.exists_prime_modEq_one_log_mem` (Lib/Analytic/Primes l.389-391). For
  4 | M′ and fixed A, the following holds for all large W. For every 1 < k with M′^k ≤ W^A and every
  U ∈ [W, W^A], there is a prime p ≡ 1 mod M′^k with log p ∈ [U, U+W].
  - It is proved from scratch, by Newman's method on the disc |z| = 1/X, with W = X²
    (l.392-451).
  - Its only analytic input is `eventually_norm_logDeriv_entireL_le_near_one` (l.138-172). That
    lemma gives entireL χ ≠ 0 and |logDeriv| ≤ X on |s−1| ≤ 1/X, for all χ mod M′^k with
    M′^k ≤ X^A.
  - The docstring cites Montgomery–Vaughan Cor. 11.19 as the known result (l.22-25). The proof does
    not use Siegel–Walfisz.
- **How it avoids exceptional zeros.** `factorsThrough_sq_of_sq_eq_one` (l.87-108): every unit
  ≡ 1 mod M′² is a square mod M′^k, so a real χ mod M′^k factors through M′². Then
  `exists_regularL_eq_of_sq_eq_one` (l.113-131) shows the two L-functions are equal, because the
  moduli have the same prime factors. Lines 150-151 then take one fixed lower bound for each of the
  finitely many χ₀ mod M′². So no Siegel-type ineffectivity arises.
- **Call site.** `eventually_exists_data` (Existence l.911) applies it with M′ = q₀d and A = n+7.
  `exists_isAdmissibleData` (l.858-867) uses it only at **k = 2(s+6)**, because
  q₂² = (q₀d)^{2(s+6)} (FieldsAndPlaces l.175). It is used only in windows U ∈ [L, 24mL].
- **k grows with x.** By `two_pow_eq` (l.559), 2^s = m^22, and m ≈ √x, so s ≈ 11 log₂ x. Hence
  **Q = q₂² ≈ x^{22 log₂(q₀d)}**, a fixed power of x.
- **Window size.** W = x^{ε/6} and L = log b ∈ [x^ε, x^ε+1]. The checks are `h_modulus` (l.862) and
  `q₂_sq_le` with 99q₀d·y ≤ n log W (l.636, l.651). They give Q ≤ W^{n+7} ≤ (log p)^{n+7}, where
  n > 594q₀d/ε depends only on (q₀, d, ε).
- **The window is long, not short.** Its multiplicative width is e^W. Only one prime is needed.
- **Effectiveness is not needed.** The theorem is `∀ᶠ W`, and Data is used only through `∀ᶠ x`
  (l.898-912). So existence for large x is enough. I take "`grh` is qualitative" from RB1G §1.1;
  I did not re-read OneSidedBound.

### 1.2 The coordinator's hints, settled

1. **"x ≥ exp(exp(Q)), so one fixed field suffices": false.** Q ≈ x^{22 log₂(q₀d)} (above), so Q
   grows with x and the field H̃(μ_Q) changes with x. Uniformity in Q is required, exactly as in
   the source, which needs it uniformly in k.
2. **Effective x₀(Q) is not needed.** Only an eventual statement in W, with A fixed, is used
   (Existence l.911).
3. **Siegel-zero device: the M′² trick, and it ports.** Proof below. It needs (★)
   cond(M_ab) | q₀ (R6/R7).

### 1.3 The exact statement the extension needs

**(PW-H̃).** Fix q₀d with 4 | q₀d, A ∈ ℕ, and the Galois field H̃ ⊇ F with H̃/F abelian and (★).
Then for all large W the following holds. For every k > 1 with (q₀d)^k ≤ W^A and every
U ∈ [W, W^A], there is a prime p ≡ 1 mod (q₀d)^k that splits completely in H̃ and has
log p ∈ [U, U+W].

p₀, p₁ and N all come from this one statement (RB1G §2, R7 D4). The modulus range is the
source's own: Q ≤ W^A ≤ (log p)^A.

**Proof route (paper).** Run Newman's method over F, with G_Q = Gal(H̃(μ_Q)/F). This group is
abelian, since both H̃/F and F(μ_Q)/F are abelian. Let a(𝔞) = Λ_F(𝔞)·[Frob_𝔞 = 1 in G_Q]. Then
the following hold.

- **Orthogonality.** Σ a(𝔞)N𝔞^{−s} = |G_Q|^{−1} Σ_λ (−L′/L)(s, λ), with |G_Q| ≤ [H̃:F]·φ(Q).
- **Main term at 0.** e^{X/4−2}/|G_Q| still beats 3U, since |G_Q| ≤ n_H X^{2A}.
- **Majorant b.** b is Λ_F on prime-ideal powers and on primes of degree 2, together with the
  finitely many ramified primes. Its series converges absolutely at 3/4, because degree-2 primes
  give Σ 2 log p / p^{3/2}. This is the analogue of `summable_vonMangoldt_not_prime`.
- **From ideals back to rational primes.** A degree-1 prime 𝔭 | p with Frob_𝔭 = 1 in G_Q means p
  splits completely in H̃(μ_Q), because H̃(μ_Q)/ℚ is Galois. So p ≡ 1 mod Q, and p splits completely
  in H̃.
- **Real characters form a fixed finite set (the M′² lemma, generalised).**
  - Put G = Gal(H̃/ℚ), A₂ = (ℤ/(q₀d)²)ˣ and C = Gal(H̃∩ℚ(μ_{(q₀d)²})/ℚ). Then
    Π = Gal(H̃(μ_{(q₀d)²})/ℚ) = G ×_C A₂.
  - Its commutator is [G,G]×1, since C is abelian. So the maximal abelian subfield of
    H̃(μ_{(q₀d)²}) is M_ab(μ_{(q₀d)²}).
  - By (★), cond(M_ab) | q₀ | (q₀d)², so that subfield equals ℚ(μ_{(q₀d)²}).
  - Hence Gal(H̃(μ_Q)/H̃(μ_{(q₀d)²})) ≅ {u ≡ 1 mod (q₀d)²} ⊂ (ℤ/Q)ˣ.
  - By l.87-108, each such u is v², with v ≡ 1 mod (q₀d)²/2, hence v ≡ 1 mod q₀. That v lies in
    Gal(H̃(μ_Q)/H̃(μ_{q₀})), which is the same kind of isomorphism, again by (★).
  - So every real λ of G_Q is trivial on that subgroup and factors through G_{(q₀d)²}.
  - The two L-functions are equal, because the prime supports agree and ramification in H̃ lies
    over q₀ by (A0). This is l.118-123 verbatim.
- **Remaining analytic input (open).** For non-real λ there is a uniform region
  σ ≥ 1 − c_F/log(N𝔣_λ(|t|+3)) with no exceptional zero. The standard partial-fraction bound then
  gives |L′/L| ≪ (A log X)² ≤ X on |s−1| ≤ 1/X, because 1/X ≪ c_F/(2A log X). For the finitely many
  real λ, take one fixed disc each, as at l.150. I have not checked this input against a source.
  The source's own Dirichlet version, Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion, I did not
  read.

**Lagarias–Odlyzko does not suffice (agrees with R7 D5).** Take L = H̃(μ_Q), so n_L ≍ φ(Q) ≈ x^c.
Their range needs log p ≫ n_L(log d_L)² ≈ x^{3c}, but log p ≈ x^ε with c ≫ ε. It fails.

### 1.4 Published results (recalled versus verified)

- **Verified by web search; the AMS page itself returned 403.** L. J. Goldstein, *A generalization
  of the Siegel–Walfisz theorem*, Trans. AMS 149 (1970) 417–429, DOI
  10.1090/S0002-9947-1970-0274416-6. Its one-sentence abstract, as reported by the search: the
  uniform PNT for progressions is generalised to Hecke L-series. **Not verified:** the exact
  hypotheses, namely the modulus range (I recall N𝔣 ≤ (log x)^N over a fixed field) and the
  ineffective constant.
- **Verified that it exists and is polylog-uniform, through W. Kai, arXiv:2209.11816, abstract
  only.** "Mitsui's prime number theorem" is the number-field analogue of Siegel–Walfisz, with
  N(𝔮) up to a power of log X. Kai refines it to e^{√log X}. **Recalled only:** T. Mitsui,
  *Generalized prime number theorem*, Japan. J. Math. 26 (1956). The title "Mitsui 1968, On the
  prime ideal theorem, J. Math. Soc. Japan 20" is in R5/R7; I could not confirm that it is the right
  paper, so do not cite it.
- **Recalled only:** Fogels, Acta Arith. 7 (1962), and Lagarias–Montgomery–Odlyzko, Invent. Math. 54
  (1979). Either is a candidate source for the conductor-uniform Hecke zero-free region of 1.3.
- **Recommendation.** Cite Goldstein/Mitsui as "classical". The proof itself needs only the
  zero-free region plus the M′² lemma above, which is what the source does over ℚ.

## Item 2: δq₁d ∈ 𝔇_E at the 7 unchecked uses

The generic lemmas take any N with N ∈ 𝔇_E, and their constants are **linear in N**:

- cuspConst = 8fn·rd + 48n⁶f²N + 1 (Cuspidality l.81);
- shortBasisConst = 6N(f·#n)² (FirstMinimumShortBases l.845, ClassCount l.50).

Replacing N by δq₁d multiplies the N-term by δ. Here log δ ≤ constantBound ≤ 10⁻¹² log log b
(F2F3 §0), so δ is negligible against every bound below.

| Site | Use | Verdict |
|---|---|---|
| PrimeDecomposition l.671 `natCast_notMem_sq` | valuative: w² ∋ p ⇒ w ∣ 𝔇 ∋ q₁d ⇒ p ∣ q₁d | **fits**: p ∣ δq₁d ⇔ p ∣ q₁d, since rad δ ∣ q₀ ∣ q₁. Hypothesis `¬p ∣ q₁d` unchanged. (File is rewritten under R8 anyway.) |
| DeepLevelVanishing l.325 | cusp estimate; needs M·cuspConst(E,n,c)² ≤ β (field l.138, proved l.732 by `le_of_hasLogBound`) | **fits**: β = √M^{⌈x⌉} ≥ b^{10x}; the δ factor adds 2 log δ to a logarithm of size O(log b) |
| ExchangeData l.198 `shortRows` | definition; passes membership only | **fits** (no size). Must use the same N as FirstFactors l.292/409 |
| FirstFactors l.292 | `.choose_spec.left`, integrality of g⁻¹Yᵀ | **fits** (valuative, no size) |
| FirstFactors l.409 | ‖ψ(Y)‖ ≤ shortBasisConst ≤ M⁴ (l.410, `le_of_hasLogBound`) | **fits**: 6δq₁d(f·#n)² = poly(x)·δ ≪ b^{80} ≤ M⁴. Literal `P.q₁ D.towerExp * P.d` at l.408 must be edited |
| Size/Estimates l.275 `card_stdClasses_le` | c = 1+2(6q₁d(fr)²)³; needs 4fr²·log c ≤ x^{29} (l.278) | **fits**: δ adds 3 log δ to log c = O(log x); 4fr² is a fixed power of x below x^{29} |
| ShortColumns l.994 `span_isShort_eq_top` | 4^f(6q₁d(fk)²)^{6(kf+fa)} ≤ exp(f·a·(log b)³) (l.991) | **fits**: base log O(log x)+log δ against (log b)³/6, with log b = x^ε. Literal `D.q₁ * P.d` at l.987 must be edited |

**Bookkeeping.**

- `le_of_hasLogBound` needs a log bound for δ: add log δ to `constantBound`, as F2F3 §0 already
  says.
- Rather than editing each literal, one can pass N := δ·q₁d as a new Data field, say
  `differentNat`. Do not redefine `cyclotomicConductor`. R5 relies on its value being q₁d through
  `hasLogBound` and C1, although both would survive a constant factor.

## Read in full
- Lib/Analytic/Primes.lean (453 lines)
- Existence l.270-360, l.420-590, l.600-925
- F2F3-SIEVE-MARGINS, R7-REDUCTION-DATA, R5-UNLISTED-USES, R2-CHECK, RB1G-DELTA-N
- the context of each `conductor_mem_differentIdeal` site:
  - PrimeDecomposition l.262-300 and l.630-680
  - DeepLevelVanishing l.120-145, l.290-335 and l.700-768
  - ExchangeData l.185-205
  - FirstFactors l.270-300 and l.395-425
  - Estimates l.255-300
  - ShortColumns l.960-1017

## Skimmed (grep or a few lines)
- FieldsAndPlaces (`q₂`, l.171-188)
- Cuspidality (`cuspConst` l.76-90, plus signatures)
- FirstMinimumShortBases (signatures, `shortBasisConst`)
- ClassCount (signatures)
- web: the Goldstein bibliographic record via search, and the abstract of Kai's arXiv:2209.11816

## Not read
- Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion
- OneSidedBound (`grh`)
- `le_of_hasLogBound` instances
- the bodies of `exists_short_basis` and `norm_le_of_firstMinimum_lt`
- any Goldstein or Mitsui text

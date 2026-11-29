# R5: the unlisted uses of E ⊂ ℚ(μ_{q₁d}), checked against E′ = H̃·K(ζ_{q₁}) (2026-11-28)

**Verdict: PORT WITH CHANGES. Nothing BREAKS.** There are six changes, C1-C6 below. One of them settles an
open audit item: the level primes p₀ and p₁ **must** split completely in H̃ (C3). The suspected break in
`LocalLoss/Basic.lean` (no case for primes ramified in H) is **not** a break. Those primes divide q₀, so they
land in the `ℓ ∣ q₁` branch, and that branch uses only K = ℚ(√−d).

Standing assumption (A0): `grh` picks q₀ after χ. So every prime of cond(χ)·disc(F) divides q₀. H̃ is
the Galois closure of the field cut out by χ, so it ramifies only above those primes. Hence
**rad disc(E′) | q₁d = `D.cyclotomicConductor`**, and `cyclotomicConductor` keeps its value and its
size bounds (`hasLogBound`) unchanged.

Method: read-only `gh api` raw reads of all 57 files of `grh/src/New/Congruences` (34.8k lines), plus
`Lib/Cyclotomic/OddSha.lean` and `Lib/ClassField/Global/ExistenceTheorem.lean`. Full proof bodies of
the five sites and their consumers (`LocalLoss/CrystallineDefect.lean` l.120-301, 480-590; `OddSha`
l.83-289). The file is `grh/src/New/Congruences/LocalLoss/Basic.lean`.

## Per-site results

### 1. `FirstOrder/DenominatorBound.lean` l.74-80 (`exists_isUnit_cyclotomicChar_pow_sub_one`)
- (i) **Fact used.** γ is in an inertia group of G_ℚ at ℓ, with ℓ > halfGap² ≥ q₁d. Then
  `cyclotomicCharMod_eq_one_of_mem_inertiaGroup` makes γ trivial on μ_{q₁d}. `algebraMap_mem_cycloField`
  then gives E ⊂ ℚ(μ_{q₁d}), so γ fixes E. What is really needed: *inertia at ℓ fixes E*.
- (ii) **Holds for E′?** The cyclotomic route does not, because E′ ⊄ ℚ(μ_N). The conclusion does hold:
  by (A0), ℓ ∤ q₁d means ℓ is unramified in E′, so every inertia group at ℓ acts trivially on E′.
- (iii) **Change C1.** New lemma: "ℓ ∤ q₁d ⇒ for every place A | ℓ of Ω, I_A fixes E′".
  - Proof: E′/ℚ is Galois and unramified at ℓ, so the inertia subgroup of Gal(E′/ℚ) is trivial, and
    I_A restricts into it.
  - Size cost: **none**. The hypothesis `cyclotomicConductor ≤ halfGap²` is unchanged.
  - Lean cost: medium (Mathlib inertia vs ramification index; "rad disc(H̃) | q₀" as a data field).
    The choice of γ (`exists_inertia_cyclotomicChar_eq`) is in G_ℚ and is untouched.

### 2. `DenominatorBound.lean` l.352-359 and `TrianglePrimes.lean` l.645 (one chain)
- (i) **Fact used.** l.352 only checks the size `q₁d + rankDiff < halfGap`. l.359 passes
  `D.algebraMap_mem_cycloField` as `hE` to `exists_isPrimeTriangle`.
  - Inside that proof, `hE` is used **once**, at l.660, as `exists_detecting_points_mem_ker hE`.
    `hN : N + t < y` gives `t + 2 ≤ y` and `N ≤ y`.
  - The real content is `OddSha.exists_detecting_points_cocycles` (l.182-255). It puts
    K = ℚ(μ_M), M = N·l². Then:
    - (a) E ⊂ ℚ(μ_N) ⊂ K, so G_K ⊂ G_E (`r`, l.202);
    - (b) G_K is the kernel of cyc mod M on G_E, so there are at most φ(M) cosets;
    - (c) `exists_detecting_points_hom` holds for K, and **is general**: any totally complex K
      (ExistenceTheorem l.957);
    - (d) a class-number bound h(K)·[idèles : M-th powers] ≤ 2^{M³+5M²+M}, from |disc ℚ(μ_M)| ≤ 2^{M²}.
      This gives #s ≤ φ(M) + M³ + 5M² + M ≤ M⁴ ≤ y^20.
- (ii) **Holds for E′?** (a) fails as stated. (b)-(c) hold once K is replaced by K′ = E′(μ_M) = H̃(μ_M).
  That equality holds because q₁d | M and √−d ∈ ℚ(μ_d). (d) needs a new bound.
- (iii) **Change C2.** Generalise `exists_detecting_points_cocycles` to the hypothesis "E ⊂ H̃(μ_N)
  with H̃ fixed and Galois over ℚ", using K′ = H̃(μ_M).
  - G_{K′} = ker(cyc mod M) ∩ G_{H̃} ⊂ G_{E′}, so there are still at most φ(M) coset representatives.
  - `tateTwist_smul_eq_self_of_nsmul_eq_zero` needs only cyc mod M trivial.
  - Bound: n = [K′:ℚ] ≤ n_H·M and rd(K′) ≤ rd(H̃)·M. Then log₂(h(K′)·index) ≤ C_H·M³, with
    C_H ≈ 4n_H² + log₂ rd(H̃).
  - **Size cost:** the y^20 exponent survives provided M ≥ C_H + 1. That follows from
    **q₀ ≥ C_H(H̃)**, which is free because q₀ is chosen after χ. So the downstream `y^22·h` in
    `IsPrimeTriangle` (TrianglePrimes l.693-699) is unchanged.
  - Lean cost: medium-hard. Mathlib has no discriminant bound for a compositum. Two routes: the
    divisibility disc(K′) | disc(H̃)^{[K′:H̃]}·disc(ℚ(μ_M))^{[K′:ℚ(μ_M)]}, or a different-based
    root-discriminant bound.

### 3. `LocalLoss/Basic.lean` l.148-163 (`fixes_emb_of_fixes_rootsOfUnity`)
- (i) **Fact used.** e : E → ℚ̄_ℓ extends to ψ on ℚ(μ_{q₁d}), which ζ_{q₁d} generates (power basis).
  So any g ∈ G_{ℚ_ℓ} fixing μ_{q₁d} fixes e(E).
- (ii) **Holds for E′?** **False as stated.** A g ∈ G_{ℚ_ℓ} that fixes μ_{q₁d} but acts nontrivially on
  the H̃-part of the completion is a counterexample, for example a Frobenius when ℓ is inert in H̃
  over ℚ(ζ)∩H̃. The lemma has exactly two consumers (CrystallineDefect), and they need different things:
  - **(3a) l.236-238, `h_un`.** If ℓ ∤ q₁d, inertia fixes e(E), so the Kummer chart is unramified.
    By (A0) this is C1 again: true, same proof, size cost none.
  - **(3b) l.294-301, `mem_range_of_modEq_one`.** If ℓ ≡ 1 mod q₁d, *all* of G_ℓ fixes e(E): the
    completion group is the whole of G_ℓ. It is applied at **ℓ = D.levelPrime n** (l.513, l.586,
    tame case). There `h_emb` says every g ∈ G_{p_n} reads the same complex embedding, and
    `hasCupExponent_of_isTameType` takes the range hypothesis. For E′ this holds iff p_n splits
    completely in H̃.
- (iii) **Change C3.** Add the hypothesis "p₀ and p₁ split completely in H̃" to the data, next to
  `levelPrime_modEq_one`.
  - Proof: the decomposition group at p_n in Gal(E′/ℚ) is trivial, so G_{p_n} fixes e(E′).
  - The same hypothesis is consumed silently in three more places, each needing a degree-1 place of
    E′ above p_n:
    - `DenominatorBound` l.102-111 (a chosen place with `v.q = D.levelPrime i`);
    - `GaloisRepresentations/AttachedRepresentations` l.243-248;
    - `RowsAndColumnsFromLabels` l.367 (q₂² | #residue field − 1).
  - **This settles the audit's C3 question ("whether they must split"): they must.** (Allowing
    residue degree f > 1 would mean re-proving the tame cup-exponent bound; not worth it.)
  - **Cost: in `Reduction/Data/Existence.lean` l.288-343.** Siegel-Walfisz mod q₂² becomes a
    prime-ideal theorem in progressions for the fixed field H̃ (Mitsui 1968; Goldstein 1970): primes p
    that split completely in H̃(μ_{q₂²}), with modulus ≤ (log x)^A. The shape is the same and the
    constants are ineffective, as SW already is. **Size cost:** none asymptotically; the constants depend
    on H̃. This is classical on paper, but new analytic input for Lean.

### 4. `LocalLoss/Basic.lean` l.279-288 (`cmSign_eq_of_mem_bPlaces`) and its siblings l.167-277
The lemma splits into two branches, "ℓ ∣ q₁" and "ℓ = d".

- **Branch ℓ ∣ q₁ (l.294-321).**
  - (i) Fact used: opposite CM signs mean g g′⁻¹ sends √−d to −√−d, hence x = (1+√−d)/2 to 1 − x.
    Since ℓ | x(1−x) = (d+1)/4 (`dvd_d_add_one_div_four_of_dvd_q₁`), ultrametricity gives a
    contradiction. **No ζ is used.** It needs only K ⊂ E, the CM type induced from K
    (`map_sqrtNegDInE_eq_cmSign_mul`, confirmed in EXTENSION-STAGE1), and d ≡ q₀/2 − 1 (mod q₀).
  - (ii) Holds for E′, for **every ℓ | q₀**: for odd ℓ | q₀, ℓ | d+1, and 8 | d+1.
  - **Primes ramified in H̃ divide q₀ by (A0), so they fall into this branch. There is no missing case.**
  - (iii) No change. q₁ has the same prime support as q₀, and enlarging q₀ keeps the congruence for d.
- **Branch ℓ = d (l.322-339), plus `placeClass_eq_cmSign_mul_pow` (l.196-243) and
  `notMem_bPlaces_of_short_arc` (l.252-277).**
  - (i) Fact used: Φ ≅ (ℤ/q₁)ˣ (`placeMulEquiv`, `phi_mul`, `galOfPlace_zeta`). The ratio y of two
    places acts on ζ as the power k = class(y). G_ℓ acts on μ_{q₁} by ℓ-powers when ℓ ∤ q₁
    (`exists_apply_eq_pow`). b-places have class −1 mod q₀. And d^n ≢ −1 mod q₀.
  - (ii) For E′, Φ is not ≅ (ℤ/q₁)ˣ (the an internal decision fibre structure). But every step is a comparison of
    **ζ-values of two embeddings**, and ζ ∈ E′. d is unramified in H̃, since d ∤ q₀.
  - (iii) **Change C4.** Define k(σ, σ′) ∈ (ℤ/q₁)ˣ by Φ_σ(ζ) = Φ_σ′(ζ)^k; it exists for any two
    embeddings. This is the an internal decision row "LocalLoss 214, easy". The proof body is then verbatim.
    - Requirements on `Reduction/Data` (**not read**): b-places must have constant cyclotomic
      projection −1 mod q₀ in every fibre, and `D.sparse` must be stated on ζ-exponents.
    - Size cost: none. Lean cost: easy-medium.
- **Same file, related.** CrystallineDefect l.186-192 (ξ = e(ζ)^{ℓ^v}, F fixes e(ζ)) needs only
  ζ ∈ E′. l.282-285 ("ℓ ≤ 7 divides the conductor") is unchanged.

## Other changes found by the sweep

- **C5. `GaloisRepresentations/SelmerHypotheses.lean` l.59-66.** The `CMFieldWithRoot5040 D.E`
  instance *defines* the embedding E ↪ Ω through `P.toCycloField`, and `algebraMap_mem_cycloField`
  is read off it. For E′, choose any embedding into Ω (μ₅₀₄₀ ⊂ E′ still). Trivial.
- **C6. `CrystallineDefect` l.256-259.** `Nat.card (E →+* ℂ) ≤ halfGap` via `hasLogBound`. The degree
  grows by at most n_H = [H̃:ℚ], which is absorbed once q₁ ≥ n_H. Size cost: a constant.
- **Already listed (audit (c), Odd Ш).** `TraceRelations` l.72-93 and `FitTwistsExist` l.155-170
  call `exists_length_shaOdd_le … D.algebraMap_mem_cycloField`: the Step-9 gap, not re-analysed.

## Grep sweep of `New/Congruences/**` (all 57 files)

Patterns: `zeta`, `P.ζ`, `IsPrimitiveRoot`, `cyclotomic`, `cycloField`, `toCycloField`,
`cyclotomicConductor`, `IsCyclotomicExtension`, `ZMod q`, `(ℤ/q)ˣ`, `q₁`, `galOfPlace`, `placeClass`,
`placeMulEquiv`, `phi_mul`, `P.Φ`, `CommGroup`, `IsAbelianGalois`, `bPlaces`, `modEq_one`,
`IsChosen`/`levelPrime`.

- `galOfPlace`, `placeClass`, `placeMulEquiv`, `phi_mul`, `P.Φ`: **only** in `LocalLoss/Basic`
  l.196-338 (C4).
- `IsCyclotomicExtension`, `IsAbelianGalois`: no hits. `CommGroup` hits (`OnePrime` l.532, 722;
  `SelmerData` l.498) are coefficient groups, not Galois groups.
- `ZMod q` characters in `Selmer/{AuxiliaryPrimes, Line, OneSystem, StickelbergerLine, Untied, Count}`:
  order-q characters of Gal(Ω/E) at auxiliary primes with N𝔓 ≡ 1 (mod q). General for any E.
- `IsPrimitiveRoot` in `Selmer/RootsOfUnity`, `Lifting/{ExponentLattices, TameCharts}`,
  `RowsAndColumnsFromLabels` l.379: local roots of unity in ℚ̄_ℓ or residue fields. General.
- `q₂`/`towerExp` arithmetic (`RowsAndColumnsFromLabels` l.106-130, `AttachedRepresentations`
  l.78-101): integers and the tame character `chiMLocal`, not E. No change.
- "anticyclotomic" (`IsFromU1`) and the ℓ-adic `cyclotomicChar`: general over CM E.

Not read: `Reduction/Data/{FieldsAndPlaces, Existence, AdmissibleData}` (b-place set, `sparse`,
level-prime existence). C3 and C4 put the requirements on them listed above.

## Summary table

| # | Site | Cyclotomic fact | E′ | Change | Size cost |
|---|---|---|---|---|---|
| C1 | DenomBound 74-80; CrysDefect 236-238 | E ⊂ ℚ(μ_N), so inertia at ℓ ∤ N fixes E | conclusion true by (A0) | unramified ⇒ inertia trivial | none |
| C2 | DenomBound 352-359 → Triangle 645/660 → OddSha 182-255 | G_{ℚ(μ_M)} ⊂ G_E; class number of ℚ(μ_M) | fails as stated | K′ = H̃(μ_M); new disc/class-number bound | needs q₀ ≥ C(H̃); y^20 kept |
| C3 | Basic 148-163 via CrysDefect 296-301, 513, 586; DenomBound 102-111; AttachedReps 248; RowsCols 367 | p ≡ 1 mod N ⇒ G_p fixes E | **false** unless p splits in H̃ | level primes split completely in H̃; Mitsui/Goldstein PNT in Existence | none asymptotically; new analytic input |
| C4 | Basic 167-339 | Φ ≅ (ℤ/q₁)ˣ; ℓ ∣ q₁ ∨ ℓ = d | ℓ ∣ q₁ branch unchanged and covers H̃-ramified ℓ; ℓ = d via ζ-exponents | ζ-value placeClass; b-place projection −1 | none |
| C5 | SelmerHyp 59-66 | embedding defined via `toCycloField` | redefine | trivial | none |
| C6 | CrysDefect 256-259 | [E:ℚ] ≤ halfGap | factor n_H | absorbed | constant |

Dominant costs: C3 on paper (Siegel-Walfisz-type PNT for H̃(μ_{q₂²})), C2 in Lean (compositum
discriminant). Neither is an obstruction.

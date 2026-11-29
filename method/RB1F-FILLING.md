# RB1F: LocalDivisibility, ValuationAtLevel, FillingData, SeriesPeriod, and where supp 𝔞 sits

2026-11-28. Paper level, read-only, nothing compiled. Source: lsernau/grh-lean (`grh/src`), local
copy plus files fetched with `gh api`. Notation as in RP-ROUTE-B and RB1E: ϖ′ = m√−d,
m = δq′/2, (ϖ′) = 𝔇·𝔞, τ the finite idele of 𝔞 with τ̄ = τ, t the filling torus,
LB′ = `besselLatticeBasis`·t.

## Verdict

**REDUCED.** No line breaks. Two things are left, neither new mathematics:

1. **Fix δ so that rad δ | q₀** (or at least rad δ | (d+1)/4). The claim "supp 𝔞 lies above q₀,
   where w̄ ≠ w" is true only under this stipulation. R1-S-PRIME defines δ only as "a constant
   of E₀ with δ·𝔇_{E₀/E₁}⁻¹ ⊂ 𝓞_{E₀}", which does not fix its prime support. The minimal δ
   satisfies it (§3).
2. **Correct RP-ROUTE-B §0**: supp 𝔞 is not "the places above q₀". It is
   {w | 3} ∪ {w | δ : v_w(δ) > v_w(𝔇_{E/C′})}, and it **always contains every place above 3**
   (§3). So supp τ is never empty, T ⊋ places above M always, and the twisted statements are
   never vacuous.

Items R-a/R-b and the Lean restatements of RB1E are unchanged and still open.

## What was read

**In full:** LocalDivisibility (528 lines); ValuationAtLevel (561); FillingData (552);
SeriesPeriod (755); RP-ROUTE-B, RB1E-RESIDUAL, RP-PRINCIPAL-DIFFERENT, R1-S-PRIME, R4-WEILDATA.

**In part:** Columns l.860-1020 (`Translations`, `translateDatum`, `admissibleTranslations`,
`supportedTranslations`, `IsChainDatum`, `compositeLift`, `IsWeakChainDatum`); LevelAndTwists
l.255-300 (`TameChar`, `Twist`); FillingLevel l.100-125, 385-420; PrimeDecomposition l.340-372,
787-795; FieldsAndPlaces l.100-125, 175; EdgePairEvaluation l.1142-1162; RB2-SIEVE §1, §4.5, §5.4.

**Grep or code search only:** AdmissibleData, ChainValuation, ChainDatumExpansion, GoodDatum,
FitTwistsExist, Setup, Size/Estimates; repo-wide search for `deltaE`, `genericConst`,
`gradedLatticeBasis`, `latticeBasis`, `xFin`, `differentIdeal`, `relDifferentGen`, `normQ`.

**Not read:** ThetaLiftGauge (`mem_raises_of_standardData`), IntegralVacuum, MarkOperator,
ValuationAtNonSplitPrimes, ColengthAtLevel, SetupAtLevel, CharactersAtLevel, FitTwists bodies.

## 1. LocalDivisibility and ValuationAtLevel: clean

Neither file, nor any file under `UpperBound/Divisibility/`, contains `deltaE`, `span_deltaE`,
`genericConst`, `gradedLatticeBasis`, `latticeBasis` or `xFin` (code search; the 18 `deltaE`
files are those of RP-ROUTE-B). Reading the bodies confirms it:

- Everything lives on the definite spaces X_j and on Y_m. The data are `translateDatum x j`,
  Heisenberg translates of `P.intVacuum (homX j)` (Columns l.871). The frames of Y₀..Y_{m−1} do
  not occur. The only Y-object is `restrictToY` to Y_m, where the string is trivial and T_m = 1.
- `gaugeLe_restrictedChain_one` (LocalDivisibility l.161-181): hypotheses p ≠ N, p ≠ d,
  p prime to `ϑ.normQ`. The scale is `star piMBar · d` (l.169-170); no generator. This is the
  case that covers every prime below supp τ: the primes of 3δ split in K, so they are not in
  `smallNonsplitPrimes` and fall in the first branch of l.419-436 with gain 0.
- The non-split branches (l.190-398) and the Hecke operators act at primes p with χ_K(p) ≠ 1.
  These do not divide q₁d (`not_dvd_q₁_mul_d_of_inert`, PrimeDecomposition l.727) and, given
  rad δ | (d+1)/4, do not divide m. Disjoint from supp τ. The operators act on X₀, where t = 1.
- ValuationAtLevel works only at the places above N (`nonInducedPlaces`, `piNPlaces`,
  `diagPointN`). N ≡ 1 mod (q₀d)^{2(s+6)} (AdmissibleData l.158, FieldsAndPlaces l.175) and
  N ≥ b^{101} > m, so no place above N is in supp τ.
- `IsChainDatum` (Columns l.960) asks that translations vanish at places prime to M·q. This is a
  hypothesis here, produced by `seesaw_identity`. At supp τ it says the X-side datum is the
  untwisted integral vacuum, which is what R-a/R-b of RB1D/RB1E must deliver. Not re-proved
  here.

Two dependencies that are **not Route B** but will bite the new E (flagged, not counted):
- ValuationAtLevel l.109-110: the residue field at an induced place has order N
  (`q_eq_of_modEq_one D.N_modEq_one`), i.e. N splits completely in E. For E ⊋ K(ζ) this needs
  more than N ≡ 1 mod q₂².
- LocalDivisibility l.167-178: the factor d in `mem_raises_of_standardData`. I did not open
  ThetaLiftGauge to confirm it comes from ȷ = −1/√−d and not from the different.

## 2. FillingData and SeriesPeriod bodies: no new use

**FillingData.** The generator appears only in the `filling` structure literal: l.465
(`deltaE := P.deltaE D.towerExp`), l.498 (`star_deltaE`), l.499 (`span_deltaE`). Nothing else.
- l.56-420 (Bessel systems) is archimedean representation theory; no ϖ, no κ_v, no lattice.
- `natCast_levelPrime_dvd_iff` (l.431-446) and `M_dvd_iff` (l.487-496) use only that p₀, p₁ are
  unramified (`not_dvd_q₁_mul_d_of_modEq_one`).
- `levelX_zero_eq_comap` (l.537-548) goes through `inclHFin_mem_latticeStabilizer_iff` and
  `reduction_inclHFin_eq_one_iff`. The statement survives LB′ because t commutes with
  `toBesselH`; the two simp lemmas must be re-proved for LB′ (same rewording as
  `range_inclHFin` in RB1E §6.2).
- Size fields (l.501-524) involve rd_E, b, M, N, k, f only.

**SeriesPeriod.** Agrees with RB1E §6.2, now line by line.
- `hj_genericConst` is used at l.144-163, 170, 258, 282, 406, 621 as a hypothesis and proved at
  l.699-702 by `simp [gradingY, filling, M, field]` from the definition
  c = −(ȷ·M·ϖ)⁻¹ (EdgePairEvaluation l.1151). True for any nonzero purely imaginary ϖ. The
  `star c = c` used at l.161 needs only ϖ̄′ = −ϖ′.
- `shift_eq_smul_besselCharMatrix` (l.123-135), `adelicEquiv_inclX` (l.91-103),
  `besselChar_eq_unipotentChar` (l.143-163): rational coordinates, global; frame-free.
- The frame enters only through `finiteEquiv_eq_conj_adelicToFin`, `mem_stdPrincipalLevel_iff`,
  `finiteEquiv_inclXFin` (PoincareSeries) and the BesselLevelStructure lemmas at l.359, 378-387,
  396, 440, 474. At l.395-397 the quotient `besselChar u / unipotentChar (adelicToFin …)` is
  `prod_wave_simpleRootSum_adelicToInf`; with σ_lat = τ⁻¹σ_std and
  selfDualChar′ = ψ_f(−xτ/ϖ′) it holds verbatim. For diagonal t the identity
  (t⁻¹gt)_{a,a+1} = τ⁻¹g_{a,a+1} holds for every g, not only on `besselS`.
- l.559 needs `stdPrincipalLevel ≤ stdLevel`; generic once xFin and LB are twisted together.
- No use of (ϖ) = 𝔇 and no untwisted basis at a place of supp τ.

## 3. Where supp 𝔞 sits, rederived

From the setup: 18480 | q₀; d ≡ q₀/2 − 1 mod q₀; q′ = 2^a3^b; P′(ζ′) = (q′/6)·ζ′^{q′/6−1}·(2ξ−1)
with (2ξ−1)² = −3 (R4 §2); 𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)); δ ∈ 𝔇_{E/C′} (from
𝔇_{E/C′}⁻¹ ⊂ Λ* ⊂ δ⁻¹𝓞_E). Then m/P′(ζ′) = ∓δ√−3 up to a root of unity, so

  **𝔞 = (√−3)·δ·𝔇_{E/C′}⁻¹.**

- **At w | 3:** v_w(𝔞) ≥ e_w(3)/2 ≥ 1. Always in the support, for every s and every χ.
- **At w ∤ 3:** v_w(𝔞) = v_w(δ) − v_w(𝔇_{E/C′}) ≥ 0. Non-zero only above primes of δ. In the
  tame case it is non-zero at every w | δ.
- **At w | 2:** in the support only if 2 | δ.
- **At √−d:** not in the support (E/K is unramified there and d ∤ m), provided d ∤ δ.
- Absorbed case, δ = 1: 𝔞 = (√−3), supp 𝔞 = places above 3, N𝔞 = 3^f. Consistent with
  N𝔞 ≤ (3δ²)^f.

**w̄ ≠ w.** The Lean argument (PrimeDecomposition l.789-794, FieldsAndPlaces l.117-125) is:
p | q₁ ⇒ p | (d+1)/4 = ββ̄, and a self-conjugate w cannot contain ββ̄ since β + β̄ = 1. It uses
only K ⊂ E and star|_K = conjugation, so it carries to the new E, and it covers exactly the primes
of (d+1)/4. So:
- above 2 and 3: w̄ ≠ w, unconditionally (16 | q₀ gives d ≡ 7 mod 8; 3 | q₀ gives d ≡ 2 mod 3);
- above a prime of δ: w̄ ≠ w **iff that prime divides (d+1)/4**. True if rad δ | q₀, which holds
  for the minimal δ because the primes ramified in E₀/E₁ divide cond χ·disc F·q₀′ | q₀ (the
  standing hypothesis of R1-S-PRIME). Not implied by "δ is a constant of E₀".
- If a prime of δ were inert or ramified in K, RB1E §5 (E/E⁺ unramified) still gives τ̄ = τ, but
  supp τ would then meet the non-split primes of LocalDivisibility. Avoid by the stipulation.

**Against the other sets.**

| Set | Constraint in the source | Meets supp τ? |
|---|---|---|
| p₀, p₁, chosen places, `piM` | ≡ 1 mod (q₀d)^{2(s+6)} (AdmissibleData l.144); ≥ b^{10} | No |
| N, `piN`, Σ_N | same congruence (l.158); ≥ b^{101} | No |
| non-split p < x₁, marks Λ, Hecke operators | χ_K(p) ≠ 1 | No, given rad δ \| (d+1)/4 |
| twist set ϑ.Q | only: prime to M·N, disjoint from its conjugate (LevelAndTwists l.264-274); auxiliary for ℓp₀p₁N | **Can meet it** |
| sieve set T | no avoidance condition; must contain supp τ (FillingLevel l.117-123) | Contains it; places above 3 and δ are admitted (RB2 §1) |
| "detecting points" | belong to the Selmer/Sha side (OddSha), Galois elements, no lattice | Not applicable |

The one overlap is Q ∩ supp τ. On the X side nothing is asked at places of Q
(`admissibleTranslations q`, "integral away from q"), and both upper-bound files assume p prime
to `normQ`. On the Y side, GoodDatum (l.371, 461, 496) asks `y k ∈ localLevel` only at places
prime to q. So no hypothesis conflicts. What the twisted frame does to the residue datum at a
place of Q ∩ supp τ was not read; by equivariance under T_k ∈ U(Y_k)(E_w) it should be a
transport, as elsewhere.

No hypothesis in the four files refers to 2, 3 or δ.

# Design B, stage 1: can χ enter through the U(1)-character machinery?

Source: `lsernau/grh-lean` at HEAD, read on 2026-11-28 via `gh api`. Paths are under `grh/src/`.
Line numbers are from the raw files as downloaded.

## Verdict: INFEASIBLE as stated

**Decisive reason.** There is no hypothetical zero to feed anywhere, and the U(1) characters never
meet a zero. The proof is direct. The only step that turns anything into a statement about zeros is
`New.LFunction_ne_zero_of_primeRemainder_le` (`New/Reduction/Zeros/Criterion.lean:37`), a Landau
argument on a sum over rational prime powers `n ≡ 1 mod q₀`. The Hecke L-functions `New.AutChar.L`
of the characters ν in `New.Data.CriticalPair` (`New/Derivatives/Field/ChosenPlaces.lean:272`)
appear only as values `L(z, ν⁻¹)` at integers `1 ≤ z ≤ t` with weights `z ≤ c(v) ≤ 4b`
(`CriticalPair.ratio`, `New/Determinant/Twist/FitTwists.lean`, header lines 1-50). Those are
critical values used for heights and congruences, not L-functions whose zeros are examined. So
"a zero of L(s, χ∘N_{E/F} · adjustment) as a zero of a U(1)-type L-function" has no receiving
declaration.

## Q1. Where the zero enters

It does not enter as an assumption.

- `Main.lean:5,13,17`: `riemannHypothesis`, `LFunction_ne_zero_of_half_lt_re`,
  `LFunction_eq_zero_re`, all from `New.grh`.
- `New/Main.lean:28,47`: `New.zeros_on_line`, `New.zeta_zeros_on_line` (functional equation only).
- `New/Reduction/OneSidedBound.lean:239`: `theorem grh : DirichletLNonvanishingRightOfHalf`. It
  takes χ mod q and ρ with Re ρ > 1/2, picks β between, sets q₀ = 18480q, d₀ = q₀/2 − 1, and applies
  the criterion to `χ.changeLevel`.
- `OneSidedBound.lean:200`: `eventually_primeRemainder_le_rpow`: R_{q₀}(y) ≤ y^(−1/2+ε), with no
  hypothesis on zeros.
- `Criterion.lean:37`: the criterion. Its line 57 defines
  `n s = ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s`; line 78 is
  `h_polar.landau`. Positivity of the residue needs the sum over ALL ψ mod q₀, so what is controlled
  is ζ_{ℚ(μ_{q₀})} against its twist by (·/d). `logDerivMean` is only the constant c_q in
  `primeRemainder`.

So the object is a one-sided bound for Σ_{n≤x, n≡1 (q₀)} Λ(n)(1−χ_K(n))(1/n − 1/x). The ρ in `grh`
is only used at the last step.

## Q2. Is the place-class form essential?

Yes, on the evidence read. The bound for R_{q₀} comes from `star_inequality`
(`New/Reduction/MainInequality.lean:87`) through `Data.primeRemainder_le`
(`OneSidedBound.lean:33`) and `totalRemainder_eq` (`New/Reduction/PrimeSums.lean:177`). The
congruence condition `n ≡ 1 mod q₀` is manufactured only by the shape of the weight κ on Φ:

- `New/Reduction/Data/AdmissibleData.lean:251`: `primeSum y σ = ∑ Λ_K(ν)(y/ν − κ(placeOfInt(−ν)·σ))₊`.
- `AdmissibleData.lean:238` `aPlaces` (class 1) and `:126-129` `bPlaces`,
  `placeClass_of_mem_bPlaces` (class −1).
- `PrimeSums.lean:89` `mem_aPlaces_iff_of_mul_mem_bPlaces`, `:101` `card_filter_mem_bPlaces`,
  `:114` `sum_aPlaces_lambdaKResidueClass_mul_posPart`, `:135` `sum_aPlaces_primeSum`.

The primes are rational prime powers ν acting on Φ by `placeOfInt(−ν)`. The character of U(1)
contributes only its infinity type (the weights κ, `liftWeight`, `AdmissibleData.lean:245`) and a
tame part on chosen places. A finite-order twist such as χ∘N_{E/F} has weight 0 and leaves
`primeSum` unchanged; it cannot create a new selector on primes. So the machinery controls exactly
the L-functions of characters of the quotient of Φ ≅ Gal(E/K) by which a- and b-places are cut out,
with primes seen through their Frobenius action on Φ.

## Q3. Can a non-Dirichlet Hecke character of F take that form with E cyclotomic?

No. To isolate L(s,χ), or a positive combination containing it such as ζ_H for H the field cut out
by χ, the a-places must be the kernel of a map Φ → Gal(H·K/K), so E ⊇ H. If χ is not of Dirichlet
type then H/ℚ is not abelian, so H ⊄ ℚ(μ_N). With E = F·K(ζ_{q₁}) ⊂ ℚ(μ_N), `placeOfInt(−n)`
depends only on n mod N and every class function on Φ is a Dirichlet character. Design B therefore
proves nothing beyond the existing theorem. For χ of Dirichlet type (genus characters, χ = ψ∘N_{F/ℚ})
it works but is already covered: L(s,χ) = L(s,ψ)L(s,ψχ_F).

This returns to Design A: E ⊇ H is forced, and `Lib/Cyclotomic/OddSha.lean`
(`exists_length_shaOdd_le`, via `D.algebraMap_mem_cycloField` in
`New/Congruences/FirstOrder/TraceRelations.lean`) is the real obstruction.

## Q4. Next cheap test

Read `Lib/Cyclotomic/OddSha.lean` and its one call site in `TraceRelations.lean` to decide whether
`exists_length_shaOdd_le` uses "E ⊂ ℚ(μ_N)" itself or only a consequence of it (Stickelberger /
an explicit annihilator for an abelian CM field over ℚ). If only the latter, test whether the same
bound holds for E abelian over F instead of over ℚ (Brumer-Stark; from memory, Dasgupta-Kakde
away from 2 and Dasgupta-Kakde-Silliman-Wang at 2, citations not checked here). That is a reading task of two files, no compute.

A second, independent check: in `New/Reduction/Data/Sizes.lean` and `jetSize_sub_mainPrimeSum_le`,
confirm that the base of the prime sum (rational ν) can be replaced by primes of F at all. If not,
the extension to F fails earlier than OddSha.

## Not read

- Where `primeSum` originates in the geometry (`Sizes.lean`, `ShortAndEnough.lean`, Theorem C
  `integral_forms_long`). The claim that ν contributes only its weights rests on the definitions
  and file headers above, not on the proofs.
- `New/Reduction/Data/FieldsAndPlaces.lean` beyond the names given in the brief (downloaded, not
  re-read).
- `New.IsFromU1` (found only under `New/Congruences/Selmer/*`), `New.Data.TameChar`, the body of
  `FitTwists.lean`, and `OddSha.lean` / `TraceRelations.lean` themselves.
- Whether any `AutChar.L` is ever evaluated off integer points: a code search for `AutChar.L` gave
  8 files (FitTwists, TwistedRatio, ClassSums, HeckeBaseChange, FiniteTateIntegral, three in
  `grh-compact`); only the FitTwists header was read.
- `grh-compact/` was not compared with `grh/`.

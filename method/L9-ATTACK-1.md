# L9 attack 1

> Written under an internal decision (Lean-first). an internal decision reversed that rule; see L9-ATTACK-2.md, which gives a
> conditional proof at ℓ = 2 and supersedes "CS₂ is not proved" below. Section 1 (quantifier
> order) and the Lean-feasibility tags still stand.

## Verdict: OBSTRUCTED as a Lean proof; REDUCED as mathematics

- **No Lean-feasible route was found, and the gap is not confined to ℓ = 2.** Under an internal decision the odd-ℓ
  input (Gambheera–Popescu Thm 7.16) is not usable either: it rests on Dasgupta–Kakde. L9 is open
  in Lean at every ℓ once E is not inside a cyclotomic field.
- **Angle (c) fails.** The Lean source ties E to x, and the level ν is chosen after the bound, so a
  finite but non-explicit 2-adic loss cannot be absorbed. Details in section 1.
- **As mathematics, L9 at ℓ = 2 reduces to one named statement:** the 2-primary refined
  Coates–Sinnott annihilation for E/F (statement CS₂ below). It is very likely true, as a limit and
  twist of the integral minus-ETNC of Dasgupta–Kakde–Silliman (arXiv 2312.09849). I did not find it
  in print and did not prove it.

## 1. Angle (c): quantifier order (read from the Lean source)

1. **E depends on x.** `Data P` (`New/Reduction/Data/AdmissibleData.lean`) has `E := P.E D.towerExp`,
   with `m = 2^(e+1)`, `towerExp = 22(e+1)`, and `towerExp ≤ 32 log x`. `Sizes.lean` uses `f ≤ x^12`.
   Only `P = (q₀, d)` is fixed before x. The field, `t = 5r` and the conductor all grow with x.
   So a bound B(E, e) with no explicit size is not ≤ x^2000. There is no "choose x after E".
2. **Where ℓ = 2 enters.** `denominatorError D ℓ = t·v_ℓ(oddClassBound) + c·v_ℓ(chosenGroupOrder)`
   (`TraceRelations.lean`). It is summed with weights log ℓ over every finite set of primes
   (`IsNegligible`, `FitTwists.lean`; `sum_clearingBound_add_padicValNat_le`, `FitTwistsExist.lean`)
   against `D.denominatorBudget`. This is a height, so the 2-adic place cannot be dropped.
3. **The level ν cannot be kept small.** In `RibetElement.lean` the cost of the character cyc^(−e)
   is `crystallineColength + length O (shaOdd ℓ E O e ν)`. In `DenominatorBound.lean` (line ~596) ν
   is chosen so that the final constant `bound` divides ℓ^(ν+1), and `bound` already contains the
   odd cost. The trivial estimate length ≤ (number of detecting points)·ν is therefore circular.
   What is needed is exactly: some ν ≤ poly(x) with length(shaOdd(ν)) well below ν/t. That is L9
   again, at the same strength.
4. **Tower remark.** `q₁ = q₀·3·l₀·2^s`, so for ℓ = 2 the fields E_s are layers of a cyclotomic
   ℤ₂-tower. Iwasawa growth μ2^s + λs + ν is polynomial in the degree, but the invariants are not
   explicit and the base changes with l₀. No help.

Tag: NOT LEAN-FEASIBLE as an escape. It is a fact about the existing proof, not a route.

## 2. How OddSha.lean gets its bound, and what breaks

`New.exists_length_shaOdd_le` has three ingredients:

- (A) **Detecting points** for small ℓ ≤ y²: at most y^20 elements of G_E detect cocycles
  unramified outside ℓ, from generators of a ray class group of ℚ(μ_{Nℓ²})
  (`exists_detecting_points_cocycles`, using `classNumber_le` and `index_idelesPowAt_ne_zero_and_le`).
- (B) **One annihilator at every ℓ, 2 included**: `4φ(N)·4X²` kills shaOdd, with X ≤ 2^((N+e+3)^6)
  a Stickelberger bound (`nsmul_shaOdd_eq_zero_of_isStickelbergerBound`). The proof splits by
  Dirichlet characters (`exists_character_components`) and uses Jacobi sums and their explicit
  prime factorisation.
- (C) **Large ℓ > y²**: v_ℓ(X)+1 detecting points per odd character, from Kolyvagin derivative
  cocycles built on the same Gauss-sum Euler system (`exists_detecting_points_component`).

Length ≤ v(m^k) then follows from `length_shaOdd_le_addVal_pow`. For e = 0 the class number serves
at every ℓ, and that part carries over unchanged.

For E = H·K(ζ_{q₁}), abelian over real quadratic F:

- (A) carries over. **LEAN-FEASIBLE**: restate for a general CM field with M = (conductor)·ℓ²; the
  class number and idele-index bounds are already general or nearly so. Bounded new material.
- (B) and (C) do not. Splitting shaOdd(E) by characters ψ of Gal(E/F), the ψ that factor through
  the norm to ℚ are Dirichlet and the existing code handles them. The rest need an annihilator
  tied to L_F(ψ, −e). There is no Gauss or Jacobi sum for these, and no Euler system:
  - Ind_F^ℚ ψ is a 2-dimensional *even* Artin representation (complex conjugation acts as −1),
    so it is not attached to holomorphic forms; no cyclotomic or elliptic units apply.
  - E is abelian over FK (biquadratic CM) but not over K, so elliptic units over K do not apply.
  - Shintani/Siegel formulas give the values L_F(ψ, −e) elementarily (a Voronoi-style bounded
    denominator is plausible), but a value is not an annihilator. Annihilation is Brumer–Stark and
    Coates–Sinnott over F, whose only proofs are Dasgupta–Kakde (Hilbert modular Eisenstein
    congruences, Ribet's method).

Tag: **NOT LEAN-FEASIBLE**. Reason: the elementary engine of OddSha is explicit Gauss sums over ℚ;
its real-quadratic analogue is the Brumer–Stark unit, which has no elementary construction.

## 3. The maths angles

**(b) Rank × exponent.** The rank half is (A). The exponent half is an annihilator, i.e. (B). The
group H²(O_E[1/2], ℤ₂(e+1)) can be cyclic, so an exponent bound is as hard as an order bound;
Kummer theory gives no shortcut. Tag: rank LEAN-FEASIBLE, exponent NOT (same reason as (B)).

**(a) Totally real fields and Wiles at 2.** After twisting by ω the needed statement is the 2-adic
main conjecture for F with arbitrary even characters of Gal(E(μ₄)/F), including characters of
2-power order (residually indistinguishable). Wiles 1990 at p = 2 does not cover this. A bound on
μ alone would not help; one needs the full characteristic ideal. Tag: NOT LEAN-FEASIBLE (main
conjecture). As mathematics it is subsumed by the next item.

**Truth route (evidence only).** Named statement:

> **CS₂.** For E/F abelian CM over totally real F, e ≥ 1 and S ⊇ {2, ramified}: a T-smoothed
> Stickelberger element Θ_{S,T}(E/F, −e), times an explicit power 2^(c·d) with c absolute,
> annihilates the odd part of H²(O_{E,S}, ℤ₂(e+1)) (equivalently, by the known Poitou–Tate step,
> the module shaOdd 2 E O e n for all n).

CS₂ ⟹ L9 at 2: Θ(−e) lies in ℤ[G] up to bounded denominators (Deligne–Ribet, Cassou-Noguès), its
norm has archimedean size ≤ (N·e)^(O(d·e)) by the functional equation, and (A) gives ≤ poly(x)
detecting points. So log X ≤ poly(N, d, t), well under x^2000.

Why CS₂ should hold: Dasgupta–Kakde–Silliman–Wang 2310.16399 prove strong Brumer–Stark over ℤ.
Dasgupta–Kakde–Silliman 2312.09849 deduce the minus part of ETNC for the Tate motive of K/F over
ℤ, "the prime 2 is not inverted" (abstract). Applied to all layers E(μ_{2^n}) this should give a
2-adic equivariant main conjecture with no μ hypothesis, and Gambheera–Popescu's limit-and-twist
argument (2303.13603, §7) then gives CS₂. The DKSW authors themselves only say the main conjecture
at 2 "should" follow. Tag: **NOT LEAN-FEASIBLE**; and not a finished proof on paper either.

**(d) Restriction–corestriction, Brauer relations.** With E₀ = K(ζ_{q₁}) and Δ = Gal(E/E₀), the
Δ-invariant part of shaOdd(E) comes from E₀ up to |Δ|, and the existing code bounds it. The
non-trivial Δ-characters are exactly the non-Dirichlet ψ of section 2. Brauer induction in the
generalised dihedral group expresses everything through Dirichlet characters and Ind_F^ℚ ψ; the
latter are the problem. Tag: reduction step LEAN-FEASIBLE, but it removes nothing.

## 4. Sources

- lsernau/grh-lean: `grh/src/Lib/Cyclotomic/OddSha.lean` (`New.exists_length_shaOdd_le`);
  `grh/src/New/Congruences/FitTwistsExist.lean` (`isNegligible_padicValNat_oddClassBound`; note the
  path is `Congruences/`, not `Determinant/Twist/`); `.../FirstOrder/TraceRelations.lean`,
  `RibetElement.lean`, `DenominatorBound.lean`; `New/Reduction/Data/AdmissibleData.lean`, `Sizes.lean`.
- Gambheera–Popescu, arXiv 2303.13603: abstract states p odd throughout; Thm 7.16 as cited in the
  brief (I did not open the body).
- Dasgupta–Kakde–Silliman–Wang, arXiv 2310.16399 (Brumer–Stark over ℤ); 2310.16396 (residually
  indistinguishable Ribet method, GL₂).
- Dasgupta–Kakde–Silliman, arXiv 2312.09849 (minus ETNC over ℤ, weight 0).
- de la Torre Durán, arXiv 2611.06300: torsion bounds via perfect forms; confirmed irrelevant here.

## 5. What remains uncertain

- CS₂ is not proved here. I read abstracts only for the DKS/DKSW/GP papers; where exactly GP use
  p odd, and whether their §7 descent survives at 2 (no idempotent (1−c)/2, real places in
  cohomology), is unchecked. The constant 2^(c·d) is a guess at the shape of the defect.
- I did not check whether the Ribet-element argument really needs all of shaOdd(E), or only
  cocycles satisfying extra conditions (`IsCharacterCocycle`) that might confine them to
  Dirichlet-type eigenspaces. This is the one place a Lean-feasible escape could still hide, and
  the cheapest next check.
- I did not look for a 2-adic denominator bound for the projection to lifts that avoids Selmer
  groups altogether.
- The claim "no elementary Euler system over real quadratic F" is the state of the literature as I
  know it, not a theorem.
- Consequence for planning: under an internal decision, L9 at odd ℓ needs the same missing input. Formalising
  Dasgupta–Kakde is far outside "bounded elementary material".

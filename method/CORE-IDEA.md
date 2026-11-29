# GRH (Alpöge, Lean, lsernau/grh-lean): the core idea, the kill test

Sources read on 2026-11-28: grh/README.md, grh/GUIDE.md (sections 1-3), the head of grh/INDEX.md,
grh/src/Main.lean, the repo tree, and https://alpo.ge/remark.pdf (4 pages, informal timeline).
I did NOT read any proof bodies. Everything below comes from the docs, file heads and that remark.
Paths are relative to `grh/src/`, and the `New.` prefix is dropped.

**Kill test verdict: PASSED, with caveats.** A one-page skeleton can be extracted. It is a
Stepanov / transcendence-style "auxiliary object + height" argument, run inside automorphic forms
on definite unitary groups. It is not a spectral positivity argument.
Confidence: skeleton medium-high; the role of each part medium; extension opinions low.

## 1. Core idea (one page)

**Step 0. Reduce GRH to a one-sided prime bound.** `Reduction/Zeros/Criterion` (Landau 1905;
Suzuki 2024) and `Reduction/OneSidedBound` (`grh`).
- Setup: K = Q(sqrt(-d)), with d a prime ≡ q0/2 - 1 mod q0 and 18480 | q0.
- The bounded quantity is R_q(x) = Σ_{n≤x, n≡1 (q)} Λ(n)(1 - χ_K(n))(1/n - 1/x) - log x/φ(q) - c_q.
- R_q(x) ≤ x^(-1/2+ε) is an upper bound only, but it is enough:
  - The weights Λ(n)(1 - χ_K(n)) are ≥ 0, so this is a Landau-type situation.
  - The congruence n ≡ 1 mod q expands as an average over all characters mod q, so the series is
    Σ_χ [-L'/L(s,χ) - L'/L(s,χχ_K)].
  - A zero gives a pole whose residue has a fixed sign, so different L-functions cannot cancel.
    A one-sided bound then rules out zeros with re s > 1/2 for every χ mod q.
- The whole proof is an upper bound for a weighted count of primes that are ≡ 1 mod q and inert
  (or ramified) in K.

**Step 1. Auxiliary object (Stepanov's polynomial).**
- Work over the CM field E = K(ζ_{q1}), where q1 = q0·T and T comes from a 2-power/3-power Iwasawa
  tower chosen using a Behrend sparse set.
- Take definite hermitian spaces X_0 ⊂ X_1 ⊂ … ⊂ X_m over E, with m ≈ sqrt(x) lifts.
- The object is the composite of m iterated theta lifts U(X_0) → … → U(X_m)
  (`UpperBound/Objects`, `D.compositeLift`), applied to Poincaré series (`D.poincare`).
- The remark says the m-fold lift "wins multiplicity m" (π ↦ π ⊞ μ_j[t]). It plays the role of
  vanishing to high order in Stepanov's method: "multiplicity is hard to find over the integers",
  and iterating theta lifts supplies it.

**Step 2. Upper bound on the index (Theorem A; `Reduction/ShortAndEnough`, `New/Derivatives`, `UpperBound`).**
- The lifts are Taylor jets of theta functions at a CM point, i.e. derivatives D^a θ(0).
- Over a CM elliptic curve, D^p ≡ 0 for p inert in K, and D^a θ(0)/Ω^a is divisible by
  p^(a/p + a/p² + …).
- So the composite lift is divisible by a product of prime powers whose log is exactly the prime sum
  (`D.primeSum`, weight (1 - χ_K)). This is where the primes enter.
- A seesaw identity (`D.seesaw_identity`) turns lift∘Poincaré into the composite lift.
- Sizes come from archimedean bounds on the jets (`D.jetSize`).

**Step 3. Spanning (Theorem B; `New/Spanning`).**
- A relative-trace-formula second moment of Poincaré series shows that few translates span almost
  all target forms. This is the needed "approximate orthogonality".

**Step 4. Lower bound on the determinant (Theorem C; `Determinant/Twist/LongForms`, `OneLift`, `Congruences`).**
- The Gram determinant of the lifts equals norms of theta lifts.
- By Rallis inner product / Siegel–Weil (`Exchange.exchange_identity`, `OneLift/HeckeValues`), these
  norms are squared Hecke L-values of anticyclotomic characters of E, times local factors.
- Their ℓ-adic denominators (congruence numbers) are controlled by:
  - attaching Galois representations to the eigenforms (`Lib/GaloisRep`, `Lib/Shimura`);
  - p-adic Hodge theory (`Lib/PadicHodge`, `Congruences/Lifting`);
  - Selmer bounds for anticyclotomic twists. The remark says this is "a significant weakening of
    Vandiver" (`Congruences/Selmer`, `Lib/Cyclotomic/Kolyvagin`).
- Twisting by a family of characters ("twisted lattice", "gcd" over twists) kills the remaining
  classes.

**Step 5. Slope inequality (`Reduction/Lattices`, `Reduction/MainInequality`).**
- On the twisted lattice, the Bost slope / product formula gives covolume + index ≥ 0
  (`TwistedLattice.covolume_add_index_nonneg`).
- Combining A, B and C, the main terms (m·k times the cost per direction) cancel (`star_inequality`).
- What is left is R_q(x) ≤ (error)/m·k ≈ x^(-1/2+6ε). This is where m ≈ sqrt(x) gives exponent 1/2:
  "for the von Mangoldt sum of length X … length of chain … was sqrt(X)".

**What forces the line.** The positivity is arithmetic, not spectral:
- the product formula / height ≥ 0 for a nonzero integral determinant;
- the fixed-sign weights in the Landau criterion.
The 1/2 comes from balancing the multiplicity m against the length x of the prime sum.

## 2. Where abelian / CM structure is used

1. **The criterion.** n ≡ 1 mod q together with the weight (1 - χ_K) reads Frobenius in the abelian
   field E = K(ζ_q). Files: `New/Reduction/Zeros/Criterion`, `New/Reduction/PrimeSums`.
2. **Divisibility of jets.** This uses the formal group of a CM elliptic curve at inert primes and
   the Chowla–Selberg periods Ω. Files: `New/Derivatives/{Divisibility,FormalGroup,Field,Vacuum}`,
   `Lib/CM/{FormalGroup,Sigma,Integrality}`.
3. **The groups and the lifts.** Unitary groups and theta lifts over the CM field E, with
   anticyclotomic U(1) twists of E. Files: `New/Reduction/Data/FieldsAndPlaces`,
   `New/Determinant/Twist`, `Lib/Weil`, `Lib/SiegelWeil`.
4. **Arithmetic of the L-values.** Hecke L-values of E, controlled by cyclotomic and anticyclotomic
   Iwasawa / Selmer theory. Files: `New/Congruences/Selmer`, `Lib/Cyclotomic`, `Lib/ClassField/HeckeL`.
5. **Choice of tower.** E/E⁺ is unramified at finite places ("stably unramified", a primitive
   5040-th root of unity). The weights at infinite places are indexed by (Z/q1)^×. File:
   `New/Reduction/Data/FieldsAndPlaces`.
6. **Galois representations and Shimura varieties.** These are general tools (unitary Shimura
   varieties, ℓ-adic cohomology, crystalline comparison), used only to bound congruence numbers.
   Files: `Lib/Shimura`, `Lib/GaloisRep`. As far as the docs show, they are not abelian-specific.

## 3. First opinion on extensions (low confidence)

**(i) Hecke L-functions of CM or abelian extensions of other base fields: most plausible.**
- What carries over: the Landau criterion works for any family of Hecke characters closed under
  conjugation. Unitary theta lifts and Siegel–Weil exist over any CM field.
- Breaks first: the jet divisibility (item 2).
  - The proof uses CM elliptic curves and the Chowla–Selberg periods over Q.
  - Over a totally real F ≠ Q it needs CM abelian varieties, Shimura–Taniyama reduction at inert
    primes, and a Lerch / Chowla–Selberg (Colmez-type) period formula with explicit
    integrality (`Lib/CM`).
- Second obstacle: the Behrend/Iwasawa tower and the weak-Vandiver input are written for Q(ζ).
- Rough estimate: hard but in the same paradigm.

**(ii) Artin L-functions / Dedekind zeta of non-abelian fields: breaks at the start.**
- The criterion survives: for ζ_L the series -ζ'_L/ζ_L has nonnegative coefficients, so a one-sided
  bound on ψ_L still suffices, and no Artin conjecture is needed for ζ_L.
- The upper bound has no mechanism: a prime enters only through Frobenius in an abelian CM field,
  via inertness in K and supersingular reduction of a CM curve, plus a congruence mod q.
- A non-abelian splitting condition is not a congruence condition. The proof would need a geometric
  object whose reduction at p records Frobenius in a non-abelian group, with an analogue of
  "D^p ≡ 0".
- Breaks first: Step 2 (`New/Derivatives`).

**(iii) GL2 holomorphic newforms: breaks at Step 0 and Step 2.**
- The coefficients Λ_f(n) = (α_p^k + β_p^k) log p have no sign, so the Landau criterion needs
  a positive combination, e.g. ζ·L(f⊗f̄) or L(sym²).
- The divisibility step counts primes by a congruence/inertness condition, not by the weight a_f(p).
- A Stepanov-style argument "with multiplicity" for a_f(p) would need theta lifts or jets whose
  p-divisibility reads a_f(p). Nothing like that is visible here.
- The automorphic and Galois machinery for U(n) (Steps 3-4) is the part most likely to transfer.

**Next cheap test (not done):** read the file heads of `New/Derivatives/Divisibility` and
`New/Derivatives/Field` to confirm the claim in item 2, then check whether the divisibility lemma
is stated for a general CM field or only for K = Q(sqrt(-d)). (Done in the second pass below.)

---

# Extension (i): GRH for Hecke L-functions over an imaginary quadratic or CM base (2026-11-28, second pass)

Read: the header docstrings of all files in `New/Derivatives/{Divisibility,Field}`, `Lib/CM/**` and
`New/Reduction/Zeros/*`, plus keyword counts. No proofs were read.

## A correction to the first pass (important)

K = Q(sqrt(-d)) is **auxiliary, not the target.**
- `Reduction/Zeros/Criterion` assumes R_q(x) <= x^(beta-1) "for all d of a suitable class".
- From that it excludes zeros of L(s,psi) for **all psi mod q**.
- The twists psi·chi_K are by-products, and varying d removes the need to know anything about real zeros.
- So the target's abelian structure is Gal(Q(zeta_q)/Q) only. The CM field K is a tool the prover
  chooses (d = 7 mod 8 prime). This corrects section 2, item 1 above: there the weight (1 - chi_K)
  was read as part of the target.

## (1) How general is each key lemma, from the headers

| File(s) | Generality | Hypotheses that mention Q, zeta_q, or "1 mod q" |
|---|---|---|
| `New/Reduction/Zeros/{Criterion,PrimeError,PrimeNumberTheorem}` | Q-rational: Dirichlet psi mod q; weight Lambda(n)(1-(n/d)) on rational n = 1 mod q | All of them: "prime powers = 1 mod q", Legendre symbol (./d), d prime |
| `Lib/CM/*` (ChowlaSelberg, GoodReduction, FormalGroup/*, Integrality/*, Sigma/*, FiniteLattices, ConjugateCurve) | Specialised: K = Q(sqrt(-d)), d = 7 mod 8 prime, odd class number, CM **elliptic** curves y^2+a1xy = x^3+x, one-variable theta/sigma | d = 7 mod 8 throughout; zeta_K = zeta·L(chi); rational p split/inert/ramified in K |
| `Lib/CM/KroneckerLimit`, `Lib/CM/Integrality/Doubling` | Generic (any lattice in C / any ring) | none |
| `New/Derivatives/Divisibility/{Count,NormalForm,NullFrames}` | **Generic in form**: any integral series over C_p with the "normal form" F(w z) = W·exp(c_w Xi), c_w = w^(p+1)/p; Legendre's bound on jets | Only through p and the places of E. The exponent p+1 is the height-2 (inert, supersingular) formal-group signature |
| `New/Derivatives/Field/{PrimeDecomposition,WeilData,ChosenPlaces}` | Specialised: E = K(zeta_{q1}). The infinite places of E form a group = Gal(E/K) = (Z/q1)^x, used to index a- and b-places | zeta_{q1}; p not dividing q1·d; p = 1 mod q1·d |

## (2) The analogue of the prime sum over a base K0 (imaginary quadratic or CM)

- **Target.** A finite-order Hecke psi of K0 with conductor f.
- **Prime sum.** Sum over N(a) <= x, with a -> 1 in Cl_f(K0), of Lambda_{K0}(a)(1 - chi_{L/K0}(a))(1/Na - 1/x),
  with L = K0(sqrt(-d)).
- **Equivalent form.** Primes splitting completely in the ray class field H_f and not splitting in L.
  The Dirichlet series is Sum_psi [-L'/L(s,psi) - L'/L(s,psi·chi_L)].
- **Criterion side: needs only known results.** The same Landau positivity holds, using Hecke L
  explicit formulae (Lagarias–Odlyzko) and varying d.
- **Simpler alternative.** Rational primes that split completely in H (the Chebotarev sum for zeta_H).
  The Lambda-coefficients of zeta_H are nonnegative, so a one-sided bound still gives RH for zeta_H,
  and so for every psi that cuts out H.

## (3) The six abelian/CM points, rated

1. **Criterion: needs a known generalisation (easy).** Landau/Suzuki for Hecke L, or for zeta_H.
2. **Jet divisibility from CM formal groups: needs a known generalisation (hard), in part open.**
   - The auxiliary CM elliptic curve over Q(sqrt(-d)) may survive unchanged, since K is only
     auxiliary.
   - If the auxiliary field must grow to L = K0(sqrt(-d)), one needs:
     - CM abelian varieties and their formal groups (Shimura–Taniyama: known);
     - multivariable theta integrality at torsion points: Kubert–Lang-type results exist only in
       dimension 1. This is partly open.
     - a Chowla–Selberg period formula: Colmez's conjecture, known for abelian CM fields
       (Colmez 1993, Obus 2013) and on average (Andreatta–Goren–Howard–Madapusi Pera,
       Yuan–Zhang 2018).
   - Mixed formal-group slopes would change c_w = w^(p+1)/p in `NormalForm`.
3. **Unitary theta lifts / Siegel–Weil / Rallis over a CM field E: generic already**
   (Gan–Qiu–Takeda 2014; Ichino). **But this requires E to be CM**, for definite hermitian spaces
   and compact-at-infinity algebraic modular forms.
4. **Cyclotomic and anticyclotomic Selmer / weak-Vandiver bounds: needs a known generalisation.**
   Euler systems and anticyclotomic Iwasawa theory over CM fields (Rubin, Hida–Tilouine).
   Large, but probably fine.
5. **The tower: genuinely open, and decisive.** E must be a CM field that contains the target's
   class field, so that the target's Frobenius condition becomes "splits completely in E".
   - Over Q this is automatic: by Kronecker–Weber, Q(zeta_q) is CM.
   - Over imaginary quadratic K0, ring and ray class fields are mostly **not CM**. For example,
     for the Hilbert class field of Q(sqrt(-23)), the field fixed by conjugation is the cubic field
     of discriminant -23, which is not totally real.
   - A field abelian over K0 is CM only if complex conjugation is central. Dihedral (ring class)
     characters other than genus characters therefore never live in a CM field.
   - Without a CM field there are no definite unitary groups. That pushes the method to indefinite
     U(p,q) with cusps, and the "algebraic modular forms + integral lattices" framework is lost.
6. **Shimura varieties and Galois representations: generic already** over CM fields. In the repo
   they only bound congruence numbers.

## Verdict

**Hardest missing step: point 5.**
- The method needs the target's Frobenius condition realised as complete splitting in a **CM
  field** carrying definite unitary groups.
- Kronecker–Weber gives this over Q. For genuine dihedral / ring class Hecke characters of an
  imaginary quadratic field it fails, because those class fields are not CM.
- So the obstruction is structural, not technical.

**What is reachable instead.**
- Characters whose class field lies in a CM field:
  - base changes of Dirichlet characters (reduces to the known case);
  - genus characters;
  - totally odd or totally even characters of a totally real base F.
- Even these need `Field/WeilData`'s indexing of places by Gal(E/K) = (Z/q1)^x to be redone for
  E/Q non-abelian.

  needs a new idea that replaces definite unitary groups over a CM field.

**Confidence.**
- The CM-field obstruction: medium. It rests on headers plus a standard fact about CM fields; I did
  not check whether E being CM is used essentially or only for convenience.
- Ratings for points 2, 4 and 6: low-medium.

**Next cheap kill test:**
- Grep `Lib/Adelic`, `Lib/Weil` and `New/UpperBound/Kernels` for totally-real / definiteness
  hypotheses.
- Check where `Field/WeilData` needs Gal(E/K) to be abelian.

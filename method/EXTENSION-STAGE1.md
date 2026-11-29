# Extension stage 1: is CM necessary, and a skeleton for totally odd Hecke characters of a totally real F (2026-11-28)

Scope: read-only. Headers, docstrings and theorem statements of 87 files fetched via `gh api` from
lsernau/grh-lean (`grh/src` and `grh-compact/src`): `Lib/Adelic/{Unitary,CuspForms,Reduction}`,
`Lib/Weil/{CompactLift,DualPair,Fock}`, `New/UpperBound/Kernels`, `New/Derivatives/Field`,
`New/Reduction/Zeros`, `New/Data/WeilDataOfE`. No proof bodies were read, except two inline
comments quoted below.

## (A) CM-necessity test: CM is genuinely used, not merely convenient

Evidence:

1. **CM is a typeclass hypothesis of the unitary-group layer itself.**
   - `grh/src/Lib/Adelic/Unitary/Defs.lean` is headed "Adelic unitary groups over a CM field". It
     carries `variable (E) [IsCMField E]`, and its groups `G E s` take signs `s : n → ℤˣ` at the
     infinite places.
   - `star w` (complex conjugation on finite places) defines split/inert places. The standard level
     `stdLevel E n` has measure 1 "for a CM field E".
   - `grh/src/Lib/Weil/DualPair/Defs.lean`: `New.Space` is "a hermitian space over a CM field E with
     `CMType E`" and carries `[NumberField.IsCMField E]`. A modulus is an ideal "prime to its complex
     conjugate". The U(1) splitting character `upsilonU1` lives on norm-one adeles of E.
2. **Definiteness carries real mathematical weight.**
   - `grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean`: `New.Space.isCocompact_of_definite`
     (hypothesis `h_definite : ∀ i j, s i = s j`) says the adelic group is compact modulo rational
     points.
   - That theorem gives finite class sums. These are the Gross "algebraic modular forms" that the
     whole lift calculus runs on.
3. **The theta lift is the definite lift.**
   - `grh/src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` and
     `grh-compact/src/Lib/Weil/CompactLift/RallisFormula.lean` cite a known result: "Theta lift for a
     definite unitary pair as a class sum on algebraic modular forms ... U(n)×U(n′) over a CM field".
     The sources are Gross 1999, Kashiwara–Vergne and Howe.
   - The kernel is "the matrix of Taylor coefficients of the theta function against Schur
     polynomials". That requires the Fock model at a compact real group.
4. **Integrality of the kernels needs definiteness.**
   - `grh/src/New/UpperBound/Kernels/DefiniteKernelSize.lean` covers rational equivariance,
     integrality and size of the theta kernels `modKernelStdSpace` of the standard definite spaces
     `I_n`.
   - An inline comment says the real point lies "in the maximal compact subgroups (the spaces are
     definite) and acts on the Fock vector by substitution and a scalar". That is what makes the
     kernels algebraic, and so integral, which is what jet divisibility needs.

Why this is structural:
- A definite hermitian space over E/E⁺ exists only if every archimedean place of E⁺ is real and
  every place above it in E is complex. That is exactly "E is CM", or "E is totally real ⊗
  imaginary quadratic".
- A non-CM E would give U(n) ≅ GL_n(ℂ) at complex places of E⁺. That brings non-compact quotients,
  cusps, no Fock/Schur kernel and no finite class sums.
- Replacing all of that is a new method, not an adaptation.

**Verdict (A): CM is necessary (confidence medium-high).** The appendix's obstruction stands.

Secondary finding (Galois structure):
- `grh/src/New/Derivatives/Field/WeilData.lean` says "the infinite places of E form a group
  isomorphic to Gal(E/K) and to (ℤ/q₁)ˣ". It uses `v • w` = the pullback of a finite place along
  `galOfPlace v`, and `q_eq_of_modEq_one` and `nonempty_infinitePlace_equiv_finPlace` for p ≡ 1 mod q₁d.
- The torsor statement needs only that E/K is Galois and that K = ℚ(√-d) has one infinite place.
- The headers do not show whether **commutativity** of Gal(E/K) is used. The identification with
  (ℤ/q₁)ˣ, and the weights indexed by that group, suggest it is used at least for bookkeeping.
- Status: unclear; see step 5 below.

## (B) Skeleton for F totally real, χ totally odd of conductor f

### (1) Criterion

**Correction to the brief.** The narrow ray class field H_{f∞} of F is **not** CM once [F:ℚ] > 1.
- Its group contains the complex conjugations c_v (v real). These are distinct elements whose
  pairwise ratios generate the kernel of the map to the wide ray class group.
- Mixed-sign characters cut out fields that are neither CM nor totally real.

The correct object is the **CM ray class field**:
- H := H_f^CM = the fixed field of ⟨c_v c_w : v, w real⟩ inside H_{f∞}.
- Its characters are exactly the totally odd and totally even characters of Cl_{f∞}(F).
- H is CM. All c_v agree on H and are nontrivial (if some odd χ exists). The fixed field of the
  common c is totally real. A single totally odd χ cuts out a CM field, since its image is cyclic,
  so every c_v maps to −1.

Prime-sum form:
- Primes of F splitting completely in H are the 𝔭 = (α) with α ≡ 1 mod* f and α totally positive
  or totally negative. This is the analogue of n ≡ ±1 mod q.
- Weighted sum: Σ_{N𝔭^k ≤ x, 𝔭 split in H} Λ_F(𝔭^k)(1 − χ_{FK/F}(𝔭))(1/N𝔭^k − 1/x). Its Dirichlet
  series is Σ_{χ odd/even mod f} [−L′/L(s,χ) − L′/L(s,χ·χ_{K})].
- Landau positivity and the d-variation trick of `New.LFunction_ne_zero_of_primeRemainder_le`
  carry over with Hecke explicit formulae (Lagarias–Odlyzko).
- Primes 𝔭 of degree ≥ 2 contribute O(x^{1/2} log x). That is below every x^{β−1}-scale bound with
  β > 1/2, so they may be dropped. Only degree-1 𝔭 (N𝔭 = p) matter.

**Generalises (known).**

Cleaner variant, worth taking seriously:
- Let F be Galois over ℚ and f Galois-stable. Then H is Galois over ℚ, and RH for ζ_H follows from
  a one-sided bound on Σ_{p split completely in H, p inert in K} log p (…).
- This is literally the ℚ-shape of the repo criterion, with "p ≡ 1 mod q" replaced by "p splits
  completely in the CM field H".

### (2) Fields

- Keep **K = ℚ(√-d) auxiliary and unchanged**: d ≡ 7 mod 8 prime, as in `New.Parameters`.
- E_s := H · K(ζ_{q₁(s)}), with the repo's tower q₁ = 3^c 2^s q₀.
- E_s is CM, because a compositum of CM fields is CM. It contains the ℚ-tower, so the tower and the
  Behrend/5040 choices are inherited on the cyclotomic side.
- Counted primes p (split completely in H and in ℚ(ζ_{q₁}), inert in K) have residue field 𝔽_{p²} at
  every place of E above p. This matches the ℚ case exactly.

### (3)–(4) Ingredients, rated

| # | Step | Literature over F / for E | Status |
|---|---|---|---|
| 1 | Criterion (Landau / Suzuki for Hecke L, varying d) | Lagarias–Odlyzko explicit formula; Suzuki 2024 is over ℚ | generalises |
| 2 | H_f^CM is CM; E_s = H·K(ζ_{q₁}) is CM | standard | generalises |
| 3 | "Stably unramified" E/E⁺ at finite places (5040 trick) | composing with H can add ramification of E/E⁺ at primes dividing f | needs new work |
| 4 | Definite unitary groups, Fock model, algebraic modular forms, definite theta lift over E | already stated for an arbitrary `[IsCMField E]` in the repo (`Lib/Adelic/Unitary`, `Lib/Weil`) | generalises |
| 5 | Weil data: infinite places of E as a Gal(E/K)-torsor indexed by (ℤ/q₁)ˣ (`Field/WeilData`, `ChosenPlaces`) | E/K is Galois only if F/ℚ is Galois (and f is stable); then Gal(E/K) is non-abelian | needs new work; **open** if commutativity is used essentially |
| 6 | Jet divisibility: height-2 normal form c_w = w^{p+1}/p from the CM elliptic curve over K at p inert in K | K is unchanged. If the CM type of E is induced from K, the CM abelian variety is isogenous to a power of the elliptic curve (Shimura–Taniyama), so Chowla–Selberg over K suffices and Colmez is not needed | generalises (plausible, conditional on the CM-type check) |
| 7 | Siegel–Weil / Rallis inner product / Rallis non-vanishing, U(n)×U(n′) over CM E | Ichino 2004 (unitary SW), Gan–Qiu–Takeda 2014 (regularised SW, Rallis inner product), Rallis 1984, J.-S. Li 1992 | generalises |
| 8 | Congruence numbers via Galois representations of unitary Shimura varieties | Kottwitz, Harris–Taylor, Shin, Chenevier–Harris, Caraiani–Scholze: all over CM fields | generalises |
| 9 | Cyclotomic Selmer / weak-Vandiver input (`Lib/Cyclotomic`, `New/Congruences/Selmer`) | the minus-part main conjecture for odd characters of totally real F is Wiles 1990. A weak-Vandiver analogue for H(ζ) is not known | needs new work |
| 10 | Anticyclotomic Selmer **upper** bound for Hecke characters of E | Rubin (Euler system of elliptic units) covers imaginary quadratic only. Over CM fields, Hida–Tilouine and Hsieh (JAMS 2014) give the **lower**-bound divisibility (char ideal divides L). No Euler system for CM fields | **open**, if the proof needs the upper-bound direction, which a "congruence-number bound" suggests |
| 11 | Bost slope inequality closing | generic (Arakelov over any number field) | generalises |

**Count: 2 steps open (5, conditionally; 10). 2 need new work (3, 9).**

Caveats:
- Step 6's "generalises" rests on the unverified assumption that the repo's `CMType E` is the type
  induced from K.
- The directions of steps 9 and 10 (which inequality is used) are inferred from file names, not
  from statements.

### Warning on the "cleaner variant"

- If step 5 truly needs only "E/K is Galois", the cleaner variant would give RH for ζ_H for
  **every** Galois CM field H. That includes non-abelian H, and hence Artin L-functions.
- That contradicts CORE-IDEA (ii), which says non-abelian breaks at the upper bound. So most likely
  commutativity is used somewhere: step 5, step 10, or the U(1) anticyclotomic twists in
  `New/Determinant/Twist`.
- Locating that use is the **next cheap kill test**: grep `Field/ChosenPlaces`, `Field/PrimeDecomposition`,
  `New/Determinant/Twist` and `New/Congruences/Selmer` for `CommGroup`, `mul_comm` on Galois
  elements, `IsAbelianGalois` and `IsCyclotomicExtension`.
- If it is found, and the proof needs Gal(E/ℚ) or Gal(E/K) abelian, then H must be abelian over ℚ.
  So H ⊂ ℚ(ζ_N) and every χ is a base change of Dirichlet characters, which reduces to the known
  case and leaves **no new content**. If only Gal(E/F) abelian is needed, a real target survives. The live question is therefore whether commutativity is essential.

## COMMUTATIVITY KILL TEST (2026-11-28)

Method: read-only `gh api` on lsernau/grh-lean (tree listing; keyword grep over raw file text of
`grh/src/New/Derivatives/Field/{ChosenPlaces,PrimeDecomposition,WeilData}.lean`,
`grh/src/New/Determinant/Twist/{FitTwists,LongForms}.lean`,
`grh/src/New/Congruences/Selmer/{StickelbergerLine,GeneralTheorem,SelmerData}.lean`,
`grh/src/Lib/Weil/Construction/WeilData.lean`). Keywords searched: IsCyclotomicExtension,
IsAbelianGalois, IsGalois, CommGroup, mul_comm, (ZMod q)ˣ, Kronecker-Weber, Stickelberger,
Colmez, Obus, Rubin, abelian, cyclotomic. Proof bodies were not read.

Findings:
- No `IsAbelianGalois`, `CommGroup Gal(..)`, Kronecker-Weber, Colmez, Obus or Rubin appears in
  any of these files. The `mul_comm` hits are on field or ring elements (ChosenPlaces l.82, 101,
  243; WeilData l.416), not on Galois elements.
- Abelian-over-Q enters **only through the concrete choice E = K(ζ_{q₁})** (step 5):
  - `Field/WeilData` docstring: the infinite places `P.Φ s` "form a group isomorphic to
    Gal(E/K) and to (ℤ/q₁)ˣ". `v • w` is the pullback along `P.galOfPlace s v`.
  - Complete splitting is detected by a congruence: `p ≡ 1 [MOD q₁ d]` in
    `smul_eq_self_iff_eq_one`, `q_eq_of_modEq_one`, `star_mem_iff_notMem` and
    `nonempty_infinitePlace_equiv_finPlace`.
  - `Field/PrimeDecomposition`: `IsCyclotomicExtension {q₁} ℚ ℚ⟮z⟯` (l.169) is used to compute
    the relative different as P'(ζ) (`eval_derivative_cyclotomic_dvd_q₁`). `Field/ChosenPlaces`
    uses the same cyclotomic-polynomial arithmetic (l.356-377).
  - `norm_gal_vacuumRoot` gives a uniform ‖σ s₀‖ for all σ over K. Whether its proof needs Gal
    abelian was not checked.
- Steps 9 and 10: `New.Selmer.StickelbergerSystem` has elements Θ_Q of the group rings of class
  groups Cl_Q **of E**, and `exists_anticyclotomic_twist` produces characters of Gal(Ω/E). Both are
  abelian over E only, which is automatic for any base field. Rubin-style input over K is not in
  the statements.

Verdict: **(c) leaning (b). No KILL.**
- No statement found needs Gal(E/ℚ) or Gal(E/K) to be commutative as an abstract hypothesis.
- The abelian-over-ℚ uses are all concrete cyclotomic arithmetic: the congruence test for complete
  splitting, the different equal to P'(ζ), and Φ ≅ (ℤ/q₁)ˣ. For E = H·K(ζ) each has a non-abelian
  replacement: a Chebotarev choice of p, the different of the compositum, and Φ as a
  Gal(E/K)-torsor. That is "needs new work", not an obstruction.
- Two loose ends remain. First, the proof bodies of `norm_gal_vacuumRoot` and the Φ group
  structure (a possible `mul_comm` on Φ). Second, the CORE-IDEA (ii) warning, which says
  non-abelian breaks at the upper bound and was not located here.
- Next cheap test: read the proof of `New.Parameters.norm_gal_vacuumRoot` and the definition of
  `P.Φ s` and its group instance in `New.Parameters`.

## an internal decision PROOF READ (2026-11-28)

Read-only `gh api` raw reads of `grh/src/New/Derivatives/Field/WeilData.lean`,
`.../Field/PrimeDecomposition.lean`, `grh/src/New/Reduction/Data/FieldsAndPlaces.lean`.

- `norm_gal_vacuumRoot` (WeilData l.518-552): **SURVIVES.** σ ∈ Gal(ℂ/K) fixes a power of s₀
  lying in K (`exists_vacuumRoot_pow_mem` l.488, `σ.commutes` l.524). The rest is norm arithmetic:
  `vacuumRoot_pow_numInfPlaces`, `ideleAbs_alpha_eq_prod` (l.498, product formula),
  `infinitePlace_apply_deltaE`, `prod_deltaE_eq_rootDiscr_pow`. No Galois elements are commuted.
  (The `mul_comm` at l.416 is on valuations.) The cyclotomic content is in the inputs: `relDifferentGen`
  and `deltaE` come from P'(ζ) (PrimeDecomposition l.169, `IsCyclotomicExtension`).
- `P.Φ s` (FieldsAndPlaces l.200): `abbrev Φ := InfinitePlace (P.E s)`. **The group instance is
  `instance : CommGroup (P.Φ s)` (l.264-275).** It transports `.commGroup` along a bijection
  Gal(E/K) → places, g ↦ mk(lift ∘ g). The bijection proof uses only that E/K is Galois and K is
  imaginary (`algHom_eq_of_mk_eq` l.253, `exists_smul_eq_of_comap_eq`). The `CommGroup Gal(E/K)` it
  needs comes from `IsAbelianGalois P.K (P.E s)` (l.246, `.tower_top` of `IsAbelianGalois ℚ E`
  l.244, via the embedding `toCycloField` into a cyclotomic field l.234-242). Also: `galOfPlace`
  (l.278) is `≃*` onto Gal(E/K), and `placeMulEquiv`/`placeClass` (l.282-293) go to (ZMod q₁)ˣ.
  `placePerm` (PrimeDecomposition l.49) is `Equiv.mulLeft` and is fine in any group.

Verdict: **UNCLEAR, no KILL.** With `Group` instead of `CommGroup`, the transport works for any
Galois E/K. The abelian hypothesis is used here only to put `CommGroup` on Φ. Whether a downstream
proof uses `mul_comm` on Φ, or `placeMulEquiv`/(ZMod q₁)ˣ, was not checked. That is the next grep:
look for `mul_comm`/`mul_left_comm`/`placeClass`/`placeMulEquiv` on `P.Φ s` across `grh/src/New`.

## an internal decision STAGE 2 (2026-11-28): what replaces `placeClass`

Read-only raw reads of `grh/src/New/Reduction/PrimeSums.lean`, `.../UpperBound/Divisibility/MarkedPrimes.lean`,
`.../Reduction/Data/FieldsAndPlaces.lean` (l.250-470); module headers of `Lib/CM/ChowlaSelberg`,
`Lib/CM/Sigma/CurveTheta` and code search for `QuadField`/`chowlaSelbergConst`.

**(1) How `placeClass` is used.**
- PrimeSums: `s_fin(y,τ) = Σ_{n≤a} Λ_K(n)(y/n − κ(−n·τ))₊`, with `−n·τ = placeOfInt(−n) * τ`. The
  counting lemmas (`mem_aPlaces_iff_of_mul_mem_bPlaces`, `card_filter_mem_bPlaces`, `card_aPlaces`)
  use only: a hom Φ → (ℤ/q₀)ˣ, left translation (`Equiv.mulLeft`), a-places = kernel, b-places in the
  coset of −1 (= complex conjugation c), and `placeClass_placeOfInt`: the class of placeOfInt(ν) is ν.
  So placeOfInt(−p) = Frob_p·c ∈ Gal(E/K) (p inert in K), and its class is its image in a cyclotomic quotient.
- MarkedPrimes: `orderOf (placeOfInt (−p))` = residue degree (`q_eq_pow_orderOf`), 2-adic LTE in
  `ZMod 2^(s+1)` (`m_dvd_orderOf`), odd order o₀ of −p in (ℤ/q₀)ˣ (`notMem_bPlaces`), and orbits of
  induced p-adic primes under ⟨placeOfInt(−p)⟩. The explicit ZMod arithmetic is only on the
  **cyclotomic projection** of Frob_p. `d_pow_ne_neg_one` (d² ≡ 1, d ≢ −1 mod q₀) is a fact about d.

**(2) Is [K:ℚ] = 2 essential?** Yes, for K itself. Replacing K by a CM quadratic K'/F **KILLS** the
CM side:
- `Lib/CM/*` (`ChowlaSelberg`, `CurveTheta`, `FormalGroup`, `GoodReduction`) is built on
  `QuadField d` with CM lattices in ℂ. It supplies Chowla–Selberg (`chowlaSelbergConst`, in
  `bigOmega`), odd class number, and ζ_K = ζ·L(χ).
- `algHom_eq_of_mk_eq` and the `CommGroup Φ` transport need the **one** complex place of K.
- `CMType (P.E s)` (l.300) is the type induced from K. This resolves the step-6 caveat:
  "induced from K" is confirmed.

So K = ℚ(√−d) stays. The twisting base must be a second field.

**(3) Stage-2 sketch.**
- Fields:
  - F is totally real, degree n, with F ∩ ℚ(ζ_{2^∞}) = ℚ (that is, √2 ∉ F).
  - K = ℚ(√−d), unchanged.
  - K' := FK = F(√−d), which is CM.
  - H = H_f^CM.
  - E := H·K(ζ_{q₁}), with d chosen so that √−d ∉ H(ζ_{q₁}).
  - Then E/K' is abelian with Gal(E/K') ≅ Gal(H(ζ_{q₁})/F), a quotient of the CM ray class group
    mod f·q₁∞. E/K is not Galois unless F/ℚ is.
- Places: Φ ≅ Hom_K(E,ℂ) still holds (`algHom_eq_of_mk_eq` needs only K imaginary). But Φ is now a
  **free Gal(E/K')-set with n orbits** (one per real embedding of F), not a group.
- Replacement for `placeClass`: the class map Φ → G_f := Gal(H(ζ_{q₀})/F), taken fibrewise
  (after choosing a base point per orbit). Then:
  - a-places are the kernel;
  - b-places are the c-coset;
  - `placeOfInt(−n)·τ` becomes Frob_𝔫·c acting on τ, for ideals 𝔫 of F.
  - Target χ: characters of G_f. `logDerivMean` becomes Σ_ψ [L′/L(ψ·χ_K∘N) − L′/L(ψ)].

| Step | Status |
|---|---|
| PrimeSums counting via a hom, translation, kernel and the c-coset | generalises (n-fold bookkeeping) |
| Λ_K(n) becomes Λ_F(𝔫)(1 − χ_K(N𝔫)); degree ≥ 2 𝔭 dropped | generalises (stage-1 (1)) |
| MarkedPrimes 2-adic LTE and odd o₀ (cyclotomic projection only; N𝔭 = p) | generalises if F ∩ ℚ(ζ_{q₁}) = ℚ. Otherwise an index factor, so new work |
| Induced primes: the fibre of σ_j lands over 𝔭_j \| p, a different 𝔭 per fibre. Restrict exceptional p to p split completely in F (positive density, Chebotarev) | new work |
| Every product τ·σ of **two general places** (not Frob·place), e.g. `phi_mul`, and WeilData `v • w` with v ∈ Φ acting on finite places, must become a Gal(E/K')-action or a p-adic-embedding bijection | new work. **Open** if some proof needs a group law on Φ across fibres. Not audited; ~20 files use `placeClass` |
| Stage-1 steps 3, 9 (new work) and 10 (anticyclotomic upper bound) | unchanged; step 10 still **open** |

**Verdict: SURVIVES.** No declaration found forces F = ℚ. The ZMod arithmetic sits on the cyclotomic
projection, and the abelian group needed is Gal(E/K'), which is abelian over F. K must remain
ℚ(√−d), so "K = CM quadratic over F" is the wrong substitution. The right one is the two-field set-up
K ⊂ K' = FK.


Next cheap test: grep `grh/src/New` and `grh-compact/src/New` for `* σ`, `τ * `, `mul_comm`, `phi_mul` and
`galOfPlace` applied to a non-`placeOfInt` place.

## an internal decision AUDIT (2026-11-28, inline): every product of places, classified

Method: `gh api` code search for `phi_mul` and `galOfPlace` (19 and 14 hits; 10 files in `grh/src`, the
rest are `grh-compact` twins). Raw reads of the 10 `grh/src` files (6,246 lines), grep for `* `, `⁻¹ *`,
`mulLeft`, `orderOf`, `→*`, then a read of each hit. The question: does any proof need a group law on Φ
**across** Gal(E/K')-fibres, which the general-n set-up (Φ = free Gal(E/K')-set with n = [F:ℚ] orbits) lacks?

| Use | File, line | What it really needs | Port |
|---|---|---|---|
| `phi_mul` definition; CM type `Φ v = lift ∘ σ_v` | FieldsAndPlaces 278-377 | Φ v ∘ g for g a Galois element: a right action, not a product of two places | right Gal(E/K')-action on Hom_K(E,ℂ). Easy |
| Norm = product of conjugates | FieldsAndPlaces 516 | Φ₁(N y) = Π_v Φ_v(y) | holds for any separable E/K (embedding form). Easy |
| `coe_trace_eq_sum` | TightFrames 194 | Tr_{E/K} = Σ over embeddings | general. Easy |
| Different at `galOfPlaceInt u` | TightFrames 271 | valuation of g·P'(ζ) | use the embedding Φ_u directly; P'(ζ) ∈ K(ζ) ⊂ E. Easy-medium (E/K no longer monogenic: different = cyclotomic part × d(HK/K), coprime to q₁ if f is) |
| `placePerm` (σ ∈ Aut(ℂ/K) permutes places) | PrimeDecomposition 49-64 | σ ∘ Φ_v is again an embedding over K | left Aut(ℂ/K)-action on Hom_K(E,ℂ); no group law. Easy |
| `v • w` on finite places; `u⁻¹v` fixes no prime above split p | WeilData 114-118, ShortVectors 180 | distinct embeddings give distinct primes above p (p split) | p-adic-embedding bijection Hom(E,ℚ̄_p) ↔ primes above a totally split p. Easy-medium |
| `placeClass y` with y = ratio of two places, compared on ζ | LocalLoss 214 | exponent k with Φ_g(ζ) = Φ_{g'}(ζ)^k | define k from ζ-values alone (exists for any two embeddings). Easy |
| Frob·c acting on places; orders, orbits, residue degrees | MarkOperator 150-401, MarkedPrimes 150-305, ThetaProducts 142-171 | `placeOfInt(-p)` = Frob_p·c, an element of Gal(E/K) acting on τ | fibrewise: on fibre j act by Frob_{𝔭_j}·c ∈ Gal(E/K') (p split in F). Medium, see risk (R2) |
| **Tight-frame orbit** {ζ^i · σ_ρ(y) : ρ ∈ Gal(E/K)} | ShortVectors 229-253 | Σ_ρ \|Φ(τρ)y\|² independent of τ: reindexing by `Equiv.mulLeft τ` over the **whole** group, plus ζ-powers separating all places | **the one essential use.** Over Gal(E/K') the sum depends on the fibre, and ζ-powers do not separate places that agree on K(ζ). Needs a new construction, see (R1) |

**Verdict: the kill point PASSES.** No proof multiplies two general places as a group law except the
tight-frame orbit, and that use has a plausible replacement:

- **(R1) Tight frames without a Galois group.** What is needed is a family w in the lattice 𝔞₀ with
  Σ_w Φ_σ(w) conj Φ_τ(w) = L·δ(σ,τ) on the CM type, in two lengths L, L' prime to each other and to q₁.
  In K-coordinates this says L·G⁻¹ = Σ c_w c_w^* with c_w ∈ O_K^m, where G is the Gram matrix of
  𝔞₀. G⁻¹ is positive-definite Hermitian with entries in K. Rationally, LDL* with positive rational
  pivots, and each pivot a sum of four rational squares (Lagrange), gives such a decomposition. Clearing
  denominators gives a frame of length L for every L in a fixed multiple of ℤ. The only obstruction is
  local at the primes ℓ | q₁, where L must be a unit. There 𝔞₀ ⊗ ℤ_ℓ is the cyclotomic lattice tensored
  with an unramified extension (choose f prime to q₁), so the authors' ℓ-adic computation
  (`dualResolutionFactor`, the β-cross-term trick) should carry over unchanged. **New work, medium. No
  obstruction seen.**
- **(R2) Fibre-dependent Frobenius orders.** The residue degree of the places over 𝔭_j is the order of
  Frob_{𝔭_j} in Gal(E/K'), and it can differ from fibre to fibre (same cyclotomic part, different
  H-part). The 2-adic LTE and odd-o₀ arithmetic use only the cyclotomic projection, which is the same
  on all fibres. `q_inducedPlace` and `isLargeDegree_of_le_card` become fibrewise statements, with a min
  over j.
  - Risk: exceptional primes are **small** (p ≤ x₁). If the argument needs a lower bound on how many
    exist, adding "p split in F" needs an unconditional Chebotarev count in F̃(ζ_{q₀}) at scale x₁.
    That could be circular (GRH-strength) unless x₁ is large compared with the conductor.
  - **This is the next kill test** (stage 3, item 1).

still dominated by step 10 (the anticyclotomic Selmer **upper** bound over CM fields).

## STAGE 3 SKETCH: what a full proof would consist of, in order of risk

1. **Kill test (R2), inline, ~10k.** Find where `IsExceptional` primes are counted (grep `card` and
   `exists` near `IsSmallNonsplit`, plus `x₁` in `New/UpperBound`). Find how large x₁ is compared with
   q₀, d and the conductor.
   - Pass: either (a) no lower count is needed (the marks use whatever primes exist), or (b) x₁ is
     polynomially larger than the conductor of F̃(ζ_{q₀}), so an unconditional Chebotarev bound
     (Lagarias–Odlyzko with the Stark/Siegel-zero term, or Thorner–Zaman) suffices.
   - Fail: a count needed at a scale only GRH reaches. Then change angle: drop "split in F" by working
     with degree-1 primes of F one fibre at a time.
2. **Step 10 literature check, ~15k (Sonnet Explore).**
   - Is there any 2024-2026 upper-bound divisibility for anticyclotomic Iwasawa main conjectures over CM
     fields? Candidates: Hsieh's ordinary CM main conjecture (JAMS 2014) for the lower bound;
     Büyükboduk–Lei; Jetchev–Nekovář–Skinner; Kings–Sprang (Eisenstein–Kronecker classes for CM fields,
     an Euler system candidate); Burungale–Castella–Skinner.
   - Also check whether the GRH proof's step 10 really needs the full upper bound, or only a
     congruence-number inequality that Hida's method gives.
   - Kill: an upper bound is required and no Euler system exists over CM fields of degree > 2. Then
     restrict F to the cases Kings–Sprang cover, if any.
3. **(R1) write-up, inline, ~10k.** The rational sum-of-Hermitian-squares frame, plus the ℓ-adic unit
   check at ℓ | q₁ against `dualResolutionFactor`.
4. **Remaining stage-1 new work (steps 3, 9).** Re-cost after items 1-2.
5. **Assembly memo.** List the ~20 files to rewrite with their status. Not formalisation: Lean is a later
   decision for the project lead.

Budget: an internal decision gave 28k + 80k = 108k. Spent ~12k this stage (inline reads). The 36k per-agent cap
(a third of what remains) is respected. Items 1 and 3 are inline; item 2 is one Explore agent.

### Stage 3, item 1 result (R2): PASS (a), tentative

Read: module headers and grep of `UpperBound/Size/ShortColumns` and `UpperBound/Divisibility/JetExponent`.
Search hits for `IsExceptional` and `IsSmallNonsplit` in `grh/src`: MarkOperator, MarkedPrimes,
ShortColumns, JetExponent, LocalDivisibility, HeckeEdges, ValuationAtNonSplitPrimes.

The gain is summed over **every** small non-split p < x₁. For a non-exceptional p,
`mul_collisionSum_le_loss` bounds the collision loss. Exceptional p are the bad case that the marks
(MarkedPrimes/MarkOperator) control from above. Nothing found asks for exceptional primes to exist, or
counts them from below.

In the general-n set-up, the sum runs over pairs (p, fibre j) with 𝔭_j of degree 1. The degree ≥ 2 fibres
are already dropped from the weight (stage-1 (1)), so no "split completely in F" restriction and no
Chebotarev count are needed.

Tentative because HeckeEdges and LocalDivisibility were not read. Next cheap confirmation: grep those
two files for `∃ p` and for `card` over primes.

### Stage 3, item 2 result (step 10): no longer "no Euler system". Two 2025-26 papers move it

Done inline: one web search, plus arXiv API abstracts. Full texts not read.

- **Yu-Sheng Lee, arXiv 2508.05861 (Aug 2025), "Anticyclotomic Euler systems for CM fields."**
  - Setting: a general CM extension K/F, an odd ordinary prime p, a finite-order anticyclotomic ψ.
  - When K has a degree-one place above p, Lee builds an Euler system (Urban's method) and proves one
    side of the anticyclotomic main conjecture **with p inverted**.
  - The Euler-system side is the Selmer **upper** bound we needed. Caveat: "p inverted" loses
    μ-invariant and p-power information. The GRH proof's divisibility bounds are prime by prime, so
    whether that suffices is the open check.
- **Kim Tuan Do, arXiv 2610.28196 (Oct 2026).**
  - An anticyclotomic Euler system for self-dual Hecke characters over an **imaginary biquadratic**
    K₀, giving the **full** Iwasawa–Greenberg main conjecture there (it generalises Rubin).
  - An imaginary biquadratic K₀ is exactly K' = F(√−d) with F real quadratic, so this is the **n = 2
    case of our set-up**.

**Consequence: narrow the general totally real case to F real quadratic first.**
- Target: GRH for totally odd Hecke characters of a real quadratic field.
  is new.
- Step 10 for n = 2 is plausibly covered by Do. Open: does the GRH proof need self-dual characters
  only, and at which primes (Do's p-hypotheses)?
- For n > 2, Lee 2508.05861 is the partial input; p inverted is the gap.

  stage-1 steps 3 and 9, and the hypotheses on p in Do).

Next cheap test, ~10k:
1. Read Do's main theorem hypotheses (p split or inert in K₀; self-dual condition).
2. Match them against which primes and which characters the GRH proof's step 10 consumes.

# Extending Alpöge's method to Hecke L-functions of real quadratic fields

*Preprint draft, November 2026. Not peer reviewed.*

**Lee Marshall**, Independent researcher (leemarshall1113@gmail.com). A collaborator who closes the open items below joins the author list.

## Abstract (draft)

Alpöge's proof of GRH for Dirichlet L-functions uses that its auxiliary CM field is cyclotomic in about a dozen places. For a CM field E abelian over a real quadratic F, we give replacements or state the remaining porting obligations at each cyclotomic use:
- an explicit odd Tate–Shafarevich bound (Theorem A). It is a direct consequence of integral Brumer–Stark at ℓ = 2 (Dasgupta–Kakde–Silliman–Wang) and of Gambheera–Popescu at odd ℓ. We make it explicit for the cocycle module the proof uses, and claim no novelty for it in substance;
- tight frames without ζ-separation of places;
- zero-free quadratic twists of degree-2 Hecke L-functions, via Heath-Brown's quadratic large sieve;
- zero detection over F;
- the non-abelian Galois bookkeeping;
- an idelic substitute for a principal generator of the different, in the WeilData construction (F13, F14) and in the filling data (Route B).

With these we reduce the Riemann hypothesis for ζ_{L₀}, where L₀ is a CM abelian extension of a real quadratic field F, to a short list of explicitly stated porting items (Theorem B). L₀ is chosen to contain the field cut out by any given totally odd or totally even Hecke character χ of F, so the reduction covers L(s,χ) for all such χ. (ζ_F and the Galois-invariant χ already follow from Alpöge's Dirichlet theorem.) Section 1.1 (added in v1.1) records consequences, conditional exactly as Theorem B: GRH for the Artin L-functions of Galois extensions of ℚ that are totally real or CM and abelian over a real quadratic field, and RH for ζ_F of every totally real cubic field and of every quartic field that is totally real or CM with a real quadratic subfield. We are working on the open items and invite collaboration on them.

## 1. Main results

**Theorem A** (explicit odd-Sha bound; an input, not claimed as new in substance). The statement and proof are in [THEOREM-A.md](THEOREM-A.md). All referee and citation fixes are merged, and its novelty section is narrowed: odd ℓ is GP 7.16 plus Poitou–Tate; ℓ = 2 with F = ℚ is Burns–Greither plus Flach; general F follows from DKSW by descent, and probably from Kurihara 2025 Thm 4.1.

**Theorem B** (conditional). Assume (I) and (II), including the WeilData step below. Let F be a real quadratic field and χ a finite-order Hecke character of F that is totally odd or totally even. Then every zero of L(s, χ) with 0 < Re s < 1 has Re s = 1/2. (For ζ_F, and for every χ = ψ∘N_{F/ℚ} fixed by Gal(F/ℚ), this already follows from Alpöge's theorem, since L(s, ψ∘N) = L(s,ψ)·L(s,ψχ_{d_F}). The new content is the χ with χ^σ ≠ χ.)

**WeilData step (closed on paper).** Construct α from local generators of the inverse relative different, prove `self_dual` and |α|_𝔸 = N_{E/ℚ}(𝔇_{E/K})^{1/2}, and verify the `chiFin α` and `vacuumRoot` consumers (source: `WeilData.lean` l.173, l.278-295, l.456-510, which use a global generator of the different). This step is needed for every real quadratic F, including when 2 and 3 are unramified (inert 2 or 3, and ramification in the fixed part of q₀). A proposed proof on paper is F13-R1E-DIFFERENT (with the correction δq₁ for q₁ at `q₁_mul_alpha_mem`, consistent with F7's δ-sites); F13 with F14 (the δq₁d size argument) closes it on paper, after two hostile reviews: Codex (FIXABLE, fixes adopted) and an independent Fable review (CLOSED, five bookkeeping corrections adopted). It uses δ := |disc H̃(ζ_{q₀′})|, and it relies on Route B's replacement of the different generator elsewhere (F18, F21), which is still under review. Not Lean-checked.

*Status: a conditional reduction, not yet a theorem.* We claim: **if** the external results (I) hold as stated **and** the porting lemmas (II) hold, then Theorem B holds. Most lemmas in (II) have a proof on paper in the file named and have passed at least one hostile review (Codex, and for F1–F7 also an independent Fable review). **The last verification items** (stated exactly in F12-LAST-CHECK-REPAIRS §1.4 and §2) were:
- the full T-local sieve body (`GlobalSieve`);
- the ported proofs of the three independent inputs of `star_inequality`: `span_short′`, `indexLe′` (integrality at l ∣ N𝔞, where the string tori twist the lattices) and `integral_forms_long′`.

All four now have proofs on paper that have passed a hostile review (Fable). Route B's replacement of the deltaE half of `LevelIdeles` and its consumers (F18, F21, F24, F25, F28) is now also closed on paper. Three hostile reviews found no gap, and their fixes are adopted. The only frame-side bound it needs at ShortVectors l.736 is an upper bound, which follows from R1-S-PRIME Lemma D (F28 review, Lemma B.4). The four items in detail:
- **The sieve body** (F15, F20, F22). A hostile review found no gap. Its one statement-level fix is adopted: keep the self-dual `charOnPlaces` and put the twist in the Poisson frequency. The energy estimate (`EnergyEstimate` l.208) does not port literally. It closes at the generic normalisation κ_gen = M·rd/2π (F22), provided Λ_gen replaces the frame-scale product at every place F22 lists. A hostile review found no leftover factor; its fixes are adopted. The caller obligation on the α-twisted heads at `EnergyEstimate` l.590-615 is closed on paper in F27, with the corrections F29 makes. It went through two hostile reviews; both found no gap, and their fixes are adopted. The twist enters through a single identity, t⁻¹·weylElem(p)·t = weylElem(α·p) with α_a = (aā)^{w_a}. `cosetAmplitude_eq_kloostermanSum_smul` keeps its statement, and nine signatures change. The head density cancels exactly against r_gen, so no factor growing in k remains. The besselLatticeBasis sites all close as well. The sieve body is therefore closed on paper, conditional on F15's twisted GlobalSieve and on F22's r_gen.
- **`span_short′` and `indexLe′`** (F16): closed on paper. This is conditional on four inputs: the stipulation rad δ | q₀ (RB1G §1.2), the conductor change q₁d → δq₁d (F7), δ ≤ constantBound (F14), and F16's correction sections. A hostile review found no gap. The integrality clause of the ported seesaw lemma they rely on is proved in F23, where a second hostile review also found no gap; both reviews' fixes are adopted.
- **`integral_forms_long′`** (F19): closed on paper. A hostile review checked the frame argument independently and found no gap; its citation fixes are adopted. Theorem C′ still rests on Theorem A and on (I), as stated there.

The restated `exists_spaceY_xFin_eq′`, on which the twisted lattice factorisation in `Fits′` rests, is closed on paper (F17 with its Codex review, fixes adopted). The ported `IsNear.norm_map_leadingMinor_sq_le` and the `minorNorm′` comparisons are closed on paper (F15 §2 and F20, with a hostile review that found no gap). Nothing has been checked in Lean. Input (I)7, that every step of Alpöge's development not in (II) carries over unchanged, rests on reading and searching, not on a rebuild:
- the field and place audit (EXTENSION-STAGE1);
- a 57-file sweep of cyclotomic uses (R5);
- a sweep of all 803 source files for commutativity uses on the Galois group (F11). Every BREAK it found is one already handled in R7 (D2, D3) and R8/N1, and none comes from Γ being non-abelian. Eight `simp_all`/`grind` sites can only be settled by a rebuild.
A Lean rebuild of the source with a non-abelian Γ is under way. Until it, or a referee, confirms (I)7, Theorem B should be read as this reduction.

*(I) External inputs, used exactly as stated:*
1. Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark conjecture over ℤ*, arXiv:2310.16399, Thm 2.4. **Preprint, with no journal reference as of 2026-11-28.** Used for Theorem A at ℓ = 2.
2. Deligne–Ribet, Invent. Math. 59 (1980), (0.4), (0.5), (8.2). Used for Theorem A at ℓ = 2.
3. Gambheera–Popescu, Res. Math. Sci. 12 (2025), Paper 95 (arXiv:2303.13603), Thm 7.16 and the integrality statement (2.4) (Prop. 7.17 is not used). Used for Theorem A. Theorem A also uses Poitou–Tate duality and standard facts of étale cohomology of number rings (as cited in THEOREM-A.md).
4. Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72 (1995). Theorem 1 only. Used for R3, the zero-free quadratic twists. Statement checked against Liu's restatement (arXiv:2505.09637, eqs. (2) and (10)) and, by the Codex last check, against the original paper.
5. For the fixed real quadratic F and each narrow ray modulus 𝔮 with 4d_F(N𝔮)² sufficiently large, Zaman's Theorem 1.1 with r = 1 bounds the product over all characters modulo 𝔮 as follows: ∏_{χ mod 𝔮} L(s,χ) has at most one zero in σ ≥ 1 − 0.0875/(log d_F + ¾ log N𝔮 + 2ν(2)), |t| ≤ 1, and such a zero is real and belongs to a real χ (Zaman, J. Number Theory 162 (2016) 312–375, arXiv:1502.05679, Thm 1.1). Also used: Zaman's explicit formula (Lemma 2.2) and gamma-factor bound (Lemma 2.3), for primitive non-real characters before the imprimitive factors are restored. Only the low-height region is used, on the disc |s−1| ≤ 1/X with log N𝔮_{Q,fin} ≤ 4A log X + O(1), through the prime-window theorem (PW-H̃) of F7 for p₀, p₁, N and the level primes (R5, R7 D5). Use the common omitted set S₀. For each of the finitely many fixed real characters χ₀ (through G_{(q₀d)²}), the pole-removed function ℰ_{χ₀} satisfies ℰ_{χ₀}(1) ≠ 0, so it is zero-free with bounded logarithmic derivative on the eventual disc (F7 §1.3, F9, F12 §3.3). The Zaman statements were read on arXiv; Lemmas 2.2-2.3 through a summary only. Goldstein, Trans. AMS 149 (1970), is the classical Siegel–Walfisz analogue. The earlier citation "Mitsui (1968)" could not be confirmed and is withdrawn.
6. Hecke's functional equation and analytic continuation for Hecke L-functions of F, and the prime ideal theorem over the fixed field F with a quantitative error term (for the cutoff remainders), with S₀-imprimitive Euler factors. Used in zero detection over F and in R3. Classical (Hecke 1918/1920; e.g. Neukirch, *Algebraic Number Theory*, VII.8 and VII.13). Not in Mathlib.
7. Alpöge's proof of GRH for Dirichlet L-functions, Lean development lsernau/grh-lean at commit 72fead102f66. Every step not listed in (II) is used unchanged. **This is the input with the least coverage; see the Status note above.** Class field theory for F (Artin reciprocity and the existence of ray class fields) is used throughout, as in the source over ℚ.

Kurihara 2025 is cited only for priority (Theorem A). It is not an input.

*(II) Porting lemmas (one per row of §3).* There is one per row of §3:
- R1 (with F1, F9 b), and the WeilData step above (R1-E; F13, F14);
- R2;
- R3 (with F5, F6, F9 c);
- zero detection;
- R4 via Route B: RB1, RB2, RB1G;
- R5;
- R6;
- R7, including D2/D3, which replace `placeMulEquiv` by a surjection with a section;
- R8 (with F4);
- o₀;
- N1–N5 (ASSEMBLY-MEMO, F11 (B));
- WeilData δq₁α and δq₁d ∈ 𝔇_E (F2, F7 item 2);
- the prime-window theorem (PW-H̃) (F7, F9 a);
- the size substitution of Corollary B (the step-9 bound of [THEOREM-A.md](THEOREM-A.md), not Theorem B);
- the parameter order (F3).
The three load-bearing chain statements are written out exactly in F10-CHAIN-STATEMENTS.md:
- the twisted seesaw/period interface;
- the normalised sieve and its remaining terms, with unipotentCovolume := C/Λ_gen;
- `star_inequality`, which holds verbatim.
With the Poisson quotient w_gen restored (F12 §1), the composed check from sieve through filling to the main inequality matches constant for constant, assuming the unverified items listed in the Status note; G2's pairing bound and discriminant ratio are exact identities. logLevelMin and `Fits′` are as restated in F12 §2. Two earlier passages are superseded: RP-ROUTE-B (I3) and RB2 §1 main term. The parameter order is: χ, then H̃, then q₀ (with 2·cond(M_ab) | q₀, rad(disc H̃) | q₀ and q₀ ≥ C(H̃)), then δ := |disc H̃(ζ_{q₀′})|, then d, then x.

*Scope.* Under (I) and (II), the method gives RH for ζ_{L₀}, L₀ = H̃(ζ_{q₀}). Characters with mixed signs at the two real places are not covered, because E must be CM (MISREADING-AUDIT (a)).

### 1.1 Corollaries (added in v1.1)

*Conditionality.* Lemma 1.1 is elementary and unconditional. Corollaries 1.2–1.5 are deduced from Theorem B and are conditional exactly as it is: they assume (I) and (II), including the WeilData step, and use nothing else beyond class field theory and Artin formalism. They are proved no more than Theorem B is, and the Status note above applies to them unchanged. Lemma 1.1 and Corollary 1.2 passed a hostile review (Fable); Corollaries 1.3–1.5 passed a hostile review (Fable) and a referee read (Codex), whose fixes are adopted. Nothing here is machine-checked.

*Notation.* F is real quadratic, with discriminant d_F, real places v₁, v₂ and Gal(F/ℚ) = ⟨σ⟩. For a finite abelian L/F, c_i ∈ Gal(L/F) is the complex conjugation at v_i. A character θ of Gal(L/F) is a finite-order Hecke character of F, and θ(c_i) = θ_{v_i}(−1) is its sign at v_i.

**Lemma 1.1** (signature lemma). Let L/F be finite abelian with G = Gal(L/F). The following are equivalent:
1. every character of G is totally odd or totally even;
2. c₁ = c₂ in G;
3. L is totally real or CM.

If L is the narrow ray class field mod 𝔪, so that G = Cl⁺_F(𝔪), they are also equivalent to:
4. there is a totally positive unit u of O_F with u ≡ −1 mod 𝔪.

In general the characters satisfying (1) are those of G/⟨c₁c₂⟩, and L^{c₁c₂} is the largest subextension that is totally real or CM. For the narrow ring class field of any order O ⊆ O_F, c₁ = c₂ always. In particular this holds for the narrow Hilbert class field.

*Proof.*
- **(1)⇔(2).** θ(c_i) is the sign of θ at v_i, and the characters of G separate its points.
- **(2)⇒(3).** If c₁ = c₂ = 1, both real places split completely and L is totally real. If c₁ = c₂ = c ≠ 1, both split completely in L^c, so L^c is totally real, while every place of L above v₁ or v₂ is complex and [L : L^c] = 2. So L is CM.
- **(3)⇒(2).** In a CM field, complex conjugation is the same automorphism under every complex embedding. In a totally real field each c_i = 1.
- **(2)⇔(4).** c₁c₂ is the class of the idele that is −1 at both real places and 1 elsewhere. Multiplying by the principal idele −1, it is also the class of the idele −1 at every finite place. Choose γ ∈ O_F with γ ≡ −1 mod^× 𝔪 and γ totally positive. Then c₁c₂ is the class of (γ)^{−1} in Cl⁺_F(𝔪). That class is trivial iff (γ) = (δ) with δ ≡ 1 mod^× 𝔪 and δ totally positive, that is, iff u = γ/δ is a totally positive unit with u ≡ −1 mod 𝔪. (The case 𝔪 | 2 is u = 1.)
- **Ring class fields.** P⁺(O) contains every (γ) with γ totally positive and γ congruent mod f to a rational integer prime to f, where f is the conductor of O. The γ above qualifies, since −1 ∈ ℤ.
- **Examples** (checked by hand in the review). For F = ℚ(√2) and 𝔪 = (3), ε⁴ = 17 + 12√2 ≡ −1 mod 3 and ε⁴ ≫ 0, so every character of Cl⁺_F(3) is totally odd or totally even. For F = ℚ(√3) and 𝔪 = (5), ε = 2 + √3 has ε³ = 26 + 15√3 ≡ 1 mod 5, so the totally positive units never reach −1 mod 5, and characters of mixed signature occur. ∎

*What is new.* Nothing: this is elementary class field theory. We record it because it says exactly which abelian L/F Theorem B reaches.

**Corollary 1.2** (Artin L-functions over ℚ; conditional as Theorem B). Assume (I), (II) and the WeilData step. Let L/ℚ be Galois with F ⊆ L, L/F abelian, and L totally real or CM. Then for every representation ρ of Gal(L/ℚ), every zero of the Artin L-function L(s, ρ) with 0 < Re s < 1 has Re s = 1/2.

*Proof.* Let A = Gal(L/F). It is abelian of index 2 in G = Gal(L/ℚ). It suffices to treat irreducible ρ, since L-functions of sums are products. Let θ be a character of A occurring in ρ|_A. By Frobenius reciprocity ρ ⊆ Ind_A^G θ, so dim ρ ≤ 2.
- **dim ρ = 1.** ρ factors through the abelian group Gal(L^{ab}/ℚ), so by Kronecker–Weber L(s, ρ) is a primitive Dirichlet L-function, and Alpöge's theorem applies.
- **dim ρ = 2.** Then ρ = Ind_A^G θ with θ ≠ θ^σ, and L(s, ρ) = L(s, θ) by Artin formalism, with θ read as a primitive Hecke character of F by Artin reciprocity. By Lemma 1.1, θ is totally odd or totally even, so Theorem B applies. ∎

*Remarks.*
- Artin's holomorphy conjecture for these G is classical and unconditional: every irreducible ρ is one-dimensional or induced from a character of A, so L(s, ρ) is entire by Hecke (for ρ ≠ 1). Only GRH needs Theorem B.
- The groups G have an abelian subgroup of index 2, and need not be non-abelian: L = ℚ(ζ₅) ⊃ F = ℚ(√5) satisfies the hypotheses with G cyclic of order 4. For the narrow ring class fields of F, conjugation by a lift of σ acts on A by inversion, so G is non-abelian as soon as A has an element of order greater than 2. The paper's own L₀ = H̃(ζ_{q₀}) is covered too, and is non-abelian over ℚ whenever H̃ is.
- If L/F is abelian and L is totally real or CM but L/ℚ is not Galois, apply the corollary to the Galois closure L·L^σ. It is again abelian over F and again totally real or CM.
- For irreducible ρ of dimension 2, ρ(c) = ±1 for complex conjugation c, because θ is totally odd or totally even. So these ρ are of the type attached to Maass forms of eigenvalue 1/4, not to holomorphic weight-one forms; the latter come from θ of mixed signature, which are not covered.

*What is new.* Alpöge's theorem supplies GRH for the one-dimensional Artin factors. For the groups in this corollary, the two-dimensional irreducible factors are covered by Theorem B under its stated hypotheses. The corollary is Theorem B restated in the language of Artin L-functions: immediate from Theorem B, and the most quotable form of it.

**Corollary 1.3** (totally real cubic fields; conditional as Theorem B). Assume (I), (II) and the WeilData step. Let F be a totally real cubic field (in this corollary only, F is cubic and the real quadratic field is K). Then every zero of ζ_F with 0 < Re s < 1 has Re s = 1/2.

*Proof.* If F/ℚ is cyclic, ζ_F is a product of Dirichlet L-functions and Alpöge's theorem applies. Otherwise D_F > 0 is not a square, the Galois closure N = F(√D_F) is totally real with group S₃, and K = ℚ(√D_F) is real quadratic with Gal(N/K) cyclic of order 3. By Artin formalism ζ_F = ζ·L(s, ψ), where ψ is a character of order 3 of Gal(N/K), read as a primitive Hecke character of K. ψ is totally even, since ψ_v(−1) = ±1 has order dividing 3, and ψ^σ = ψ̄ ≠ ψ. Theorem B applies to ψ, and Alpöge's theorem to ζ. ∎

*What is new.* Nothing beyond Theorem B: this is Corollary 1.2 applied to N, and the factorisation is classical (Hasse). We state it because it is the simplest non-abelian case: ζ_F/ζ is the L-function of a dihedral Maass form, a two-dimensional factor that lies outside the direct Dirichlet factorisation. It uses only the totally even case of Theorem B. Complex cubic fields are not covered: there the same induction is from the imaginary quadratic field ℚ(√D_F).

**Corollary 1.4** (quartic fields; conditional as Theorem B). Assume (I), (II) and the WeilData step. Let M be a quartic field that is totally real or CM and has a real quadratic subfield k. Then every zero of ζ_M with 0 < Re s < 1 has Re s = 1/2. In particular this holds for every quartic CM field, taking k its maximal totally real subfield.

*Proof.* Artin formalism in the two quadratic extensions gives ζ_M(s) = ζ_k(s)L(s, χ_{M/k}) = ζ(s)L(s, χ_k)L(s, χ_{M/k}). At each real place of k the local character is trivial if the place splits in M and is the sign character if it becomes complex, so χ_{M/k} is totally even when M is totally real and totally odd when M is CM. If M/ℚ is Galois, its group is C₄ or V₄; the character of Gal(M/k) extends in exactly two ways to Gal(M/ℚ), and Artin induction gives L(s, χ_{M/k}) = L(s, η₁)L(s, η₂) with η₁, η₂ the corresponding primitive Dirichlet characters, so Alpöge's theorem applies to every factor. Otherwise the non-trivial automorphism σ of k/ℚ exchanges M with a distinct quadratic extension of k, so χ_{M/k}^σ ≠ χ_{M/k}; Theorem B applies to L(s, χ_{M/k}) and Alpöge's theorem to the other two factors. (A quartic whose Galois closure has cyclic group is itself Galois. In the non-Galois case the closure MM^σ has group V₄ over k and D₄ over ℚ, and is totally real in the even case and CM in the odd case.) ∎

*What is new.* Only the non-Galois cases go beyond Alpöge. They have group D₄ and use the two-dimensional Artin factor supplied by Corollary 1.2 for the Galois closure. Quartic fields of signature (2,1), and quartic fields without a quadratic subfield (groups A₄ and S₄), are not covered.

**Corollary 1.5** (subfields; conditional as Theorem B). Assume (I), (II) and the WeilData step. Let N/ℚ be Galois, totally real or CM, with Gal(N/ℚ) having an abelian subgroup of index 2. Then ζ_M satisfies RH for every subfield M ⊆ N.

*Proof.* Write G = Gal(N/ℚ) and H = Gal(N/M). If G is abelian, every irreducible Artin factor is a Dirichlet L-function and Alpöge's theorem applies. Otherwise choose an abelian subgroup A of index 2. If N is totally real, K = N^A is real quadratic. If N is CM, its maximal totally real subfield N⁺ is preserved by G, so the non-identity element c of Gal(N/N⁺) is central; c ∉ A would make G = A × ⟨c⟩ abelian, so c ∈ A and K = N^A ⊆ N⁺ is real quadratic. Corollary 1.2 applies with F = K. Artin formalism gives ζ_M(s) = ∏_{ρ ∈ Irr(G)} L(s, ρ)^{dim ρ^H}, the multiplicities of the permutation representation on G/H. The trivial representation occurs once and gives ζ(s). Every other factor is entire, its representation being one-dimensional or induced from a non-trivial character of A, so every zero of ζ_M in 0 < Re s < 1 is a zero of one of the factors. ∎

*Remark.* The non-Galois cases of Corollaries 1.3 and 1.4 follow by taking the Galois closure, with group S₃ and D₄ respectively. The totally real or CM hypothesis provides the uniform parity used in the proof. For a D₄ quartic M of signature (2,1), one real place of its quadratic subfield k splits and the other becomes complex, so χ_{M/k} has mixed signature and Theorem B does not apply to that factor. Sources: the working notes P1-COROLLARIES and P3-CUBIC-QUARTIC-COROLLARIES (not included in this version), with the fixes of their hostile reviews (P1-REVIEW-FABLE, P3-REVIEW-FABLE) and of the Codex referee report [reviews/CODEX-COROLLARIES-REVIEW-2026-11-29.md](reviews/CODEX-COROLLARIES-REVIEW-2026-11-29.md) adopted.

## Related work (added in v1.2)

On 2026-11-29 at 18:43 UTC, AxiomMath published a Lean 4 proof of the extended Riemann hypothesis for the Dedekind zeta function of every totally real field. It also covers totally even or totally odd ray-class characters of totally real fields, Dirichlet characters composed with the norm over totally real and CM fields, and fields with central complex conjugation. [AxiomMath repository](https://github.com/AxiomMath/erh-totally-real)

Like ours, their proof builds on Alpöge’s Lean proof of GRH for Dirichlet L-functions. The Lean proof uses three published theorems as axioms.

- The averaged Colmez conjecture (Yuan–Zhang).
- The Brumer–Stark conjecture (Dasgupta–Kakde).
- Its integral form at 2 (Dasgupta–Kakde–Silliman–Wang).

Our Theorem B appears to be the degree-two case of AxiomMath’s `totallyReal_uniformSign`. Our v1.1 corollaries follow from their results in the same way. Their result is strictly more general and is formalized in Lean relative to those three theorems.

Baiying Liu submitted v1 of *On the Generalized Riemann Hypothesis for Totally Real and CM Fields* (arXiv:2612.00545 [math.NT]) on 2026-11-30 at 23:30:50 UTC. The paper states its theorems unconditionally. Theorem 1.1 gives RH for the Dedekind zeta function of every totally real or CM field. Theorem 1.2(a) gives the corresponding zero and pole statement for Artin L-functions of Galois extensions whose top field is totally real or CM. [Liu’s paper](https://arxiv.org/abs/2612.00545)

For a finite-order Hecke character of a totally real field, Liu’s Theorem 1.2(b) says that the cyclic field it cuts out is totally real or CM exactly when the signs at all real places agree. It gives GRH for those characters and their imaginary norm twists, with a parallel result over CM fields. Theorem 1.2(b) contains the CM-descent equivalence we used and the uniform-sign case of our Theorem B. Liu’s results are more general.

On 2026-12-12 OpenAI added to its openai/math collection a manuscript dated 2026-12-11, *The extended Riemann hypothesis for Dedekind zeta functions*. It states, unconditionally, a proof of the extended Riemann hypothesis for the Dedekind zeta function of every number field (Theorem 1.1). Its Corollary 1.2 extends this to finite-order Hecke L-functions and Artin L-functions over any number field. If correct, it contains all of our results. [OpenAI’s manuscript](https://github.com/openai/math/blob/2c4c41b/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf)

Our v1.0 (commit `7d8a7dff`) was public on 2026-11-29 at 02:33 UTC (9:33 p.m. EST on November 28). We recommend the AxiomMath development, Liu’s paper and OpenAI’s manuscript to readers.

## 2. Method

We follow Alpöge's proof of GRH for Dirichlet L-functions (Lean development lsernau/grh-lean; remark at alpo.ge/remark.pdf), with E = K(ζ_{q₁}) replaced by E = H̃·K(ζ_{q₁}). Here K = ℚ(√−d) as in the original (forced: EXTENSION-STAGE1), and H̃ is the Galois closure of the field cut out by χ. For totally odd χ that field is CM; for totally even χ it is totally real, and the cyclotomic compositum L₀ = H̃(ζ_{q₀}) supplies the CM field.

[To expand from the files in grh/method/: one paragraph per row of the table below.]

## 3. What is proved here and what is open

| Item | What it replaces in Alpöge's proof | Status | File |
|---|---|---|---|
| Field and place set-up | E cyclotomic, Φ a torsor under (ℤ/q₁)ˣ | done; audit passed | EXTENSION-STAGE1.md |
| **Theorem A at ℓ = 2** (step 9) | Jacobi-sum Stickelberger in OddSha | PROVED; three hostile reviews passed | L9-ATTACK-2.md |
| **Theorem A at odd ℓ** (step 9) | same | PROVED modulo Gambheera–Popescu Thm 7.16; Codex review CORRECT (K_w terms essential) | L9-ODD-ELL.md |
| R1: tight frames | ζ-powers separating places (ShortVectors) | **CLOSED on paper (F1).** The final Codex review caught a misstatement: R1-PROOF §2b's gcd(h, m₀q₁) = 1 and the split at l.225 on p \| q₁ are wrong. Both consumers (StandardDataProducts l.218-219, ShortVectors l.585) need only gcd(h, L) = 1, where L is the base length. We adopt Codex's stronger repair: repeat the base frame q₀′ times, before the pair replacements, so L = m₀q₁, at a fixed cost; the fallback at p ∤ L is the product frame (not the ζ-powers, which no longer separate places). Codex re-review: F1 closes coprimality once both consumers use the new frames; F1's "q₁ ≤ log b" is false (q₁ = O(x^{11} log x)), being re-derived in F9. Fable's minimal fix (L = m₀q′, with the split on p \| L) is an equivalent alternative. The γ-CRT is in three cases. The R1-S-PRIME condition is corrected to A ≡ 0 mod 6^e (RB1G). IntegralVacuum l.165 swaps in the new frame | F1-R1-COPRIME.md | R1-PROOF.md, R1-S-PRIME.md, CODEX-FINAL-REVIEW |
| R2: exceptional primes | lower counts of primes | PASSES (none needed) | R2-CHECK.md |
| R3: zero-free quadratic twists | `zero_density_quadTwist` (degree 1 over ℚ) | **CLOSED on paper (F5).** The final Codex review objected to dropping d ∤ k. The step was valid, because Cauchy–Schwarz in k comes first (l.134, l.141), but its stated reason was wrong. We now use a cleaner argument that avoids the issue: count the primes d ≤ X^{0.6} as bad, and for d > X^{0.6} every k < d, so the indicator never arises. Only HB Thm 1 is used, and #bad ≪ X^{1−δ} at β = 1/2+9δ. Both cutoff remainders are kept in totalRemainder_eq, with R_{L₀} normalised by [L₀:ℚ]^{−1} and R₁ at the level of ℚ. New stipulation: rad(disc H̃) \| q₀. The HB statement was checked against Liu's restatement (arXiv:2505.09637) and, in the Codex last check, against the original paper (see (I)4). Lean port needs the Hecke functional equation over F (not in Mathlib) | R3-ZERO-DENSITY.md, R3-REVIEW.md |
| Zero detection over F | Landau criterion summed over Dirichlet ψ mod q₀ | carries over (trivial Frobenius on L₀) | ZERO-DETECTION.md |
| R4: WeilData (deltaE, splitting character) | `instWeilDataE`, deltaE | REDUCED to (P), which Route B (rows below) supplies: the different of E_s over C′_s has no principal, purely imaginary generator in general. The other WeilData steps are closed; the splitting character holds; the CRT fix is applied | R4-WEILDATA.md, RP-PRINCIPAL-DIFFERENT.md |
| (P) via Route B: filling side | global generator in `deltaE` | WORKS: ϖ′ = m√−d times a finite idele a times a torus t (weights a^{ϱ−i}), the same device `Filling` uses for piN. The sizes fit only through the idele (b^22.02 against b^23) | RP-ROUTE-B.md |
| (P) RB1: seesaw | GluedLevel, StandardLines, Sandwich, AdmissibleEvaluation | **No gap known; remaining changes are restatements.** First Codex review FIXABLE: a finite-only torus conjugation breaks rational invariance. Repaired along Codex's route: each Y_k becomes its own space (same rational structure, finite frame twisted by T_k), and τ cancels inside each Y_k against c′. A second Codex review found that the repair SURVIVES (one exponent slip in a side calculation, used nowhere). The filling side needs τ̄ = τ, which is available; T ⊇ supp τ. Restatements: SpansLattice, LevelIdeles l.86, selfDualChar, simpleRootSum_adelicToFin; latticeBasis and toLatticeBasis change together. The filling files are read (RB1F-FILLING); the exact interface statement is F10 (i) | RB1-SEESAW.md, RB1C-FRAMES.md, RB1D-SCALARS.md, RB1E-RESIDUAL.md, CODEX-RB1-REVIEW(-2) |
| (P) RB2: sieve set and RemainingTerms | sieve set T, `isIntegral_frameProducts` | **No gap known; every N𝔞 factor cancels exactly.** T ⊇ supp 𝔞, which is forced and free. There is one source of change: the bridge frameGram = D·Z·D̄ with D = diag(a^{ϱ−i}). The covolume lemma [L:L′] = N𝔞^{k·Σ(ϱ−a)} is proved, and unipotentCovolume cancels exactly. The ν^{−w} sharpening needs κ_gen = M·rd/2π ≥ 1 (a new IsAdmissible field). Exact repairs: SchurOrbit l.743/823/838, Packing l.216, decayConst in boundsDecay_prod (G1), isIntegral_termDisc (G2). A crude Liouville bound would break, so none is used | RB2-SIEVE.md, RB2E-COVOLUME.md |
| R7: Reduction/Data | Data sums, level structure | PORT WITH CHANGES D1-D10 (D4 and D9 corrected by R8) | R7-REDUCTION-DATA.md |
| R8: PrimeDecomposition | prime splitting in E | PORT WITH CHANGES P1-P8 | R8-PRIME-DECOMPOSITION.md |
| o₀: jet exponent order | o₀ (ShortColumns l.113) | PORTS: redefined as the order in Γ₀ (JetExponent, MarkedPrimes, MarkOperator); no Chebotarev needed | O0-SWEEP.md |
| N1 review | global Frobenius congruence | FIX NEEDS CHANGES: a fixed ι_p in single-τ statements; Data sums are ι_p-free because N₀ is central | N1-REVIEW.md |
| R5: further cyclotomic uses | DenominatorBound, TrianglePrimes, LocalLoss/Basic + 57-file sweep | PORT WITH CHANGES (C1-C6), nothing breaks. New needs: level primes split completely in H̃, which comes from (PW-H̃) (F7; input (I)5); detecting-points field becomes H̃(μ_M), with a discriminant bound q₀ ≥ C(H̃). Reduction/Data: see R7 | R5-UNLISTED-USES.md |
| F7: prime windows and the δ-sites | `exists_prime_modEq_one_log_mem` (Primes l.389); `conductor_mem_differentIdeal` uses | **Prime windows REDUCED, no gap.** The modulus is Q ≈ x^{22 log₂(q₀d)} ≤ (log p)^{n+7}, the source's own polylog range; only an eventual (not effective) statement is used (Existence l.911). The source avoids exceptional zeros by Newman's method plus "real χ mod M′^k factor through M′²" (l.87-131); this ports to Gal(H̃(μ_Q)/F) by a fibre-product argument using cond(M_ab) \| q₀. Lagarias–Odlyzko does not suffice. Zero-free region sourced (F8: Zaman JNT 2016 Thm 1.1; Thorner–Zaman Lemma 2.5). **δ-sites CLOSED**: 10 uses (not 11), all accept N = δq₁d; two literals change (FirstFactors l.408, ShortColumns l.987); log δ joins constantBound | F7-PRIMES-CONDUCTOR.md |
| F8–F11 (after the re-reviews) | analytic source; small repairs; chain; CommGroup | F8: Hecke zero-free region sourced (Zaman 2016). F9: PW-H̃ with common S₀ and pole removed; q₁ size; F5 range; Theorem A wording — all CLOSED. F10: chain statements exact; composed check matches once F12 §1 restores w_gen. F12: conductor bound 4A log X and the disc estimate via Zaman Lemmas 2.2-2.3 (CLOSED); F11 consumer account corrected (CLOSED). F11: 803-file sweep, no break from non-abelian Γ; 7 proof changes (incl. LocalLoss/Basic l.269/273/336), 8 simp/grind sites for the rebuild | F8-ZERO-FREE-SOURCE.md, F9-REREVIEW-REPAIRS.md, F10-CHAIN-STATEMENTS.md, F11-COMMGROUP-SWEEP.md, CODEX-REREVIEW, REREVIEW-FABLE |
| R6: F ⊂ ℚ(ζ_{q₀}) | place bookkeeping (fibre product) | HARMLESS on paper, with one normalisation: cond(M) divides q₀, where M is the maximal abelian-over-ℚ subfield of H̃. Then Γ = Gal(E₀/K) ×_{(ℤ/q₀)ˣ} (ℤ/q₁)ˣ and #Φ_a = q₁/q₀. `placeClass` lands in Gal(L₀/ℚ). Checked by hand plus an example (F = ℚ(√5), 𝔭 above 89). Lean not re-read | R6-F-IN-CYCLOTOMIC.md |
| R1-E: the WeilData step | the R1 non-absorbed case; `WeilData` global different generator | **CLOSED on paper (F13 + F14; Codex FIXABLE with fixes adopted, Fable CLOSED).** Depends on Route B's deltaE chain (F18, F21, F24, F25, F28), which is closed on paper after three hostile reviews. The frame and `HasUnitLinearForm` close on paper (F12 §5). `WeilData` uses the different generator globally (l.173, l.498-510), and 𝔇_{E/C′} need not be principal; this can occur for any real quadratic F (Codex scope check). F13 defines α idelically: ideleAbs(α)² = absNorm 𝔇_{E/K}, chiFin valuation-only, and δq₁ at `q₁_mul_alpha_mem` | R1-S-PRIME.md, F12-LAST-CHECK-REPAIRS.md, F13-R1E-DIFFERENT.md, CODEX-SCOPE-CHECK, CODEX-F13-REVIEW, F14-DELTA-SIZE.md, F13F14-REVIEW-FABLE.md |
| U: unread proof bodies | New/Derivatives, Spanning, UpperBound, Determinant | NEW ITEMS, no breaks: N1 the global Frobenius congruence (PrimeDecomposition l.755) is false for non-abelian Gal(E/K), fixed by Frobenius at the base prime 𝔓₁; N2 six place commutations rewritten via central c; N3 stabiliser lemmas at 𝔓₁; N4 μ(E) = μ_{q₁} or w_E; N5 constants gain h, disc(H̃). Lean-time risk: the `CommGroup (P.Φ s)` instance may be used silently by simp/grind | ASSEMBLY-MEMO.md |

No part of the extension has been formalised in Lean. Formalisation is planned after release.

## 4. Dependencies (stated plainly)

- Dasgupta–Kakde–Silliman–Wang, *The Brumer–Stark conjecture over ℤ*, arXiv:2310.16399. **An arXiv preprint (v1, 25 Oct 2023), with no journal reference as of 2026-11-28.** Thm 2.4. Theorem A at ℓ = 2 rests on it.
- Deligne–Ribet, Invent. Math. 59 (1980): p-adic measures, integrality, interpolation.
- Gambheera–Popescu, Res. Math. Sci. 12 (2025), Paper 95 (arXiv:2303.13603v1), Thm 7.16 (odd ℓ).
- Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72 (1995), Thm 1 (R3).
- Alpöge's proof and its Lean development: the frame of the whole argument.

## 5. Disclosure

**AI assistance.** The method notes, the drafting and the internal review of this work were done with AI assistants: Anthropic's Claude (Opus and Fable), with OpenAI's Codex as an independent referee. They worked under the direction of Lee Marshall, who chose the problem, set the standards for review and release, and made every decision about scope and publication. Lee Marshall is the sole author and takes responsibility for the content. No AI system is listed as an author. The argument extends Levent Alpöge's proof of GRH for Dirichlet L-functions. Every claim marked PROVED has passed at least one independent AI hostile review, and the review files are included. No human expert has refereed the argument yet. Nothing has been formalised in Lean.

## 6. Collaboration

The open items in §3 are concrete porting tasks with stated targets. We are working on them. A mathematician who closes one or more of them is invited to join as a co-author.

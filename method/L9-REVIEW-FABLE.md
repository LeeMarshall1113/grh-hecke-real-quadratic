# L9-ATTACK-2: independent hostile review (Fable)

## Verdict: CORRECT, conditional. No fatal error found in Steps 1-7.

Sources used: the write-up above "## Hostile review 1" and DKSW (arXiv 2310.16399, PDF text).
Nothing else. I did not obtain Deligne-Ribet; the measure normalisation is checked from first
principles below. I did not read any Lean file, so one input (the exact oddness definition) is
taken from the write-up and is the main residual risk.

Conditions the proof rests on:

1. DKSW Thm 2.4 (preprint).
2. Deligne-Ribet: the T-smoothed Stickelberger elements form a 2-adic measure on G_inf with the
   stated interpolation, and w_k * zeta_S(sigma, 1-k) is integral.
3. The Lean oddness is exactly z(c h c^-1) = -z(h) for all h in G_E, c one fixed complex
   conjugation, with NO extra sign (-1)^e from c acting on the coefficients (-e). If the
   definition carries that sign, then for odd e the restriction factors through X^+ and not X^-,
   and Step 3 fails for odd e. Not checkable from my two sources. Check this first.

Small repairs needed (none changes the result) are listed at the end.

## What DKSW actually state

- Standing hypotheses (Section 1.1): F totally real of degree n, H/F finite abelian CM, S and T
  finite disjoint, S contains the real places and the primes ramifying in H, and T "contains two
  primes of different residue characteristic, or one prime of residue characteristic larger than
  n + 1."
- Thm 2.4: "Theta_{S,T}/2^{n-1} in Ann_{Z[G]^-}(Cl^T(H)^-)" (their (9)), with S, T "as in the
  statement of Theorem 1.1". Here n = [F:Q], not the tower index.
- Minus part: "M^- = M tensor_{Z[G]} Z[G]^- = M/(1 + c)M", with Z[G]^- = Z[G]/(1+c). So the
  write-up's reading (quotient, not eigenspace) is right.
- Convention, their (4): chi(Theta) = L(chi^-1, 0) for odd chi.

There is no hypothesis on ramification at 2 or on roots of unity in H beyond the T-condition.

## Step by step

**Setup / hypotheses at every layer. Holds.** F is quadratic, so n + 1 = 3 and one prime of
residue characteristic q >= 5 meets the T-condition. It must also lie outside S at every layer:
E_n/F ramifies only at 2 and at primes ramified in E, all in S, and q is prime to cond(E), so
yes. The 2-adic primes are in S because zeta_16 in E forces ramification index 8 over Q against
at most 2 for F. The purpose of the T-condition (no root of unity congruent to 1 mod T) also
holds directly: such a root has q-power order, and zeta_q in E_n would make q ramify in E_n/F.
mu_{2^inf} is harmless since 1 - zeta is a unit away from 2.

**Step 1. Holds.** Norm-compatibility is the standard property for fixed S containing all
ramification. Cl^T(E_n) -> Cl(E_n) is onto, and tensoring with Z_2 and with Z[G]^- is right
exact. All groups are finite, so the inverse limit is exact: lim(A_n/(1+c)) = (lim A_n)/(1+c),
and the limit of surjections is a surjection. So Theta_inf kills X/(1+c)X and its quotient
X'/(1+c)X'. Thm 2.4 gives Theta/2, which is stronger than used.

**Step 2. Holds.** c is not in Gamma (c is non-trivial on E), so Z_2[[G_inf]]/(1+c) is free over
Lambda_E on coset representatives of <c> x Gamma, rank [E:F]/2. Cayley-Hamilton gives
det = Theta * (element of Lambda^-). No index issue arises: freeness is all that is used.

**Step 3. Holds, given condition 3.** I recomputed the cocycle identity:
z(g h g^-1) = (1 - kappa(h)^-e) z(g) + kappa(g)^-e z(h), which is kappa(g)^-e z(h) for h in
G_{E_inf}. The local condition is zero on D_w intersect G_{E_inf}, which contains inertia, so
the restriction is unramified and split above 2 and factors through X'. Kernel of restriction:
cocycles inflated from Gamma, which is procyclic (inside 1 + 16 Z_2), so they are fixed by
z(gamma). Gal(E_inf/E^+) is abelian, so c h c^-1 is another lift of gamma and oddness gives
2 z(gamma) = 0. The kernel embeds in (O/2^n)[2], length at most v_O(2). No information is lost
beyond that.

**Step 4. Holds.** Specialisation commutes with the determinant because Lambda^- is free over
Lambda_E. The specialised algebra is Q_2[Gal(E/F)]/(1 + (-1)^e c), which is semisimple, so
a_e is the product over psi with psi(c) = (-1)^{e+1}, exactly [E:F]/2 characters, with no extra
factor. Normalisation from first principles: with DKSW's (4), Theta = sum zeta(sigma,0) sigma^-1,
formally sum over ideals of sigma_a^-1. Since kappa(sigma_a) = N(a),
(kappa^-e psi)(sigma_a^-1) = psi^-1(a) N(a)^e, the Dirichlet coefficient of L(psi^-1, s) at
s = -e. The T-factor (1 - sigma_q^-1 Nq) goes to 1 - psi^-1(q) Nq^{e+1}, matching DKSW (2) at
s = -e. So the landing point is s = -e, as claimed. Parity: L(psi, 1-k) is non-zero for totally
real F exactly when psi has sign (-1)^k at every real place; k = e + 1 matches. S-factors
1 - psi^-1(p) Np^e are non-zero for e >= 1. So a_e is non-zero. It may be a unit; that only
helps.

**Step 5. Holds.** X_Gamma = Gal(L/E_inf) with L/E abelian, pro-2, unramified outside 2.
Generator counts pass to subgroups of finitely generated Z_2-modules. Class field theory gives
at most rk_2 Cl(E) + sum over v | 2 of ([E_v:Q_2] + 1), which is at most log_2 h_E + 2[E:Q].

**Step 6. Holds.** phi is Lambda_E-linear, so it is fixed by g values in (O/2^n)[a_e], each of
length at most v_O(a_e). The bound does not involve n.

**Step 7. Holds as a polynomial bound.** A_e is a rational algebraic integer, so an integer,
and v_2(A_e) >= v_2(a_e). The functional-equation estimate is schematic but of the right shape.

## Repairs

- Cite DKSW (4), not (3), for chi(Theta) = L(chi^-1, 0). (3) is the Brumer-Stark unit formula.
- Step 7: the exponent of w_{e+1}(E) must be at least the number of characters, [E:F]/2. Say
  which degree d denotes; d/2 is enough under either reading.
- Step 1: state that n in Thm 2.4 is [F:Q] = 2, to avoid a clash with the tower index.
- Setup: say that q is unramified in E (and so in every E_n), not only prime to cond(E).
- State condition 3 explicitly in the write-up and verify it against the Lean definition.
- Confirm the Deligne-Ribet theorem numbers; my check of the normalisation is a derivation, not
  a comparison with their text.

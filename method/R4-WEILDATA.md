# R4: the WeilData port for α = diag_{w|β}(g_s/P′(ζ′))

**Verdict: REDUCED.** The lower bound that R1-S-PRIME §5 asked for is **not needed**. Its two
consumers (ShortVectors l.660/697 and `ideleAbs` l.499) close without it (§2). The real
archimedean input of the original is elsewhere: `deltaE`, a **global generator of 𝔇_{E/ℚ}** with
bounded size at every place. For the new E this needs premise **(P)** (§4): 𝔇_{E_s/C′_s} is
principal, with a generator of controlled size. (P) holds with constant sizes when the
2,3-ramification is absorbed and one fixed ideal class capitulates. Otherwise it is open. The
splitting-character premise (Codex item 4c) holds by the same proof (§5). Codex's CRT objection is
correct, and its fix works (§3). Paper level only, nothing Lean-checked.

Files live under `grh/src/New/Derivatives/` (R1 drops that prefix); `deltaE` is defined in
`Field/PrimeDecomposition.lean` l.353.

## 1. What the original bounds (task 1)

- **l.255 `α`**: diag_{w|β}(1/P′(ζ)). Everything is valuative. `self_dual` (l.399) says
  v_w(ȷαᾱ) = −v_w(𝔇_{E/ℚ}), with ȷ = −1/√−d.
- **l.499 `ideleAbs_alpha_eq_prod`**: the identity |α|_𝔸 = ∏_v |v(P′(ζ))|. It is not an
  inequality. Proof: αᾱP′(ζ) is a unit at every finite place (l.304). By the product formula,
  |α|² = ∏_v |v(αᾱP′)|_∞ = ∏_v|vP′|². It is used only in `norm_gal_vacuumRoot` (l.518):
  |σs₀|² = rd_E/√d. That lemma feeds `IntegralVacuum`.
- **l.697 `one_le_norm_phi_relDifferentGen`**: 1 ≤ |τP′(ζ)|. This is deduced from
  √d ≤ |τ(deltaE)|, which is the lower half of the instance `hasLogBound_deltaE` (ChosenPlaces
  l.421): |v ϖ| ∈ [x¹⁰, x¹²]. Here ϖ = deltaE = c·P′(ζ)·√−d, with c a unit of absolute value 1.
  **That bound is not Liouville.** It is the explicit formula
  `exists_abs_log_le_and_apply_deltaE_eq` (l.354): Φ_{q₁}(X) = Φ_{q₀}(X^T) with T = towerDeg,
  so |vP′(ζ)| = T·|Φ′_{q₀}(ξ)|, and |log|Φ′_{q₀}(ξ)|| ≤ constantBound. **The bound is uniform
  in v up to a constant.** l.697 is used once, in l.736, to bound |τ e_i| ≤ d^J q₁2^{q₀}
  (l.660).
- **Other consumers of ϖ** (grep over the 18 files that use `deltaE`):
  - `span_deltaE`: (ϖ) = 𝔇_{E/ℚ} exactly (BesselLevelStructure l.585, Box l.156).
  - `star_deltaE`: ϖ̄ = −ϖ (FillingLevel l.502, EdgePair l.1153).
  - The product ∏_v|vϖ| = rd_E^f (FrameMass l.206, ChosenPlaces l.434). This holds for any
    generator.
  - Per-place sizes:
    - 2 ≤ |vϖ| ≤ b (FrameMass l.88, `IsAdmissible.norm_deltaE_le`);
    - (2π)² ≤ |vϖ| (FrameMass l.134);
    - |vϖ|·r ≤ x¹⁸ with r ≤ 3x⁵, so |vϖ| ≲ x¹³ (FrameMass l.151).
  - The lower x¹⁰ in the instance is stronger than any explicit consumer I found. Automation
    (`le_of_hasLogBound`) may use it elsewhere; I did not rule this out.

Scale: towerExp = 22(e+1) with m = 2^{e+1} ≈ x^{1/2}, so T ≈ x¹¹·3^{log₃s+5}. The windows above
are therefore roughly [const, T^{13/11}].

## 2. The two R1-S-PRIME consumers close without a lower bound on g_s (task 2)

**ShortVectors.** In the new frame, P′ always means P′(ζ′), where ζ′ has order
q′ = 2^a3^b with a, b ≥ 1. Then Φ_{q′}(X) = Φ₆(X^{q′/6}), so
P′(ζ′) = (q′/6)·ζ′^{q′/6−1}·(2ξ−1) with ξ a primitive 6th root and |2ξ−1| = √3. Hence

  **|τP′(ζ′)| = q′/(2√3) at every τ**, exactly.

This replaces l.697 by a three-line Lean lemma (the chain rule as in ChosenPlaces l.363). It needs
no deltaE. The vectors that use P′(ζ′)⁻¹ are:
- e_{k,i} = β̄^Jγ·v_k·z_i*, with z_i* = coeff_i/P′(ζ′);
- the unpaired g = ζ′β̄^J g_s/P′(ζ′).

Their ν need only **upper** bounds on |τv_k| and |τg_s|. R1-S-PRIME has both at O(φ(q′)²).

Budget, exactly:
- h ≤ q′m₀(1 + M φ(q′)·f·(d^J·C·q′²·q′·2^{q₀})²) + ν_g + 2d^J ≪ d^{2J}q′^{9}, with f ≤ q′·const.
- d^J ≤ b^{1/100} (l.708).
- log q′ ≤ s + O(1) ≤ 32 log x + O(1).
- log b ≥ 10¹²·log x (AdmissibleData l.98–104).

So log h ≤ 0.02·log b + O(log x), with room of about 10¹⁰. This agrees with Codex item 2.

**A Liouville bound would not suffice.** Y^{−(n−1)} with n = [E:ℚ] ≍ T ≈ x¹¹ gives
log(1/|τy|) ≍ x¹¹ log Y. That exceeds log b, because x ≥ (log b)^{100}
(`mul_log_logB_le_logX`). Only a degree-free (polynomial) bound fits, and §1 shows the original
has a constant one.

**`ideleAbs` (Codex 4b).** For the new α:
- v_w(αᾱ) = −v_w(𝔇_{E/K}) at w|β, since g_s generates 𝔇_{E/C′}⁻¹ there and
  𝔇_{E/K} = 𝔇_{E/C′}·(P′(ζ′)).
- The same holds at w|β̄, by conjugation (conj ∈ Aut E fixes 𝔇).
- It holds trivially elsewhere, since every prime ramified in E/K divides ββ̄.

So |α|_𝔸² = |αᾱ|_𝔸 = ∏_w N(w)^{v_w𝔇_{E/K}} = N𝔇_{E/K}. Also |disc E| = d^f·N𝔇_{E/K} =
rd_E^{2f}, so |s₀|^{2f} = N𝔇_{E/K} = (rd_E/√d)^f. **`norm_gal_vacuumRoot` holds verbatim.** It
uses only `self_dual`: no generator and no archimedean size. In Lean, restate l.499 as
ideleAbs(α)² = absNorm 𝔇_{E/K}.

**Codex 4a (add m·rad N(β) to g_s).** Correct as stated. M = m·rad N(β) lies in every w|β. Adding
it keeps v_w(g_s) when v_w(g_s) ≤ 0, and keeps units as units. With M ≥ 1 + max_τ|τg_s|, this
gives 1 ≤ |τg_s| ≤ 2M+1 ≪ q′². **But nothing consumes this bound.** It is harmless, and it does
not touch the real gap (§4).

## 3. The CRT clash (Codex "STRONGEST OBJECTION")

**The clash is real, not hypothetical.** δ is divisible by every prime at which E₀/E₁ ramifies,
and these are the primes of cond χ·disc F. They divide q₀, hence (d+1)/4 = N(β). So for p ∤ 6 the
conditions A ≡ 0 mod 6δ and A ≡ 1 mod p clash whenever χ ramifies at p.

**Codex's fix is valid.** Take A ≡ 0 mod 6δ₍₆₎, B ≡ 1 mod 6, and A ≡ 1, B ≡ 0 mod each p ∤ 6 of
N(β). Check:
- *At w|6:* v_w(Ag₀) ≥ v_w(6) > 0 ≥ v_w(Bg₆), so g_s ≡ g₆ to leading order. If g₆ is a unit
  there, a unit plus an element of w is a unit.
- *At w|p ∤ 6:* v_w(Bg₆) ≥ e_w − v_w𝔇_{E/C′} > −v_w𝔇 = v_w(Ag₀). This uses that g₀ generates
  𝔇_{E₀/K}⁻¹, which equals 𝔇_{E/C′}⁻¹ at p. The reason is that C′/K and E₁/K are unramified at
  p, and the base change E₀ → E is unramified there.
- g_s ∈ δ⁻¹𝓞_E still holds.

## 4. What the original really needs: a generator of 𝔇_{E/ℚ} (task 3)

The candidate is ϖ = c·√−d·P′(ζ′)·u_s, with u_s a generator of 𝔇_{E_s/C′_s}. The lattice and
size requirements of §1 become **(P)**:

**(P)** For all large s:
1. 𝔇_{E_s/C′_s} = (u_s) is principal;
2. some c with |τc| = 1 makes c·u_s real;
3. (2π)²·2√3/(√d·q′) ≤ |τu_s| ≤ x¹³/(3√d·q′), so in particular **|τu_s| ≤ q′^{2/11}** up to
   constants;
4. for the x¹⁰ instance as stated, |τu_s| ≥ q′^{−1/11}.

g_s does not give this. (g_s) = 𝔇_β⁻¹·𝔠, where 𝔠 is an uncontrolled ideal prime to the places
over β. So P′/(g_s ḡ_s) generates 𝔇_{E/K}·(𝔠𝔠̄)⁻¹, not the different, and `span_deltaE` fails.
Its sizes would also fall outside the window: with 1 ≤ |τg_s| ≪ q′², the quotient is ≫ q′⁻³.
**So "a lower bound for |τ(P′/g_s)|" was the wrong formulation. The obstruction is the ideal
class [𝔇_{E_s/C′_s}] ∈ Cl(E_s), together with the exponent window in item 3.**

**Where (P) holds.** Suppose the 2,3-ramification is cyclotomically absorbed (R1-S-PRIME §3B,
e.g. cond χ prime to 6, or 2 and 3 split in F). Then E/C′ is the base change of a fixed E₀′/E₁′,
and 𝔇_{E/C′} = 𝔞𝓞_E for a fixed ideal 𝔞 = 𝔇_{E₀′/E₁′}.

- If 𝔞𝓞_{E_{s₂}} = (u₀) for one s₂, then (P) holds for all s ≥ s₂ with u₀ fixed, of constant
  size. Then |vϖ| = const·T, which is in every window.
- The realness condition holds as well. u₀/ū₀ has absolute value 1 everywhere, so it is a root of
  unity of bounded order (Kronecker). It is a square in μ(E_s) once v₂(q₁) is large, so c is a
  root of unity. This is the analogue of `differentGenPhase`.

**The condition is therefore finite and checkable per χ: the class of 𝔞 capitulates in some
E_{s₂}.**

**Where (P) is open.**
1. **The class need not capitulate.** If [𝔞] never dies in the tower, enlarging E₀ to its Hilbert
   class field would principalize it. But that field need not be CM, and I have not checked that
   the method tolerates enlarging E.
2. **The non-absorbed case.** The 6-part of 𝔇_{E_s/C′_s} varies with s: its normalized valuation
   tends to 0 without vanishing. So no fixed-level element generates it. I know neither its
   principality nor whether a generator of house ≤ q′^{2/11} exists. Pigeonhole in the conditions
   lattice only gives house ≲ rd_E^{1/2} ≈ q′^{1/2}, which is too big.
3. **The Lean-side alternative** (generalize `Filling` to a lattice 𝔟 with (ϖ) = 𝔇_{E/ℚ}·𝔟𝔟̄)
   still needs item 3 of (P), and it is an uncosted refactor of the Bessel/filling layer.

## 5. The splitting character (Codex 4c)

`instWeilDataE` gets υ from `exists_unit_prod_phi_eq_one_and_mul_star_eq` (l.370): every root of
unity y of E is δ/δ̄ for a unit δ with N_{E/K}δ = 1. The proof uses only:
1. y is a power of a generator ζ of μ(E);
2. i = ζ^{n/4} ∈ E;
3. η = i(ζ−1) satisfies ζη̄ = η, which is pure algebra for any root of unity ζ;
4. N_{E/K}(ζ−1) = N_{E/K}(ζ) = 1.

For E = H̃·K(ζ_{q₁}), let μ(E) = μ_n. Then q₁ | n, and n/q₁ divides a constant (E₀ ∩ ℚ(ζ_∞) is
fixed). Points 1–3 hold since 12 | n. For point 4: N_{E/K}(ζ−1) = Φ_n(1)^{[E:K(ζ)]} = 1, because
n is not a prime power and K ∩ ℚ(ζ_n) = ℚ (d ∤ n, since E/K is unramified at √−d). Likewise
N_{E/K}ζ = 1. **So the premise holds**, with `exists_zeta_pow_eq` replaced by "μ(E) is cyclic of
order n, 12 | n". The other pieces are unchanged:
- j ∈ K, `phi_weilData_j` and `traceOne_eq_betaKInE`;
- `exists_chiFin_pow_eq_prod`, which is generic.

`υ_inert` (Cohomology lemma) was not read. With §2, **the period identity
|σs₀|² = rd_E/√d holds.**

## 6. Next step

**Cheap kill test:** in the toy fields of R1 (toy4/toy5) and in one
genuinely non-absorbed E₀, test whether 𝔇_{E₀/E₁}𝓞_{E₀(ζ_{2^k})} becomes principal for small k.

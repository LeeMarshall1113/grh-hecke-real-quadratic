# F1: R1 frame lengths prime to every residue characteristic

**Verdict: CLOSED (paper level; not Lean-checked).** **Fable (FINAL-REVIEW-FABLE G-2) is right
on what is needed; Codex's repair is valid but unnecessary.**

The deciding lines:
- StandardDataProducts l.218–219, the statement `∃ b, p.Coprime b ∧ ∃ I _ w, IsTightFrame w 1
  (b * b)`, does not mention q₁. Only the proof's split `by_cases hp : p ∣ P.q₁ s` (l.225) does.
- ShortVectors l.585, `h_coprime : h.Coprime (P.q₁ s)`, is coprimality with the base length
  `Fin (P.q₁ s)` of l.587. It is not coprimality with every residue characteristic.

Codex's fact is true: a prime p | q₀′ with p ∤ m₀q′ can divide h. It is harmless, because such a
p does not divide the base length m₀q′, and 𝒰 serves as the fallback there.

**Recommended minimal repair, form (b) of §3:**
- keep L = m₀q′;
- make 𝒰 the fallback;
- split l.225 on `p ∣ m₀q′`;
- state l.512/l.585/l.756 with m₀q′ in place of q₁.

Form (a), Codex's q₀′-repetition, also works, at a constant cost. The objection is real against the Lean case split as written and against R1-PROOF §2b,
whose claim "gcd(h, m₀q₁) = 1" is false. It is not a mathematical obstruction: the consumer needs
only gcd(h, L) = 1, where L is the length of the base frame used in the fallback. One unlisted
consumer of the ζ-power frame, `IntegralVacuum.exists_isThetaProduct`, also needs the base frame
swapped in. It needs no coprimality, and its constant stays independent of s (§4). The repair
presupposes the RB1G correction to g_s, "A ≡ 0 mod 6^e" in place of "mod 6δ". I checked that
correction place by place in §3b. It holds and does not interact with the γ-CRT.

Notation as in R1-PROOF §2b and R1-S-PRIME. q₁ = q₀′q′, where q′ is the {2,3}-part of q₁ and
q₀′ the prime-to-6 part of q₀, which is fixed. 𝒰₀ = (u_k), k ≤ N, is the Lemma A family in
𝓞_{E_fix}, with Σ_k ι(u_k) conj ι′(u_k) = m₀δ(ι,ι′) and u₁ = 1. The base frame is
𝒰 = (u_k ζ′^{−i}), i < q′, of length m₀q′. The h-frame has length h = L·X + Tr(β̄^Jγ), with
L the base length used for the orbits.

## 1. What the consumers need

- `StandardDataProducts.exists_coprime_isTightFrame_sq` (l.217) asks, for each prime p, for some
  b with p ∤ b and some family w in 𝔞₀ with `IsTightFrame w 1 b`, i.e. multiplicity one. It then
  repeats the family b times. The case split on `p ∣ P.q₁ s` (l.225) is internal to the proof;
  the statement does not mention q₁. Its only caller is `exists_isVacuumExpansion` (l.374), which
  uses only p ∤ b, the frame identity and 𝔞₀-membership. `exists_jetSeries_map_eq_thetaProd_pow_mul`
  and `Divisibility.lean` see only the resulting `IsResolution`, not b.
- `ShortVectors.exists_short_isTightFrame_coprime` (l.754) provides `h.Coprime D.q₁`, `1 ≤ h`,
  `h ≤ b`, the frame, and a unit-form vector among the ζ-powers and v. It is consumed only by
  `exists_isTightFrame` (l.787). That function feeds `exists_isTightFrame_of_coprime` (l.584), the
  coin problem on the base and the h-frame. It needs gcd(h, L) = 1 for the base length L there,
  plus L·h + R(L + h) ≤ M.
- Everything downstream (`BoundAttained` l.395, `Sharpness/Cases`) sees only the length M = D.M
  and multiplicities ≥ 6fb. Both are unchanged.

So both consumers need exactly **gcd(h, L) = 1, where L is the length of the multiplicity-one
base frame that is also used as the fallback**. For each p, either p ∤ L, and the base serves, or
p | L, so p ∤ h and the h-frame serves.

## 2. Where the old argument fails

The old fallback, ζ-powers of length q₁, is unavailable: ζ no longer separates the embeddings of
E over K. If the code keeps the split `p ∣ q₁` and uses 𝒰 (length m₀q′) as the fallback, take
p | q₀′ with p ∤ m₀q′. Then p | q₁ sends p to the h-frame. But
h ≡ m₀q′X + Tr(β̄^Jγ) (mod p) with m₀q′ invertible mod p, so p | h is possible. Codex is right
here. R1-PROOF §2b's "gcd(h, m₀q₁) = 1" is wrong for the same reason, and R1-S-PRIME §2
repeats it.

## 3. The repair, either form

**(a) Codex: repeat first.** Let 𝒰^{(q₀′)} be 𝒰 taken q₀′ times as an indexed family, of length
L = m₀q₁. Build every orbit frame from it: (u·ρ(y)) over u ∈ 𝒰^{(q₀′)}, ρ ∈ Γ, of length
m₀q₁ν(y). The proof is that of `isTightFrame_orbit` with the frame identity of 𝒰 multiplied by
q₀′ (`mul_left`/`repeat_vectors`). Join the orbits of ḡ_k, of e_{k,i} and of g (`join_family`),
then do the M·φ(q′) pair replacements (a_{k,i}, e_{k,i}), using one copy of each a_{k,i}. The
pairs are still disjoint, and g, 1 ∈ 𝒰^{(q₀′)} stay unpaired. This gives

  h = m₀q₁·X + Tr_{K/ℚ}(β̄^Jγ),  X = ν(g) + Σ_k ν(ḡ_k) + Σ_{k,i} ν(e_{k,i}).

**(b) Minimal.** Keep L = m₀q′, so h = m₀q′X + Tr(β̄^Jγ), and change the split to p | m₀q′.

**Coprimality, prime by prime (both forms).** Put Q = L, so Q = m₀q₁ in (a) and Q = m₀q′ in (b).
Then h ≡ Tr(β̄^Jγ) (mod Q). Choose γ ∈ 𝓞_K by CRT on the disjoint sets of primes below:

1. **p | q₀** (covers p = 2, 3, every p | q′, and every p | q₀′, including p | m₀ ∩ q₀). Take
   γ ≡ 1 mod p. Then Tr(β̄^J(γ − 1)) ∈ pℤ, so h ≡ β^J + β̄^J (mod p). By R1-PROOF §0,
   p | (d+1)/4 = ββ̄, so p = 𝔭𝔭̄ with β ∈ 𝔭. If β̄ ∈ 𝔭 too, then 1 = β + β̄ ∈ 𝔭; so
   β^J + β̄^J ≡ β̄^J ≢ 0 (mod 𝔭) for J ≥ 1. This is `isCoprime_of_pow_add_conj_pow_eq` (l.403).
2. **p | m₀, p ∤ q₀, p ≠ d.** p is unramified in K (disc = −d; p = 2 is already in case 1), so the
   trace form on 𝓞_K/p is nondegenerate. β̄^J ∉ p𝓞_K because β̄ has no rational prime factor, so
   some γ mod p gives Tr(β̄^Jγ) ≢ 0. This depends on β̄^J mod p, which takes finitely many values
   as s varies, so the representative can be taken from a fixed finite set.
3. **p = d | m₀.** d ∤ q₀, since d ≡ q₀/2 − 1 mod q₀ is prime. Mod √−d, Tr(y) ≡ 2·(y mod √−d),
   and β̄ ≡ 1/2 is a unit, so γ = 1 gives Tr ≡ 2^{1−J} ≢ 0 (mod d).

These conditions sit at distinct primes, so CRT applies. γ can be chosen from a finite set fixed
by (q₀, d, m₀), with |γ| ≤ rad(q₀ m₀ d)·(1+√d), a constant. Hence **gcd(h, Q) = 1**.

In (a) this also gives gcd(h, q₁) = 1, so the statement `h.Coprime D.q₁` of l.756 survives as
written. The l.225 split still has to change to p | m₀q₁, or to p | q₁ ∨ p | m₀. A prime
p | m₀ with p ∤ q₁ divides the base length, so it must go to the h-frame, which is prime to it
by case 2 or 3. In (b) the l.756 statement becomes `h.Coprime (m₀q′)`. In both forms,
`exists_isTightFrame_of_coprime` takes 𝒰 (or 𝒰^{(q₀′)}) and L in place of (ζ^i) and q₁.

**Membership and the unit form.** 𝒰 ⊂ 𝓞_E ⊂ 𝔞₀: at w | β, 𝔞₀,w = 𝔇⁻¹_w ⊇ 𝓞_w, and 𝔞₀ is 𝓞
elsewhere. Repetition does not change membership. `HasUnitLinearForm` uses y = 1 = u₁ζ′⁰ ∈ 𝒰
or the unpaired g, as in R1-S-PRIME. `1 ≤ h` follows from gcd(h, L) = 1 with L > 1.

**Weights and sizes.** ν(·) is unchanged. In (a), every orbit length and the m₀q₁X term are
q₀′ times their values in (b), and |Tr(β̄^Jγ)| ≤ 2|γ|d^J. So h_(a) ≤ q₀′·h_(b) + O(d^J), where
h_(b) ≪ d^{2J}(q′)^9·c(E_fix) is the bound in Codex's R1 review, change 2. With d^J ≤ b^{1/100}
(l.708) and q₁ ≤ log b (from log b ≥ 10¹² log x and q₁ ≪ x^{11} log x), h ≤ b once the
constants c(E_fix), m₀, q₀′, N, |γ| are put under `constantBound`.

Coin threshold (l.794): L·h + ⌈6fb⌉(L + h) ≤ M, with L = m₀q₁ ≤ b, h ≤ b and f = #Φ ≤ c·q₁
≤ b^{0.01}. That gives ≤ b² + 14·f·b² ≤ b^{2.02} ≤ b^{20} ≤ M. Multiplicities are ≥ R as before.

**Fixedness in the tower.** q₀′ is the prime-to-6 part of q₀ and m₀ is a constant of E_fix. So
the factor q₀′ and the base family 𝒰₀ do not depend on s. Only ζ′, of order q′, grows, and
q₁ = q₀′q′ stays exact at every level.

## 3b. Interaction with the δ / g_s correction (RB1G §1.4)

The frame construction presupposes α, and so presupposes g_s. Without g_s, "𝒰 ⊂ 𝔞₀" and
"e_{k,i} ∈ 𝔞₀" have no meaning. R1-S-PRIME §2 as written cannot produce g_s. Every admissible δ
is divisible by 5: 5 | q₀′ ramifies in E₀/E₁ because E₁ ⊂ C′ is unramified at 5. Every prime of
q₀ divides (d+1)/4. So "A ≡ 0 mod 6δ" and "A ≡ 1 mod p ∤ 6, p | (d+1)/4" clash at 5. Codex's R1
review made the same objection with δ_(6). **I checked the corrected conditions place by place.**

Put e = 1 + max_{ℓ∈{2,3}} v_ℓ(den₆ g₀), with den₆ g₀ ∈ ℕ the 2,3-part of a rational denominator
of g₀. Require A ≡ 0 mod 6^e and B ≡ 1 mod 6, and A ≡ 1, B ≡ 0 mod every p ∤ 6 with p | (d+1)/4.
The moduli are coprime, so A and B exist. They depend on d, which is fixed in P before s, and not
on s. The requirement on g_s is that it generate 𝔇_{E/C′}⁻¹ at every w | β.

- *w | p, p ∤ 6, p | q₀.* C′/E₁ is unramified at p, so 𝔇_{E/C′,w} = 𝔇_{E₀/E₁}𝓞_w, and g₀
  generates its inverse. A is a p-unit. B·g₆ ∈ p𝔇⁻¹ ⊂ w𝔇⁻¹, since g₆ ∈ 𝔇_{E/C′}⁻¹. So g_s is a
  generator.
- *w | p, p ∤ q₀, p | (d+1)/4.* E/K is unramified there and g₀ is a unit, so A·g₀ is a unit and
  B·g₆ ∈ p𝓞_w. So g_s is a unit, which generates 𝔇⁻¹ = 𝓞.
- *w | ℓ ∈ {2,3}.* Here e(w|ℓ) grows with s, so this case needs care. Both v_w(6^e) and
  v_w(den₆ g₀) scale by e(w|ℓ). That gives v_w(A g₀) ≥ e(w|ℓ)(e − v_ℓ(den₆ g₀)) ≥ 1, so
  A g₀ ∈ w𝓞_w ⊂ w𝔇⁻¹_w. B is a unit, and g₆ is a local generator, provided ε_w ≡ 1 and
  ε_{w′} ≡ 0 mod w. So g_s is a generator. The δ in RB1G's e is harmless but not needed.

So RB1G's fix holds. Its δ := |disc H̃(ζ_{q₀′})| is fixed before d, and rad δ | q₀ | 8·rad((d+1)/4).
Then J₀ = max_p v_p(δ) gives δ | (ββ̄)^{J₀}, which is what makes e_{k,i} ∈ β̄^J𝔇_{E/K}⁻¹ ⊂ 𝔞₀ with
J = clog₂(q′) + J₀ + O(1).

**No clash with the γ-CRT.** The γ conditions are on a different unknown, γ ∈ 𝓞_K, at the primes
of q₀ and of m₀. A and B are rational integers chosen at 6 and at the primes of (d+1)/4. The two
sets of conditions are independent. Case 1 of §3 uses "p | q₀ ⇒ p | (d+1)/4", the same fact. A
prime p | m₀ with p ∤ q₀ and p | (d+1)/4 is covered by case 2, because β̄^J ∉ p𝓞_K still holds
(β + β̄ = 1). g_s enters the h-frame only through ν(g), g = ζ′β̄^J g_s/P′(ζ′), and
|τ g_s| ≪ |A| + |B|(q′)² is a polynomial factor. Add log δ, log|A| and log|B|, which are
constants of P and H̃, to `constantBound`.

## 4. Other consumers of the old frame lengths

- **`IntegralVacuum.exists_isThetaProduct` (l.165–186), not listed in R1-PROOF §3.** It builds the
  vacuum scale from the ζ-powers repeated q₁ times: length q₁², δ = q₁e, lattice q₁e𝔞₀ⁿ,
  coordinates Tr(y ζ̄^k)/q₁ ∈ K. It needs the same replacement, 𝒰 (or 𝒰^{(q₀′)}) repeated L
  times, δ = Le. No coprimality is needed, because integrality there is at every p regardless of
  the length. The length enters `exists_mul_vacElem_integral_bounded` (l.228–276) as
  card Γ = (L²)^f, together with L² torsion values ≤ e^M. With L ≤ m₀q₁ and f ≤ c·q₁ the bound is
  exp(C′q₁²) with C′ = (⌈M⌉+2)m₀² + 2cm₀. This is independent of s, so the ∃C ∀s shape and
  `vacuumBoundConst ≤ constantBound` survive. `map_zetaLinearSeries` and
  `exists_rational_translate_eq` act on coefficients through `placePerm`, and the frame vectors
  are fixed elements of E, so they carry over. I read these only to l.580.
- `isResolution_resolutionVectors_zeta_pow` (StandardDataProducts l.95) has no caller in grh/src
  per code search, so it is dead for this purpose.
- `TightFrames.norm_iota_periodFactor_eq_one (hp : ¬p ∣ q₁)` (l.341) is a q₁-divisibility
  hypothesis about α, not a frame length. It belongs to the Weil-data port.
- `grh-compact/` (`TightFrameExists`, `ConjugateGenerator`) also uses `isTightFrame_zeta_pow`.
  That is the parallel compact tree, outside this scope.

## 5. Read in full vs skimmed

- **In full:** R1-PROOF, R1-S-PRIME, CODEX-R1-REVIEW, CODEX-FINAL-REVIEW (all of it), RB1G-DELTA-N;
  `StandardDataProducts.lean` (all 552 lines); `ShortVectors.lean` l.420–809.
- **Partly:** `IntegralVacuum.lean` l.1–320 and l.500–580.
- **Skimmed (grep or declaration list only):** `TightFrames.lean`, `Divisibility.lean`,
  `BoundAttained.lean`, `Sharpness/Cases.lean`, `AdmissibleData.lean`. GitHub code search
  (default branch) for callers of `exists_isTightFrame_coprime`,
  `exists_short_isTightFrame_coprime`, `exists_coprime_isTightFrame_sq`, `isTightFrame_zeta_pow`,
  `exists_isTightFrame_of_coprime`, `exists_hasUnitLinearForm`, `IsTightFrame` and
  `vacuumBoundConst`.
- **Not read:** `ShortVectors.lean` l.1–420 (orbit, `replace_pairs`, `isCoprime_of_pow_add_conj_pow_eq`
  were taken from R1-PROOF's description), and IntegralVacuum l.320–500 and l.580–656.

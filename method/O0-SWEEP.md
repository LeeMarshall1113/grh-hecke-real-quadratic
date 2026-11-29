# O0-SWEEP: every use of `o₀` against the Γ₀-order (2026-11-28)

## Verdict: PORTS WITH CHANGES. Nothing BREAKS. No density or counting statement involves o₀, so no Chebotarev is needed.

Changes, all in `UpperBound/Size/ShortColumns.lean` l.109-120 and `UpperBound/Divisibility`:

- **C1 (definition).** `o₀ p := orderOf (cls₀ (u p))` in Γ₀ = Gal(E₀/K), where u(p) = c·φ_p. `IsExceptional` keeps its form: χ_K(p) = −1, p ≢ ±1 mod m, o₀ odd, o₀ ≤ 𝔯. The order is invariant under conjugation, so it does not depend on ι_p (as R8 P8 says). This supersedes R7 D9's advice to keep o₀ on π_{q₀}(u).
- **C2.** `placeOfInt_mul_mem_aPlaces_iff` (JetExponent l.126) is reproved with aPlaces = N₀ = ker cls₀. It needs u(p^e) = (cφ_p)^e for odd e, which holds because c is central and c² = 1. It is an iff only with C1.
- **C3.** `IsMarked.notMem_bPlaces` (MarkedPrimes l.360) needs c^{o₀} = 1 for the mod-q₀ class c. This holds because π_{q₀} factors through Γ₀, so the mod-q₀ order divides the new o₀. The parity step uses only that o₀ is odd. About 3 lines.
- **C4.** Fix the docstrings that say "order of −p modulo q₀": ShortColumns l.109, MarkedPrimes l.114, 147, 267, 292, JetExponent l.25, 132, MarkOperator l.293.

Method: read-only shallow clone. Grepped all of `grh/src` for `o₀`, `o0`, `orderOf`, `IsExceptional`, `ceilLogLifts`, `exceptional` and `loss`; read every hit's proof. No build.

## Where o₀ lives

The definition is `New.Data.o₀` at ShortColumns l.113: `orderOf (P.placeClass q₀ (D.placeOfInt (-p)))`. Code uses it in **four files only**: ShortColumns, JetExponent, MarkedPrimes and MarkOperator. `LocalDivisibility` uses it only through the `IsExceptional` case split (l.420). There are **zero** uses in `UpperBound/Size/Estimates.lean`, any `Count.lean`, `Reduction/*` (including PrimeSums and Existence) or `Lib`. The `CutExponentBounds` "o₀" is an unrelated local depth function. The `Lib/Analytic/Primes` "exceptional" means exceptional zeros.

## Use-by-use

| Site | Property of o₀ used | Γ₀-order? |
|---|---|---|
| ShortColumns l.113-120, `IsExceptional` | definition: Odd o₀, o₀ ≤ 𝔯 are *hypotheses* | C1 |
| JetExponent l.126 `placeOfInt_mul_mem_aPlaces_iff` | u^e·τ ∈ aPlaces ⟺ o₀ ∣ e (odd e, τ ∈ aPlaces) | true exactly for the Γ₀-order (C2). With the mod-q₀ order only ⇒ holds |
| JetExponent l.134 `IsCollision.ne_and_odd_and_dvd` | ⇒ direction: a collision gives o₀ ∣ e | yes |
| JetExponent l.166-183 `mul_collisionSum_le_loss` (non-exceptional) | collision ⇒ e odd multiple of o₀; not exceptional ⇒ o₀ even or o₀ > 𝔯 ⇒ e ≥ 𝔯+1 | yes. A larger o₀ only makes collisions rarer |
| MarkedPrimes l.115 `odd_o₀` | unpacks the definition | yes |
| MarkedPrimes l.242 `exists_isFullMark` | ⇐: u^{o₀}τ ∈ aPlaces | **needs C1** |
| MarkedPrimes l.272-302 `HasExceptionalOrbits` | carries Odd o₀ and o₀ ≤ 𝔯. The other fields (m ∣ ord u, norm p^{ord u}, 𝔯 ≤ l₀) do not involve o₀ | yes |
| MarkedPrimes l.150 `m_dvd_orderOf` | 2-adic projection of ord u; no o₀ | yes: m ∣ ord π(u) ∣ ord u |
| MarkedPrimes l.360 `notMem_bPlaces` | c^{o₀} = 1 mod q₀; o₀ odd | yes (C3) |
| MarkedPrimes l.540-545 | o₀ ≤ 𝔯 = 1 ⇒ o₀ = 1 ⇒ the whole u-orbit of an a-place is a-places | **needs C1**. With the mod-q₀ order 1 this is false when Frob_p is nontrivial on H̃ |
| MarkOperator l.149-168 `exists_orbit_of_mem_aPlaces` | u^i·τ ∈ aPlaces ⟺ o₀ ∣ i | **needs C1** (an iff) |
| MarkOperator l.359-361 | o₀ ∣ ord u (`orderOf_map_dvd`); ord u = o₀·N, with N = ord(u^{o₀}) | yes: Γ → Γ₀ is a homomorphism |
| MarkOperator l.303-319 `exists_frobeniusCycle` | o₀ only as the exponent e in t(i+1) = u(p^e)·t(i); embeddings ≡ p^e-th powers; parity flips because e is odd | yes, for any odd e (via R8 P5, mod w) |
| MarkOperator l.282 `card_residueField`, l.397 | p^{ord u} = p^{o₀·N}; m ≤ o₀·N | yes, given ord u = o₀·N |
| MarkOperator l.392-394, HeckeEdges `IsLargeDegree` | 0 < frobExp = o₀ ≤ 𝔯 | hypothesis of `IsExceptional` |

The original never uses o₀ ≤ q₀, any divisibility of o₀ beyond the above, or Σ 1/o₀.

## Density and counting (item 3)

**None exists.** The exceptional/non-exceptional split is a per-prime case analysis inside `exists_colengthDvd_gaugeLe_compositeLift` (LocalDivisibility l.410-475). Both branches get the **same** budget, `allowedLoss p = 2·loss p` (Estimates l.318). The only sum over primes is `sum_allowedLoss_mul_log_le` (Estimates l.342). It is elementary: each p < x₁ is charged to some c ≤ p with p ∈ {c, mc ± 1}, and then a harmonic sum bounds the total. It never asks how many primes are exceptional or what their o₀ is. So redefining o₀ moves primes between branches but changes no estimate. A larger o₀ (even, or above 𝔯) sends p to the non-exceptional branch. That branch is paid by the same loss, because collisions there need e ≥ o₀.

So Chebotarev in E₀/ℚ is **not needed** for o₀. If a later change does add a density statement about o₀, a fixed E₀ would suffice. E₀ does not depend on s or x, so its Chebotarev constants are absolute, and unconditional Chebotarev for a fixed field gives any positive-proportion statement as x → ∞. That suffices when x need only be large in terms of E₀. It would fail only if uniformity in a growing field were needed, for example in E′ = H̃·K(ζ_{q₁}) with q₁ depending on s. No o₀ statement asks for that.

## Side observations

- Any odd e has u(p^e) = (cφ_p)^e, but the d-branch has no such identity (R7 D10). The o₀ sites all sit under χ_K(p) = −1, so p ≠ d holds there and nothing is lost.
- If exp Gal(E₀/K(ζ_{q₀})) is even, the new o₀ can be even where the old one was odd. Such p become non-exceptional, and the non-exceptional branch still works. The HeckeEdges constants see only o₀ ≤ 𝔯, so they are unaffected.
- Open: no build. The "places inducing w_τ or w̄_τ are u^i·τ" field (`eq_or_star_iff`) is a decomposition-group question (R8 P6, N2), not an o₀ one, and it was not re-derived here.

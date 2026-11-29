VERDICT: **FIXABLE.** The covolume bound is proved on paper. F20:107 understates the crude Schur loss, but the corrected exponent fits the source budget.

STRONGEST OBJECTION: With \(i=\min(\rho,j)\), the loss is \(A^{i w_j/2}\). From \(A\le b^{2f}\) it is bounded by \(b^{i w_j f}\), so F20:107 drops a factor \(i\) in the exponent. Replace `h_one_le` at `SchurOrbit:737` by \(P\ge A^{-w_j/2}\). This enters `h_small` only, and \(135n^2fi+i w_j f\le136n^3f\) fits `Terms:484`. The \(k\)-th-power cancellation at `SchurOrbit:702–711` is exact. [Pinned SchurOrbit](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/SchurOrbit.lean#L698)

CHANGES:

1. **Gauge.** The extra index \(\rho\) has weight zero, so `subframeMinor` and `leadingMinor` both have weight \(w_j\). Write \( \mathrm{maxGauge}'=A^{w_j}\mathrm{maxGauge}\) with the unprimed comparison evaluated using the same, transported row indices. At top rank both indices are \(1\). [Pinned BorderedDeterminant:404–778](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/RemainingTerms/BorderedDeterminant.lean#L404)

2. **Branch.** \(K\) is empty **on the rank-\(j\) set** for \(j\le\rho\), since `termDisc` vanishes there. Those terms use the comparison branch. At rank \(\rho+1\) both sides scale equally, and F12:107–124 gives the open-cell ratio. `Terms:121`, `Size:669–692`, `OrbitSize:149–153,368–390`.

3. **Volume.** Cite `RB2-SIEVE.md:514–547` at F20:121 and :247. The proof computes \([L:L']=A^{kw_j/2}\) by local freeness of the rank-\(k\) coefficient lattice. Multiplying the original covolume by that index gives the required bound. Use \(L'\) both for the fundamental domain and for the unfolding sum at `SchurOrbit:835–845`.

UNSURE ABOUT: Lean implementation of the twisted lattice and its unfolding. The paper covolume argument supplies the required \(k\)-th-power factor.

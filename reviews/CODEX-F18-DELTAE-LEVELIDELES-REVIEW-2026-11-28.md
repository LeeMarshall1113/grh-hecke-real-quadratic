VERDICT: FIXABLE

STRONGEST OBJECTION: F18:56–63 changes the left-hand side of the Lean calculation. The terminal \(v_w(\tau_w)\) is correct only for the source’s product \(v_w(jM\varpi')v_w(a\bar a)\). [Pinned LevelIdeles.lean:86–114](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/LevelIdeles.lean#L86)

CHANGES:

1. **Replace F18:56–63.** Write \(a=D.\mathrm{ideleA}\) and \(d_w=\operatorname{ord}_w\mathfrak D_{E/\mathbf Q}\). The ideal identity gives \(v_w(\varpi')=v_w(\tau_w)\exp(-d_w)\). The source’s \(\alpha\bar\alpha\) identity and Weil self-duality give
   \[
   v_w(jM\varpi')v_w((a\bar a)_w)
   =v_w((j\alpha\bar\alpha)_w)v_w(\varpi')
   =v_w(\tau_w).
   \]
   Inverting \(jM\varpi'\) gives the correct row 12, \(v_w(c'_w\tau_w)=v_w((a\bar a)_w)\).

2. **Fix both support statements.** RP-ROUTE-B:70 is wrong for Route B. The sieve set \(T\) contains \(\operatorname{supp}\mathfrak a\); disjointness applies to the chosen level places. Use the self-dual character from \(\varpi_{\rm loc}=\varpi'/\tau\) at \(T\) and put \(\tau^{-1}\) into the Poisson frequency. F18:38 also has a false support equivalence. Replace it with \(\operatorname{ord}_w\mathfrak D=\operatorname{ord}_w(\varpi')-\operatorname{ord}_w\mathfrak a\). `RB2-SIEVE.md:43–48`, `F15-SIEVE-BODY.md:121–123`.

3. **Separate the constants.** With \(A=N\mathfrak a\), the product is \(rd^f A^{1/2}\). A literal substitution into `unitSphereMass(l)` introduces \(\nu^{-(l-1/2)}\) per place and multiplies the total frame mass by \(A^{-(r^2-k^2)/4}\). Define the frame masses at \(rd\) to preserve `prod_frameMass_mul_openCellConst_eq`. `GlobalSieve.prod_abs_realM` at the actual scale gains \(A^{1/2}\). At its `EnergyEstimate:208` consumer use \(\kappa_{\rm gen}\), with the F12 Poisson quotient and decay normalization. The final constants survive through those exact cancellations. `F10-CHAIN-STATEMENTS.md:28–41`, `F12-LAST-CHECK-REPAIRS.md:59–81`. [Pinned PrimeDecomposition.lean:366 onward](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/PrimeDecomposition.lean#L366)

UNSURE ABOUT: F18’s blanket closure of the other consumer clusters. This check establishes the corrected identities and the named normalization repairs at paper level.

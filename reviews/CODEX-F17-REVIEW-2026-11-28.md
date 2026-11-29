VERDICT: FIXABLE

STRONGEST OBJECTION: F17:48 puts the torus on the wrong side of the finite frame. From \(x_{\rm fin}=L\gamma\), the transported frame is \(T_jx_{\rm fin}=LT_j\gamma\). The stated \(x_{\rm fin}T_j\) generally changes the frame Gram and gives no reason for \(T_j^{-1}\gamma T_j\) to be integral. [F17:48](a local copy

CHANGES:

1. **Lemma T.** The mirror weight is \(\overline{w_b}^{-1}\), so \(T^HJT=J\) for any \(\tau\). For even \(s\), \(L\) is diagonal. For odd \(s\), its sole off-diagonal glue joins two weight-one coordinates. Thus \(LT=TL\), and \((LT)^HJ(LT)=(TL)^HJ(TL)=L^HJL\). Replace F17:26–29 with this calculation. [Grading.lean:83–86](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/Grading.lean#L83) · [AdmissibleCombinations.lean:73–84](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean#L73)

2. **Rows.** Replace F17:67–72. The unchanged Gram permits the same integral orthonormalizer \(l\). `liftResidue` chooses an integral **unitary** \(k'\) with residue \((\operatorname{red}_w l)^{-1}\). The same \(k'\) gives \(\gamma'=lk'\) integral and congruent to \(1\). The proof never reduces \(LT_jl\). `Rows.lean:218–239`.

3. **Fits′.** Right-multiply the *basis identity* \(L=(u\cdot\mathrm{toBesselH}(\eta))LB\) by \(t\), then append \(\gamma'\). This gives \(x'_{\rm fin}=(u\cdot\mathrm{toBesselH}(\eta))(LBt)\gamma'\) with the same witnesses. Use \(LBt\) consistently in `latticeBasis` and `toLatticeBasis`, and delete the block-diagonal claim at F17:95. `FillingAdmissible.lean:63–83,96–102`, `PoincareSeries.lean:69–86`, `Setup.lean:329–335`.

4. **Normalization.** Choose \(\tau_w=1\) off \(\operatorname{supp}\mathfrak a\), including at the chosen places. On the support, the places occur in distinct conjugate pairs, so choose a local generator at one place and its conjugate at the other. This achieves both \(t_w=1\) and \(\bar\tau=\tau\). The latter is needed separately for the filling character. `RB1F-FILLING.md:102–123`, `RB1E-RESIDUAL.md:200–218`, `FillingLevel.lean:500–521`.

UNSURE ABOUT: Lean elaboration of the ported definitions. This review checks the paper argument against the pinned source.

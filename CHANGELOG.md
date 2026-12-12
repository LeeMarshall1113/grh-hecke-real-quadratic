# Changelog

## v1.2.1 (2026-12-12)

- **Related work:** added one paragraph crediting OpenAI's manuscript *The extended Riemann hypothesis for Dedekind zeta functions* (dated 2026-12-11, added to openai/math on 2026-12-12), which states ERH for every number field unconditionally and, if correct, contains all of our results.
- **Unchanged:** all theorems, statuses and proofs.

## v1.2 (2026-12-02)

- **Added a Related work section** to PAPER.md, before §2. It credits AxiomMath's Lean development erh-totally-real (2026-11-29 18:43 UTC) and Baiying Liu, arXiv:2612.00545 (v1, 2026-11-30 23:30:50 UTC). Both contain the uniform-sign case of Theorem B and are more general. Dates are stated factually.
- **Unchanged:** all theorems, statuses and proofs.

## v1.1 (2026-11-29)

- **Added PAPER.md §1.1, Corollaries.** Every item is conditional exactly as Theorem B, and the Status note is unchanged.
  - Lemma 1.1 (signature lemma) is elementary and unconditional.
  - Corollary 1.2 covers Artin L-functions of Galois L/ℚ that are totally real or CM, with L abelian over a real quadratic F.
  - Corollary 1.3 gives RH for ζ_F of every totally real cubic field F.
  - Corollary 1.4 gives RH for ζ_M of every quartic M that is totally real or CM and has a real quadratic subfield.
  - Corollary 1.5 covers subfields of totally real or CM Galois N/ℚ whose group has an abelian subgroup of index 2.
- **Wording correction for Corollary 1.2.** In the internal draft it was Corollary 2.3. Its "What is new" paragraph no longer says that we know of no non-abelian Galois group for which GRH is known. That was a claim about the whole literature, and we had not checked it. The paragraph now says only what this paper deduces: Alpöge's theorem gives the one-dimensional factors, and Theorem B gives the two-dimensional ones.
- **Codex referee fixes adopted:**
  - in Corollary 1.4's Galois case, the factor is a product of two Dirichlet L-functions;
  - Corollary 1.5's proof now gives the multiplicities and the totally real branch;
  - the remark on signature (2,1) is made precise.
- **Added** reviews/CODEX-COROLLARIES-REVIEW-2026-11-29.md. It uses the draft's numbering, 2.3 and 2.5–2.7, which correspond to 1.2–1.5 here.
- Abstract and README: one sentence each pointing to §1.1.
- **Unchanged:** Theorem A, Theorem B, its Status note, inputs (I), porting lemmas (II), the method notes and the earlier reviews.

## v1.0 (2026-11-28)

Initial release, commit 7d8a7dff.

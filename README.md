# Extending Alpöge's method to Hecke L-functions of real quadratic fields

**What this is.** A conditional reduction, written out on paper. It extends Levent Alpöge's proof of GRH for Dirichlet L-functions ([lsernau/grh-lean](https://github.com/lsernau/grh-lean), pinned at commit `72fead102f66`) to the Riemann hypothesis for ζ_{L₀}, where L₀ is a CM abelian extension of a real quadratic field F. This covers L(s, χ) for every totally odd or totally even Hecke character χ of F, and ζ_F.

**What is claimed, and what is not.**
- Read [PAPER.md](PAPER.md) §1 first, and in particular the *Status* note under Theorem B. The theorem holds **if** the external results (I) hold as stated **and** the porting lemmas (II) hold. The note also lists the items whose verification is still open.
- Nothing here has been checked in Lean. A Lean rebuild of the source, with the non-abelian Galois group the extension needs, is under way.
- No human expert has refereed the argument yet.
- Alpöge's `WeilData` uses a global generator of the different, which need not exist here. Its idelic replacement (method/F13-R1E-DIFFERENT.md, F14-DELTA-SIZE.md) is closed on paper after two hostile reviews, but not checked in Lean. See PAPER.md Theorem B.
- Characters of mixed signature at the two real places are **not** covered.
- v1.1 adds corollaries (PAPER.md §1.1), conditional exactly as Theorem B: GRH for the Artin L-functions of Galois extensions of ℚ that are totally real or CM and abelian over a real quadratic field; RH for ζ_F of every totally real cubic field; RH for ζ_M of every quartic M that is totally real or CM with a real quadratic subfield. The status is unchanged. See `CHANGELOG.md`.

**Contents.**
- `PAPER.md`: the entry point. It contains the main results, the status, every external input, and the table of ported steps (§3).
- `THEOREM-A.md` and `THEOREM-A-CITATIONS.md`: the explicit odd Tate–Shafarevich bound. It is an input and is not claimed as new in substance.
- `method/`: one file per ported step or repair, as named in PAPER §3. These are working notes and are kept unedited. Mentions of "an internal decision" refer to the project's decision log, which is not included. The "toy scripts" these notes mention are not included.
- `reviews/`: the independent hostile reviews (OpenAI Codex), kept verbatim. The Claude Fable reviews are in `method/` (`FINAL-REVIEW-FABLE.md`, `REREVIEW-FABLE.md`, `L9-REVIEW-FABLE.md`).

**Author.** Lee Marshall, Independent researcher.

**AI assistance.** The method notes, the drafting and the internal review were done with AI assistants: Anthropic's Claude, with OpenAI's Codex as an independent referee. Lee Marshall is the sole author and takes responsibility for the content. No AI system is listed as an author. For details, see PAPER.md §5.

**Collaboration.** The open items are listed in PAPER.md. A collaborator who closes them joins the author list.

**License.** [CC BY 4.0](LICENSE) (Creative Commons Attribution 4.0 International).

**How to cite.** See `CITATION.cff`.

**Contact.** leemarshall1113@gmail.com

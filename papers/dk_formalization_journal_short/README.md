# DK Formalization Journal Short

Deletion-and-move editorial baseline, copied from `../dk_formalization_journal/`
at repository revision `5ef206f6065607a49dfca6108dacfe7b3f7d058c`.
The original manuscript remains the extended/pedagogical version.

## Build

From the repository root:

```sh
make -C papers/dk_formalization_journal_short paper
```

The PDF is `build/paper.pdf`. The four independent switches at the top of
`paper.tex` control anonymity, author–year citations, semantic symbol colors,
and hovertext. For a named working preview with numeric citations and the
mathematical review aids enabled, use:

```latex
\DKAnonymousfalse
\DKAuthorYearCitationsfalse
\DKColoredSymbolstrue
\DKHovertexttrue
```

The short article prints only the compact result inventory; the printed glossary
and detailed appendices remain in the long manuscript. The short article has
no figures; the optional counterexample figure generator is retained.

Run `make overleaf` for a modular editable project with the current preview
settings. For Research in the Mathematical Sciences, which uses
[single-anonymous review](https://link.springer.com/journal/40687/ethics-and-disclosures),
run `make submission`. It enforces the following settings **in the generated
copy only**, regardless of the working preview:

```latex
\DKAnonymousfalse
\DKAuthorYearCitationsfalse
\DKColoredSymbolsfalse
\DKHovertextfalse
```

The flattened source and freshly built PDF are packaged in
`build/dk_formalization_short_submission.zip`. The exporter compiles with
pdfLaTeX, independently of the local LuaLaTeX preview configuration, matching
Editorial Manager's engine. Upload `build/submission/paper.tex` as the main
manuscript, `references.bib`, `sn-jnl.cls`, and `sn-mathphys-num.bst` from that
folder as LaTeX supporting files, and `paper.pdf` for reference. No `latexmkrc`
is needed by the submission system.

Run `make arxiv` to produce `build/dk_formalization_short_arxiv.zip` with the
same publication settings except that semantic math colors are enabled.
Hovertext remains disabled. It includes pdfLaTeX-compatible flattened source,
the bibliography and styles, and the freshly generated `paper.bbl`. The archive
contains source files only; its compiled preview is
`build/arxiv/build/paper.pdf`.

For an optional preprint with native PDF symbol tooltips, run
`make arxiv-hover`. This enables hovertext in addition to semantic colors and
writes `build/dk_formalization_short_arxiv-hover.zip` and a local preview at
`build/arxiv-hover/build/paper.pdf`. The widgets use native PDF form fields
with no JavaScript. This is a separate opt-in target: the default `make arxiv`
remains the fallback without widgets. Verify that the arXiv-generated PDF
retains the fields and that the intended PDF viewer displays their tooltips.
Minor math spacing and line-break differences are possible with hovertext.

Neither publication export changes the source `paper.tex` or `build/paper.pdf`.
Standard blue hyperlinks and Lean syntax highlighting are retained. The
exporter fails if any switch is missing or ambiguous, the build uses the
wrong engine or has missing glyphs, or the bibliography/reference checks fail.
The default LuaLaTeX working build retains the optional hover reminders and
emoji author comments; pdfLaTeX also supports native hover annotations.
Other engines disable hovertext with a warning if it is requested. For a different venue
requiring double-anonymous review, set `\DKAnonymoustrue` in the working copy
and build it with `make paper`; the RiMS submission export is deliberately named.

## Final submission artifact

Before submission, commit the final formalization and proof index and verify
that revision in a fresh checkout. Follow the [repository build instructions](../../README.md#build),
including `lake build` and `lake build Challenge` for the completed comparison
proofs. The [source result index](../../Challenge/DavisKahanSource/README.md)
links to the formal statements and completed proofs and documents the separate
Comparator checks. Run those checks and the journal checks described in
[Challenge/README.md](../../Challenge/README.md) as additional verification.

Set `\DKArtifactRevision` in `paper.tex` to the full commit ID of the verified
artifact (or an immutable release reference). All result-index, inventory,
and code-availability URLs in the paper then refer to that revision. The
working-draft value `main` is not an immutable citation. Check the exported
PDF links at the pinned revision before submission. This can be a subsequent
manuscript-only commit; the artifact commit must already contain the proof
index and the formal proofs described in the paper.

## Editorial baseline

This second compression of the first editorial pass permits deletion and
verbatim relocation, including relocation of the definition of an acute pair
from the long appendix into the counterexample section. The manuscript's
scientific prose is drawn from the long version. Sentence fragments were
removed without introducing new words; whitespace and punctuation may change
where a deletion joins retained material. All three Lean listing bodies are
unchanged, as are the abstract, title, bibliography source, symbol registry,
and the complete 29-result table relative to the first short version.

The standalone mathematical background and formalized foundations sections
are removed. The result-selection paragraph and real/complex formalization
remarks are in the introduction, the principal-angle and acute-pair setup is
in the counterexample section, and the unbounded-domain discussion is in the
sine-theta section. The counterexample figure, redundant small-angle
corollary, repeated explanations, and illustrative material are removed.
The counterexample construction, global-optimality argument, failed
singular-value comparison, Q-norm consequence, historical attribution, and
all six steps of the transport matching proof are retained. The optional
figure-generation scripts remain unchanged. No original manuscript, Lean
source, or shared visualization model is modified.

This is not a smoothing or scientific-claims review. Commit this baseline
before revising wording. The long manuscript retains the omitted explanations,
glossary, authoring notes, and source evidence.

```sh
git diff --no-index --word-diff=plain \
  papers/dk_formalization_journal/paper.tex \
  papers/dk_formalization_journal_short/paper.tex
```

`git diff --no-index` returns 1 when files differ.

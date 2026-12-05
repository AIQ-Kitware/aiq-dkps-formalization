# DK Formalization Journal Short

Deletion-and-move editorial baseline, copied from `../dk_formalization_journal/`
at repository revision `5ef206f6065607a49dfca6108dacfe7b3f7d058c`.
The original manuscript remains the extended/pedagogical version.

## Build

From the repository root:

```sh
make -C papers/dk_formalization_journal_short paper
```

The PDF is `build/paper.pdf`. The original author-style default, semantic
symbol registry, tooltips, and bibliography are preserved. The short article
prints only the compact result inventory; the printed glossary and detailed
appendices remain in the long manuscript. The short article has no figures;
the optional counterexample figure generator is retained for possible reuse.
Use `make overleaf` or `make submission` in this directory for export; the latter
retains the original publisher-export convention of monochrome journal style.

For blind review, use `make blind-paper` and submit `build/paper-blind.pdf`.
In that PDF, the result IDs are plain text and identifying artifact links are
omitted. `make submission` prepares the regular publisher source bundle.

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

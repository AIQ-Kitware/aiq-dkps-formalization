# DK Formalization Journal Short

Deletion-only first editorial pass, copied from `../dk_formalization_journal/`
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
appendices remain in the long manuscript. The counterexample figure is
regenerated from the existing visualization model. Use `make overleaf` or
`make submission` in this directory for export; the latter retains the
original publisher-export convention of monochrome journal style.

## Editorial baseline

The four manuscript files `paper.tex`, `counterexample.tex`,
`formalization_enabled_extension.tex`, and `appendices.tex` contain only
characters retained in order from their original counterparts. No new prose,
mathematical notation, or proofs were introduced. All three Lean listing bodies
are identical to the original. The title, original bibliography, symbol
registry, and publisher templates are unchanged.

Cuts remove the historical survey, most repeated mathematical preliminaries,
the illustrative sine-theta and matching figures and their examples, detailed
Section 8 exposition, the redundant contributions list and discussion, the
printed glossary, Lean reader guide, and detailed source-result summaries and
notation correspondence. The three main mathematical results, proofs and
formalization displays remain, including the counterexample illustration and
all 29 source-result inventory rows. The matching proof loses only its
cross-reference to the removed illustrative example.

Build infrastructure is copied/adapted to the one retained figure; no original
manuscript, Lean source, or shared visualization model is modified. This is
not a smoothing or scientific-claims review. Commit this baseline before any
wording revision, and consult the long version for the retained authoring
notes and source evidence. A deletion diff can be inspected directly, e.g.:

```sh
git diff --no-index --word-diff=plain \
  papers/dk_formalization_journal/paper.tex \
  papers/dk_formalization_journal_short/paper.tex
```

`git diff --no-index` returns 1 when files differ.

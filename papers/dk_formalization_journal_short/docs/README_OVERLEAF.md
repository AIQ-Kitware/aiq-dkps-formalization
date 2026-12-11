# Editing the manuscript in Overleaf

Upload `dk_formalization_short_overleaf.zip` as a new project. Set the compiler to
**LuaLaTeX** and the main document to **paper.tex**. The short manuscript compiles without Python, Manim, Lean, or access to the proof repository.
The upload uses `latexmkrc` and leaves output paths under Overleaf's control;
the repository's local `.latexmkrc` is not included.

At the top of `paper.tex`, select the four independent settings:
`\DKAnonymous`, `\DKAuthorYearCitations`, `\DKColoredSymbols`, and
`\DKHovertext`, each with a `true` or `false` suffix. For a named working
preview with numeric citations, colored symbols and hover reminders, set
`\DKAnonymousfalse`, `\DKAuthorYearCitationsfalse`, `\DKColoredSymbolstrue`,
and `\DKHovertexttrue`. Both citation styles use the supplied Springer Nature
class.

The repository is the primary source. The Overleaf project uses the same
filenames as `papers/dk_formalization_journal_short/`; there is
no separate copy of the manuscript to maintain in the repository.

To bring collaborator edits back, download the Overleaf **source ZIP**, extract
it elsewhere, and copy the changed `.tex` and `.bib` files into the manuscript
directory under the same names. Review `git diff` before committing, especially
if the same file was edited locally. Copy any newly authored source files too.
Generated PDFs and figures do not replace their repository generators.

To send local edits to Overleaf, run `make overleaf` in the manuscript directory
and upload the files from the resulting ZIP over the existing project. Download
outstanding collaborator changes first. Overleaf is a review/editing copy;
these steps do not set up automatic two-way synchronization.

`make submission` produces a separate publisher archive with a generated,
single-file `paper.tex`, its compiled PDF, and bibliography/styles. The RiMS
publisher copy is named, uses numbered citations, and disables semantic symbol
colors and hovertext, regardless of the working settings. The exporter changes
only the staged copy, not the working manuscript. It builds with pdfLaTeX,
so the publisher does not need a custom compiler configuration.
`make arxiv` builds with pdfLaTeX, using the same publication settings except
that semantic math colors are enabled. Hovertext remains disabled. It packages
the source and generated bibliography, without the preview PDF.
`make arxiv-hover` is an opt-in variant enabling native PDF tooltips, with a
separate archive and preview. Verify remote compilation and viewer support
before using that variant for the preprint.
Do not overlay that flattened `paper.tex` back onto the repository or Overleaf;
use the modular Overleaf archive for collaborative edits.


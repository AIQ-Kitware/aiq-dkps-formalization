PYTHON ?= python3

.PHONY: all paper paper-figures counterexample-figure overleaf submission arxiv arxiv-hover clean

FIGURE_STYLE = scripts/figure_style.py math_symbol_colors.tex
FIGURE_MODELS = ../../visualizations/dkvis

all: paper

paper:
	latexmk -pdf paper.tex
	@if grep -Eq 'There were undefined (references|citations)' build/paper.log; then \
		echo 'ERROR: paper has unresolved LaTeX references or citations' >&2; exit 1; fi
	@if grep -Fq '???' build/paper.bbl; then \
		echo 'ERROR: bibliography has ??? placeholders; check references.bib' >&2; exit 1; fi

overleaf: paper
	$(PYTHON) scripts/package_manuscript.py overleaf

submission:
	$(PYTHON) scripts/package_manuscript.py submission

arxiv:
	$(PYTHON) scripts/package_manuscript.py arxiv

arxiv-hover:
	$(PYTHON) scripts/package_manuscript.py arxiv-hover

paper-figures: figures/Fig2.pgf

figures/Fig2.pgf: scripts/build_counterexample_figure.py $(FIGURE_STYLE) $(FIGURE_MODELS)/prop44.py
	mkdir -p figures
	$(PYTHON) scripts/build_counterexample_figure.py

# Explicit refresh also recreates optional standalone PDF/SVG exports.
counterexample-figure:
	mkdir -p figures
	$(PYTHON) scripts/build_counterexample_figure.py

clean:
	latexmk -C paper.tex

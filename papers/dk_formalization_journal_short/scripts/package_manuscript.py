#!/usr/bin/env python3
"""Export editable Overleaf, journal submission, or arXiv sources."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
from zipfile import ZIP_DEFLATED, ZipFile

PAPER = Path(__file__).resolve().parents[1]
OVERLEAF_SOURCES = (
    'paper.tex', 'math_symbol_colors.tex', 'counterexample.tex',
    'formalization_enabled_extension.tex', 'appendices.tex',
    'references.bib', 'sn-jnl.cls', 'sn-mathphys-num.bst',
    'sn-mathphys-ay.bst', 'latexmkrc',
)
PUBLICATION_SUPPORT = ('references.bib', 'sn-jnl.cls', 'sn-mathphys-num.bst')
INPUT = re.compile(r'^\s*\\input\{([^}]+)\}\s*$', re.MULTILINE)
# RiMS uses single-anonymous review. Force these settings in the exported
# copy only, independently of the author's local preview configuration.
SUBMISSION_SWITCHES = {
    'DKAnonymous': 'false',
    'DKAuthorYearCitations': 'false',
    'DKColoredSymbols': 'false',
    'DKHovertext': 'false',
}

ARXIV_SWITCHES = {
    **SUBMISSION_SWITCHES,
    'DKColoredSymbols': 'true',
    'DKHovertext': 'true',
}


def submission_configuration(source, switches=SUBMISSION_SWITCHES):
    """Replace exactly one active setting per independent manuscript switch."""
    for name, value in switches.items():
        pattern = re.compile(
            rf'^([ \t]*)\\{name}(?:true|false)([ \t]*(?:%[^\n]*)?)$',
            re.MULTILINE,
        )
        source, count = pattern.subn(
            lambda m: m[1] + '\\' + name + value + m[2], source,
        )
        if count != 1:
            raise ValueError(
                f'paper.tex: expected exactly one active \\{name}true/false '
                f'setting, found {count}; update the manuscript configuration'
            )
    # The old preset no longer exists in the independent-switch preamble.
    if re.search(r'\\ifDKAuthorStyle\b', source):
        raise ValueError(
            'paper.tex: obsolete \\ifDKAuthorStyle remains; use the appropriate '
            'independent switch (e.g. \\ifDKAuthorYearCitations for bibliography layout)'
        )
    return source


def check_submission_build(stage):
    """Reject the wrong engine, missing glyphs, and incomplete references."""
    build = stage / 'build'
    log = (build / 'paper.log').read_text(errors='replace')
    if not log.startswith('This is pdfTeX'):
        raise ValueError('Publication build did not use pdfLaTeX')
    if 'Missing character:' in log:
        raise ValueError('Publication build has missing glyphs')
    if re.search(r'There were undefined (references|citations)', log):
        raise ValueError('Submission has unresolved LaTeX references or citations')
    if '???' in (build / 'paper.bbl').read_text(errors='replace'):
        raise ValueError('Submission bibliography has ??? placeholders')
    aux = (build / 'paper.aux').read_text(errors='replace')
    if re.findall(r'\\bibstyle\{([^}]+)\}', aux) != ['sn-mathphys-num']:
        raise ValueError('Submission did not select sn-mathphys-num bibliography style')


def flattened_source(path, source=None):
    """Expand the article's standalone TeX includes."""
    if source is None:
        source = path.read_text()
    return INPUT.sub(
        lambda m: flattened_source(PAPER / Path(m[1]).with_suffix('.tex')),
        source,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kind', choices=('overleaf', 'submission', 'arxiv'))
    parser.add_argument(
        '--hovertext', choices=('true', 'false'),
        help='arXiv only: enable native PDF tooltips (default: true)',
    )
    args = parser.parse_args()
    if args.hovertext is not None and args.kind != 'arxiv':
        parser.error('--hovertext applies only to arxiv')
    stage = PAPER / 'build' / args.kind
    archive = PAPER / 'build' / f'dk_formalization_short_{args.kind}.zip'
    # Never leave an earlier archive looking like the result of a failed export.
    archive.unlink(missing_ok=True)
    publication = args.kind != 'overleaf'
    if publication:
        try:
            switches = SUBMISSION_SWITCHES
            if args.kind == 'arxiv':
                switches = dict(ARXIV_SWITCHES)
                if args.hovertext is not None:
                    switches['DKHovertext'] = args.hovertext
            source = submission_configuration((PAPER / 'paper.tex').read_text(), switches)
        except ValueError as exc:
            parser.error(str(exc))
    if stage.exists():
        shutil.rmtree(stage)
    stage.mkdir(parents=True)
    if publication:
        source = flattened_source(PAPER / 'paper.tex', source)
        (stage / 'paper.tex').write_text(source)
        for name in PUBLICATION_SUPPORT:
            shutil.copy2(PAPER / name, stage / name)
        # Editorial Manager uses pdfLaTeX and does not honor our preview's
        # latexmkrc. Match that engine without reading any latexmk rc file.
        subprocess.run([
            'latexmk', '-norc', '-pdf', '-interaction=nonstopmode',
            '-halt-on-error', '-file-line-error', '-no-shell-escape',
            '-outdir=build', 'paper.tex',
        ], cwd=stage, check=True)
        try:
            check_submission_build(stage)
        except ValueError as exc:
            parser.error(str(exc))
        shutil.copy2(stage / 'build/paper.pdf', stage / 'paper.pdf')
        if args.kind == 'arxiv':
            # Keep the local preview easy to find, but upload only sources.
            shutil.copy2(stage / 'build/paper.bbl', stage / 'paper.bbl')
    else:
        for name in OVERLEAF_SOURCES:
            shutil.copy2(PAPER / name, stage / name)
        shutil.copy2(PAPER / 'docs/README_OVERLEAF.md', stage / 'README_OVERLEAF.md')
        shutil.copy2(PAPER / 'build/paper.pdf', stage / 'paper.pdf')

    with ZipFile(archive, 'w', compression=ZIP_DEFLATED) as bundle:
        for path in sorted(stage.rglob('*')):
            relative = path.relative_to(stage)
            if not path.is_file() or 'build' in relative.parts:
                continue
            if args.kind == 'arxiv' and relative == Path('paper.pdf'):
                continue
            bundle.write(path, relative)
    print(f'Wrote {(stage / "paper.pdf").relative_to(PAPER)}')
    print(f'Wrote {archive.relative_to(PAPER)}')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Rename four semantic keys in the DK journal without changing their glyphs.

Run from the repository root:
    python3 ~/Downloads/dk_journal_rename_symbol_keys_2026-11-19.py

The new keys describe mathematical roles rather than the current typography.
Only exact semantic TeX arguments and four known registry declarations change.
The source-wide notation audit regenerates its two reports after editing.
No Lean source, raw mathematical variables, or staging state is touched.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys

JOURNAL = Path('papers/dk_formalization_journal')
KEYS = {
    'Eambient': ('AmbientHilbertSpace', r'\mathcal H'),
    'Ftrial': ('TrialCoordinateSpace', r'\mathcal F'),
    'Hexact': ('ExactCoordinateSpace', r'\mathcal F_{\mathrm{ex}}'),
    'Gunwanted': ('ComplementaryCoordinateSpace', r'\mathcal G'),
}
# Only semantic-key positions, never arbitrary prose, single-letter names,
# figure annotations, or mathematical symbols written directly in LaTeX.
SEMANTIC_ARGUMENT = re.compile(
    r'(\\(?:sym|symglyph|like|dkSymbolDescription|dkSymbolType|'
    r'dkSymbolGlossaryStatus|dkDeclareNotationAlternative|'
    r'dkDavisKahanRow|dkDeclareLeanSineThetaCorrespondence)\s*\{)([A-Za-z][A-Za-z0-9]*)(\})'
)


def rename_argument(match: re.Match[str]) -> str:
    old = match.group(2)
    return match.group(1) + KEYS[old][0] + match.group(3) if old in KEYS else match.group(0)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=Path.cwd(),
                        help='repository root (defaults to current directory)')
    args = parser.parse_args()
    journal = (args.repo / JOURNAL).resolve()
    registry = journal / 'math_symbol_colors.tex'
    if not registry.is_file():
        parser.error(f'expected journal registry at {registry}')

    sources = [registry, *(journal / name for name in (
        'paper.tex', 'appendices.tex', 'counterexample.tex',
        'formalization_enabled_extension.tex',
        'studies/matching_proof_study.tex'))]
    sources += sorted((journal / 'figures').glob('*.py'))
    sources += sorted((journal / 'figures').glob('*.pgf'))
    # A semantic key is stable only when one corresponding declaration exists.
    registry_source = registry.read_text(encoding='utf-8')
    for old, (new, glyph) in KEYS.items():
        original = '{' + old + '}{' + glyph + '}'
        replacement = '{' + new + '}{' + glyph + '}'
        count = registry_source.count(original)
        if count not in (0, 1) or (count == 0 and replacement not in registry_source):
            raise SystemExit(f'Expected exactly one registered {old} or {new}, found {count}')
        if count == 1 and replacement in registry_source:
            raise SystemExit(f'Ambiguous registry: both {old} and {new} declared')

    changed = []
    for path in sources:
        if not path.is_file():
            continue
        before = path.read_text(encoding='utf-8')
        after = SEMANTIC_ARGUMENT.sub(rename_argument, before)
        if path == registry:
            for old, (new, glyph) in KEYS.items():
                after = after.replace('{' + old + '}{' + glyph + '}',
                                      '{' + new + '}{' + glyph + '}')
        if path.name == 'appendices.tex':
            previous = r';\ \sym{TrialCoordinateSpace},\sym{ExactCoordinateSpace},\sym{ComplementaryCoordinateSpace}'
            updated = r',\ \sym{TrialCoordinateSpace},\ \sym{ExactCoordinateSpace},\ \sym{ComplementaryCoordinateSpace}'
            if previous in after:
                after = after.replace(previous, updated, 1)
            elif updated not in after:
                raise SystemExit('Cannot locate expected four-space notation row')
        if before != after:
            path.write_text(after, encoding='utf-8')
            changed.append(path.relative_to(journal).as_posix())

    # Verify semantic references in all edited sources and the authoritative
    # registry, including source alternatives.
    for path in sources:
        if not path.is_file():
            continue
        contents = path.read_text(encoding='utf-8')
        leftovers = [old for old in KEYS if re.search(r'\b' + old + r'\b', contents)]
        if leftovers:
            raise SystemExit(f'Old keys remain in {path}: {", ".join(leftovers)}')
    for old, (new, glyph) in KEYS.items():
        if '{' + new + '}{' + glyph + '}' not in registry.read_text(encoding='utf-8'):
            raise SystemExit(f'Renamed key {new} was not declared with original glyph')

    auditor = journal / 'scripts/audit_notation_registry.py'
    subprocess.run([sys.executable, str(auditor), '--strict',
                    '--output', str(journal / 'docs/NOTATION_CENSUS.md'),
                    '--occurrences', str(journal / 'docs/NOTATION_OCCURRENCES.csv')],
                   cwd=journal, check=True)
    if changed:
        print('Updated source files: ' + ', '.join(changed))
    else:
        print('Source keys already renamed; census regenerated.')
    print('No glyphs changed. Updated notation inventory.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())

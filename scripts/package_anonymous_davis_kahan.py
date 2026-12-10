#!/usr/bin/env python3
"""Stage a frozen Davis--Kahan review workspace for Anonymous GitHub (4open.science).

The output is NOT anonymized: it contains the original Lean sources and
license notices. Only the separate, redacted review-service view is intended
for reviewers. No network access, Git history, or upload is involved here.
"""
from __future__ import annotations

import argparse
import io
import json
import posixpath
import re
import subprocess
import tarfile
import tomllib
import zipfile
from pathlib import Path, PurePosixPath

PACKAGE = "davis_kahan_review"
INDEX = "Challenge/DavisKahanSource/README.md"
JOURNAL = "Challenge/Journal/README.md"
INVENTORY = "dev/davis-kahan-1970-formalization-result-inventory.json"
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([^\n]*?)(?:\s*--.*)?$", re.M)
LINK = re.compile(r"\]\(([^)\s]+\.lean)(?:#L\d+(?:-L\d+)?)?\)")
HEX = re.compile(r"(?<![0-9a-fA-F])[0-9a-fA-F]{7,40}(?![0-9a-fA-F])")


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args])


def stage_source(repo: Path, revision: str) -> dict[str, bytes]:
    """Read only committed files, not a potentially changing working tree."""
    paths = ["DavisKahan", "DavisKahan.lean", "ForTauCeti", "ForTauCeti.lean",
             "Challenge/DavisKahanSource", "Challenge/Journal", INVENTORY,
             "lakefile.toml", "lake-manifest.json", "lean-toolchain", "LICENSE", "comparator"]
    raw = git(repo, "archive", "--format=tar", revision, "--", *paths)
    result = {}
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for member in archive.getmembers():
            name = member.name
            if member.isfile() and (
                name.endswith(".lean") or name in {INDEX, JOURNAL, INVENTORY,
                    "lakefile.toml", "lake-manifest.json", "lean-toolchain", "LICENSE"}
                or name.startswith("comparator/davis-kahan-source-") and name.endswith(".json")
                or name == "comparator/challenge-journal.json"
            ):
                result[name] = archive.extractfile(member).read()
    return result


def local_path(base: str, link: str) -> str:
    return posixpath.normpath(posixpath.join(posixpath.dirname(base), link))


def select_lean(files: dict[str, bytes]) -> set[str]:
    """Include the production import closure and the two comparison suites.

    ForTauCeti's glob is a real build target, so retain every one of its
    source modules. Keep paths/line numbers of all included proofs intact.
    """
    pending = ["DavisKahan.lean", "DavisKahan/All.lean", "ForTauCeti.lean"]
    pending += [p for p in files if p.endswith(".lean") and p.startswith((
        "ForTauCeti/", "Challenge/DavisKahanSource/", "Challenge/Journal/"))]
    for index in (INDEX, JOURNAL):
        pending += [local_path(index, match) for match in LINK.findall(files[index].decode())]
    selected = set()
    while pending:
        name = pending.pop()
        if name in selected:
            continue
        if name not in files:
            raise SystemExit(f"Missing local source/index target: {name}")
        selected.add(name)
        for line in IMPORT.findall(files[name].decode()):
            for module in line.split():
                dep = module.replace(".", "/") + ".lean"
                if dep in files:
                    pending.append(dep)
                elif module.startswith(("DavisKahan.", "ForTauCeti.", "Challenge.")):
                    raise SystemExit(f"Missing local import {module} in {name}")
    return selected


def review_lakefile(source: str) -> str:
    """Keep dependency declarations and relevant library options verbatim.

    Only the package name, default targets and unrelated library declarations
    differ. The lockfile retains every pinned dependency.
    """
    sections = re.split(r"(?m)(?=^\[\[lean_lib\]\])", source)
    prefix = sections[0]
    prefix = re.sub(r'(?m)^name\s*=.*$', f'name = "{PACKAGE}"', prefix, count=1)
    prefix = re.sub(r'(?m)^defaultTargets\s*=.*$',
                    'defaultTargets = ["ForTauCeti", "DavisKahan.All"]', prefix, count=1)
    retained = [section for section in sections[1:] if re.search(
        r'(?m)^name\s*=\s*"(?:DavisKahan|ForTauCeti|Challenge)"\s*$', section)]
    # The comments in the development configuration refer to excluded tracks.
    out = "\n".join(line for line in (prefix + "".join(retained)).splitlines()
                    if not line.lstrip().startswith("#")) + "\n"
    before, after = tomllib.loads(source), tomllib.loads(out)
    if before["require"] != after["require"] or before["leanOptions"] != after["leanOptions"]:
        raise SystemExit("Review Lake configuration changed a dependency or Lean option")
    if {lib["name"] for lib in after["lean_lib"]} != {"ForTauCeti", "DavisKahan", "Challenge"}:
        raise SystemExit("Review Lake configuration lost a required library")
    return out


def review_index(source: str, journal: bool = False) -> str:
    # Preserve the exact statement/proof links and descriptions. The following
    # development-only runner/verification records are not copied to the review
    # workspace; do not present an old verification as a fresh build result.
    marker = "Run from the repository root."
    if not journal:
        marker = "Run from the repository root with the usual Comparator installation:"
    if marker not in source:
        raise SystemExit("The proof index layout changed; review its export boundary")
    text = source.split(marker, 1)[0].rstrip()
    return text + "\n\nSee the [review workspace build instructions](../../README.md#build).\n"


def make_workspace(files: dict[str, bytes]) -> dict[str, bytes]:
    selected = select_lean(files)
    out = {name: files[name] for name in selected}
    out["Challenge.lean"] = b"-- Review comparison modules are built by the Challenge library glob.\nmodule\n"
    for name in ("LICENSE", "lean-toolchain"):
        out[name] = files[name]
    out["lakefile.toml"] = review_lakefile(files["lakefile.toml"].decode()).encode()
    manifest = json.loads(files["lake-manifest.json"])
    manifest["name"] = PACKAGE
    out["lake-manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    out[INDEX] = review_index(files[INDEX].decode()).encode()
    out[JOURNAL] = review_index(files[JOURNAL].decode(), journal=True).encode()
    # Reader-facing projection of the existing inventory, not new evidence or
    # a copy of internal audit history. Retain result IDs and declaration names.
    original = json.loads(files[INVENTORY])
    keys = ("id", "result_kind", "source_anchor", "title", "disposition", "lean_declarations")
    rows = [{key: row[key] for key in keys} for row in original["results"]]
    out[INVENTORY] = (json.dumps({"description": "Result-to-Lean mapping extracted from the full inventory; internal review notes omitted.",
                                 "result_count": len(rows), "results": rows}, indent=2, ensure_ascii=False) + "\n").encode()
    for name, contents in files.items():
        if not name.startswith("comparator/"):
            continue
        config = json.loads(contents)
        for key in ("challenge_module", "solution_module"):
            if config[key].replace(".", "/") + ".lean" not in out:
                raise SystemExit(f"Missing Comparator module: {config[key]}")
        out[name] = contents
    out["README.md"] = b"""# Davis--Kahan formalization: review artifact

This standalone workspace contains the Lean formalization and the matching
and counterexample results discussed in the manuscript. The Lean proof files
are taken from the submitted formal development; the separate review package
omits unrelated projects, development records, and Git history.

## Build

Install Lean via elan (https://lean-lang.org/install/). The `lean-toolchain`
file selects the required version; `lake-manifest.json` fixes dependencies.
From the extracted review workspace (no Git submodules required):

```sh
lake exe cache get
lake build
lake build Challenge
```

If a dependency cache is unavailable, build from the pinned sources instead.
Do not run `lake update` to select newer dependency revisions.

## Results and proofs

- [The 29 selected Davis--Kahan results](Challenge/DavisKahanSource/README.md):
  formal statements and direct links to completed proofs.
- [Manuscript formalizations](Challenge/Journal/README.md): the sine-theta
  result, trace-norm counterexample/refutation, and the matching results.
- [Completed manuscript proof wrappers](Challenge/Journal/Leaderboard.lean).
- [Result-to-Lean mapping](dev/davis-kahan-1970-formalization-result-inventory.json).

Production proofs are in `DavisKahan/` and `ForTauCeti/`. The comparison
files named `Conformance.lean` (and related conformance modules) deliberately
leave statements open; their solution modules invoke the completed production
proofs. These comparison placeholders are not unproved production results.
The ordinary build checks the production proofs. `lake build Challenge`
checks the included comparison and solution modules; it does not by itself
run Comparator or certify absence of additional axioms.

## Optional independent comparisons

The `comparator/` directory includes the source-result and manuscript
comparison configurations. With a working Lean Comparator installation
(https://github.com/leanprover/comparator) compatible with `lean-toolchain`,
run each configuration using its documented invocation. For example, from
this workspace with the configured comparator executable available on PATH:

```sh
lake env comparator comparator/challenge-journal.json
```

This comparison is separate from the normal Lean build. The review artifact
has no dependency on author-specific local tools or paths.
"""
    out[".gitignore"] = b".lake/\n"
    return out


def private_terms(repo: Path, workspace: dict[str, bytes]) -> str:
    """Suggest author-side service settings; never put these in the mirror."""
    terms = [r"\b(?:Jon|Jonathan)\s+Crall\b", r"\bCrall\b", r"\bJon\b",
             r"\bEdward\s+Wang\b", r"\bBrian\s+Hu\b", r"\bCarey(?:\s+E\.)?\s+Priebe\b",
             r"\bPriebe\b", r"\bKitware\b", r"\bErotemic\b", r"\bJohns\s+Hopkins(?:\s+University)?\b",
             r"\bJHU\b", r"jon[._-]?crall", r"ewang43", r"brian\.hu", r"cep@jhu\.edu",
             r"aiq[-_]dkps[-_]formalization", r"AIQ-Kitware", r"\bAIQ\b", r"aiq-gpu", r"toothbrush",
             r"edward\s*\(aiq-gpu\)", r"jon\s*\(toothbrush\)", r"HR001125CE017", r"HR00112520026"]
    # Only local repository commit references actually present in the exported
    # texts are added. Dependency revision pins are never treated as identities.
    commits = git(repo, "rev-list", "--all").decode().splitlines()
    prefixes = {sha[:n] for sha in commits for n in range(7, 41)}
    pins = {p["rev"] for p in json.loads(workspace["lake-manifest.json"])["packages"]}
    tokens = {m.group().lower() for content in workspace.values()
              for m in HEX.finditer(content.decode())}
    for token in sorted(tokens & prefixes):
        if not any(pin.lower().startswith(token) for pin in pins):
            terms.append(r"\b" + token + r"\b")
    return "\n".join(terms) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--revision", default="HEAD", help="committed source revision (default HEAD)")
    parser.add_argument("--for-4open", action="store_true", required=True,
                        help="acknowledge that the staged source is NOT anonymized")
    parser.add_argument("--output", type=Path, required=True, help="new author-side ZIP path")
    args = parser.parse_args()
    repo = Path(git(args.repo, "rev-parse", "--show-toplevel").decode().strip())
    revision = git(repo, "rev-parse", "--verify", args.revision + "^{commit}").decode().strip()
    output = args.output.resolve()
    settings = output.with_name(output.stem + "-PRIVATE-redaction-terms.txt")
    if output.exists() or settings.exists():
        raise SystemExit("Refusing to overwrite an existing export/settings file")
    if output.suffix.lower() != ".zip":
        raise SystemExit("--output must name a ZIP file")
    if output.is_relative_to(repo):
        raise SystemExit("Put the export outside the development repository")
    workspace = make_workspace(stage_source(repo, revision))
    for name, content in workspace.items():
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or ".git" in path.parts:
            raise SystemExit(f"Unsafe output path: {name}")
        content.decode("utf-8")  # only text is eligible for service redaction
        if len(content) >= 8_000_000:
            raise SystemExit(f"File exceeds service size limit: {name}")
    terms = private_terms(repo, workspace)
    output.parent.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(output, "x", compression=zipfile.ZIP_DEFLATED) as archive:
        for name, content in sorted(workspace.items()):
            info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, content)
    settings.write_text(terms, encoding="utf-8")
    print(f"Source revision (author record only): {revision}")
    print(f"Wrote {output} ({len(workspace)} text files)")
    print(f"PRIVATE candidate redaction terms: {settings}")
    print("NOT ANONYMIZED. Do not attach this ZIP to a blind submission.")


if __name__ == "__main__":
    main()

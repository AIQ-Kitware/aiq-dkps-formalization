# Anonymous review artifact

Author-side procedure for the short Davis--Kahan journal manuscript. This is
not part of the reviewer workspace. The normal repository and publication
artifact retain full attribution, history, and exact revision links.

## 1. Freeze and stage

Verify the final mathematical revision using the normal repository procedure
before exporting it. Use a committed revision containing the completed
production proofs, the result inventory, and the proof index. Record the full
source commit ID privately. Do not disclose that ID in the blind submission.

From the development repository:

```sh
REV=$(git rev-parse HEAD)
python3 scripts/package_anonymous_davis_kahan.py \
    --for-4open --revision "$REV" \
    --output ../dk-review-staging.zip
```

The exporter reads the committed revision, not the working tree. It preserves
all included Lean proof files byte-for-byte, includes the production import
closure and two comparison suites, and retains both the Lean toolchain and
pinned dependencies. It supplies a reader-facing result inventory and proof
index. It changes only workspace packaging, not the mathematics. It omits
Git history, unrelated application libraries, submodules, figures, PDFs,
agent logs, manuscript sources, and local tooling. It replaces the old
standalone anonymous archive mode, which did not cover the modern build.

**The staged ZIP is NOT anonymized.** Original copyright and attribution
notices remain intact. The separate `*-PRIVATE-redaction-terms.txt` contains
candidate service patterns, including any matched source-repository commit
references. Neither the ZIP nor that settings file should be sent to a
reviewer. Do not commit the settings file to the staging repository.

Extract the ZIP outside the development repository and verify the staged
workspace using its README. The dependencies should resolve using the
preserved manifest. From the extracted tree, run:

```sh
lake exe cache get
lake build
lake build Challenge
```

If caches are unavailable, build from pinned source. Do not refresh pins
with `lake update`. Run the included source-result and journal Comparator
configurations with the verified compatible Comparator toolchain if those
checks are part of the submission evidence. A build alone does not prove
Comparator conformance or the permitted-axiom policy.

## 2. Create a dedicated private GitHub repository

Use a new neutral repository name that is not a Lean library, dependency,
package name, author name, or original repository name. Do not make it a
fork or mirror with the original history. Do not push the development
repository's `.git` directory. The staging repository should have only the
exported review workspace and its own initial snapshot commit. Restrict
access to the appropriate organization/coauthors.

Use the existing organization's approved sharing policy; confirm the
required rights-holder and publication approvals before granting an outside
service access to the workspace. Anonymization must not remove required
third-party attribution or violate copyright/notice requirements. Keep the
original copyright notices in the staging repository; arrange any temporary
review-view redaction of owner names with the rights holder.

In a new directory containing only the extracted ZIP contents:

```sh
git init -b main
git add .
git commit -m "Frozen review artifact"
# Create the private repository separately in GitHub first.
git remote add origin <new-private-review-repository-url>
git push -u origin main
```

Run the build in a separate copy, or ensure that no generated build outputs
are staged. Record the new staging commit privately alongside the original
source revision. Do not change the staging branch during review without
explicitly coordinating an updated submission.

## 3. Create the anonymous review link

Open <https://anonymous.4open.science/> and connect the GitHub App to only the
new review repository. Use its frozen snapshot branch or a fixed revision if
supported by the current interface. Do not connect unrelated private repos.
The service caches repository content; granting access is a disclosure to
an external service, not a private local operation.

Use the generated candidate terms as a starting point for the custom regex
settings, one pattern per line. Check case variants and actual replacements
in the preview. The service also redacts the GitHub owner and repository
name. Do not redact broad mathematical names (e.g. `Wang`, `Hu`, `Davis`,
`Kahan`, `TauCeti`, `Mathlib`, `ForTauCeti`), identifiers, or pinned dependency
URLs/revisions. Add any remaining direct author names, email addresses,
organization names, local machine paths, funding IDs, or author-identifying
repository links found in the staged or rendered content. Preserve third-party
scientific citations and attribution. Avoid broad regexes that change code.

Choose a lifetime that covers the review and revision process; on expiration,
remove content rather than redirect to the identifying GitHub repository.
Do not use a repository name or alias containing an author or organization.
Do not rely on the service to scrub binary files or prove anonymity. The
review link may be accessed by anyone who has it.

## 4. Verify the actual reviewer view

Open the new URL in a logged-out/private browser window. Inspect the README,
result index, source files and license notices; verify the file/line links.
Download the service's anonymized ZIP, extract it into a fresh directory, and
repeat the builds from step 1. Inspect the redacted source for unintended
changes to identifiers, declarations, dependency pins, and paths. The
original source and copyright records must remain preserved. Check the
redacted output for direct identities, especially embedded comments and
self-referential commit URLs. Do not treat the candidate terms or a source
scan as a guarantee of anonymity. The public development repository and
public upstream contributions already make deliberate identification possible.

Keep the verified downloaded ZIP checksum and source/staging revision
mapping privately for reproducibility. Do not link to author-side revision
records from the reviewer view.

## 5. Link the manuscript

The current short manuscript has an anonymous-review switch that omits
identifying links. After the anonymous URL is issued, use it in the blind
code-availability statement and the Appendix A proof-index links, or provide
it via the journal's separate anonymous supplementary-material field. Test
real service paths/anchors rather than guessing them. Maintain the ordinary
public `DKArtifactRevision` separately for the non-anonymous version.

For an anonymous journal PDF, select both `DKAnonymousReview` and
`DKJournalStyle`; the existing `blind-paper` target may select only the
former. Inspect the rendered PDF metadata and every URI, as well as the
visible content. A conditional in TeX does **not** anonymize the underlying
TeX source: it still contains author and funding information in inactive
branches. Do not send the unredacted source bundle as a blind attachment.
If the journal requires anonymous editable sources, prepare and inspect a
separate stripped-source export, leaving the author version intact.

Restore normal attributed artifact links and disclosures in the final
publication version, as appropriate to the journal's requirements.

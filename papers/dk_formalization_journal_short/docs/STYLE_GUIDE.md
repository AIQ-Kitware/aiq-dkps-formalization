# Short journal manuscript: style and review criteria

This guide governs the short version of *Formalizing Davis--Kahan
Perturbation Theory in Lean 4*, intended for Research in the Mathematical
Sciences (RiMS). It records the major concerns from the earlier manuscript
reviews and the author's subsequent decisions through 4 December 2026.
It is a guide for future writing and review, not an audit of the current
manuscript or a list of changes that must still be made.

Read the shared [paper style guide](../../STYLE_GUIDE.md),
[banned words and phrases](../../BANNED_WORDS_AND_PHRASES.md), and
[recurring review failures](../../SPECIFIC_NEGATIVE_PROMPTS.md). The extended
manuscript's [style guide](../../dk_formalization_journal/docs/STYLE_GUIDE.md),
[authoring notes](../../dk_formalization_journal/docs/AUTHORING_NOTES.md), and
[scope document](../../dk_formalization_journal/docs/FORMALIZATION_PAPER_SCOPE.md)
retain the mathematical conventions, historical decisions, and evidence. This
local guide takes precedence on short-paper audience, level of detail, selected
results, and typography. Do not reintroduce material merely because an older
review of the extended manuscript requested it.

## Review history and editorial purpose

The following summarizes the 27 November coauthor discussion, as recalled in
subsequent manuscript review. It is not a verbatim transcription of the
original annotations, and attribution of individual minor comments is incomplete.
The section numbers refer to the earlier, longer draft.

| Reviewer | Main concern | Criterion for the short paper |
| --- | --- | --- |
| Brian Hu | Section 2 was about ten pages; reconsider the length and placement of Section 4 and streamline the matching section. | Remove standalone background surveys and consolidate the supporting mathematics; keep the follow-on proof proportional to the formalization paper. |
| Carey Priebe | The mathematical background read like an extended tutorial. | Write for mathematicians rather than teaching introductory linear algebra and operator theory. |
| Edward Wang | Make the sine-theta exposition leaner; the operator-theory emphasis obscured the Courant--Fischer and Weyl formalizations. | Present the sine-theta result directly; name and explain the eigenvalue results and give their formalization proper credit. |
| Author | Redundancy, inconsistent terminology, LLM prose, imprecise statements, and repository language. | Favor precise, consistent mathematical prose and check each claim against the mathematics. |

Write for a mathematician who may work outside spectral perturbation theory.
The extended manuscript remains the pedagogical reference. Brevity comes from
removing explanations that the intended reader does not need, not from
suppressing definitions or the nontrivial steps of a proof. Do not run another
general compression or smoothing pass solely because the earlier draft was long.

## Scientific scope and order of exposition

- Retain the formalization-centered title and motivation. The project began with
  a variant of the sine-theta estimate needed for DKPS and grew into a
  formalization of the original Davis--Kahan theory. Explain the mathematical
  contributions of the supporting foundations, not the development workflow.
- Preserve the selection criterion (the four headline theorems and every named
  theorem, proposition, lemma, and corollary established in the 1970 paper) and
  accounting: 29 results, of which 28 are proved and printed Proposition 4.4 is
  refuted. Appendix A lists the full selection. Explain concisely why the
  sine-theta theorem, which motivated the project, is the one proved source
  result exhibited in detail. The new counterexample and follow-on theorem are
  also exhibited.
- Organize the introduction around the research: motivation and scope, supporting
  formalizations and their attribution, discovery of the error, then the
  follow-on theorem. Integrate references to Sections 2--4 and Appendix A into
  these paragraphs instead of repeating the contribution list in a roadmap.
- Explain the Courant--Fischer min--max characterization of eigenvalues and
  Weyl's eigenvalue perturbation inequalities in mathematical terms. Credit
  the Mathlib and Spectra work used or adapted, and the later adaptations into
  Tau Ceti. Distinguish originality of a formalization from originality of a
  mathematical theorem. An import from Tau Ceti does not establish the origin
  of the imported proof.
- Present the counterexample as a discovery during the formalization. Credit the
  classical complex-phase mechanism and its realification, the earlier related
  Q-norm and Schatten results, and subsequent literature. Distinguish the
  invalid comparison in the published proof from the false claim itself.
- Keep the counterexample's significance modest: use the supported qualified
  priority claim about the explicit real small-angle refutation, identify
  where the erroneous assertion was repeated and where nonminimality was
  acknowledged, and report that the literature search found no later theorem
  relying on it. The main perturbation bounds are unaffected. Do not promote
  this into a claim of broad downstream harm or claim every ingredient is new.
- Keep the matching theorem as a selected nontrivial extension made possible
  by the formal development. Do not imply it follows logically from the
  sine-theta estimate, invent an application, or recast the paper as a general
  treatise on optimal transport. The author needs to be able to understand and
  present the included proof. Prefer a conceptually simpler proof over a
  stronger result requiring additional difficult arguments.
- The structural contribution of the matching theorem is the existence of a
  minimizing orthogonal transporter with blocks containing at most two
  principal planes. Matching expresses the resulting discrete optimization.
  The further sorted-angle formulas simplify the algorithm, but do not by
  themselves replace the proof of the block reduction. Do not automatically
  add the sorted-sum refinement, dimension-minimality theorem, complex transport
  results, or other stronger results. They remain available in the formal
  development and companion work; inclusion requires an explicit scope decision.
- Keep the conclusion concise, summarizing the actual results. The existing
  brief AI-assistance disclosure naming ChatGPT and Claude is the author's
  chosen level of detail. Do not expand it into an account of agent workflows
  or add resource accounting merely because the data are available.

## State the complete result at the right level of detail

The abstract, introduction, conventional theorem statements, Lean signatures,
proofs, and conclusion should describe the same mathematics. Summaries may omit
technical detail that belongs in the body, but must not change the result's
scope. Before publication, compare each summary with the final proved statement,
not an intermediate lemma or an older draft. Check scalar fields, dimensions,
quantifiers, endpoint inequalities, domain and membership conditions, existence,
and optimality. If a stronger theorem is already proved, decide explicitly
whether it belongs in this paper; do not silently expand the scope.

| Topic | Review criterion |
| --- | --- |
| Matching exponent | The final result covers $1\le p<2$, including the trace norm. State that unified range in the abstract, introduction, and conclusion. Keep $1<p<2$ for the smooth proof and any lemmas that actually require it. |
| Matching scope | Equal-dimensional real subspaces of a finite-dimensional inner-product space. Both determinant classes are allowed. Do not claim complex or infinite-dimensional generality. |
| Block structure | Existence of a minimizer with blocks of at most two principal planes, not a classification of every minimizer or a bijection between arbitrary transporters and matchings. |
| Matching objective | Minimize full-displacement Schatten norm (equivalently its $p$th power). State attainment as well as the equality of minima. Positive angles retain multiplicity, including right angles; zero angles may be omitted with justification. |
| Counterexample | Two real two-dimensional subspaces in dimension four, both angles $\theta$, for every $0<\theta<\pi/2$. The competitor attains the global trace-norm minimum $4\sin\theta$, strictly below the direct rotation cost $8\sin(\theta/2)$. Angles $\theta\le\pi/3$ directly refute the original small-angle assertion; distinguish this restricted claim from the full family of examples. |
| Q-norm repair | Restrict the norm class, not the angle further: for finite-dimensional acute real or complex pairs, direct rotation minimizes full displacement for Q-norms. Give a short mathematical definition in the abstract (e.g. $N(Z)^2=M(Z^*Z)$ for a unitarily invariant norm $M$) and the complete definition in the body. Include the Frobenius norm example. |
| Sine-theta estimate | Separable ambient Hilbert space over the real or complex field; self-adjoint operators may be unbounded. State the constant-one bound under interval/exterior or ordered spectral separation, with the required domain and normalized symmetric ideal-norm hypotheses. |
| Norm membership | Both the residual and the sine operator are required to belong to the ideal. Ky Fan dominance on the norm's domain is not a theorem of ideal membership. Preserve rank-one normalization and the norm law used in the proof. |
| Operator domains | State the domain inclusion and bounded extension of the residual directly. Agreement on a common dense subspace does not by itself imply the required natural-domain inclusion. Preserve the complementary spectral-block intertwining and its domain condition. |
| Spectral gap | Specify interval/exterior or ordered separation, including the two orientations. Do not imply that arbitrary positive pairwise spectral distance gives the displayed constant-one estimate. Avoid vague qualifiers such as "appropriate spectral separation" when the actual alternatives can be named. |
| Angle convention | Define principal cosines from singular values with multiplicity. Decreasing singular values correspond to increasing principal angles; specify the paper's indexing and the Lean list ordering, or give an ordering-independent multiset statement. Do not equate differently ordered indices. |
| Direct rotation | Distinguish the source's acuteness condition (both crossed defects vanish) from stronger sufficient conditions. Distinguish full displacement $I-W$ from restricted displacement $(I-W)P$. Preserve the real/complex, angle, and norm hypotheses of each optimality statement. |

Define technical objects at first substantive use in the body, including trial
and exact spectral subspaces, principal planes, approximation numbers, Ky Fan
sums, and the angle operator (with spectrum in $[0,\pi/2]$). Use short definitions
or reminders instead of restoring the foundations survey. Distinguish eigenvalue
error from eigenspace error. Relate Weyl's inequalities to eigenvalue perturbation
and Rayleigh--Ritz residual estimates to the angle between the trial and desired
exact spectral subspaces. Explain the rectangular complementary error operator,
its positive modulus, and the equality of the relevant norm values. Preserve
branch and domain conditions wherever a result uses them, including the
$\pi/4$ restriction for the double-angle branch when discussing those results.

## Mathematical proof exposition

Keep the matching proof self-contained at the intended audience's level.
The preferred conceptual organization is the structural block theorem, the
one- and two-plane optimization, and the resulting matching formula. The
specific proof architecture may change when a simpler argument is verified;
these are mathematical obligations, not a prescription to preserve a particular
number of proof steps or the old complex-coordinate calculation.

- Establish compact attainment of the orthogonal transport problem. Explain the
  transport-preserving variations and their stationarity consequences, including
  any averaging used to obtain the spectral gradient. Do not confuse a device
  for computing a derivative with an admissible variation.
- Explain why the spectral-gradient levels reduce the problem to at most two
  distinct rotation phases, then why the relevant simultaneous invariant blocks
  have dimension at most four and contain at most two principal directions.
  Two distinct phase values alone do not bound their multiplicities or establish
  the desired block decomposition. Treat the zero-gradient subspace as well.
- For each decomposition, establish that it preserves the constraint, splits
  the angle data, and adds the displacement power costs. Prefer geometric
  arguments and standard projection decompositions where they supply a complete
  proof. State the goal of a substantial calculation before performing it.
- Derive the singleton and paired minima and justify the four-dimensional scalar
  minimization, including admissible rotation-phase pairs. Distinguish the
  positive-determinant paired cost from the unrestricted two-angle minimum
  (which also permits the singleton alternative).
- Prove both directions of the matching equality: obtain a lower bound from a
  global minimizer and construct a feasible transporter attaining the cost of
  any matching. For each selected pair use a transporter attaining the paired
  cost. Explain how zero-angle directions can be fixed and a positive angle
  formerly paired with a zero angle can be assigned its singleton cost.
- Define matching on the finite general graph of positive-angle labels, allowing
  the empty matching and repeated angle values at distinct vertices. Edge weight
  equals the singleton costs minus the paired cost. Distinguish maximum-weight
  matching from maximum-cardinality matching.
- Recover the trace norm with a justified $p\downarrow1$ limit, including
  uniform convergence of the costs and convergence of the minimum values where
  used. Do not silently include the endpoint in a differentiability argument.

Compactness of the orthogonal group, exponentiation of skew-symmetric
matrices, block-diagonal singular values, real rotation-plane decomposition, and
the convergence of minima under uniform convergence can use standard facts with
a concise justification. The article must retain the nontrivial reasoning that
links them. Put longer worked algebra, background tutorials, and rehearsal
questions in the [extended manuscript's study note](../../dk_formalization_journal/studies/matching_proof_study.tex)
or companion notes; do not use those notes in place of a necessary proof step.
A proposed alternative proof is not an established repair until its argument
has been checked. Do not alter a theorem's hypotheses or conclusion just to
make its proof easier to present.

## Language and terminology

Use the same term for the same mathematical object. Stylistic variation is not
an improvement when it suggests a different definition. In particular:

| Use | Distinction or alternative to avoid |
| --- | --- |
| Transporter | An orthogonal or unitary map satisfying the transport constraint; a competitor is an alternative admissible transporter. Do not alternate names arbitrarily. |
| Full-displacement operator; trace-norm displacement | Distinguish the operator $I-W$ from its norm. Prefer trace norm to nuclear norm in prose; preserve actual Lean names. |
| Complementary spectral block $\Lambda_1$; complementary error operator $S$ | Different mathematical objects, not two uses of an undefined "complementary block". |
| Exact spectral decomposition | Avoid invented synonyms. Exact is relative to the operator under consideration. |
| Singleton cost, paired cost, edge weight, maximum-weight matching | Use the established terms consistently. Distinguish the determinant-restricted paired cost from the unrestricted minimum. |
| Small-angle; equal singular values | Avoid "short-angle" and "equisingular" in prose. |
| Formalization, Lean statement, Lean signature | Avoid "surface", "endpoint", or "listing" as names for a mathematical formalization. |

Write ordinary mathematical sentences. State the relationship or consequence
instead of announcing its importance. Follow the shared negative guidance:
no empty rhetorical emphasis ("matters", "silently", "quietly", "unusually",
"particularly"), slogan contrasts, gratuitous significance adjectives, or
follow-up negatives addressing implications nobody would reasonably infer.
Do not exchange banned rhetoric for synonyms. Use "to the best of our knowledge"
once where supported rather than repeated defensive qualifications. Keep necessary
mathematical restrictions and evidence-based uncertainty.

Keep repository vocabulary out of scientific exposition. In particular do not
say "journal Comparator suite", "verification targets", "canonical Lean
surface", "source-faithful", "project-local", "dependency snapshot", "census",
"supplied interfaces", or "analytic proof engine" to describe mathematical
results. Use direct authorial statements of the work and its scholarly
attribution. If a software tool is scientifically relevant enough to name,
introduce and cite it properly. Comparator runs, build and proof-repair history,
exact provenance, and verification commands remain in evidence files or
non-rendered comments. Do not narrate the manuscript's editing history, sibling
paper decisions, or tool configuration to its readers.

## Conventional and formal mathematics

- State the conventional theorem before its actual compiled Lean signature.
  Number the displays "Formalization". Explain theorem-specific predicates
  (e.g. trial-residual conditions, exact spectral decomposition, spectral gap,
  ideal membership and norm, `IsLeast`) in mathematical language. A concise
  explanation of omitted ambient type context is sufficient where relevant.
- Check semantic agreement, including existence/attainment and the meaning of
  the predicates, against the Lean declarations and definitions. Do not replace
  compiled declarations with illustrative pseudocode. Do not infer mathematical
  fidelity solely from successful kernel checking.
- Preserve the inline plain square after `:= by`, produced by `\laaettr`. The
  rendered explanation is that the square denotes a proof omitted from the
  paper; the complete machine-checked proofs are in the accompanying Lean
  source. The macro name is a source-only joke; never expand it into "left as an
  exercise to the reader" in the paper. General Lean tutorials belong outside
  the short manuscript.
- When editing proofs or theorem statements, inspect the current formal sources
  and evidence; preserve the established formalization obligations. Editorial
  review is distinct from independent mathematical proof checking and a new
  Lean build or external literature search.

## Notation, typography, and citations

The [symbol registry](../math_symbol_colors.tex) controls semantic glyphs,
colors, and hover definitions. Register named mathematical objects (including
local vectors and operators); use existing semantic macros and centralized
norm expressions. Do not scatter bold commands through the manuscript. Ordinary
scalar indices, local scalar coefficients, arithmetic, and standard functions
can remain literal LaTeX. Check mathematical meaning before changing a glyph.

- Use bold italic vectors, matrices, and linear operators, including identity
  and zero matrices and angle operators. Leave scalar angles, costs, exponents,
  norm functions, and subspaces at regular weight. Standard mathematical
  functions are upright. Keep calligraphic $\mathcal H,\mathcal F,
  \mathcal F_{\mathrm{ex}},\mathcal G$ for the Hilbert and coordinate spaces,
  $\mathcal W$ for feasible transporters, and $\mathcal G_\delta$ for separation.
  Preserve the established singular-value, singleton/paired cost, and edge
  weight notation. Do not conflate Lean binder letters with paper symbols.
- Preserve independently selectable colors and tooltips for the working preview.
  All configurations share the mathematical typography and standard blue citation,
  cross-reference, and URL hyperlinks. `make submission` forces named authors,
  numbered citations, monochrome semantic symbols and no hover annotations in
  the generated RiMS copy (`\DKAnonymousfalse`, `\DKAuthorYearCitationsfalse`,
  `\DKColoredSymbolsfalse`, `\DKHovertextfalse`). The manuscript must
  be readable in monochrome; color is not the sole carrier of meaning. Lean
  highlighting may remain. The short version omits the printed glossary.
- Keep the abstract's normal math font state (`\unboldmath` in the existing
  abstract-font fix); the scalar $p$ and inequalities must not inherit bold
  math from author names. Retain intentional bold glyphs from the registry.
  Do not modify the Springer class to implement manuscript typography.
- Use the Springer Nature class and numbered mathematics bibliography style in
  journal mode. Preserve Natbib and `references.bib`. Put external result
  locators in citation postnotes (e.g. `\citep[Proposition~4.4]{davis1970rotation}`)
  and use cross-references for this paper's numbered results. Keep explicit
  appendix references and references before appendices. Use short source
  descriptions in the abstract rather than ambiguous bare external numbers.
- Check the venue's current [submission guidelines](https://link.springer.com/journal/40687/submission-guidelines)
  and the existing [guideline audit](../../dk_formalization_journal/submission/GUIDELINE_AUDIT.md)
  when preparing a submission. Do not assume older guideline snapshots are
  current. Keep the provided class and bibliography styles unmodified; edit the
  modular sources, not the generated flattened export.

## Review and validation workflow

Read the applicable review comments and author responses; do not treat rejected
or qualified suggestions as instructions. Distinguish lasting preferences from
one-passage decisions. For a review-only request, report findings with locations
and concrete suggested repairs without editing. For an agreed correction pass,
make targeted, reviewable changes. Do not expand the article to match the latest
research conversation or reintroduce the older tutorial to address a local gap.

Use the [authoring notes' evidence index](../../dk_formalization_journal/docs/AUTHORING_NOTES.md#local-evidence-index)
for source passages, mathematical attribution, and formal proof provenance.
Relevant records include the [29-result inventory](../../../dev/davis-kahan-1970-formalization-result-inventory.json),
[claims to evidence](../../dk_formalization_journal/research/claims_to_evidence.md),
[Proposition 4.4 literature map](../../dk_formalization_journal/research/PROPOSITION_4_4_LITERATURE_MAP.md),
and [Courant--Fischer/Weyl lineage audit](../../dk_formalization_journal/research/COURANT_FISCHER_LINEAGE_AUDIT.md).
Inspect the actual declarations for result scope. Preserve the long manuscript,
companion proofs, evidence, and formal sources unless the task explicitly
includes them.

For changed TeX, build from `papers/dk_formalization_journal_short/` using
`make paper`. Check both working-preview and submission configurations after typographic or
structural changes. Inspect logs and rendered pages for unresolved references,
font warnings, overfull boxes, bad page breaks, and math font-state leakage.
Check that the Lean signatures, equation labels, and semantic registry have not
changed unintentionally. Keep generated exports and build outputs untracked;
use the existing `make overleaf` and `make submission` commands for packaging.
Report what was actually verified and distinguish compilation from proof
verification. Documentation-only guidance updates need a link and consistency
check, not a TeX or Lean rebuild. No new audit framework is required.

# Literature search: real Schatten transport minima — 10 December 2026

## Scope and conclusion

This is a dated supplement to the [23 October literature map](PROPOSITION_4_4_LITERATURE_MAP.md), the [24 October novelty review](MATHEMATICAL_NOVELTY_REVIEW_2026-10-24.md), and the [26–28 October priority review](../../../dev/historical-priority-review-2026-10-26.md). It updates the search evidence for the short journal manuscript's Section 4, using the source archive at `8ca42385747cd9649f65ec6f0906cc6eb6f35532`. It does not change any mathematical statement, paper text, bibliography, proof, or source-result count. The search seeks equivalent prior results whether or not they use our terminology.

For equal-dimensional real subspaces `M,N` of `R^n`, the target is

```
min { ||I-W||_p : W in O(n), W(M)=N },  1 <= p < 2.
```

The manuscript's `formalization_enabled_extension.tex` states attainment and an exact matching reduction over the positive principal angles, counted with multiplicity (zero and right angles are allowed). In particular, a minimizing transporter can be chosen to preserve blocks of one or two principal planes and act as the identity on their orthogonal complement. There is no determinant, individual-plane-preservation, or other restriction on the original feasible set. The declarations named in the manuscript are `real_nuclear_transport_matching` and `real_schatten_transport_matching` in `DavisKahan/FiniteDimensional/DirectRotation/RealNuclearMatching.lean`. The paired costs for `1<p<2` minimize over a scalar phase parameter; they are not generally the trace-norm pair cost raised to the pth power. The distinction between the cost and its pth power matters when comparing formulas. No Lean compilation was rerun in this literature task.

**Assessment as of this date:** the ambient minimization problem, the Q-norm regime, and failure of direct-rotation optimality for some smaller Schatten exponents are established prior art. No correct general formula or equivalent block-of-at-most-two theorem for the unrestricted real `1<=p<2` problem was located in the sources examined. This is qualified negative evidence, not proof of historical priority. The existing wording, “To the best of our knowledge, this matching formula has not appeared in the literature,” remains defensible given this search. A prior formula need not mention matching to defeat a priority claim. The broader complex and infinite-dimensional results of the repository require separate comparisons; this search does not clear their priority.

## Equivalent problems and screening criteria

An admissible `W` satisfies `WP=QW` (equivalently `WPW^T=Q`), where `P,Q` project onto `M,N`. If `X,Y` are real orthogonal adapted bases with the first `k` columns spanning `M,N`, write `W=Y diag(V1,V2) X^T`. Here `V1 in O(k)` and `V2 in O(n-k)` are independent. Orthogonal invariance gives

```
min ||I-W||_p = min ||Y^T X - diag(V1,V2)||_p.
```

Consequently the problem can occur as an extrinsic quotient metric on the real Grassmannian, projection conjugacy, minimal distortion, orthogonal matrix nearness with a two-block constraint, or least-action block diagonalization. Frobenius-only results, projection distances `||P-Q||_p`, optimization over bases alone, logarithmic displacement and intrinsic angular/path distances are related but do not in general determine this minimum. In particular, `2^(1/p) ||theta||_p` is the angular length, while the direct-rotation chordal cost is `2^(1/p) ||2 sin(theta/2)||_p`. Neither is the general subquadratic extrinsic minimum.

To check a competing result, compare field, ambient dimension, rank, endpoint constraint, objective, exponent, determinant restrictions, permitted couplings, and whether the result proves a global optimum or merely constructs a competitor. A unitary complex formula does not automatically settle the real problem. For `p>=2`, the Schatten p-norm is a Q-norm (`||X||_p^2=||X^*X||_(p/2)`, with the analogous operator-norm identity), so the established single-pair direct-rotation result applies in that regime. For `1<=p<2` the corresponding Schatten p/2 functional is not a norm in general.

## Primary-source findings

The following page numbers are printed page numbers unless marked as PDF pages. Evidence levels distinguish inspection of actual source pages, the prior repository audit, and abstract/metadata screening.

### Davis–Kahan (1970) and Bolotnikov–Li–Rodman (2001)

- Davis and Kahan, [*The Rotation of Eigenvectors by a Perturbation. III*](https://doi.org/10.1137/0707001), SIAM J. Numer. Anal. 7, 1–46. The older source-level audit documents Example 4.2 (complex phase improvement), Proposition 4.3 (squared displacement), and the false Proposition 4.4 (real full displacement, `theta<=pi/3`). The present real four-dimensional example realifies their phase mechanism. The new contribution is not the discovery that direct rotation can fail in trace norm.
- Bolotnikov, Li, and Rodman, [*Minimal distortion problems for classes of unitary matrices*](https://doi.org/10.13001/1081-3810.1058), ELA 8 (2001), 26–46; [journal PDF](https://journals.uwyo.edu/index.php/ela/article/download/117/117/117). Problem 1.1 poses the minimization for chains of subspaces; the one-pair case is the problem above (real version), and (1.6) expresses it as a block-diagonal matrix-nearness problem. Theorem 3.1 gives Q-norm optimality under its structural hypotheses, Lemma 3.3 exhibits failure of analogous optimality for Schatten `1<=p<2`, and Theorem 4.2 addresses the Frobenius regime. These source locations were already checked in the October map. The general real matching formula is not among those results. Do not attribute to the authors an explicit open problem about matching or claim that they cover arbitrary chains for all Q-norms.

The Section 4 transition should credit the existing problem, their positive results, and their negative result before describing our corresponding smaller-exponent minimum. If the author revises the text, a compact candidate is: “Bolotnikov, Li, and Rodman formulate the ambient unitary minimal-distortion problem, establish optimality results for Q-norms, and show that direct rotation need not be optimal for Schatten p-norms with 1 ≤ p < 2 [Problem 1.1, Theorem 3.1, Lemma 3.3]. Using the principal-angle geometry and singular-value norms developed for the formalization, we solve the corresponding minimization problem among orthogonal transporters between equal-dimensional real subspaces.” This is a suggestion for the author, not an applied manuscript edit. Their Frobenius theorem may also be cited if useful.

### Sherif (1977): historical propagation of Proposition 4.4

Nagwa A. Sherif, [*Angles Between Subspaces and Application to Perturbation Theory*](https://doi.org/10.71548/17810), MSc thesis, McMaster University, August 1977; supervisor Z. V. Kovarik. OpenAlex `W3154413558`. User supplied the McMaster scan and an OpenAlex PDF/XML copy. The source was inspected in Chapter 1 §1.5, pp. 30–42 (PDF pages 38–50 of the McMaster scan); p. 41 and p. 42 were checked visually. Theorem 1.5.1 and its corollary, pp. 33–35, concern displacement restricted to the source. Theorem 1.5.3, pp. 37–41, concerns unitarily invariant norms of squared displacement, so it supplies the Q-norm result.

The example on pp. 41–42 uses the real reflection `V=[[cos(theta),sin(theta)],[sin(theta),-cos(theta)]]` versus the direct rotation `U=[[cos(theta),-sin(theta)],[sin(theta),cos(theta)]]`. Their trace displacements are `2` and `4 sin(theta/2)`, respectively (the thesis denotes its two-singular-value sum by a 2-indexed Ky Fan norm, not the modern Schatten 2-norm). The reflection improves on the rotation for `theta>pi/3`. Sherif then states Theorem 1.5.4, explicitly citing Davis–Kahan and referring to them for the proof, asserting direct-rotation optimality for every unitarily invariant norm in real space when the angle is at most `pi/3`. This repeats the erroneous statement rather than repairing it. Our equal-angle four-dimensional example beats the canonical cost for every positive acute angle and rules out every positive smaller uniform angle bound. No general paired-plane minimization theorem was found in the inspected chapter. The rest of the thesis focuses on perturbation bounds and computing the direct rotation, not on determining the unrestricted subquadratic minimum.

### Poon (2001): projection-frame quotient metrics

Edward Poon, *Frames of Orthogonal Projections*, PhD thesis, University of Toronto, 2001; supervised by Chandler Davis (acknowledgements). OpenAlex [`W2601930862`](https://openalex.org/W2601930862). The user supplied its OpenAlex PDF/XML in `dk_literature_fulltext.zip`. The relevant portions of Chapter 4 were examined using the PDF text and page images; the scan's OCR is unreliable for formulas.

- Proposition 4.1.1, equation (4.2), p. 24 (PDF page 30), defines the quotient metric `inf_(h in H) ||U-Vh|| = inf_(h in H) ||I-U^* Vh||` on isomorphic projection frames. For ordered two-element frames `(P,I-P)` and `(Q,I-Q)`, the stabilizer is the block-diagonal unitary group, yielding the complex counterpart of our minimum-displacement problem.
- Definition 4.2.4 and Theorem 4.2.5 (attributed to Davis), p. 30 (PDF page 36), identify intertwiners and squared-displacement optimality for two projections; Remark 4.2.6 identifies the Q-norm consequence. Poon poses the corresponding frame-intertwiner question and gives a counterexample to a common minimizer for larger frames. This is not a solution of the smaller-Schatten problem for a single ordered pair.
- Matching of unordered projection frames concerns permuting the constituent projections of the frames. It is different from pairing principal planes of one fixed ordered pair to minimize the norm of an ambient transformation. No equivalent theorem was located in the examined Chapter 4 sections.

### Qiu–Zhang–Li (2005/2006) and Zhang–Qiu (2010)

- Qiu, Zhang, and Li, [*Unitarily invariant metrics on the Grassmann space*](https://doi.org/10.1137/040607605), SIAM J. Matrix Anal. Appl. 27, 507–531 (2005 volume; also indexed as 2006). The prior source audit identifies §5 item 3 as a repetition of the small-angle full-displacement assertion. Their logarithmic/angle metric theorems are distinct; the counterexample does not refute those results.
- Zhang and Qiu, [*From subadditive inequalities of singular values to triangle inequalities of canonical angles*](https://doi.org/10.1137/09074841X), SIAM J. Matrix Anal. Appl. 31 (2010), 1606–1620. The October map already checked this paper; access was recovered in the December search via the [published article on Qiu's university site](https://eeqiu.people.ust.hk/wp-content/uploads/2021/04/From-Subadditive-Inequalities-of-Singular-Values-to-Triangle-Inequalities-of-Canonical-Angles.pdf). The page image of printed p. 1615 (PDF index 9, §4) confirms the authors explicitly distinguish Frobenius minimization, general trace-norm nonminimality, and additional spectral-norm minimizers. They work over complex subspaces in that passage. This acknowledges nonminimality but does not explicitly refute the real small-angle proposition or solve the arbitrary real Schatten minimum. Reference [4] is Davis's 2006 private email to Bhatia, Kahan, Li, and Qiu. The correspondence itself has not been inspected; do not infer its exact contents from the bibliography. No additional acquisition of this published article is needed.

### Aubrun–Szarek (2017): the exact real quotient problem and a false formula in the preliminary version

Guillaume Aubrun and Stanislaw J. Szarek, [*Alice and Bob Meet Banach*](https://doi.org/10.1090/surv/223), AMS Mathematical Surveys and Monographs 223. The October 28 [version-specific audit](../../../dev/historical-priority-review-2026-10-26.md#independent-version-specific-update--28-october-2026) had already authenticated (B.13), p. 316, Exercise B.12, p. 317, and its hint, p. 371, in the [authors' preliminary PDF](https://math.univ-lyon1.fr/~aubrun/ABMB/ABMB.pdf). December review recovered the same lead. Equation (B.13) defines exactly the real orthogonal quotient problem (with their Schatten normalization); Exercise B.12 asserts that the direct rotation attains the minimum, and its hint claims singular-value domination.

For two principal angles equal to `pi/6` in `R^4`, the direct rotation has singular values `(2 sin(pi/12), 2 sin(pi/12), 2 sin(pi/12), 2 sin(pi/12))` and trace cost `8 sin(pi/12) = 2.07055236...`. The phase realification has singular values `(1,1,0,0)` and trace cost `2`. Thus the asserted extrinsic formula fails at `p=1`. This conclusion also holds with a shared positive normalization of the norm. It does not challenge the intrinsic angular distance formula. The posted [errata](https://case.edu/artsci/math/szarek/ABMB/errata.pdf), dated 7 September 2023, did not list an Exercise B.12 correction when inspected.

**Edition boundary:** the preliminary author PDF is not the authenticated final printed edition. The October record expressly preserves this distinction. December access to a textual reproduction or the same draft is not an upgrade to final-edition authentication. Cite the quotient problem and version-specific observation in research notes; before asserting an error in the printed book, obtain the corresponding printed pages or authenticated publisher PDF. No author correspondence was initiated. This lead is important because the exact objective is known even outside the Davis–Kahan citation chain.

## OpenAlex search record

Two authenticated API exports were run locally by the user on 10 December 2026. The [compact metadata index](literature-search-2026-12-10.json) records timestamps, SHA-256 hashes of the original JSON exports, seed IDs and citation counts, ordered work IDs for every query, returned/reported counts, available pagination evidence, and source-file hashes. It preserves the returned bibliographic metadata and query membership, without redistributing the full exports, abstracts, or copyrighted article/thesis files. Keep the original exports and full texts locally if needed for replay. No credentials are included. The compact index counts IDs, not distinct publications (preprints and journal versions can differ). It does not claim that every full text was read or document a reason for excluding each work.

| Export | Retrieval UTC | Returned occurrences | Distinct IDs | Abstract available | GROBID XML advertised |
|---|---|---:|---:|---:|---:|
| Round 1 | 20:04:26 | 701 | 696 | 576 | 647 |
| Round 2 | 20:23:02 | 1858 | 1772 | 1544 | 1729 |

The two sets overlap in 73 IDs; the union contains 2395. XML availability is an API metadata flag, not evidence of full-text download or reading. The seed records are counted only if also returned as search results. Round 1 used eight broad searches, six capped at 100 results, plus the Bolotnikov citing query (zero results) and nine related works. Round 2 used six forward searches and fourteen independent phrase/Boolean searches; all reported no API errors. The following table compares reported seed citation counts with retrieved results. Counts are as returned by the service, not independent bibliometric facts.

| Seed | OpenAlex ID | Reported citations | Returned | Filter |
|---|---|---:|---:|---|
| Bolotnikov et al. (2001) | W2155423027 | 1 | 0 | none |
| Aubrun–Szarek (2017) | W4250131430 | 191 | 61 | norm-related terms |
| Qiu–Zhang–Li (2005) | W1970453577 | 87 | 83 | none |
| Zhang–Qiu (2010) | W2014414743 | 13 | 12 | none |
| Cederbaum et al. (1989) | W1990865511 | 128 | 7 | norm-related terms |
| Bravyi et al. (2011) | W2043452671 | 931 | 57 | norm-related terms |

The norm filter is `Schatten OR "trace norm" OR "nuclear norm" OR "direct rotation" OR "principal angles"`. Three round-2 queries had remaining cursors: `"block diagonal" AND orthogonal AND "nuclear norm"` (500 of 1178), `"block diagonal" AND unitary AND Schatten` (500 of 552), and `"principal angles" AND matching AND orthogonal` (500 of 1388). The exact Bolotnikov title query returned only the seed. The discrepancy between the seed count and zero citing records persists across both exports; neither zero nor one is evidence of the true citation count. The earlier MaRDI index also produced temporally inconsistent apparent citation edges. A separate citation index remains useful; do not describe OpenAlex as an exhaustive forward search.

Titles, reconstructed abstracts, source metadata, query membership and selected primary source sections were used to identify leads. Sparse abstracts and noisy searches (especially literal matching/orthogonal terms in other fields) limit screening. There was no full-text census. A negative phrase match does not rule out a mathematically equivalent formula written differently.

## Adjacent works screened during the December search

The table records the earlier December search findings and level of inspection as reported in that search. It is a shortlist of leads, not a work-by-work exclusion certificate for every OpenAlex hit. Source links permit rechecking the strongest candidates.

| Source | Relationship / screening level |
|---|---|
| Szarek, [*Metric Entropy of Homogeneous Spaces* (1998)](https://doi.org/10.4064/-43-1-395-410) | Grassmannian and orthogonal-group quotient metrics; entropy estimates, not a located exact smaller-Schatten minimum. Relevant source/abstract screened. |
| Zhang and Qiu, [*On the angular metrics between linear subspaces* (2007)](https://doi.org/10.1016/j.laa.2006.08.015) | Angular and projection spectra; prior source audit. |
| Antezana, Larotonda, Varela, [*Optimal Paths for Symmetric Actions in the Unitary Group* (2014)](https://arxiv.org/abs/1107.2439) | Intrinsic path optimization, different objective; theorem/abstract screening. |
| Larotonda, [*Short curves in homogeneous spaces of the unitary group for unitarily invariant norms* (2026)](https://arxiv.org/abs/2610.31535) | Intrinsic Finsler distances; not a located chordal-minimum formula. Abstract-level screening. |
| [*Finsler geometry and actions of the p-Schatten unitary groups* (2009)](https://doi.org/10.1090/s0002-9947-09-04877-6) | Intrinsic geometry, mainly even exponents; abstract/metadata screening. |
| Bendokat, Zimmermann, Absil, [*A Grassmann manifold handbook* (2024)](https://doi.org/10.1007/s10444-023-10090-8) | Riemannian quotient and geodesic geometry; related exposition. |
| Cederbaum, Schirmer, Meyer, [*Block diagonalisation of Hermitian matrices* (1989)](https://doi.org/10.1088/0305-4470/22/13/035) | Least-action unitary block diagonalization in the Frobenius regime; literature/statement screening. |
| Bravyi, DiVincenzo, Loss, [*Schrieffer–Wolff transformation for quantum many-body systems* (2011)](https://doi.org/10.1016/j.aop.2011.06.004) | §2 direct rotations, Frobenius/operator norm extremality; no subquadratic solution located. |
| Mankodi, DiVincenzo, [*Perturbative power series for block diagonalisation of Hermitian matrices* (2024)](https://arxiv.org/abs/2408.14637) | Least-action versus generator constraints; available material screened. |
| Guan et al., [*Optimal Effective Hamiltonian for Quantum Computing and Simulation* (2026)](https://arxiv.org/abs/2602.03618) | Frobenius displacement objective. |
| Guo, [*Generalized Schrieffer–Wolff Transformation* (2026)](https://arxiv.org/abs/2611.22014) | Distinguishes geodesic and extrinsic Frobenius objectives; available material screened. |
| Bar-Itzhack, Hershkowitz, Rodman, *Pointing in Real Euclidean Space* (1997) | BLR cite this as a real single-pair Frobenius antecedent; identified through BLR, not a new full-text audit. |
| Massey, Rios, Stojanoff, *Local Lidskii's Theorems for Unitarily Invariant Norms* (2018) | Spectral/singular-value orbit minimization, different feasible set. Available source screening. |
| Lankeit, Neff, Nakatsukasa, *The Minimization of Matrix Logarithms* (2014) | Polar-factor logarithmic displacement, different objective. Abstract/statement screening. |
| Gabriel, *Minimization of the Frobenius Norm of a Complex Matrix Using Planar Similarities* (2002) | Different norm and objective. Abstract/metadata screening. |
| Contino, Giribet, Maestripieri, *Weighted Procrustes Problems* | Bounded-operator approximation, different constraints. Abstract/metadata screening. |
| Wang, Li, Lim, [*Generalized Matrix Nearness Problems II* (2026)](https://arxiv.org/abs/2605.30181) | Especially relevant author and topic; no equivalent transporter theorem identified in stated results. |
| [*Matrix Nearness Problems Revisited* (2026)](https://arxiv.org/abs/2610.40313) | Advertised survey scope screened; complete text not obtained in that pass. |
| Bourin, Lee, [*Involutions and Angles Between Subspaces* (2026)](https://arxiv.org/abs/2602.19599) | Structural decomposition of involutions and angle relations, different problem. |
| Plevnik, Rani, [*Schatten Isometries of Grassmann Spaces* (2026)](https://arxiv.org/abs/2611.19919) | Main theorem studies isometries of the projection distance, not the transporter minimum. |
| Pintér et al., [*The Geometry of the Hermitian Matrix Space and the Schrieffer–Wolff Transformation*](https://arxiv.org/abs/2407.10478) | Distance to Hermitian degeneracy manifolds, different constraints/objective. |
| Kovarik/Sherif, *Characterization of Similarities Between Two n-Frames of Projectors* (1984), *Perturbation of Invariant Subspaces* (1985), *Geodesics and Near-Geodesics in the Manifolds of Projector Frames* (1988), *On Transformations and Perturbations of Orthogonal r-Frames* (1993) | Indexed descriptions/abstracts concern balanced transformations, perturbation bounds, geodesics and computation. No equivalent theorem located; these were not all read in full. |

## Priority status and next steps

| Claim | Search conclusion |
|---|---|
| Ambient transporter minimum as a research problem | Prior art, explicitly in Sherif/Poon/BLR and Aubrun–Szarek (the latter exact real quotient formulation). |
| Direct-rotation nonoptimality, including the complex phase mechanism | Prior art; DK, BLR, Zhang–Qiu. Sherif's reflection is a further early example outside the small-angle restriction. |
| Q-norm and Frobenius optimality | Prior art. |
| Failure of the *printed real small-angle* claim | The explicit realification supplies a formal refutation, with prior complex mechanism credited. No earlier explicit correction of that precise scope located; a mathematical deduction from prior art is not necessarily first-discovery novelty. |
| Exact trace minimum and exact `1<p<2` real minimum for arbitrary equal-dimensional subspaces | No equivalent correct general result located. |
| Sufficiency of singleton/paired principal planes and maximum-weight matching | No equivalent structural theorem or formula located. |

No further bulk API pull is needed for the immediate journal submission. If extending the search, the useful unresolved tasks are (i) authenticate the final printed Exercise B.12 and hint, (ii) obtain an independent forward-citation index for BLR (Google Scholar, MathSciNet, Scopus, or Web of Science; also look for alternate BLR records), (iii) if readily available, inspect Sherif's 1980 doctoral dissertation, *Transformation and Perturbation of Subspaces of a Banach Space*, and (iv) inspect the complete matrix-nearness survey and any candidates identified by the independent index. These are concrete leads, not a requirement to exhaust all possible searches. The Zhang–Qiu 2010 source is no longer an acquisition blocker. Do not claim an earlier author explicitly recognized the real short-angle error without locating the passage, nor assert the contents of Davis's private correspondence without seeing it. No external messages were sent.

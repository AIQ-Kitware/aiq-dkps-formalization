# Real Schatten matching consolidation

The proof revision is `77992c7669b250654ed45d47cdf967c518b8a90a`. It uses the
same singleton and positive-determinant paired costs for the lower bound
from a minimizer and the attaining construction. The two published
Lean statements retain their types. In particular, `IsLeast` asserts both
attainment and a comparison with every orthogonal transporter of the
equal-dimensional real subspaces. The labels are precisely the positive
principal-angle indices, with multiplicities and right angles included. The
Schatten exponent covers the full interval `1 ≤ p < 2`. [Challenge statements](../../Challenge/Journal/MatchingConformance.lean) · [Challenge vocabulary](../../Challenge/Journal/MatchingVocabulary.lean)

## Proof dependencies

The public proofs invoke the attained transport value
`isLeast_realTransportPowerMinimum`, `realTransportPowerMinimum_eq_matching` for
`1 < p < 2`, and `realTransportPowerMinimum_one_eq_nuclearMatching` for the
endpoint. The smooth theorem now uses
`realPositiveSchattenMatchingMinimum_le_of_map_eq` for the lower bound and
`exists_real_transport_attaining_positive_matching` for attainment.
The trace-norm theorem reaches the same smooth proof through continuity.

| Argument or declaration | At `df95f62efe70` | At `77992c766` |
| --- | --- | --- |
| Real skew gradient, two-phase blocks, source-adapted complexification and two-angle angular bound | Used | Used |
| Unrestricted pair weights and `exists_positive_weight_matching_cost_eq` | Used | Outside both proofs |
| Determinant conclusion of the stationary-pair calculation | Used through a conjunction | Outside both proofs |
| Four-dimensional phase rectangle and negative-determinant optimization | Outside both proofs | Outside both proofs |
| Signed complex-gradient splitting, conjugation block doubling and fixed-point coordinates | Outside both proofs | Outside both proofs |
| Exact minimality of each restriction of an ambient minimizer | Outside both proofs | Outside both proofs |

The singleton lower bound now applies the one-angle spectral inequality to
the actual restriction. The upper bound still uses the one-angle attaining
theorem. The phase model reuses one spectral-projection calculation for
idempotence and for the transporter formula. The target orthonormal basis
is the isometric image of the source basis. The lower bound glues the
principal-angle indices directly, leaving the separate multiset statement
available with the earlier block certificates.

A transitive walk of Lean constants, using the same `import all` list and
`ConstantInfo.getUsedConstantsAsSet` at both revisions, gave the following
counts in the `RealTransport` namespace. This counts reachable declarations
in the loaded environment, including constants in types.

| Declaration | Before | After |
| --- | ---: | ---: |
| `real_schatten_transport_matching` | 130 | 117 |
| `real_nuclear_transport_matching` | 127 | 114 |
| `exists_minimizing_real_schatten_transport_matching` | 96 | 83 |

Compared with the parent of the two proof commits, the Lean diff adds
559 lines and removes 238. Some additional source preserves the earlier
exact and unrestricted formulations while sharing relabelling, block sums,
zero-angle deletion, and the two-angle cost calculation. The separate module import closure still includes the earlier proofs. For example,
`SchattenRealAngleCosts` still imports `SchattenRealRestrictions` and
`SchattenRealStationaryPair` for the retained proofs. Those imports bring in
the earlier decomposition and unrestricted optimization modules. The
dependency walk checks which declarations both public results actually use.

## Conventional proof outline

Write $f_p(t)=(2\sin(t/2))^p$. The orthogonal transporters taking the
source onto the target form a nonempty compact set. Fix a minimizer $W$
and let $P$ be the source projection. For $1<p<2$, the derivative along
$W\exp(tX)$ is $-\operatorname{tr}(AX)$, where $X$ is skew-adjoint and
$A$ is the skew-adjoint spectral gradient. On a rotation plane of angle
$t_0\in(0,\pi)$, $A$ is $f_p'(t_0)$ times the oriented quarter-turn.
It vanishes on the scalar eigenspaces and commutes with $W$. The
derivative follows by averaging over sign changes on rotation planes
and scalar lines, then differentiating on each plane. Equivalently,
in complex coordinates the Hermitian gradient satisfies $\overline G=-G$,
so $iG$ is the complexification of $A$. Variations with $XP=PX$ preserve transport. Testing against the two
diagonal compressions of $A$ gives $AP=(I-P)A$.

Both $P$ and $W$ preserve every eigenspace of $-A^2$. On a positive
level $g^2$, put $J=A/g$. Then $J^2=-I$, $J^*=-J$, and $J$
exchanges the range and kernel of $P$. The phase equation $f_p'(t)=g$
has at most two roots in $(0,\pi)$, since the sign of $f_p''(t)$ is the
sign of $p-1-\tan^2(t/2)$. The gradient fixes the orientation of $J$,
so on each phase subspace $W=\cos(t)I+\sin(t)J$. Let $E$ be the
orthogonal projection onto one phase subspace, with $E=0$ when there is
only one phase. It commutes with $J$.

On a nonzero remainder, the two-projection theorem supplies a common
invariant subspace $B$ for $P,E$ of dimension at most two. Set

$$
N=B+JB.
$$

The projection identities give invariance under $P,E,J$, and their
adjoints give invariance of $N^\perp$. Induction yields an orthogonal
decomposition into blocks of dimension at most four. The range and kernel
of $P$ have equal dimension on these blocks, so each has at most two
principal angles. On the zero level, $W$ is a symmetric involution.
Apply the two-projection theorem to $P$ and $(I-W)/2$ to get blocks of
dimension at most two. Every block also reduces $WPW^*$. The compressions
that determine the principal angles and the displacement singular values
therefore split over the same orthogonal sum.

On a four-dimensional block, write $F$ for its source plane. The
isometry $x+iy\mapsto x+Jy$ takes the complexification of $F$ onto the
block and identifies $W$ with a complex unitary $U$ with phases
$0<\beta\leq\alpha<\pi$. For the angular inequality, put
$\mu=(\alpha+\beta)/2$, $a=(\alpha-\beta)/2$, $V=e^{-i\mu}U$, and
$c=\cos a$. Diagonalization gives $\|V-cI\|_{\rm op}=\sin a$. The
identity

$$
VV^T-I=V\big((V-cI)^T-(V-cI)^*\big)
$$

gives $\|VV^T-I\|_{\rm op}\leq 2\sin a$. As $VV^T$ is unitary with
determinant one, its phases are $\pm\delta$ with $0\leq\delta\leq\pi$.
The chord bound $2\sin(\delta/2)\leq 2\sin a$ gives $\delta\leq 2a$.
The principal cosines are the singular values of $C=\operatorname{Re}U$,
the overlap matrix between the real coordinate frame and its image under $U$.
From $CC^*=(2I+UU^T+(UU^T)^*)/4$ these are
$|\cos(\mu\pm\delta/2)|$. Both unfolded angles lie in $[\beta,\alpha]$
and sum to $\alpha+\beta$. Folding into $[0,\pi/2]$ can only decrease
either, so $\theta_1\leq\alpha$ and $\theta_1+\theta_2\leq\alpha+\beta$
for $\theta_1\geq\theta_2$.

For the paired cost, put $h=(\theta_1+\theta_2)/2$ and
$d=(\theta_1-\theta_2)/2$. Take $x=\max(d,h-\beta)$. The angular
inequalities give $x\in[d,h]$, $h+x\leq\alpha$, and $h-x\leq\beta$.
Each complex phase contributes twice in the real displacement. Since
$f_p$ is increasing on $[0,\pi]$, the block cost is at least

$$
\min_{d\leq x\leq h}2\big(f_p(h+x)+f_p(h-x)\big).
$$

A one-angle block contributes at least the singleton cost
$\min(2f_p(\theta),2^p)$. A block with identical source and target
contributes a lower bound of zero. Sum these bounds and match the
corresponding labelled angles. A pair with a zero angle has $d=h$
and costs $2f_p(\theta)$, so splitting it into singletons can only
decrease the cost. Discard the zero labels. This gives a matching whose
cost is at most the minimum displacement.

Conversely, choose a minimum-cost matching. On each unmatched principal
plane take the cheaper of the direct rotation and a transporting
reflection. On the two planes of a pair, realify
$\operatorname{diag}(e^{i\theta_1},e^{i\theta_2})R_\gamma$, where
$R_\gamma$ is the real planar rotation and
$\cos\gamma=\cos x/\cos d$ at a minimizing $x$. The trace and determinant
give complex phases $h\pm x$. The direct sum, with identity on unused
directions, attains the matching cost. Finally $s^p\to s$ uniformly
on $[0,2]$. Transport minima and the finitely many matching costs
converge, including the minima over the fixed paired phase intervals.
This gives the trace-norm result and the same equality at $p=1$.

The two-projection argument with a complex structure and the two-dimensional
angular inequality are the two lemmas to state separately. The paired
attaining construction and the deletion of zero-angle edges can be given
within the matching proof.

## Verification

The following commands passed on the proof revision named above. The
Lean sources were checked against that revision before and after the run.

```sh
lake build DavisKahan.FiniteDimensional.DirectRotation.All \
  Challenge.Journal.Conformance Challenge.Journal.Leaderboard
aiq-lean imports check dev/policy/import-layers.yaml
python3 scripts/check_comparator_signatures.py --no-build comparator/challenge-journal.json
bash scripts/run_challenge_comparator.sh --only-comparator --fake-landrun \
  --config comparator/challenge-journal.json
```

All five journal signatures matched, and Comparator's Lean kernel accepted
the solution in a 166-second run. The VM exporter used the documented
fake-landrun configuration. The semantic check compared `IsLeast`, the
orthogonal transport constraint, and the labelled angle weights against
the unchanged challenge statements. The production signatures are
unchanged from `df95f62efe70`, including the equal-rank hypothesis and
the exponent restrictions.

The axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound` in both public proofs, the new positive matching lower bound,
and the stationary-pair cost bound. It also checked the preserved exact
global route and the unrestricted four-dimensional optimizer, with the
same axiom set. This verification concerns the journal suite.

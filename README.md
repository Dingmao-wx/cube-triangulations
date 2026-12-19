# The asymptotic efficiency of cube triangulations

Lean 4 companion to the manuscript by Yincheng Li and Taole Sun

Northwest A&F University, Yangling, China.

## Scope

Lean 4 verifies the regular triangulation upper bound in Theorem 1 (equation (1)), the existence of a minimum over **all** face-to-face corner triangulations, the limit zero in Corollary 2 and both orders of magnitude in the efficiency estimate. These statements have no geometric or probabilistic hypotheses left to discharge. The lower estimate in (2) has a separate, partial formalization. See the boundary below.

## Reproduction

Use Lean 4.19.0 with the Mathlib revision in lake-manifest.json. The source has no platform-specific imports. In the extracted directory with elan and git available, run

    lake exe cache get
    lake build
    lake env lean Audit.lean

The first command needs network access unless the dependencies are already cached.

## How to read the proof

1. Cube/Definitions.lean defines Corner, point, hull, isTri, fullCells and lowerEvent. A cell is a set of binary vertices. The three conditions on the maximal cells are affine independence with exactly n+1 vertices, intersection equal to the convex hull of the common vertices, and coverage of the closed coordinate cube. All index sets are finite. Cube/Disjoint.lean also derives containment and pairwise interior disjointness.
2. Cube/Existence.lean, LowerFaces.lean, Generic.lean and Tri.lean give lower supporting graphs, the boundary extension, the common-face identity and simultaneous genericity almost everywhere for Lebesgue measure. The averaging step integrates a probability density against that measure.
3. Cube/Height.lean, Event.lean, Change.lean, Intercept.lean, GraphIntegral.lean and Probability.lean compute the integral of each ordered lower-basis event, including the singular case. See event_probability. Cube/Basis.lean, Count.lean and Average.lean prove the injection by orderings and the existence of a height vector meeting the average bound. Cube/Exact.lean proves the converse almost everywhere, the ordering bijection and the exact expectation identity in Lemma 4 (expected_cells).
4. Cube/Bernoulli.lean, Moment.lean and CubeMoment.lean prove the product law, centering, the second determinant moment and Cauchy--Schwarz. Cube/Logistic.lean and Slope.lean integrate the majorant. Cube/Efficiency.lean supplies the Stirling argument.
5. Cube/Main.lean proves exists_efficient_lift, minimum_attained, minimum_le, efficiency_limit and efficiency_rate in namespace CubeEfficiency. No inequality on the minimum is assumed in those declarations.
6. Cube/Enclosure.lean, Orthant.lean, Volume.lean and Order.lean prove an independent elementary lower bound via an exponential integral over the nonnegative orthant. In particular efficiency_order proves that eventually the product of the efficiency and the square root of dimension belongs to [1/e, π√e]. This proves the two-sided order, with a weaker lower constant than the paper's centroid method.
7. Cube/Centroid.lean proves the weighted determinant bound and centroid_volume_le. The latter takes hdet (the simplex volume formula) and hJ (the Jensen and integration estimate) as explicit inputs. The analytic verification of these inputs, the tangent-envelope argument, and the limiting covering lower bound with constant π/e are outside this Lean proof. No exact formula for the arbitrary-vertex dissection minimum is claimed.

8. Cube/Reciprocal.lean proves the deterministic leave-one-out inequality and the bound for finite exchangeable laws used in Proposition 7. The specialization to barycentric product measures and the rest of the covering argument remain on paper.

## Audit

The reports use only propext, Classical.choice and Quot.sound. The audit lists the dependencies of twelve theorems. It does not replace inspection of the definitions or establish priority of the mathematical results. The manuscript describes the use of AI tools in the development of the code and proofs.

The conditional column-sum improvement in Proposition 5 and the full covering argument of Proposition 7 are not verified here. The formalization does not determine exact minimum counts in every dimension. OpenAI ChatGPT and Codex assisted in developing the proofs and Lean code.



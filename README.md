# The asymptotic efficiency of cube triangulations

Lean 4 companion to the manuscript by Yincheng Li and Taole Sun

Northwest A&F University, Yangling, China.

## Scope

Lean 4 verifies the regular triangulation upper bound in Theorem 1 (equation (1)), the existence of a minimum over **all** face-to-face corner triangulations, the limit zero in Corollary 2 and both orders of magnitude in the efficiency estimate. These statements have no geometric or probabilistic hypotheses left to discharge. Lean also proves Lemma 6 and the finite inequality (5) of Proposition 7 for every finite cover with real vertices. The asymptotic lower constant in (2) remains to be formalized.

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
7. Cube/Centroid.lean supplies the weighted determinant bound. Cube/Cone.lean and Cube/ConeCell.lean prove the geometric estimate for arbitrary measurable subsets of positive volume. Cone.centroid_measurable has no simplex-volume or Jensen hypotheses. For a set B with centroid c, the proof lifts x to (r,r(x-c)). Integrating in r yields n! times the volume of B as a lower bound by Jensen and the gamma integral. Changing coordinates by the matrix with columns (1,v_i-c) gives the absolute determinant times the product of positive scales as an upper bound. Positive volume forces this matrix to be invertible. The scales are (n+1)p_i+t with t tending to zero from above, so zero barycentric weights require no division by zero. This proves the required inequality directly, bypassing the separate simplex-volume identity.

8. Cube/Reciprocal.lean proves the deterministic leave-one-out inequality and the bound for finite exchangeable laws used in Proposition 7. Cube/Sampling.lean specializes this to independent draws with arbitrary finite barycentric probabilities. Sampling.envelope proves the pointwise tangent envelope (7) with one common sample for all coordinates. Cube/Family.lean constructs the fixed family of tangents. Theorems family_card, plane_diff and density_domination give the binomial cardinality bound, oscillation estimate and pointwise domination of the product density. Cube/Layer.lean proves the layer integral estimate, the product integral on the cube and the passage to arbitrary overlapping covers. Sampling.cover_estimate assumes the superlevel volume estimate explicitly. Cube/Scalar.lean evaluates the scalar integral and proves the superlevel estimate assuming the centroid inequality on compact subsets. Sampling.finite_cover_of_centroid proves the finite covering bound with that hypothesis explicit. Cone.finite_cover discharges it for the stated constant and quantifies over arbitrary finite index types.

## Audit

The reports use only propext, Classical.choice and Quot.sound. The audit lists the dependencies of twenty-nine theorems. It does not replace inspection of the definitions or establish priority of the mathematical results. The manuscript describes the use of AI tools in the development of the code and proofs.

The conditional column-sum improvement in Proposition 5 and the asymptotic error estimate in Proposition 7 are not verified here. The formalization does not determine exact minimum counts in every dimension. OpenAI ChatGPT and Codex assisted in developing the proofs and Lean code.

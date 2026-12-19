# The asymptotic efficiency of cube triangulations

Lean 4 companion to the manuscript by Yincheng Li and Taole Sun

Northwest A&F University, Yangling, China.

## Scope

The seven numbered mathematical results and equations (1) through (7) are formalized in the namespace `CubeEfficiency`. The following table gives entry points. The statements use equivalent integral, finite-sum and limit formulations.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1, (1) and (2) | `exists_efficient_lift`, `minimum_attained`, `Rate.cover_attained`, `Rate.dissection_attained`, `Rate.sandwich`, `Rate.three_bounds` |
| Corollary 2 | `efficiency_limit`, `efficiency_order`, `Rate.sharp_efficiency`, `Rate.three_log_orders`, `Rate.beats_geometric` |
| Lemma 3 | `ae_isTri`, `triangulation_ae`, `corner_used` |
| Lemma 4, (3) | `event_probability`, `expected_cells`, `expected_integrable`, `expected_integral` |
| Proposition 5, (4) | `Profile.conditional_second`, `Profile.profile_bound`, `Profile.K_integral`, `Profile.proposition_five` |
| Lemma 6 | `Cone.centroid_measurable`, `classical_volume` |
| Proposition 7, (5) | `Cone.finite_cover`, `cover_formula`, `Rate.cover_rate`, `Rate.minimum_rate` |
| Layer integral (6) and tangent envelope (7) | `layer_identity`, `Sampling.layer_bound`, `Sampling.cell_tail`, `Sampling.family_envelope`, `Sampling.logWeight_eq`, `Sampling.tangent_eq` |
| Section 6 | `Rate.R_tendsto`, `Rate.gap_limit`, `Rate.constant_ratio` |

The minima C, D and T are `Rate.coverMin`, `Rate.dissectionMin` and `minimum`. The random heights are integrated against their joint density. In (6) the interval is open on the left and closed on the right. In (7) a witness in the finite family realizes the required inequality.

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

9. Cube/CoverRate.lean proves Proposition 7 with an explicit eventual error coefficient of 13. Cube/Minima.lean defines the two arbitrary-vertex minima by taking the least cardinality over covers by full-dimensional simplices, with pairwise disjoint interiors required for dissections. Rate.sandwich embeds corner triangulations into that class. Rate.three_bounds, Rate.three_log_orders and Rate.sharp_efficiency give the normalized bounds, logarithmic growth and scaled efficiency constants in Theorem 1 and Corollary 2.

10. Cube/Profile.lean derives the determinant second moment at fixed column sums by separating exponential characters in the existing Bernoulli moment identity. Profile.conditional_second and Profile.conditional_first are unnormalized sums over each fiber, including empty fibers. Profile.profile_bound averages the resulting estimate under the product law.

11. Cube/Beta.lean and Cube/Midpoint.lean integrate the conditional bound and prove strict improvement for each positive dimension. `Profile.R n` denotes the paper's R with index n+1. The exponent in the bound on the improvement factor is 1/2 minus (2√2/π)√n.

12. Cube/Extras.lean connects the integral and probability formulations with the geometric statements. Cube/Comparison.lean and Cube/Gap.lean compare the explicit bounds using the ceiling of the square of `Rate.scale n`, where the scale is the cube root of n/log n. The logarithm of the ratio divided by n tends to 1/2. This limit concerns the estimates. The ratio of the actual minima remains undetermined.

## Audit

The reports use only propext, Classical.choice and Quot.sound. The audit lists the dependencies of fifty-four declarations. It does not replace inspection of the definitions or establish priority of the mathematical results. The manuscript describes the use of AI tools in the development of the code and proofs.

The formalization does not determine exact minimum counts in every dimension. OpenAI ChatGPT and Codex assisted in developing the proofs and Lean code.

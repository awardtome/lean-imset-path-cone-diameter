# Exact Diameter of Path-Cone Characteristic Imset Polytopes (路径锥特征 imset 多面体的精确直径)

Zuan Fan (范祖桉), Hainan Normal University (海南师范大学)

For every integer k ≥ 2, join one universal vertex to the disjoint union of
k copies of the three-vertex path P₃. The characteristic imset polytope of the
resulting graph, with the skeleton fixed, has 1-skeleton diameter exactly 2.

- **PROOF.md**: ordinary mathematical exposition and formal proof map.
- **PathConeDiameter.lean**: standalone Lean source, including definitions,
  supporting lemmas, and the final theorem, with mathlib as its only dependency.
- **VERIFY.log**: recorded verification and axiom audit.
- **SHA256SUMS**: integrity digests for the four files above.

## Reproduce

Use Lean 4.24.0 with mathlib v4.24.0, commit
f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From that mathlib checkout:

    lake exe cache get Mathlib.Analysis.Convex.Extreme Mathlib.Data.Real.Basic \
      Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
    lake env lean -E warning /absolute/path/to/PathConeDiameter.lean

The theorem SinkEdge.PathCone.path_cone_exact_diameter_two depends only on
propext, Classical.choice, and Quot.sound. Each step is certified as
a genuine edge in the fixed-skeleton polytope, not as an arrow reversal or as
an edge in a selected subgraph.

## Relation to previous work

- P. Restadh, [Diameters of the Characteristic Imset Polytopes](https://arxiv.org/abs/2302.03647).
- S. Linusson, P. Restadh, and L. Solus, [On the Edges of Characteristic Imset Polytopes](https://arxiv.org/abs/2209.07579).
- S. Linusson and P. Restadh, [Rhombus criterion and the chordal graph polytope](https://arxiv.org/abs/2305.05275).

This is an exact diameter theorem for an infinite family, not a proof of
the diameter conjecture for arbitrary graphs. A targeted check of relevant
papers and indexed public code did not locate this exact arbitrary-k
statement or a Lean proof; this is not an absolute priority claim.

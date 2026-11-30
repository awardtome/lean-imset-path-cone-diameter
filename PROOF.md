# Exact Diameter of Path-Cone Characteristic Imset Polytopes (路径锥特征 imset 多面体的精确直径)

**Status:** The upper bound, lower bound, and combined statement have been verified in Lean. Finite checks are not premises of the theorem.

For k≥2, let H have k pairwise disjoint induced three-vertex paths H_i and no
other edges. Let G be the graph obtained by adjoining one universal vertex v.
Claim: diam(CIM_G) = 2 in the ambient polytope's genuine edge graph.

In symbols, with $G_k=K_1\vee(\bigsqcup_{i=1}^{k}P_3)$,
$$
  \operatorname{diam}\big(\operatorname{CIM}_{G_k}\big)=2
  \quad(k\ge 2),
  \qquad
  \operatorname{CIM}_{G_k}
  =\operatorname{conv}\{c_D : \operatorname{skel}(D)=G_k,\ D\text{ a DAG}\}.
$$
Here $c_D(S)=1$ iff some $j\in S$ has $S\setminus\{j\}\subseteq\operatorname{Pa}_D(j)$.
The diameter is the maximum shortest-path length in the polytope's genuine
edge graph.

Write a(S)=c(S), b(S)=c(S∪{v}) for nonempty S⊂V(G)−{v}, allowing S=V(H),
and P=Pa(v). Then b(S)=max(a(S),1[S⊆P]). For any base vertex set S other than
a full path H_i, the lower coordinate a(S) is constant across this skeleton:
e.g. triples spanning paths are zero and sets of size at least four have no
possible witness. For a full path the bit a_i is the unshielded collider at
the center. On any path both bits are attainable when all or none of its
vertices are in P (and also when exactly one leaf is in P). To realize them,
place the components' parents before v and remaining vertices after v,
preserving the chosen local order in each half. When the two leaves but not
their center are in P, the lower bit is forced to 1. When the center is in P
and at least one leaf is not, the lower bit is forced to 0.

**Normalization.** A cut meeting two or more components is anchored: for
any base vertex choose a parent in another component. A cut confined to one
path with no pair of nonadjacent leaves is a clique, hence yields a source
lift. Otherwise it contains both leaves and is equivalent to an exact full
path cut: moving the center before v if needed changes no lower bits and
only newly covered sets containing the center already have a(S)=1. Call
these points pure. Source and sink lifts are within two of each point by
the cross-layer theorem and the other point's prescribed source/sink move.

**Two anchored cuts.** Mark exactly the paths fully contained in both P and Q
with differing collider bits. Let R be the union of unmarked paths. If R has
just one full path, add one leaf from a marked path; if no unmarked path
exists, both endpoints are sinks. Set each intermediate lower bit equal to
an endpoint's whenever the corresponding full-path containment statuses
match. The requests agree by marked/unmarked construction, and the local
choices just described guarantee feasibility. R is anchored. For an
incomparable pair P,R, all P-only vertices lie in marked paths and all
R-only vertices in unmarked ones; hence any crossing pair is nonadjacent.
A vertex outside their union has a nonneighbor in either anchored cut.
These establish the two maximality conditions of the incomparable
parent-edge theorem. Use the nested parent-edge theorem if comparable.
The required lower-bit agreement follows exactly from the construction.
Repeat for Q,R; identical cuts and bit vectors give the same endpoint.

**Pure cut versus sink.** Let the pure cut be H_i and fix the target sink's
a_i equal to the pure endpoint's a_i. Fix b(L_i)=1 for the two-leaf set L_i
so both leaves are parents. For one leaf u and j outside H_i, the upper
b({u,j}) now equals membership of j in Pa(v). Write these as h_j. Let
t=b(V(H)) and m=|V(H)−H_i|. Since a(V(H))=0, t=1 implies all h_j=1 and
the DAG has a sink at v. Expose mt−Σh_j=0; if t=0 then every h_j=0, hence
the remaining points are pure in H_i (up to the center normalization).
Fix the shared a_i. On these two layers, for every other path H_j the reads
b(H_j)−t and a(H_j)−b(H_j) are respectively (a_j,0) on the pure layer
and (0,a_j−1) on the sink layer. Their ranges are [0,1−t] and [−t,0].
To enforce either bit in each layer, set its read to its selected range
endpoint at equality, using the desired bit of that layer's endpoint.
These valid linear cuts expose exactly the pure/sink edge.

**Pure cut versus any other nonsource/nonsink.** Unless Q contains H_i fully
and disagrees on a_i, take the intermediate sink with its bit in H_i
from the pure endpoint and the other bits from Q. This is adjacent to
the pure endpoint by the previous lemma and to Q by the nested theorem
if Q is anchored or the same pure/sink lemma if Q is pure. If there
is a conflict in H_i, take R = V(H)−H_i with Q's lower bits. By the
complementary-layer result this point is adjacent to the first pure point
and to Q if Q is also pure in H_i. If Q is anchored and k≥3, R is
anchored and either nested in Q, containing Q, or incomparable with
all crossing pairs nonadjacent. Apply the corresponding theorem:
all lower bits already agree.

**Two paths, remaining pure conflict.** Here anchored nonsink Q contains
H_i and a nonempty proper subset of R. If it contains both leaves of R,
it excludes the center and has collider bit 1 there. The intermediate
with cut R can be represented by those leaves alone, hence its upper
coordinates are bounded above by Q's, with identical lower imsets.
For such comparable upper points let D be the family of differing base
indices and T=∪D. Each lower coordinate in D is zero, as is a(T): a
witness for T would witness a member of D containing the witness vertex.
Set all agreeing coordinates to their shared values. Then b(T)=1
forces b(S)=1 for every S∈D. Saturating each linear inequality
b(T)≤b(S) gives exactly the two endpoints. Otherwise choose a leaf r of
R omitted by Q. Fix the lower vector and upper nonedge-pair bits not
contained in either cut to zero. The tags b(leaves of R) and b(Q) are
exclusive. The first forces r to be a parent and so forbids every vertex
of H_i as a parent; it gives the pure R point. The second forces Q
and forbids every additional R vertex, since each such vertex has a
forbidden pair with any vertex of H_i. Its endpoint is the point with
cut Q. Saturating the upper bound 1 on the tag sum gives the edge.

**Lower bound.** The sink lifts have all nonempty upper coordinates
equal to 1, and the lower part has precisely the independent bits a_i.
Choose two different path indices and hold all other bits fixed. The four
sink lifts p_{00},p_{01},p_{10},p_{11} satisfy p_{00}+p_{11}=p_{01}+p_{10}.
The two mixed points cannot lie on the segment joining p_{00} to p_{11},
because the two varying coordinates are equal throughout that segment.
Thus these opposite sink lifts are nonadjacent even in the ambient
polytope. Combined with the upper bound this gives exact diameter 2.

## Formal proof map

- path_cut_normal_form proves the source / pure / anchored trichotomy up
  to equality of characteristic imsets.
- anchored_paths_walk_two and path_touch_source / path_touch_sink prove the
  anchored and extreme-endpoint routes.
- pure_sink_matching_edge uses the two affine layer-specific reads;
  path_complement_edge instantiates the general complementary cut theorem.
- pure_other_anchored_corner covers the exceptional two-path step via
  upper-coordinate comparability or the exclusive tag argument.
- path_cim_generator_vertex shows every binary generator is an actual
  vertex. path_cone_exact_diameter_two quantifies over actual extreme points,
  proving that every pair has a walk of length at most two and at least one
  such pair has no walk of length at most one.

The code indexes all subsets rather than omitting empty and singleton
coordinates. These extra coordinates are constant (0 for the empty set
and 1 for each singleton), so including them preserves the polytope and
its edge graph up to affine identification.

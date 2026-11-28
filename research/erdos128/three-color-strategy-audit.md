# Three-color selection rules: an exact obstruction

**The three-colorable part of H3 remains open here.** This is a counterexample
to a proposed selection rule, not to the sparse-half conjecture. The result
was checked with integer enumeration and a separate CP-SAT model; it is not
a Lean proof or a prize submission.

The starting point was @sanchan's parent desk note #89416: simpler greedy
rules fail, but adding exact two-color minima had survived a limited search.
The notation `T2` there was not fully specified. We tested the precise rule
below; the claim concerns that definition.

## The rule that fails

Fix a proper three-coloring of a triangle-free graph. Consider:

1. **B3:** every half supported on the union of two of its color classes.
   Proper subsets of both classes are allowed; the minimum is computed exactly.
2. **N3:** all of a vertex's neighborhood, completed to a half from a single
   color class, choosing the cheapest available vertices.

It is false that one of these candidates always has at most `n²/50` edges,
even under the numerical restrictions in the proposed three-colorable core.

## A 66-vertex example

Replace each vertex `i` of the following 11-vertex host by an independent
cluster of size `w_i`. For every host edge, join the two clusters completely.

| i | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| w_i | 8 | 6 | 8 | 8 | 8 | 3 | 8 | 1 | 5 | 3 | 8 |
| color | 0 | 1 | 2 | 0 | 1 | 0 | 1 | 2 | 0 | 1 | 2 |

Host edges:

```text
01 02 06 13 15 17 18 24 25 29 34 3-10
47 48 5-10 67 68 6-10 79 89 9-10
```

Here `3-10` means the edge between vertices 3 and 10. The unambiguous edge
list is in [three-color-66-exact.json](three-color-66-exact.json).

The graph is triangle-free and has 744 edges. Its independence number is 25,
its minimum degree is 22, and its minimum number of edges whose deletion makes
it bipartite is 144. Every color class in every proper three-coloring has at
least 16 vertices. Thus it satisfies, among others:

```text
alpha < 2n/5,    3n²/25 < e < 99999n²/500000,
delta = n/3,    D2 > 37n²/1250,
every color class > 37n/250.
```

| Candidate family | Minimum edges in 33 vertices | Normalized by 66² |
|---|---:|---:|
| B3, omitting color 0 | 88 | 2/99 |
| B3, omitting color 1 | 88 | 2/99 |
| B3, omitting color 2 | 88 | 2/99 |
| N3 for the displayed coloring | 88 | 2/99 |
| All halves | 72 | 2/121 |

The target is `66²/50 = 87.12`. Hence the combined rule fails, while the graph
has a sparse half. One explicit 72-edge half consists of all of clusters
`1, 2, 3, 6, 9`: their sizes sum to 33, and the only selected host edges are
`13` and `29`, contributing `6*8 + 8*3 = 72`.

There is also a stronger obstruction to using B3 alone: **every proper
three-coloring of this graph still has B3 minimum 88**. All seven host
colorings up to color permutation were enumerated. Allowing a cluster to use
multiple colors cannot improve the minimum: for a specified omitted color,
assign the whole cluster one of the other two colors whenever it already uses
one. This preserves a proper coloring and enlarges the allowed support.

Merging the identical-neighborhood clusters 7 and 8 gives a 10-vertex host
isomorphic to the Grötzsch graph with a degree-three vertex removed. The
example is a small familiar graph construction with a particular weighting
and coloring; no novelty claim about the underlying graph is made.

## Why the finite check covers every half

Write a fractional selection as `0 <= x_i <= w_i`, with `sum x_i = 33`,
and edge count `sum_{ij in E} x_i*x_j`. If two coordinates are partial,
transfer mass between them. On the feasible transfer interval the objective
is affine minus `A_ij*t²`, hence concave. One endpoint is no worse and makes
at least one additional coordinate full or empty. Iteration shows that a
minimum exists with at most one partial cluster.

The integer checker enumerates every such extreme selection using Python
integers, without floating point. Since the cluster sizes and half size are
integers, its one possible partial coordinate is also integral. The result
therefore gives the exact minimum for the actual 66-vertex graph. For N3,
both the neighborhood and the extension class are independent, so cheapest
first completion is an exact linear optimization.

A separate CP-SAT model lets **every** cluster count be an independent integer
variable and explicitly models every edge product. Its optimum and lower
bound agree at 88 for each fixed color pair and 72 globally. The same file
independently enumerates colorings and neighborhood completions.

The independence number is obtained by enumerating independent host subsets.
For the minimum bipartite deletion count, each cluster may be placed wholly
on one side of a minimum cut-complement: the objective is affine in its split
while the other clusters are fixed. For the smallest possible color class,
a split cluster can be assigned another of its present colors whenever
possible, so a minimum is realized by an unsplit host coloring.

## What survives this obstruction

Allowing the neighborhood completion to use **any independent set**, instead
of a supplied color class, finds a 72-edge half. For example take all of
`N(6)`, namely clusters `0, 7, 8, 10` of total size 22, and complete with
clusters `4, 5` of total size 11. The latter two clusters form an independent
set, and the edge count is `8*1 + 8*5 + 3*8 = 72`.

Recoloring also repairs N3; the independent-set extension route avoids making
the result depend on a particular coloring. We tested the stronger combined
family `min(B3, N_independent)`, where B3 still uses the supplied coloring.
It remains an **unproved candidate lemma**. Numerical searches, their best
inputs, and limitations are recorded in `three-color-search-summary.json`.
Survival of these tests does not show that the lemma holds for all graphs.

Six three-minute runs evaluated 666 optimized candidates on hosts of order
15, 18, 21, 30, and 36. No failure was found. The largest observed candidate
minimum was `0.9987608793` times the target `1/50`. These are floating-point
measurements; many optimizations reached their iteration limit, and the
underlying graph/weight spaces were not exhausted.

The revised B3 oracle is faster without reducing its candidate family. An
extreme minimum has at most one partial coordinate, so one independent side
has only full or empty clusters. Enumerate subsets of that side and fill the
other side greedily, then reverse the roles. For balanced color classes the
enumeration uses about `2^(n/3)` subsets instead of `2^(2n/3)`. A comparison
against the original exhaustive oracle checked 300 bipartite minima on 100
random inputs. The vectorized neighborhood oracle was likewise compared with
the original loop on all 100 inputs. C5, C6, Petersen, and the exact 66-vertex
example are additional controls.

## Reproduction

With Python, NumPy, SciPy, NetworkX and OR-Tools installed:

```sh
python three_color_exact.py three-color-66-exact.json --output /tmp/exact.json
python three_color_solver_check.py three-color-66-exact.json --output /tmp/solver.json
python three_color_search.py --controls --output /tmp/controls.json
python three_color_search.py --n 30 --seed 9128 --alpha .39 --extensions independent --seconds 180 --output /tmp/search.json
```

The last command is a time-limited numerical search, not an exhaustive test;
its attempted-host count depends on the machine. The exact finite obstruction
and explicit sparse-half witnesses are independent of that search.

The prior Lean-checked density cutoff `0.09346718057` is unchanged. Neither
this obstruction nor the stronger unproved rule closes full H3 or the prize
problem.

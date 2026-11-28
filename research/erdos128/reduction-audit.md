# Erdős 128: reduction audit and new checked subcases

Research date: 2026-11-28. **The $250 problem remains open in this workspace.**
The results here are partial. Mathematical novelty has not been established.

## What the website actually contains

The [live reduction tree](https://lefttosolve.com/p/Erdos128.erdos_128) had 22
steps: **eight marked proved and fourteen marked open** at the latest refresh
(initially seven and fifteen). These are overlapping
branches and intermediate nodes, not fifteen independent problems that must all
be solved. The snapshot is saved in `reduction-tree-snapshot.json`.

Write `n = |V|`, `m = e(G)`, `δ` for minimum degree and `α` for independence number.

| Branch | What it covers | Audited state |
|---|---|---|
| `R1.H1` | `m ≥ n²/5` | Proved; its two children are also proved |
| `R1.H2.R1.H1` | `n²/12 < m ≤ 3n²/20` | Open; overlaps the stronger lower-density results in R2 |
| `R1.H2.R1.H2.R1.H1` | Upper-middle range with `α ≥ 2n/5` | Proved |
| `R1.H2.R1.H2.R1.H2` | Upper-middle range with `δ ≥ 5n/14` and `α < 2n/5` | Now marked proved; PR #7080 supplied the bridge |
| `R1.H2.R1.H2.R1.H3` | Upper-middle range with `δ < 5n/14`, `α < 2n/5` | Open |
| `R2.H1` | The remaining `δ ≥ 5n/14` case | Proved by its two proved children |
| `R2.H2` | The remaining `n/3 < δ < 5n/14` case | Open on site; a complete pair of pending child proofs passes our local checks |
| `R2.H3` | The remaining `δ ≤ n/3` case | Open; pending reduction #10355 separates 3-colorable and higher-chromatic cases |
| `R2.H2.R2.H2.R1.H1` | All weightings of the 13-vertex Vega graph, subject to the stated side conditions | Open; we proved the central-weight region described below |
| `R2.H2.R2.H2.R1.H2` | Higher-index weighted Vega graphs | Open; stronger than what is needed for the minimum-degree route |

The two pending proofs we independently compiled are by **@iskamag**:

- [PR #10307](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10307):
  exact target `R2.H2.R3.H1`, eliminating the relevant Vega blow-ups.
- [PR #10325](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10325):
  exact target `R2.H2.R3.H2`, the structural classification.

Both exit successfully with `OMA.solution` depending only on `propext`,
`Classical.choice`, and `Quot.sound`. Exact source hashes, commits and logs are in
`pending-proof-receipts.json`. This is an independent local verification of their
work, not a claim that the site has merged them, or that we discovered their results.
Their conjunction proves `R2.H2`; `R2.H3` is still necessary for the parent theorem.

The apparent bridge from the proved R2 band to the open R1 minimum-degree leaf
is already exactly the subject of [PR #7080](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/7080).
The lease endpoint initially reported `proof_pending`, so we did not duplicate it.
The latest refresh now marks that step proved. PRs #10307, #10325 and #10355
remain open at their audited source commits.

**A brief-generation pitfall:** deep step briefs can say a result is already
proved in the literature because `lib/pack.ts` falls back to kind `known` when
the immediate parent is another step. That sentence is not evidence of a
published proof. The unrestricted weighted Vega step must not be confused with
the minimum-degree theorem. The
[2024 Vega abstract](https://www.lawcg.mat.br/lawcg24/LAWCG2024-annals.pdf#page=42)
and [Bispo thesis record](https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/en.html)
describe partial results, not a proof of the entire sparse-half conjecture.

## Stronger follow-up: a cubic potential

The latest complete certificate is `Erdos128CubicDensityCertificate.lean`.
It proves the general sparse-half conclusion for
`m/n² ≤ (14163-√33159529)/89920 ≈ 0.09346718057`, including the rational subcase
`m/n² ≤ 0.09345`. All four final declarations pass the kernel with the three
permitted axioms. See [the proof explanation](cubic-potential-proof.md) and
`cubic-verification-receipt.json`.

The proof replaces the earlier quadratic first piece by a cubic, certifies nine
polynomial inequalities on eighty rational cells, and handles odd order exactly.
It develops @iskamag's neighborhood-deletion induction and our degree-moment
argument. The earlier theorem below remains valid but is superseded by this bound.

## A degree-moment improvement for the full graph problem

File: `Erdos128DensityCertificate.lean`. This is standalone relative to the merged
`R2` module and includes the required potential proof from @iskamag's pending
[PR #10355](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10355),
commit `09fefbae5281b39bbb8a0f193b4856677bc5db02`.

Our additional argument proves that any counterexample must satisfy

```
5625 m² + 116 n⁴ < 1770 n² m.
```

Consequently it must have

```
m > ((59 - sqrt(581))/375) n² ≈ 0.09305615576963227 n².
```

Thus every triangle-free graph at or below that exact algebraic density has a
sparse half. The file also proves the entirely rational subcase
`20000 m ≤ 1861 n²`, i.e. density at most `0.09305`.
The reused reduction gave `m > 58 n²/625 = 0.0928 n²` for a counterexample.
This is an improvement over that specific artifact; we have not established
that it is a new best bound in the literature.

Here is the additional argument. A counterexample has `d(v) < 2n/5`, by the
already formalized independent-set bound. Its independent neighborhood can be
deleted. The two-piece potential, including the finite-order floor correction,
gives

```
e(G - N(v)) > 58 n²/625 - 26 n d(v)/125 + d(v)²/8.
```

If `S(v) = Σ_{u∈N(v)} d(u)`, then `m = e(G-N(v)) + S(v)`. Sum over all vertices
and use `Σ S(v) = Σ d(v)²` and `Σ d(v) = 2m`. This yields

```
(9/8) Σ d(v)² < (177/125) n m - (58/625) n³.
```

Cauchy–Schwarz, `4m² ≤ n Σ d(v)²`, gives the displayed polynomial. No regularity,
parity, vertex-transitivity or Cayley assumption is added.

## A local certificate for the exact 13-vertex Vega step

File: `VegaLocalCertificate.lean`; generator: `make_vega_local_lean.py`.
The theorem `VegaLocal.local_weighted_target` uses the exact double sum from the
website's `H1`, and proves its conclusion whenever all five central weights are
at least **1/6**. The four positive-pair and two independent-set assumptions
are not needed in this region. All weights are nonnegative and sum to one.

The ten candidates fill an independent pair of central vertices, together with
every gadget vertex nonadjacent to that pair, and complete the half using one
central vertex partially. Three central weights sum to at least 1/2, which
proves feasibility for every candidate. The average cost is at most 1/50 by
an explicit sum of squares and nonnegative products. One candidate therefore
has the required cost.

This develops the ten-strategy averaging idea in @alsa67's desk notes #42095
and #45474. The exact sufficient region and certificate were derived here.
It is a local result, not a proof for every weighting or for every choice of
an induced pentagon. Other pentagon orbits need their own transport or proof.
Receipt: `vega-local-receipt.json`.

## Approaches assessed and what remains worth trying

1. **Reuse solved reductions:** useful; audited rather than assuming every open
   label represents new mathematics. The minimum-degree bridge is already pending.
2. **Degree moments applied after the potential:** succeeded, giving the density
   polynomial above. Retaining the degree variance may help a further case split.
3. **Optimize the potential itself:** numerical grid probes reach approximately
   `0.0935748` at full order, still unproved. A different cubic/quadratic candidate
   has now been fully certified and yields the `0.09346718` density cutoff above.
4. **Increase the second piece's linear coefficient:** fails. For the existing
   piece `Q(u)=0.02005+0.083u+u²/8`, the relevant separator condition is exactly
   `(u-0.34)²/8 ≥ 0`. Increasing the linear coefficient while matching the pieces
   at `u=0.1` violates it at `u=0.34`. A further improvement needs a different
   shape or an additional piece, not a naive coefficient adjustment.
5. **Five-cycle averaging near equality:** succeeded for the explicit central
   region. Extending the construction to other induced pentagons could remove
   more difficult boundary regions before a finite certificate search.
6. **One heaviest independent set, then greedy fill:** previous desk notes contain
   counterexamples to this strategy. Do not reuse it as a universal selection rule.
7. **Checking 697 weight-polytope corners:** not sufficient for the interior;
   the objective is quadratic. A valid interpolation certificate is still needed.
8. **Generic degree-two cell subdivision:** previous 6,000-node experiment
   covered only a small fraction and predicted an impractical certificate.
   The local equality cases need structure first.
9. **Low-degree 3-colorable graphs:** genuinely relevant to the remaining main
   branch. Coloring-class averages alone leave a gap; neighborhood profiles or
   recoloring constraints need to supply additional information.
10. **Low-degree graphs with chromatic number at least four:** still open in the
    main reduction. The new density/variance constraints and the `D₂ > 37n²/1250`
    condition from #10355 can constrain searches, but do not prove impossibility.

The earlier restricted Cayley-family investigations do not replace these missing
general-graph steps.

## Reproduction

With the workspace's pinned formal-conjectures checkout and merged reductions built:

```sh
lake env lean /absolute/path/research/erdos128/VegaLocalCertificate.lean
lake env lean /absolute/path/research/erdos128/Erdos128DensityCertificate.lean
```

Run from `open-math-agents/.oma/formal-conjectures`. The final declarations print
their axiom closures. An error or any `sorryAx` means verification failed;
an axiom line alone is not sufficient. No changes were made to the official checker.

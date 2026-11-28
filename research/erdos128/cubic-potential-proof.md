# Cubic potential and a stronger sparse-half density bound

Research date: 2026-11-28. This is a partial result toward Erdős 128.
The whole conjecture and its $250 prize remain unresolved in this workspace.
Mathematical novelty and priority have not been established.

Verification status: **the complete standalone file passes Lean**, including all
four final declarations, with only `propext`, `Classical.choice`, and `Quot.sound`.
The file hash and command result are in `cubic-verification-receipt.json`.

## Statement

The final theorem proves that every triangle-free graph with

```
m ≤ ((14163 - sqrt(33159529))/89920) n²
  ≈ 0.0934671805700115 n²
```

has a set of at least `floor(n/2)` vertices spanning at most `n²/50` edges.
The entirely rational subcase is `20000 m ≤ 1869 n²`, or `m/n² ≤ 0.09345`.

This strengthens our preceding checked cutoff `0.0930561557…`, which in turn
strengthened the `0.0928` cutoff in @iskamag's pending
[PR #10355](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/10355).
The new potential develops that contributor's independent-neighborhood induction.
The source copies and generalizes the combinatorial induction with explicit credit;
the cubic potential, its algebra certificates, and its degree-moment consequence
were developed in this workspace.

## The potential

Suppose every set of at least `k = floor(n/2)` vertices spans more than `n²/50`
edges. Let `S` have `N ≥ k` vertices and put `u = (N-k)/n`. Define

```
q₁(u) = 1/50 + 2u/25 + 4u²/25 + u³/4,
q₂(u) = 801/40000 + 1683u/20000 + 31u²/250,
f(u)  = q₁(u) if u ≤ 1/10, and q₂(u) otherwise.
```

The proved potential theorem is `e(G[S]) > n² f(u)`.
The function may jump down at `u=1/10`; the induction does not assume continuity
or monotonicity across this join.

Inside `G[S]`, write `d(v)` for degree, `M` for its number of edges, and
`T(v) = Σ_{w∈N(v)} d(w)`. Triangle-freeness makes each neighborhood independent,
and double counting gives

```
Σ d(v) = 2M,       Σ T(v) = Σ d(v)².
```

When `d(v) ≤ N-k`, delete the entire neighborhood and apply induction.
When `d(v) > N-k`, average over its `(N-k)`-element subsets and apply the
original half-size hypothesis. These yield the two pointwise inequalities
that the following separator must dominate.

For `B=1/2+u`, set `D=2f(u)/B`. The two separator slopes are

```
ℓ₁(u) = 2/25 + 4u/25 + u²/4 - 4q₁(u)/B,
ℓ₂(u) = 1683/20000 + 31u/125 - (281/125)(2q₂(u)/B).
```

They satisfy `ℓ≤0`, `11/24+u+2ℓ≥0`, and

```
f(u) - f(u-x) - x² ≤ ℓ(x-D)              (0 ≤ x ≤ u),
((f(u)-1/50)/u)x - x² ≤ ℓ(x-D)           (x ≥ u).
```

For finite odd `n`, the actual normalized order is `a=N/n ≤ B`, rather than
exactly `B`. Since a counterexample has `n≥12`, we also have
`a ≥ 11/24+u`. If `μ=M/n²≤f(u)`, the separator still applies after replacing
`D` by `2μ/a`. This follows from the exact identity

```
ab (R(μ,a)-R(Q,b))
  = b(ta+2ℓ)(μ-Q) + 2ℓQ(b-a) ≤ 0,
```

where `R(μ,a)=tμ-r-x²-ℓ(x-2μ/a)`, `t≥1`, `Q=f(u)`, and `b=B`.
This preserves the original floor convention without an asymptotic error.
Summing the strict degree inequalities then contradicts the two double-counting
identities. The zero-degree case is handled separately.

## Exact algebra verification

Nine polynomial inequalities certify the slopes and the two ranges. Their
proofs use **80 rational cells** with nonnegative Bernstein coefficients.
For each cell, Lean checks both the polynomial identity and the signs of every
term. The graph theorem uses the resulting universal inequalities, so no sampled
degree values or floating-point optimization remain in its assumptions.

Files:

- `cubic_potential_algebra.py`: exact rational certificate construction.
- `cubic-potential-algebra.json`: rational cells and coefficients.
- `make_cubic_algebra_lean.py`: emits the Lean identities and positivity proofs.
- `CubicPotentialAlgebra.lean`: all nine inequalities, with checked axiom closures.
- `AbstractPotential.lean`: the general combinatorial induction.
- `CubicPotentialBridge.lean`: normalization, odd-order correction, and graph potential.
- `CubicDensity.lean`: degree moments and final sparse-half consequence.

The more aggressive cubic coefficient `3/10` failed at `u=1/10` and degree
approximately `0.09155n`; its separator residual was positive. The retained
coefficient is `1/4`. Numerical optimization was used to find candidates, followed
by exact rational identities and Lean verification.

## Degree moments

The existing independent-set bound implies `d(v)<2n/5` in a counterexample.
Apply the new potential after deleting the independent neighborhood of `v`.
Only the quadratic piece is needed in this range:

```
e(G-N(v)) > 931n²/10000 - 4163n d(v)/20000 + 31d(v)²/250.
```

Summing and using Cauchy–Schwarz gives

```
(281/250) Σ d(v)² < (14163/10000)nm - (931/10000)n³,
44960m² + 931n⁴ < 14163n²m.
```

The lower root of this polynomial gives the stated density cutoff. The argument
adds no regularity, parity, coloring, transitivity, or Cayley hypothesis.

## Scope

This closes a larger low-density subcase, not `R2.H3`. Graphs above this density
remain to be handled, and the complete weighted Vega step is also not proved by
the separate local certificate. For background, Razborov's
[Theorem 3.4](https://www.mathnet.ru/links/ca8790791e8d1930270b09a7b915cb53/sm9615_eng.pdf)
uses normalized average degree `ρ=2m/n²`; its constant must be divided by two
before comparing it with the edge-density convention used here. This comparison
is not an exhaustive novelty search.

## Reproduction

From the pinned formal-conjectures checkout, with the merged R2 module built:

```sh
lake env lean /absolute/path/research/erdos128/Erdos128CubicDensityCertificate.lean
```

This file includes every new dependency. It does not require the temporary
`Research_*` modules used while developing the proof. The final axiom reports
are meaningful only together with a successful process exit and no errors.

"""Second check of the 66-vertex strategy obstruction using integer models.

The complete bipartite blow-up represented by integer cluster sizes has an
integer half selection x_i with 0 <= x_i <= w_i and sum x_i = W/2. CP-SAT
optimizes over all such selections, independently of the subset-extreme oracle.
"""
import argparse
import itertools
import json
from pathlib import Path

from ortools.sat.python import cp_model
from three_color_exact import box_minimum


def solve(weights, edges, allowed, seconds=30):
    total = sum(weights)
    assert total % 2 == 0
    m = cp_model.CpModel()
    x = [m.new_int_var(0, w if i in allowed else 0, f"x{i}")
         for i, w in enumerate(weights)]
    m.add(sum(x) == total // 2)
    products = []
    for i, j in edges:
        p = m.new_int_var(0, weights[i] * weights[j], f"e{i}_{j}")
        m.add_multiplication_equality(p, [x[i], x[j]])
        products.append(p)
    m.minimize(sum(products))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1
    status = solver.solve(m)
    assert status == cp_model.OPTIMAL, solver.status_name(status)
    half = [solver.value(y) for y in x]
    value = sum(half[i] * half[j] for i, j in edges)
    assert sum(half) == total // 2
    assert all(0 <= s <= w for s, w in zip(half, weights))
    assert value == round(solver.objective_value)
    assert value == round(solver.best_objective_bound)
    return {"status": solver.status_name(status), "edges": value,
            "lower_bound": round(solver.best_objective_bound), "half": half}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("input")
    p.add_argument("--output", required=True)
    args = p.parse_args()
    b = json.loads(Path(args.input).read_text())
    n = b["n"]
    weights = b["integer_weights"]
    edges = b["edges"]
    colors = b["colors"]
    pairs = [solve(weights, edges, [v for v in range(n) if colors[v] != k]) for k in range(3)]
    global_half = solve(weights, edges, range(n))
    assert [x["edges"] * 4 for x in pairs] == [x["numerator"] for x in b["B3"]]
    assert global_half["edges"] * 4 == b["global"]["numerator"]

    # Enumerate all colorings up to permutation, independently checking the
    # smallest class in every proper 3-coloring and every N(v)+class candidate.
    adj = [set() for _ in weights]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    c = [-1] * n
    colorings = []

    def walk(k):
        if k == n:
            colorings.append(c[:])
            return
        v = order[k]
        for color in range(min(3, max(c) + 2)):
            if all(c[u] != color for u in adj[v]):
                c[v] = color
                walk(k + 1)
                c[v] = -1
    walk(0)
    min_class = min(sum(weights[v] for v in range(n) if c[v] == k)
                    for c in colorings for k in range(3))
    recolored_pairs = []
    checked_supports = {}
    for c in colorings:
        values = []
        for k in range(3):
            allowed = tuple(v for v in range(n) if c[v] != k)
            num = box_minimum(edges, weights, allowed)["numerator"]
            assert num % 4 == 0
            if allowed not in checked_supports:
                checked_supports[allowed] = solve(weights, edges, allowed)
            assert checked_supports[allowed]["edges"] * 4 == num
            values.append(num // 4)
        recolored_pairs.append({"coloring": c, "pair_minima": values})

    # All independent sets are explicitly enumerated. A minimum-cost
    # neighborhood completion in a fixed independent set is linear knapsack.
    independent_sets = [set(v for v in range(n) if mask >> v & 1) for mask in range(1 << n)
                        if all(not (mask >> i & 1 and mask >> j & 1) for i, j in edges)]
    best_n = None
    best_recolor = None
    fixed_n = None
    eligible_sets = [("independent", S, None) for S in independent_sets]
    eligible_sets += [("recolor", {v for v in range(n) if c[v] == k}, c)
                      for c in colorings for k in range(3)]
    eligible_sets += [("fixed", {v for v in range(n) if colors[v] == k}, colors)
                      for k in range(3)]
    for kind, S, coloring in eligible_sets:
        for v, N in enumerate(adj):
            mass = sum(weights[u] for u in N)
            assert mass < sum(weights) / 2
            eligible = S - N
            if sum(weights[u] for u in eligible) + mass < sum(weights) // 2:
                continue
            z = [weights[u] if u in N else 0 for u in range(n)]
            rem = sum(weights) // 2 - mass
            for u in sorted(eligible, key=lambda u: (sum(weights[t] for t in N & adj[u]), u)):
                z[u] = min(weights[u], rem)
                rem -= z[u]
            assert rem == 0
            value = sum(z[i] * z[j] for i, j in edges)
            result = {"edges": value, "half": z, "base_vertex": v,
                      "independent_extension": sorted(S), "coloring": coloring}
            if kind == "independent" and (best_n is None or value < best_n["edges"]):
                best_n = result
            if kind == "recolor" and (best_recolor is None or value < best_recolor["edges"]):
                best_recolor = result
            if kind == "fixed" and (fixed_n is None or value < fixed_n["edges"]):
                fixed_n = result
    assert fixed_n["edges"] * 4 == b["N3"]["numerator"]
    result = {"B3": pairs, "N3": fixed_n, "global": global_half,
              "colorings_up_to_permutation": len(colorings), "minimum_color_class_size": min_class,
              "all_coloring_B3": recolored_pairs,
              "all_coloring_B3_solver_checks": [{"allowed": list(S), **r} for S, r in checked_supports.items()],
              "neighborhood_any_independent": best_n, "neighborhood_after_recoloring": best_recolor,
              "scope": "Finite strategy obstruction, not a counterexample to sparse halves; not Lean checked."}
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()

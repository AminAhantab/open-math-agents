"""Independent integer checker for the B3/N3 adversarial search.

All graph/weight checks and extrema in this file use Python integers. A weight
Wi denotes Wi/W of the graph. Half selections z use denominator 2W, so sum z=W.
The reported objective numerator is sum_{ij in E} z_i*z_j, denominator 4W^2.
Enumeration is exponential and intended only for small weighted host graphs.
"""
import argparse
import itertools
import json
from fractions import Fraction
from pathlib import Path


def cost(edges, z):
    return sum(z[i] * z[j] for i, j in edges)


def box_minimum(edges, weights, allowed):
    """Enumerate every full subset plus at most one partial atom, exactly.

    A minimum has this form: transferring mass between two partial coordinates
    changes the objective by an affine function minus Aij*t^2. Its minimum on
    the feasible transfer interval occurs at an endpoint, reducing the number
    of partial coordinates. Repeating leaves at most one.
    """
    total = sum(weights)
    ids = list(allowed)
    n = len(ids)
    adj = {v: set() for v in range(len(weights))}
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    masses = [0] * (1 << n)
    internal = [0] * (1 << n)
    best = None
    witness = None
    checked = 0
    for mask in range(1 << n):
        if mask:
            bit = mask & -mask
            v = ids[bit.bit_length() - 1]
            rest = mask ^ bit
            masses[mask] = masses[rest] + weights[v]
            internal[mask] = internal[rest] + weights[v] * sum(
                weights[ids[j]] for j in range(n)
                if rest >> j & 1 and ids[j] in adj[v])
        rem = total - 2 * masses[mask]
        if rem < 0:
            continue
        if rem == 0:
            value = 4 * internal[mask]
            checked += 1
            if best is None or value < best:
                best = value
                witness = [2 * weights[v] if v in ids and mask >> ids.index(v) & 1 else 0
                           for v in range(len(weights))]
        for j, v in enumerate(ids):
            if mask >> j & 1 or not 0 < rem <= 2 * weights[v]:
                continue
            value = 4 * internal[mask] + 2 * rem * sum(
                weights[ids[k]] for k in range(n)
                if mask >> k & 1 and ids[k] in adj[v])
            checked += 1
            if best is None or value < best:
                best = value
                witness = [0] * len(weights)
                for k, u in enumerate(ids):
                    if mask >> k & 1:
                        witness[u] = 2 * weights[u]
                witness[v] = rem
    if best is not None:
        assert sum(witness) == total
        assert all(0 <= x <= 2 * w for x, w in zip(witness, weights))
        assert cost(edges, witness) == best
    return {"numerator": best, "selection_numerators": witness,
            "vertices_checked": checked}


def neighborhood_minimum(edges, weights, colors):
    total = sum(weights)
    adj = [set() for _ in weights]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    best = None
    for v, neighbors in enumerate(adj):
        mass = sum(weights[j] for j in neighbors)
        if 2 * mass >= total:
            z = [0] * len(weights)
            rem = total
            for j in sorted(neighbors):
                z[j] = min(rem, 2 * weights[j])
                rem -= z[j]
            return {"numerator": 0, "selection_numerators": z, "vertex": v}
        for color in range(3):
            eligible = [j for j in range(len(weights))
                        if colors[j] == color and j not in neighbors]
            if 2 * (mass + sum(weights[j] for j in eligible)) < total:
                continue
            z = [2 * weights[j] if j in neighbors else 0 for j in range(len(weights))]
            rem = total - 2 * mass
            for j in sorted(eligible, key=lambda j: (sum(weights[k] for k in adj[j] & neighbors), j)):
                z[j] = min(rem, 2 * weights[j])
                rem -= z[j]
            assert rem == 0
            value = cost(edges, z)
            if best is None or value < best["numerator"]:
                best = {"numerator": value, "selection_numerators": z,
                        "vertex": v, "color": color}
    return best


def verify(data, denominator=10000):
    b = data.get("best", data)
    edges = [tuple(e) for e in b["edges"]]
    colors = b["colors"]
    n = b["n"]
    if "integer_weights" in b:
        weights = b["integer_weights"]
    else:
        weights = [max(1, round(x * denominator)) for x in b["weights"]]
    assert all(isinstance(w, int) and w > 0 for w in weights)
    assert len(weights) == len(colors) == n
    assert len(set(edges)) == len(edges)
    adj = [set() for _ in weights]
    for i, j in edges:
        assert 0 <= i < j < n and colors[i] != colors[j]
        adj[i].add(j)
        adj[j].add(i)
    assert all(not adj[i] & adj[j] for i, j in edges)
    total = sum(weights)
    den = 4 * total * total
    b3 = [box_minimum(edges, weights, [v for v in range(n) if colors[v] != k])
          for k in range(3)]
    n3 = neighborhood_minimum(edges, weights, colors)
    glob = box_minimum(edges, weights, range(n))
    family = min(x["numerator"] for x in b3 + [n3] if x and x["numerator"] is not None)
    alpha = 0
    independent_witness = None
    min_deletion = sum(weights[i] * weights[j] for i, j in edges)
    deletion_witness = None
    for mask in range(1 << n):
        if all(not (mask >> i & 1 and mask >> j & 1) for i, j in edges):
            mass = sum(weights[i] for i in range(n) if mask >> i & 1)
            if mass > alpha:
                alpha, independent_witness = mass, mask
        if not mask & 1:
            deletion = sum(weights[i] * weights[j] for i, j in edges
                           if (mask >> i & 1) == (mask >> j & 1))
            if deletion < min_deletion:
                min_deletion, deletion_witness = deletion, mask
    degree = [sum(weights[j] for j in adj[i]) for i in range(n)]
    density = sum(weights[i] * weights[j] for i, j in edges)
    twins = []
    for v in range(n):
        if any(v in group for group in twins):
            continue
        twins.append([u for u in range(v, n) if adj[u] == adj[v]])
    for result in b3 + [n3, glob]:
        if result is not None and result["numerator"] is not None:
            result["normalized_exact"] = str(Fraction(result["numerator"], den))
            result["normalized_decimal"] = result["numerator"] / den
    return {"status": "EXACT_RULE_FAILURE" if 50 * family > den else "RULE_PASSES_THIS_INPUT",
            "n": n, "edges": edges, "colors": colors, "integer_weights": weights,
            "total_weight": total, "selection_denominator": 2 * total,
            "objective_denominator": den, "B3": b3, "N3": n3, "global": glob,
            "family_numerator": family, "family_excess_integer": 50 * family - den,
            "global_margin_integer": den - 50 * glob["numerator"],
            "independence_mass": alpha, "independence_witness_mask": independent_witness,
            "density_numerator": density, "min_degree_mass": min(degree),
            "degrees": degree, "bipartite_deletion_numerator": min_deletion,
            "bipartition_mask": deletion_witness, "twin_classes": twins,
            "conditions": {"alpha_below_two_fifths": 5 * alpha < 2 * total,
                           "density_above_three_twentyfifths": 25 * density > 3 * total * total,
                           "density_below_upper_cutoff": 500000 * density < 99999 * total * total,
                           "min_degree_at_most_one_third": 3 * min(degree) <= total,
                           "deletion_above_37_1250": 1250 * min_deletion > 37 * total * total}}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("input")
    p.add_argument("--denominator", type=int, default=10000)
    p.add_argument("--output", required=True)
    args = p.parse_args()
    result = verify(json.loads(Path(args.input).read_text()), args.denominator)
    Path(args.output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["status", "integer_weights", "total_weight",
                    "family_excess_integer", "global_margin_integer", "conditions", "twin_classes"]}))
    print(json.dumps({"B3": [x["normalized_exact"] for x in result["B3"]],
                      "N3": result["N3"]["normalized_exact"],
                      "global": result["global"]}))


if __name__ == "__main__":
    main()

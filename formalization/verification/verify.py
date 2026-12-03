#!/usr/bin/env python3
"""Dependency-free verifier for the Fano-plane counterexample to WOWII #422a.

Every measurement is computed from the adjacency relation; nothing is hardcoded
except the construction itself.  Run from the repository root:

    python3 verification/verify.py            # verify and write outputs
    python3 verification/verify.py --check    # verify only, compare with data/
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

LINES = [
    {0, 1, 3},
    {1, 2, 4},
    {2, 3, 5},
    {3, 4, 6},
    {4, 5, 0},
    {5, 6, 1},
    {6, 0, 2},
]


def make_adj(k: int):
    """Adjacency of G_k: 7 points, then two cliques of 7k vertices (k copies per line)."""
    block = 7 * k

    def adj(u: int, v: int) -> bool:
        if u == v:
            return False
        if u < 7 and v < 7:
            return False
        if u < 7 or v < 7:
            p, q = sorted((u, v))
            line = ((q - 7) % block) // k
            return p not in LINES[line]
        return (u - 7) // block == (v - 7) // block

    return 7 + 2 * block, adj


def neighbourhoods(n, adj):
    return [frozenset(v for v in range(n) if adj(u, v)) for u in range(n)]


def is_independent(S, N):
    return all(v not in N[u] for u, v in combinations(S, 2))


def is_dominating(S, N, n):
    S = set(S)
    return all(v in S or N[v] & S for v in range(n))


def max_independent(vertices, N):
    """Exact maximum independent set size by branching on a max-degree vertex."""
    vertices = frozenset(vertices)
    if not vertices:
        return 0
    v = max(vertices, key=lambda x: (len(N[x] & vertices), -x))
    if not (N[v] & vertices):
        # v isolated in the remaining subgraph: always take it.
        return 1 + max_independent(vertices - {v}, N)
    return max(
        max_independent(vertices - {v}, N),
        1 + max_independent(vertices - N[v] - {v}, N),
    )


def connected(n, N):
    seen, stack = {0}, [0]
    while stack:
        for w in N[stack.pop()]:
            if w not in seen:
                seen.add(w)
                stack.append(w)
    return len(seen) == n


def analyse(k: int, count_triples: bool = True):
    n, adj = make_adj(k)
    for u in range(n):
        assert not adj(u, u), "loop"
        for v in range(n):
            assert adj(u, v) == adj(v, u), "asymmetric"
    N = neighbourhoods(n, adj)
    deg = [len(N[v]) for v in range(n)]
    edges = sorted((u, v) for u in range(n) for v in N[u] if u < v)
    delta = max(deg)
    M = sorted(v for v in range(n) if deg[v] == delta)
    rest = [v for v in range(n) if deg[v] != delta]
    mM = sum(1 for u, v in edges if u in M and v in M)
    alpha_rest = max_independent(rest, N)

    def ids_of_size(s):
        return [S for S in combinations(range(n), s)
                if is_independent(S, N) and is_dominating(S, N, n)]

    ids_counts = {s: len(ids_of_size(s)) for s in (0, 1, 2)}
    i_value = None
    for s in range(n + 1):
        if s in ids_counts and ids_counts[s]:
            i_value = s
            break
        if s not in ids_counts:
            found = next((S for S in combinations(range(n), s)
                          if is_independent(S, N) and is_dominating(S, N, n)), None)
            if found is not None:
                i_value = s
                break
    triples = len(ids_of_size(3)) if count_triples else None
    dist = {}
    for d in deg:
        dist[d] = dist.get(d, 0) + 1
    rhs_catalogue = alpha_rest + 2 * (mM // 3)
    rhs_published = Fraction(alpha_rest) + Fraction(2, 3) * mM
    return {
        "k": k,
        "order": n,
        "size": len(edges),
        "connected": connected(n, N),
        "degree_distribution": {str(d): c for d, c in sorted(dist.items())},
        "max_degree": delta,
        "max_degree_set": M,
        "max_degree_set_independent": is_independent(M, N),
        "edges_in_max_degree_set": mM,
        "alpha_outside_max_degree_set": alpha_rest,
        "independent_dominating_sets_by_size": {str(s): c for s, c in ids_counts.items()},
        "independent_dominating_triples": triples,
        "independent_domination_number": i_value,
        "catalogue_422a_rhs": rhs_catalogue,
        "published_2_3_rhs": str(rhs_published),
        "catalogue_422a_violated": i_value > rhs_catalogue,
        "published_2_3_violated": i_value > rhs_published,
        "published_2_4_violated": is_independent(M, N) and i_value > alpha_rest,
        "_N": N,
        "_edges": edges,
    }


def graph6(n, edges):
    assert n < 258048
    eset = set(edges)
    bits = [1 if (i, j) in eset else 0 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    if n <= 62:
        out = [chr(n + 63)]
    else:  # graph6 uses '~' followed by an 18-bit big-endian order for n >= 63
        out = ["~"] + [chr(63 + ((n >> s) & 63)) for s in (12, 6, 0)]
    for t in range(0, len(bits), 6):
        out.append(chr(63 + int("".join(map(str, bits[t:t + 6])), 2)))
    return "".join(out)


def main():
    check_only = "--check" in sys.argv
    main_result = analyse(4)
    N, edges = main_result.pop("_N"), main_result.pop("_edges")
    n = main_result["order"]

    witness = [1, 7, 39]
    assert is_independent(witness, N) and is_dominating(witness, N, n)

    expected = {
        "order": 63, "size": 980, "connected": True,
        "degree_distribution": {"31": 56, "32": 7}, "max_degree": 32,
        "max_degree_set": list(range(7)), "max_degree_set_independent": True,
        "edges_in_max_degree_set": 0, "alpha_outside_max_degree_set": 2,
        "independent_domination_number": 3,
        "independent_dominating_sets_by_size": {"0": 0, "1": 0, "2": 0},
        "independent_dominating_triples": 672,
        "catalogue_422a_violated": True, "published_2_3_violated": True,
        "published_2_4_violated": True,
    }
    mismatches = {key: (main_result[key], val) for key, val in expected.items()
                  if main_result[key] != val}

    family = []
    for k in (4, 5, 6):
        r = analyse(k, count_triples=False)
        r.pop("_N"); r.pop("_edges")
        r["formula_order_ok"] = r["order"] == 14 * k + 7
        r["formula_size_ok"] = r["size"] == 49 * k * (k + 1)
        r["formula_degrees_ok"] = r["degree_distribution"] == {str(7 * k + 3): 14 * k, str(8 * k): 7}
        family.append(r)
        ok = (r["formula_order_ok"] and r["formula_size_ok"] and r["formula_degrees_ok"]
              and r["max_degree_set"] == list(range(7)) and r["independent_domination_number"] == 3
              and r["alpha_outside_max_degree_set"] == 2 and r["catalogue_422a_violated"]
              and r["published_2_3_violated"] and r["published_2_4_violated"])
        if not ok:
            mismatches[f"family_k{k}"] = r
    small_k = []
    for k in (1, 2, 3):
        n_k, adj_k = make_adj(k)
        N_k = neighbourhoods(n_k, adj_k)
        deg_k = [len(x) for x in N_k]
        dmax = max(deg_k)
        M_k = [v for v in range(n_k) if deg_k[v] == dmax]
        small_k.append({"k": k, "point_degree": deg_k[0], "clique_degree": deg_k[7],
                        "strict_separation": deg_k[0] > deg_k[7], "max_degree_set": M_k})
        if deg_k[0] > deg_k[7]:
            mismatches[f"small_k{k}"] = "unexpected strict separation"

    results = {
        "construction": "Fano complement-incidence graph G_4 (canonical encoding)",
        "main": main_result,
        "witness_independent_dominating_set": witness,
        "family_checks": family,
        "small_k_degree_separation": small_k,
        "all_expected_values_match": not mismatches,
    }

    edgelist = "".join(f"{u} {v}\n" for u, v in edges)
    g6 = graph6(n, edges) + "\n"
    data_json = {
        "name": "WOWII 422a Fano complement-incidence counterexample G_4",
        "encoding": {
            "points": "0-6",
            "clique_C0": "7-34",
            "clique_C1": "35-62",
            "clique_vertex_v": "side=(v-7)//28, line=((v-7)%28)//4, copy=(v-7)%4",
            "fano_lines": [sorted(L) for L in LINES],
            "point_clique_rule": "point p adjacent to clique vertex of line L iff p not in L",
        },
        "order": n,
        "size": len(edges),
        "measurements": {key: main_result[key] for key in (
            "max_degree", "max_degree_set", "edges_in_max_degree_set",
            "alpha_outside_max_degree_set", "independent_domination_number",
            "degree_distribution")},
        "witnesses": {
            "independent_dominating_set": witness,
            "max_independent_set_outside_M": [7, 35],
        },
        "graph6": g6.strip(),
        "edges": [list(e) for e in edges],
    }

    summary = {key: main_result[key] for key in expected}
    print(json.dumps(summary))
    for r in family:
        print(f"k={r['k']}: n={r['order']} m={r['size']} Delta={r['max_degree']} |M|={len(r['max_degree_set'])} "
              f"alpha(V-M)={r['alpha_outside_max_degree_set']} i={r['independent_domination_number']}")
    for r in small_k:
        print(f"k={r['k']}: point degree {r['point_degree']}, clique degree {r['clique_degree']}, "
              f"|M|={len(r['max_degree_set'])}, strict separation {r['strict_separation']}")
    if mismatches:
        print("MISMATCHES:", mismatches)
        sys.exit(1)

    files = {
        ROOT / "data/counterexample.edgelist": edgelist,
        ROOT / "data/counterexample.graph6": g6,
        ROOT / "data/counterexample.json": json.dumps(data_json, indent=1) + "\n",
        ROOT / "verification/results.json": json.dumps(results, indent=1) + "\n",
    }
    for path, text in files.items():
        if check_only:
            if path.read_text() != text:
                print(f"DIFFERS: {path}")
                sys.exit(1)
        else:
            path.write_text(text)
    print("PASS: all checks succeeded" + (" and data files match" if check_only else ""))


if __name__ == "__main__":
    main()

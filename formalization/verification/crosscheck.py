#!/usr/bin/env python3
"""Independent cross-check with NetworkX.

The graph is rebuilt from labelled vertices ("p", i) and (side, line, copy)
rather than from the integer adjacency of verify.py, then compared with the
published graph6 and edge-list files.  i(G) is computed as the minimum size of a
maximal independent set (enumerated as maximal cliques of the complement), and
alpha is computed with NetworkX's exact maximum-weight clique on the complement.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

import networkx as nx

ROOT = Path(__file__).resolve().parent.parent
FANO = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]


def build(k):
    G = nx.Graph()
    points = [("p", i) for i in range(7)]
    clique = {s: [(s, L, c) for L in range(7) for c in range(k)] for s in (0, 1)}
    G.add_nodes_from(points)
    for s in (0, 1):
        G.add_edges_from((a, b) for i, a in enumerate(clique[s]) for b in clique[s][i + 1:])
        for (_, L, c) in clique[s]:
            for p in range(7):
                if p not in FANO[L]:
                    G.add_edge(("p", p), (s, L, c))
    return G


def canonical(v, k):
    if v[0] == "p":
        return v[1]
    s, L, c = v
    return 7 + 7 * k * s + k * L + c


def measure(G):
    deg = dict(G.degree())
    delta = max(deg.values())
    M = {v for v in G if deg[v] == delta}
    H = G.subgraph(set(G) - M)
    alpha, _ = nx.max_weight_clique(nx.complement(H), weight=None)
    sizes = [len(S) for S in nx.find_cliques(nx.complement(G))]
    i_val = min(sizes)
    return {
        "order": G.number_of_nodes(),
        "size": G.number_of_edges(),
        "connected": nx.is_connected(G),
        "max_degree": delta,
        "M_size": len(M),
        "M_independent": G.subgraph(M).number_of_edges() == 0,
        "edges_in_M": G.subgraph(M).number_of_edges(),
        "alpha_outside_M": len(alpha),
        "i": i_val,
        "minimum_ids_count": sizes.count(i_val),
        "M": M,
    }


def main():
    ok = True
    G = build(4)
    relabelled = nx.relabel_nodes(G, lambda v: canonical(v, 4))
    from_g6 = nx.from_graph6_bytes((ROOT / "data/counterexample.graph6").read_bytes().strip())
    from_el = nx.read_edgelist(ROOT / "data/counterexample.edgelist", nodetype=int)
    same_g6 = set(map(frozenset, from_g6.edges())) == set(map(frozenset, relabelled.edges()))
    same_el = set(map(frozenset, from_el.edges())) == set(map(frozenset, relabelled.edges()))
    data = json.loads((ROOT / "data/counterexample.json").read_text())
    same_json = set(map(frozenset, map(tuple, data["edges"]))) == set(map(frozenset, relabelled.edges()))
    print(f"graph6 matches: {same_g6}; edgelist matches: {same_el}; json matches: {same_json}")
    ok &= same_g6 and same_el and same_json

    m = measure(G)
    m_points = m.pop("M") == {("p", i) for i in range(7)}
    print("k=4:", m, "M = points:", m_points)
    ok &= m_points and m == {"order": 63, "size": 980, "connected": True, "max_degree": 32, "M_size": 7,
                             "M_independent": True, "edges_in_M": 0, "alpha_outside_M": 2, "i": 3,
                             "minimum_ids_count": 672}
    rhs_a = m["alpha_outside_M"] + 2 * (m["edges_in_M"] // 3)
    rhs_b = m["alpha_outside_M"] + Fraction(2, 3) * m["edges_in_M"]
    print(f"422a rhs={rhs_a}, Conj 2.3 rhs={rhs_b}, Conj 2.4 rhs={m['alpha_outside_M']}, i={m['i']}")
    ok &= m["i"] > rhs_a and m["i"] > rhs_b and m["i"] > m["alpha_outside_M"]

    D = {("p", 1), (0, 0, 0), (1, 1, 0)}  # canonical {1, 7, 39}
    ok &= nx.is_dominating_set(G, D) and G.subgraph(D).number_of_edges() == 0

    # Structural certificate: every pair of Fano lines meets, so no two clique
    # vertices from different sides dominate all points.
    ok &= all(set(a) & set(b) for a in FANO for b in FANO)
    ok &= all(sum(p in L for L in FANO) == 3 for p in range(7))

    for k in (5, 6):
        r = measure(build(k))
        r.pop("M")
        print(f"k={k}:", r)
        ok &= (r["order"] == 14 * k + 7 and r["size"] == 49 * k * (k + 1) and r["max_degree"] == 8 * k
               and r["M_size"] == 7 and r["alpha_outside_M"] == 2 and r["i"] == 3)
    print("PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()

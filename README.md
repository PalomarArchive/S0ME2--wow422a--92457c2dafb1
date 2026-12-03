# Counterexamples to three conjectures on independent domination

**Written on the Wall II #422a** · Akmal Bakhodirov ([s0me2](https://github.com/s0me2))

[Read the four-page paper](paper/wow422a.pdf) · [Read the Lean statements](formalization/Challenge.lean) · [Run the checks](#verify-locally)

An independent dominating set is a selection of vertices with no edges between
selected vertices. Every unselected vertex must have a selected neighbor.
The number $i(G)$ is the smallest size of such a selection.

[Conjecture 422a](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)
and [two conjectures of DeLaViña, Pepper, and Waller](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf)
bound $i(G)$ using the vertices with the most connections. All three predict
a bound of two for this graph.

$$
\underbrace{2}_{\text{predicted upper bound}}
<
\underbrace{3}_{\text{minimum required}}
$$

### See why two vertices fall short

The graph has seven points and two cliques of 28 vertices. Within a clique,
every pair of vertices is connected. Each clique vertex is labeled with a
triple of points and connects to the four points outside that triple.

```mermaid
flowchart LR
    A["First clique · triple {0, 1, 3}"] -. misses .-> P(("Point 1"))
    B["Second clique · triple {1, 2, 4}"] -. misses .-> P
    classDef missed fill:#fef3c7,stroke:#b45309,color:#451a03,stroke-width:2px
    class P missed
```

- **Try one vertex from each clique.** The two triples share a point. In the
  diagram it is point 1, so neither selected vertex covers it.
- **Add point 1.** These two clique vertices together cover every other point
  and all unselected vertices in the cliques. The three selections have no
  edges between them.
- **Why the bound is two.** The seven points each have 32 neighbors. Every
  clique vertex has 31. Removing the seven points leaves two cliques, so an
  independent set in what remains can take at most one vertex from each.
  The seven points have no edges between them, so all three bounds agree.

<details>
<summary>See the graph counts and the infinite family</summary>

| Quantity | Value |
| --- | ---: |
| Vertices | 63 |
| Edges | 980 |
| Vertices of maximum degree | 7 |
| Largest independent set after removing them | 2 |
| Smallest independent dominating set | 3 |

In the [saved graph](formalization/data/counterexample.edgelist), the
three-vertex selection in the diagram is `{1, 7, 39}`. The paper rules out
the other kinds of selections of at most two vertices and proves that taking
any number of copies of each triple from four onward gives infinitely many
counterexamples. Lean verifies the 63-vertex graph and its three refutations.

</details>

## Follow the proof in Lean

[Challenge.lean](formalization/Challenge.lean) states the claims.
[Solution.lean](formalization/Solution.lean) exports the proofs.
[Counterexample.lean](formalization/Wow422a/Counterexample.lean) proves the
counts, the exact minimum, and the three refutations.
[comparator.json](formalization/comparator.json) lists the declarations that
Comparator checks.

<details>
<summary>Find a theorem by name</summary>

| Result | Lean declaration in `Wow422a` |
| --- | --- |
| The graph is connected | `fanoGraph_connected` |
| The seven points are exactly the maximum-degree vertices | `maxDegreeVertices_fanoGraph` |
| The maximum-degree vertices form an independent set | `maxDegreeVertices_isIndepSet` |
| The largest independent set outside the seven points has size two | `indepNum_outside_maxDegreeVertices` |
| The smallest independent dominating set has size three | `indepDominationNumber_fanoGraph` |
| The three conjectures are false | `not_conjecture422a`, `not_conjecture2_3`, `not_conjecture2_4` |

</details>

## Verify locally

Use [Elan](https://github.com/leanprover/elan) for the pinned Lean toolchain.
Run from the repository root.

```sh
cd formalization
lake exe cache get
lake build
```

To check the saved graph with Python 3, run from the repository root.

```sh
python3 formalization/verification/verify.py --check
```

<details>
<summary>Run Comparator or rebuild the PDF</summary>

Comparator needs Python 3 and Bubblewrap on Linux with unprivileged user
namespaces enabled. The Challenge build uses deliberate `sorry` placeholders.
Run from the repository root.

```sh
cd formalization
lake build Challenge
./verify/comparator.sh
```

To rebuild the [paper](paper/wow422a.tex), use TeX Live with BibTeX and run
from the repository root.

```sh
cd paper
pdflatex -halt-on-error wow422a.tex
bibtex wow422a
pdflatex -halt-on-error wow422a.tex
pdflatex -halt-on-error wow422a.tex
```

</details>

## Palomar submission paths

Set the Lean project directory to `formalization` and the metadata path to
`formalization.yaml`. Leave the Comparator path override blank to use
`formalization/comparator.json`.

Generative AI assisted with the discovery of the counterexample, mathematical
reasoning, formal verification, and manuscript preparation.
See [formalization.yaml](formalization.yaml) for provenance.
The code is licensed under [Apache-2.0](LICENSE).

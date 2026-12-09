# Core Routing, Absorption, and Hamilton Cycles in Tough Graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25024188.svg)](https://doi.org/10.5281/zenodo.25024188)

**Author:** David Torcivia *(with AI assistance from Gemini, Codex, and Claude)*

**Archival DOI (Zenodo):** [10.5281/zenodo.25024188](https://doi.org/10.5281/zenodo.25024188) (`v1.0.0`: [10.5281/zenodo.25024189](https://doi.org/10.5281/zenodo.25024189))

## Summary of Results

This repository contains the manuscript [paper/main.pdf](paper/main.pdf) (76 pages, LaTeX sources in `paper/`) and its companion Lean 4 formalization (`BoundedTreeAlphaToughness/`). Using a shared core-routing, rounding, cyclic binary cover, and absorption method, the paper proves Chvátal's toughness conjecture (together with Hamilton-connectedness and $r$-deletion extensions) in four hereditary graph classes, resolving all ten five-vertex forbidden induced forests:

1. **Excluded induced paths and linear forests (Theorem 1.2):** Every $P_h$-free graph ($h \ge 4$) on at least three vertices is Hamiltonian at toughness $F(h) = (6h + 2)(h - 2)^{1726}$ and Hamilton-connected at toughness $F(h) + 1$. This covers $P_5$-free graphs and every forbidden induced linear forest $L = P_{h_1} \cup \dots \cup P_{h_k}$.
2. **Bounded tree-independence number (Theorem 1.3 and Corollary 1.4):** Every graph on at least three vertices with $\text{tree-}\alpha(G) \le \beta$ is Hamiltonian at a polynomial toughness threshold $g(\beta) = O(\lceil\beta\rceil^{16})$ and Hamilton-connected at $g(\beta) + 1$. This yields polynomial connectivity bounds for graphs of bounded maximum induced-tree order and for $(P_h, K_{1,d})$-free graphs.
3. **Excluded induced stars, modulators, and $(K_{1,d} \cup P_1)$-free graphs (Theorem 1.5 and Corollary 1.6):** Every graph becoming $K_{1,b+1}$-free after deleting at most $h$ vertices is Hamiltonian at toughness $f(b, h) = O(b^5 + b^2 h)$ and Hamilton-connected at $f(b, h) + 1$. Setting $h = 0$ confirms Conjecture 1.4 of Kaiser and Vrána for line graphs of rank-$r$ hypergraphs for all $r \ge 2$, and contraposition forces $\Omega(T^{2/5})$ disjoint induced $\Omega(T^{1/5})$-stars in every $T$-tough non-Hamiltonian graph. A complete-join transfer further yields an $O(d^{14})$ bound (and $O(d^{10})$ in Lean) for $(K_{1,d} \cup P_1)$-free graphs.
4. **Fork-free graphs and all ten five-vertex forests (Theorem 1.7 and Corollary 1.8):** Combining prime fork-free structure theorems (Lozin and Milanič 2008; Dyer, Jerrum, Müller, and Vušković 2021) with two-layer modular decomposition and path-cover cluster compression yields explicit toughness thresholds for fork-free graphs, completing all ten five-vertex forests ($P_5$, $P_4 \cup P_1$, $P_3 \cup P_2$, $P_3 \cup 2P_1$, $2P_2 \cup P_1$, $P_2 \cup 3P_1$, $5P_1$, $K_{1,4}$, $K_{1,3} \cup P_1$, and $B_{3,2}$).
5. **Core-absorption criteria (Theorem 1.9 and Appendices C–D):** We establish an exact criterion $2|A_{i,j}| - e_{i,j} \le n_i - p_i$ for complete multipartite cores (showing that $2$-tough complete multipartite cores absorb arbitrary exterior paths without reserves, and yielding a linear single-core matching-extension bound $\max\{2, 2q - 1\} + r$ for $q$-colorable exteriors in Appendix C), a sharp minimum-degree criterion $\delta(G[P_i]) \ge \lceil(n_i + p_i)/2\rceil$ (Appendix C), and constructions illustrating the limits of independent pool selection in fork-free and forest exteriors (Appendix D).

### Short Verification Routes

A reader who wishes to verify one main theorem end to end without reading the full manuscript can follow either of two short self-contained paths (each relying externally only on Hall's theorem, Farkas's lemma, and the DeVos–McDonald–Pivotto theorem):

- **Excluded stars and Kaiser–Vrána Conjecture 1.4 (Theorem 1.5(1) and Corollary 6.2):** Section 2 (optional overview), Section 3, Section 4 through Section 4.1, and Section 6 through Section 6.1.
- **$P_h$-free graphs and linear forests (Theorem 1.2):** Section 2 (optional overview), Section 3, Lemma 4.1 and Section 4.2 (clique-core absorption), and Section 5.

## Lean 4 Formalization

The core routing and absorption results and the main Hamiltonicity theorems across all four families, together with Hamilton-connectedness for the star, path, and fork families, are formally verified in **Lean 4 (`leanprover/lean4:v4.33.1` + Mathlib)** across 20 files (54,945 lines; 4,102 declarations: 19 library files totaling 51,092 lines plus standalone `SubcubicTConnectors.lean` at 3,853 lines). The development uses no `sorry`, `admit`, custom `axiom`, or kernel/compiler overrides, passes `lake env leanchecker --fresh`, and depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Clean-checkout CI verification (escape-hatch scan across all 20 files, `lake build`, `#print axioms` on 29 exported theorems, `lake env leanchecker --fresh`, and `tectonic` PDF compilation) passed in GitHub Actions run [`48399030732`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/actions/runs/48399030732) (on `v1.0.0`, commit [`189bca4`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/commit/189bca4603b4fbb158eeca8f961a1ac30f9fc62f); also run [`48394180464`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/actions/runs/48394180464) on [`9d9cc62`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/commit/9d9cc62a89e805a48085bdf16248a976617fb50a)).

| Theorem family | Module | Explicit external hypotheses | Axioms |
|---|---|---|---|
| `bounded_treeAlpha_tough_hamiltonian`, `_rHamiltonian` | `MainTheorem.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `inducedTree_chvatal_erdos_hamiltonian` | `MainTheorem.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `exact_multipartite_absorption`, `twoTough_multipartite_cores_absorption`, `sequential_dense_core_absorption` | `MultipartiteAbsorption.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `cyclic_binary_parity_assembly`, `_endpoint_assembly` | `CyclicBinaryCover.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `starFree_modulator_hamiltonian`, `_hamiltonConnected`, `kaiserVrana_rankR_lineGraph_hamiltonian` | `StarFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `completeJoin_transfer_*`, `starPlusIsolate_tough_*` | `StarFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `linearSingleCore_prescribedMatching`, `_hamiltonian`, `_hamiltonConnected` | `PathFree.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `mixedPool_hamiltonian`, `pathFree_tough_*`, `linearForestFree_tough_*` | `PathFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `forkFree_tough_*`, `allTenFiveVertexForests_tough_*` (Ham, HC, $r$-Ham, $r$-HC) | `AllTheorems.lean` | `TConnectorPacker`, `DJMVPrimeForkFree` | `[propext, Classical.choice, Quot.sound]` |

### External Hypotheses and Scope

- **Explicit `Prop` hypotheses (no custom axioms):**
  - `TConnectorPacker c_conn d_conn` (`SubcubicRounding.lean`), instantiated at `(6, 6)` by the subcubic specialization of DeVos, McDonald, and Pivotto (*J. Combin. Theory Ser. B* 119, 2016, Theorem 1.6);
  - `DJMVPrimeForkFree` (`ForkFree.lean`), used only for the fork-free and five-vertex-forest theorems, encoding Lozin and Milanič (*J. Discrete Algorithms* 6(4), 2008, Theorem 3) and Dyer, Jerrum, Müller, and Vušković (*SIAM J. Discrete Math.* 35(2), 2021; `arXiv:1909.03414`, Lemma 4 and Theorem 4).
- **Paper-versus-Lean scope:** Lean certifies all four conclusions (Hamiltonicity, Hamilton-connectedness, $r$-Hamiltonicity, and $r$-Hamilton-connectedness) for $K_{1,b+1}$-free ($h = 0$), $(K_{1,d} \cup P_1)$-free, $P_h$-free, linear-forest-free, fork-free, and all ten five-vertex forests; Hamiltonicity and Hamilton-connectedness for general $h$-modulators, Kaiser–Vrána rank-$r$ hypergraph line graphs, clique-join, complete-join, and linear single-core graphs (with prescribed $r$-matching extensions via `linearSingleCore_prescribedMatching`), together with exact complete multipartite and dense-core absorption; and Hamiltonicity, $r$-Hamiltonicity, and induced-tree Hamiltonicity Corollary 1.4(1) for bounded $\text{tree-}\alpha$. The parts that remain paper-only are bounded-$\text{tree-}\alpha$ Hamilton-connectedness and $r$-Hamilton-connectedness (Theorem 1.3(2)), the $(P_h, K_{1,d})$-free and Hamilton-connectedness parts of Corollary 1.4, the $h > 0$ modulator $r$-deletion wrappers of Theorem 1.5(1), Corollary 1.6, the conditional larger-broom transfer (Proposition 7.11), and the sharpness and obstruction constructions (Proposition 4.11, Proposition C.7, and Appendix D). Via block-partitioned reserves, Lean proves tighter $O(b^5)$ clique-join, $O(d^{10})$ star-plus-isolate, and $8.40\times$ tighter fork-free bounds than the manuscript's stated thresholds.

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: 76-page manuscript and compiled PDF (`sec_overview`, `sec_routing`, `sec_absorption`, `sec_paths`, `sec_stars_joins`, `sec_fork_free`, `sec_tree_alpha`, `sec_formalization`, `app_external`, `app_constants`, `app_additional`, `app_limits`, `references.bib`).
- `BoundedTreeAlphaToughness/`: Lean 4 formalization (19 library files plus standalone `SubcubicTConnectors.lean`).
- `.github/workflows/ci.yml`: Clean-checkout CI running the escape-hatch scan, `lake build`, `#print axioms` on 29 theorems, `lake env leanchecker --fresh`, and `tectonic` PDF compilation.
- `.zenodo.json`, `CITATION.cff`, `LICENSE`: Zenodo release metadata, citation file, and dual licensing (CC BY 4.0 for manuscript and documentation; MIT for Lean 4 code).

## Reproducing Locally

```bash
# Lean 4 build and fresh kernel replay
lake exe cache get
lake build
lake build BoundedTreeAlphaToughness.SubcubicTConnectors
lake env leanchecker --fresh BoundedTreeAlphaToughness
lake env leanchecker --fresh BoundedTreeAlphaToughness.SubcubicTConnectors

# Paper PDF compilation
cd paper && tectonic main.tex
```

## Acknowledgments

This research, manuscript, and Lean 4 formalization were developed by David Torcivia with AI assistance from Gemini, Codex, and Claude.

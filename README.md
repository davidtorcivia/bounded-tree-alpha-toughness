# Core Routing, Absorption, and Hamilton Cycles in Tough Graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25024188.svg)](https://doi.org/10.5281/zenodo.25024188)

**Author:** David Torcivia *(with AI assistance from Gemini, Codex, and Claude)*

**Archival DOI (Zenodo concept DOI, always resolves to the latest release):** [10.5281/zenodo.25024188](https://doi.org/10.5281/zenodo.25024188)

**Status:** No human has reviewed the Lean statement or proof, and the manuscript has not been refereed.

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

Every main theorem in the paper (Theorems 1.2–1.9: Hamiltonicity, Hamilton-connectedness, $r$-Hamiltonicity, and $r$-Hamilton-connectedness across all four graph families, together with the core routing and absorption interfaces) is formally verified in **Lean 4 (`leanprover/lean4:v4.33.1` + Mathlib)** across 21 files (56,738 lines: 20 library files totaling 52,885 lines plus standalone `SubcubicTConnectors.lean` at 3,853 lines). The development uses no `sorry`, `admit`, custom `axiom`, or kernel/compiler overrides, passes `lake env leanchecker --fresh`, and depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Clean-checkout GitHub Actions CI verifies every commit via escape-hatch scanning across all 21 files, `lake build`, `#print axioms` on 34 exported theorems, `lake env leanchecker --fresh`, and `tectonic` PDF compilation.

| Theorem family | Module | Explicit external hypotheses | Axioms |
|---|---|---|---|
| `bounded_treeAlpha_tough_hamiltonian`, `_rHamiltonian`, `inducedTree_chvatal_erdos_hamiltonian` | `MainTheorem.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `bounded_treeAlpha_tough_hamiltonConnected`, `_rHamiltonConnected`, `inducedTree_chvatal_erdos_hamiltonConnected` | `TreeAlphaHC.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `exact_multipartite_absorption`, `twoTough_multipartite_cores_absorption`, `sequential_dense_core_absorption` | `MultipartiteAbsorption.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `cyclic_binary_parity_assembly`, `_endpoint_assembly` | `CyclicBinaryCover.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `starFree_modulator_hamiltonian`, `_hamiltonConnected`, `kaiserVrana_rankR_lineGraph_hamiltonian`, `_hamiltonConnected` | `StarFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `completeJoin_transfer_*`, `starPlusIsolate_tough_*` | `StarFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `linearSingleCore_prescribedMatching`, `_hamiltonian`, `_hamiltonConnected` | `PathFree.lean` | *(none)* | `[propext, Classical.choice, Quot.sound]` |
| `mixedPool_hamiltonian`, `pathFree_tough_*`, `linearForestFree_tough_*` | `PathFree.lean` | `TConnectorPacker` | `[propext, Classical.choice, Quot.sound]` |
| `starFree_modulator_rHamiltonian`, `_rHamiltonConnected`, `forkFree_tough_*`, `allTenFiveVertexForests_tough_*` (Ham, HC, $r$-Ham, $r$-HC) | `AllTheorems.lean` | `TConnectorPacker`, `DJMVPrimeForkFree` (fork/5-forest only) | `[propext, Classical.choice, Quot.sound]` |

### External Hypotheses and Scope

- **Explicit `Prop` hypotheses (no custom axioms):**
  - `TConnectorPacker c_conn d_conn` (`SubcubicRounding.lean`), instantiated at `(6, 6)` by the subcubic specialization of DeVos, McDonald, and Pivotto (*J. Combin. Theory Ser. B* 119, 2016, Theorem 1.6);
  - `DJMVPrimeForkFree` (`ForkFree.lean`), used only for the fork-free and five-vertex-forest theorems, encoding Lozin and Milanič (*J. Discrete Algorithms* 6(4), 2008, Theorem 3) and Dyer, Jerrum, Müller, and Vušković (*SIAM J. Discrete Math.* 35(2), 2021; `arXiv:1909.03414`, Lemma 4 and Theorem 4).
- **Paper-versus-Lean scope:** Lean certifies all four conclusions (Hamiltonicity, Hamilton-connectedness, $r$-Hamiltonicity, and $r$-Hamilton-connectedness) for bounded $\text{tree-}\alpha$ (Theorem 1.3), $K_{1,b+1}$-free with general $h$-modulators (Theorem 1.5(1)), $(K_{1,d} \cup P_1)$-free (Theorem 1.5(2)), $P_h$-free and linear-forest-free (Theorem 1.2), fork-free (Theorem 1.7), and all ten five-vertex forests (Corollary 1.8); both Hamiltonicity and Hamilton-connectedness for induced-tree connectivity (Corollary 1.4(1)), Kaiser–Vrána rank-$r$ hypergraph line graphs (Corollary 6.2), clique-join, complete-join, and linear single-core graphs (with prescribed $r$-matching extensions via `linearSingleCore_prescribedMatching`); and exact complete multipartite absorption (Theorem 1.9) and sequential dense-core absorption (Theorem C.5). The only results that remain paper-only are short secondary corollaries and counterexample or sharpness constructions: the $(P_h, K_{1,d})$-free part of Corollary 1.4(2), Corollary 1.6, the conditional larger-broom transfer (Proposition 7.11), and the sharpness and obstruction constructions (Proposition 4.11, Proposition C.7, and Appendix D). Via block-partitioned reserves, Lean proves tighter $O(b^5)$ clique-join, $O(d^{10})$ star-plus-isolate, and $8.40\times$ tighter fork-free bounds than the manuscript's stated thresholds.

## Repository Layout

- `paper/main.tex` and `paper/main.pdf`: 76-page manuscript and compiled PDF (`sec_overview`, `sec_routing`, `sec_absorption`, `sec_paths`, `sec_stars_joins`, `sec_fork_free`, `sec_tree_alpha`, `sec_formalization`, `app_external`, `app_constants`, `app_additional`, `app_limits`, `references.bib`).
- `BoundedTreeAlphaToughness/`: Lean 4 formalization (20 library files plus standalone `SubcubicTConnectors.lean`).
- `.github/workflows/ci.yml`: Clean-checkout CI running the escape-hatch scan, `lake build`, `#print axioms` on 34 theorems, `lake env leanchecker --fresh`, and `tectonic` PDF compilation.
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

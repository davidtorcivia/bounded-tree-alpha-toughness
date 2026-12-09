# Core Routing, Absorption, and Hamilton Cycles in Tough Graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25024188.svg)](https://doi.org/10.5281/zenodo.25024188)

**Author:** David Torcivia *(with AI assistance from Gemini, Codex, and Claude)*

**Archival DOI (Zenodo):** [10.5281/zenodo.25024188](https://doi.org/10.5281/zenodo.25024188) (`v1.0.0`: [10.5281/zenodo.25024189](https://doi.org/10.5281/zenodo.25024189))

## Main Results

We develop a unified core-routing, rounding, cyclic binary assembly, absorption, and modular path-cover compression framework establishing Chvátal's toughness conjecture—together with Hamilton-connectedness and $+r/2$ $r$-Hamiltonicity extensions—across four broad graph families, resolving **all ten five-vertex forbidden induced forests**:

1. **Excluded induced paths and all linear forests ($P_h$-free and $L$-free; Theorem 1.1):** Explicit threshold $F(h) = (6h + 2)(h - 2)^{1726}$ for every $h \ge 4$, resolving $P_5$-free graphs and every forbidden induced linear forest $L = P_{h_1} \cup \dots \cup P_{h_k}$ simultaneously.
2. **Bounded tree-independence number ($\text{tree-}\alpha(G) \le \beta$; Theorem 1.2 & Corollary 1.3):** Explicit polynomial threshold $g(\beta) = O(\lceil\beta\rceil^{16})$ (Hamilton-connected at $+1$, $r$-Hamiltonian at $+r/2$), extending the chordal toughness theorem ($\beta = 1$) to arbitrary $\beta \ge 1$, with polynomial connectivity corollaries for graphs of bounded induced-tree order ($\kappa \ge (t - 1)\,g(\binom{t}{2})$) and $(P_h, K_{1,d})$-free graphs.
3. **Excluded induced stars ($K_{1,b+1}$-free $+ h$-modulator) and $(K_{1,d} \cup P_1)$-free graphs (Theorem 1.4 & Corollary 1.5):** Explicit polynomial threshold $f(b, h) = O(b^5 + b^2 h)$ (confirming Kaiser–Vrána Conjecture 1.4 for line graphs of rank-$r$ hypergraphs for all $r \ge 2$, and forcing $\Omega(T^{2/5})$ disjoint induced $K_{1,\Omega(T^{1/5})}$ stars in any $T$-tough non-Hamiltonian graph), plus a complete-join transfer yielding polynomial thresholds for $(K_{1,d} \cup P_1)$-free graphs ($\Phi(d) = O(d^{14})$ in paper; $O(d^{10})$ in Lean).
4. **Fork-free graphs ($B_{3,2}$-free) and all ten five-vertex forests (Theorem 1.6 & Corollary 1.7):** Combining a prime fork-free dichotomy (building on Lozin–Milanič 2008 and Dyer–Jerrum–Müller–Vušković 2021), a two-layer modular decomposition into claw-free blocks with a $P_{36}$-free quotient, and path-cover cluster compression gives explicit thresholds $cf$ for Hamiltonicity and $2(c + 1)(f + 1)$ for Hamilton-connectedness (where $c := \vartheta(2) = 7{,}066{,}994{,}688$ and $f := F(36) = 218 \cdot 34^{1726}$)—completing Chvátal's toughness conjecture for every five-vertex induced forest ($P_5, P_4 \cup P_1, P_3 \cup P_2, P_3 \cup 2P_1, 2P_2 \cup P_1, P_2 \cup 3P_1, 5P_1, K_{1,4}, K_{1,3} \cup P_1, B_{3,2}$).
5. **Exact multipartite and density core absorption & routing boundaries (Theorem 1.8 & Appendix B):** Exact criterion $2a_j - e_j \le n - p$ for complete multipartite cores (showing every $2$-tough complete multipartite core absorbs arbitrary exterior paths with zero reserves and unbounded $\alpha$, and yielding a linear single-core matching-extension threshold $\max\{2, 2q - 1\} + r$ for $q$-colorable exteriors), sharp Dirac–Ore minimum-degree absorption $\delta(P_i) \ge \lceil(n_i + p_i)/2\rceil$, and routing-column witness constructions for fork-free and forest exteriors under independent pool selection.

### Short Verification Routes

Readers wishing to verify a single main theorem end to end without reading the entire 44-page manuscript have two self-contained paths of roughly 13–14 pages each (depending externally only on Hall, Farkas, and DeVos–McDonald–Pivotto):
- **Excluded stars & Kaiser–Vrána Conjecture 1.4** (Theorem 1.4(1) & Corollary 5.2): §2, §3 through §3.1, and §5 through §5.1.
- **$P_h$-free graphs & all linear forests** (Theorem 1.1): §2, Lemma 3.1 & §3.2 (clique-core absorption), and §4.

## Lean 4 Formalization Status

The main Hamiltonicity theorems across all four families—together with Hamilton-connectedness for the star/modulator, Kaiser–Vrána, $P_h$-free, linear-forest-free, fork-free, and all ten five-vertex forest theorems—are formally verified in **Lean 4 (`leanprover/lean4:v4.33.1` + Mathlib)** across **20 Lean files (54,945 lines; 4,102 declarations)**—19 library files (51,092 lines) plus standalone `SubcubicTConnectors.lean` (3,853 lines)—with **zero `sorry`, zero `admit`, zero custom `axiom`s, zero compiler/kernel escape hatches, zero warnings, and full `leanchecker --fresh` kernel replay** (verified in clean-checkout GitHub Actions CI run [`48394180464`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/actions/runs/48394180464) on commit [`9d9cc62`](https://github.com/davidtorcivia/bounded-tree-alpha-toughness/commit/9d9cc62a89e805a48085bdf16248a976617fb50a); see the exact scope note below for parts that remain paper-only):

| Theorem | Module | Explicit External Hypotheses | Axioms |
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

### Explicit External Hypotheses & Scope Transparency
- **No custom `axiom`s:** Every external published theorem enters strictly as an explicit `Prop` hypothesis:
  - `TConnectorPacker c_conn d_conn` (`SubcubicRounding.lean`), instantiated at `(6, 6)` by the subcubic specialization of DeVos–McDonald–Pivotto (*J. Combin. Theory Ser. B* 119, 2016, Theorem 1.6);
  - `DJMVPrimeForkFree` (`ForkFree.lean`), used **only** for the fork-free and all-ten-five-vertex-forests theorems, encoding Lozin–Milanič (*J. Discrete Algorithms* 6(4), 2008, Theorem 3) and Dyer–Jerrum–Müller–Vušković (*SIAM J. Discrete Math.* 35(2), 2021; `arXiv:1909.03414`, Lemma 4 & Theorem 4).
- **Exact scope note:** Lean certifies all four conclusions (Hamiltonicity, Hamilton-connectedness, $r$-Hamiltonicity, and $r$-Hamilton-connectedness) for $K_{1,b+1}$-free ($h = 0$), $(K_{1,d} \cup P_1)$-free, $P_h$-free, linear-forest-free, fork-free, and all ten five-vertex forests; Hamiltonicity and Hamilton-connectedness for general $h$-modulators, Kaiser–Vrána rank-$r$ hypergraph line graphs, clique-join, complete-join, and linear single-core graphs (the last also certifying prescribed $r$-matching extensions via `linearSingleCore_prescribedMatching`), together with exact complete multipartite and dense-core absorption; and Hamiltonicity, $r$-Hamiltonicity, and induced-tree Hamiltonicity Corollary 1.3(1) for bounded $\text{tree-}\alpha$. Bounded-$\text{tree-}\alpha$ Hamilton-connectedness and $r$-Hamilton-connectedness (Theorem 1.2(2)), the $(P_h, K_{1,d})$-free and Hamilton-connectedness parts of Corollary 1.3, the $h > 0$ modulator $r$-deletion wrappers of Theorem 1.4(1), Corollary 1.5, the conditional larger-broom transfer, and the Appendix B obstruction witnesses remain paper-only. Lean proves strictly tighter $O(b^5)$ clique-join, $O(d^{10})$ star-plus-isolate, and $8.40\times$ tighter fork-free bounds via block-partitioned CDS reserves.

## Repository Layout

- `paper/main.tex` & `paper/main.pdf` — Self-contained 44-page unified monograph and compiled PDF (`sec_routing`, `sec_absorption`, `sec_paths`, `sec_stars_joins`, `sec_fork_free`, `sec_tree_alpha`, `sec_formalization`, `app_external`, `app_limits`, `references.bib`).
- `BoundedTreeAlphaToughness/` — Complete Lean 4 formalization (19 library files + standalone `SubcubicTConnectors.lean`).
- `.github/workflows/ci.yml` — Clean-checkout CI verifying escape-hatch freedom across all 20 files, `lake build`, `#print axioms` on 29 top-level theorems, `lake env leanchecker --fresh`, and `tectonic` PDF compilation.
- `.zenodo.json`, `CITATION.cff`, `LICENSE` — Zenodo archival release metadata, citation file, and licensing (CC BY 4.0 for manuscript and documentation; MIT for Lean 4 formalization code).

## Reproducing Locally

```bash
# Lean 4 build + fresh kernel replay
lake exe cache get
lake build
lake build BoundedTreeAlphaToughness.SubcubicTConnectors
lake env leanchecker --fresh BoundedTreeAlphaToughness
lake env leanchecker --fresh BoundedTreeAlphaToughness.SubcubicTConnectors

# Paper PDF compilation
cd paper && tectonic main.tex
```

## Acknowledgments

This proof, manuscript, and Lean 4 formalization were developed by David Torcivia with AI assistance from Gemini, Codex, and Claude across proof discovery, simplification, writing, and formal verification.

# Independent Hostile Lean 4 Verification Audit Report

- **Project:** `/Users/david/l2s/bounded-tree-alpha-toughness/`
- **Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib `v4.33.1` (`autoImplicit = false`, `relaxedAutoImplicit = false`)
- **Audit Scope:** All 6 newly added modules (`MultipartiteAbsorption.lean`, `CyclicBinaryCover.lean`, `StarFree.lean`, `PathFree.lean`, `ForkFree.lean`, `AllTheorems.lean`), root `BoundedTreeAlphaToughness.lean`, `MainTheorem.lean`, plus full-repo escape-hatch, freshness, and axiom scans across all **20 `.lean` files**.
- **Verdict:** **CERTIFIED**

---

## 1. Executive Summary

Every mandatory adversarial check passed with zero soundness issues, zero escape hatches, zero unexpected axioms, and zero hidden vacuities:

| Check | Result | Evidence |
|---|---|---|
| Escape-hatch scan (all 20 files, 54,945 lines) | **PASS (0 hits)** | Comment/string-aware Python scanner checked all 14 restricted keywords (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `extern`, `partial`, `lcProof`, `sorryAx`, `maxHeartbeats`, `set_option`, `opaque`, `csimp`). |
| `.olean` freshness (all 20 files) | **PASS (20/20 FRESH)** | Every compiled `.olean` under `.lake/build/lib/lean/` has mtime $\ge$ its `.lean` source. |
| `#print axioms` on headline theorems | **PASS (105/105 clean)** | All 105 headline exported theorems across the 6 new modules + `MainTheorem.lean` depend strictly on `[propext, Classical.choice, Quot.sound]`. |
| Exhaustive axiom scan (`Lean.collectAxioms`) | **PASS (4,102/4,102 clean)** | All 3,860 declarations under `BoundedTreeAlphaToughness.*` (19 library files) + all 242 declarations in standalone `SubcubicTConnectors.lean` depend strictly on a subset of `{propext, Classical.choice, Quot.sound}`. |
| External theorem parameterization | **PASS** | Both `TConnectorPacker` (`SubcubicRounding.lean:140`) and `DJMVPrimeForkFree` (`ForkFree.lean:73`) are `Prop`-valued definitions/structures passed strictly as explicit theorem hypotheses—never `axiom`s. |
| Definition fidelity & non-vacuity | **PASS** | Machine-checked in Lean 4 on concrete small graphs (`K_3`, `C_5`, `P_4`, `P_5`, `K_{1,3}`, `K_{1,4}`, `K_{1,3} \cup P_1`, fork `B_{3,2}`, all 7 five-vertex linear forests, and minimal 6-vertex prime fork-free non-claw-free graph `H6`), including exact induced-embedding equivalences for `IsForkFree` and `IsStarPlusIsolateFree`. |

No soundness defects were found. Four minor, non-blocking findings are documented in Sections 5 and 6 for manuscript alignment (Section 8 `sec_formalization.tex`) and namespace hygiene.

---

## 2. Exact File and Line Counts (All 20 `.lean` Files)

Verified via both Python line count and `wc -l` (identical counts):

| # | File | Category | Lines | `.olean` Status |
|---:|---|---|---:|:---:|
| 1 | `BoundedTreeAlphaToughness.lean` | Root import aggregator (18 imports) | 18 | FRESH |
| 2 | `BoundedTreeAlphaToughness/Defs.lean` | Core library (original) | 214 | FRESH |
| 3 | `BoundedTreeAlphaToughness/Params.lean` | Core library (original) | 550 | FRESH |
| 4 | `BoundedTreeAlphaToughness/ChvatalErdos.lean` | Core library (original) | 1,157 | FRESH |
| 5 | `BoundedTreeAlphaToughness/CorePacking.lean` | Core library (original) | 1,047 | FRESH |
| 6 | `BoundedTreeAlphaToughness/ReserveAndHall.lean` | Core library (original) | 917 | FRESH |
| 7 | `BoundedTreeAlphaToughness/FractionalTrees.lean` | Core library (original) | 2,138 | FRESH |
| 8 | `BoundedTreeAlphaToughness/SubcubicRounding.lean` | Core library (original) | 5,041 | FRESH |
| 9 | `BoundedTreeAlphaToughness/ShortcutAndMatroid.lean` | Core library (original) | 4,097 | FRESH |
| 10 | `BoundedTreeAlphaToughness/AlternatingComb.lean` | Core library (original) | 2,797 | FRESH |
| 11 | `BoundedTreeAlphaToughness/FlexibleAbsorption.lean` | Core library (original) | 3,363 | FRESH |
| 12 | `BoundedTreeAlphaToughness/Corollaries.lean` | Core library (original) | 1,230 | FRESH |
| 13 | `BoundedTreeAlphaToughness/MainTheorem.lean` | Core library (original) | 1,437 | FRESH |
| 14 | `BoundedTreeAlphaToughness/MultipartiteAbsorption.lean` | **New module** | 6,001 | FRESH |
| 15 | `BoundedTreeAlphaToughness/CyclicBinaryCover.lean` | **New module** | 3,691 | FRESH |
| 16 | `BoundedTreeAlphaToughness/StarFree.lean` | **New module** | 8,625 | FRESH |
| 17 | `BoundedTreeAlphaToughness/PathFree.lean` | **New module** | 3,106 | FRESH |
| 18 | `BoundedTreeAlphaToughness/ForkFree.lean` | **New module** | 5,032 | FRESH |
| 19 | `BoundedTreeAlphaToughness/AllTheorems.lean` | **New module** | 631 | FRESH |
| — | **Library Subtotal (19 files)** | Root + 12 original + 6 new | **51,092** | **19/19 FRESH** |
| 20 | `BoundedTreeAlphaToughness/SubcubicTConnectors.lean` | Standalone module | 3,853 | FRESH |
| — | **Grand Total (20 files)** | Full repository | **54,945** | **20/20 FRESH** |

Breakdown of the library subtotal (51,092 lines):
- Root + 12 original pipeline modules: **24,006 lines** (24,000 original + 6 added imports in `BoundedTreeAlphaToughness.lean`).
- 6 newly added modules: **27,086 lines**.

---

## 3. Complete Escape-Hatch Scan

A comment- and string-literal-aware Python lexer (handling nested `/- ... -/` block comments, `--` line comments, and escaped `\"` strings) scanned all 20 `.lean` files for word-boundary occurrences of:

`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `extern`, `partial`, `lcProof`, `sorryAx`, `maxHeartbeats`, `set_option`, `opaque`, `csimp`.

- **Code hits (non-comment, non-string): `0`.**
- A stricter raw full-text scan (including docstrings and comments, plus `dbg_trace`, `unsafeCast`, `trustCompiler`, `Quot.liftOn`) found only 4 benign prose mentions in comments/docstrings across all 54,945 lines:
  - `FlexibleAbsorption.lean:152` (docstring: `"opaque payload"`)
  - `StarFree.lean:15` (module doc: `"zero-sorry"`)
  - `SubcubicTConnectors.lean:12` (module doc: `"axiom-free"`)
  - `SubcubicTConnectors.lean:802` (docstring: `"partial packing"`)

`lakefile.toml` additionally enforces `autoImplicit = false` and `relaxedAutoImplicit = false`.

---

## 4. Axiom Verification (`#print axioms` & Exhaustive `Lean.collectAxioms`)

### 4.1 Explicit `#print axioms` on 105 Headline Theorems

Executed via `lake env lean --stdin` importing prebuilt `.olean`s (no concurrent `lake build`):

- **`MultipartiteAbsorption.lean` (21 theorems):** `hamiltonPath_of_cycle_with_edge`, `heterogeneous_perfect_matching_finset`, `heterogeneous_perfect_matching`, `expand_validCoreAbsorption_single`, `multipartite_core_absorption_abstract`, `multipartite_absorption_of_bound`, `exact_multipartite_absorption`, `uniform_multipartite_absorption`, `uniform_multipartite_absorption_of_twoTough`, `sequential_core_absorption`, `sequential_multipartite_absorption`, `twoTough_multipartite_cores_absorption`, `clique_cores_absorption`, `clique_cores_absorption_hamiltonian`, `clique_cores_absorption_hamiltonPath`, `closure_preserving_matching`, `density_core_absorption_abstract`, `density_single_core_absorption`, `sequential_dense_core_absorption`, `threeQuarters_dense_cores_absorption`, `threeQuarters_dense_cores_absorption_hamiltonian`.
- **`CyclicBinaryCover.lean` (5 theorems):** `rooted_binary_tree_covers`, `cyclic_binary_digraph_cover`, `BinaryDigraph.weak_component_dichotomy`, `cyclic_binary_parity_assembly`, `cyclic_binary_endpoint_assembly`.
- **`StarFree.lean` (30 theorems):** `hypergraphLineGraph_isStarFree`, `starModThreshold_le_poly`, `starModThreshold_6_6_le`, `starPlusIsolateThreshold_le_poly`, `exists_block_partitioned_cds`, `starFree_maximal_core_packing`, `coreOnly_pools_hamiltonian`, `coreOnly_pools_hamiltonConnected`, `starFree_modulator_hamiltonian`, `starFree_modulator_hamiltonConnected`, `starFree_isTough_of_isKConnected`, `starFree_connectivity_hamiltonian`, `starFree_connectivity_hamiltonConnected`, `kaiserVrana_rankR_lineGraph_hamiltonian`, `kaiserVrana_rankR_lineGraph_hamiltonConnected`, `starFree_modulator_hamiltonian_6_6`, `kaiserVrana_rankR_lineGraph_hamiltonian_6_6`, `cliqueJoin_core_packing`, `cliqueJoin_starFree_hamiltonian`, `cliqueJoin_starFree_hamiltonConnected`, `completeJoin_transfer_hamiltonian`, `completeJoin_transfer_hamiltonConnected`, `coConnected_starPlusIsolate_dichotomy`, `starPlusIsolate_coComponent_decomp`, `starPlusIsolate_tough_hamiltonian`, `starPlusIsolate_tough_hamiltonConnected`, `starPlusIsolate_tough_rHamiltonian`, `starPlusIsolate_tough_rHamiltonConnected`, `starPlusIsolate_tough_hamiltonian_6_6`, `starPlusIsolate_tough_hamiltonConnected_6_6`.
- **`PathFree.lean` (17 theorems):** `isPathFree_of_isLinearForestFree`, `linearSingleCore_hall_pools`, `linearSingleCore_prescribedMatching`, `linearSingleCore_hamiltonian`, `linearSingleCore_hamiltonConnected`, `mixedPool_hamiltonian`, `mixedPool_endpoint_hamiltonPath`, `gravier_hoang_maffray_chi`, `pathFreeThreshold_six_six`, `pathFree_tough_hamiltonian`, `pathFree_tough_hamiltonConnected`, `pathFree_tough_rHamiltonian`, `pathFree_tough_rHamiltonConnected`, `linearForestFree_tough_hamiltonian`, `linearForestFree_tough_hamiltonConnected`, `linearForestFree_tough_rHamiltonian`, `linearForestFree_tough_rHamiltonConnected`.
- **`ForkFree.lean` (16 theorems):** `forkFree_mixed_path_attachment_le_five`, `forkFree_complete_P10_forces_module`, `prime_forkFree_clawFree_or_P36Free`, `induced_path_isPrime`, `modular_partition_not_hasInducedPathLen`, `forkFree_substitution_nonclique_not_P4_end`, `prime_not_P4_endpoint_indep_antineighborhood`, `clawFree_P10_no_indep_antineighborhood`, `forkFree_twoLayer_modular_partition`, `forkFree_modular_partition_clawFree_P36Free`, `modular_cluster_replacement_hamiltonian`, `forkFree_transfer_hamiltonian`, `modular_cluster_replacement_hamiltonConnected`, `forkFree_transfer_hamiltonConnected`, `forkFree_transfer_rHamiltonian_of_hamiltonian`, `forkFree_transfer_rHamiltonian`.
- **`AllTheorems.lean` (13 theorems):** `forkFree_tough_hamiltonian`, `forkFree_tough_hamiltonConnected`, `forkFree_tough_rHamiltonian`, `forkFree_tough_rHamiltonConnected`, `starFree_tough_hamiltonian`, `starFree_tough_hamiltonConnected`, `starFree_tough_rHamiltonian`, `starFree_tough_rHamiltonConnected`, `fiveVertexForestThreshold_eq_forkFreeCommonThreshold`, `allTenFiveVertexForests_tough_hamiltonian`, `allTenFiveVertexForests_tough_hamiltonConnected`, `allTenFiveVertexForests_tough_rHamiltonian`, `allTenFiveVertexForests_tough_rHamiltonConnected`.
- **`MainTheorem.lean` (3 theorems):** `bounded_treeAlpha_tough_hamiltonian`, `bounded_treeAlpha_tough_rHamiltonian`, `inducedTree_chvatal_erdos_hamiltonian`.

**Result:** All **105** headline theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

### 4.2 Exhaustive Environment-Wide `Lean.collectAxioms` Audit

Running `Lean.collectAxioms` over every constant in the environment whose root namespace is `BoundedTreeAlphaToughness`:
- **`import BoundedTreeAlphaToughness` (19 library files):** **3,860 declarations checked**, **0 unexpected axioms**.
- **`import BoundedTreeAlphaToughness.SubcubicTConnectors` (standalone 20th file):** **242 declarations checked**, **0 unexpected axioms**.
- **Combined:** **4,102 declarations checked**, every single one strictly within `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

---

## 5. Definition Fidelity & Non-Vacuity Audit

### 5.1 Module-by-Module Inspection

1. **`MultipartiteAbsorption.lean`:**
   - `IsHamiltonCycleList` (L38): `3 ≤ L.length ∧ L.Nodup ∧ L.IsChain G.Adj ∧ (∃ hne, G.Adj (L.getLast hne) (L.head hne)) ∧ ∀ v, v ∈ L`. Faithful; `isHamiltonian_of_isHamiltonCycleList` (L66) directly yields Mathlib's `G.IsHamiltonian`.
   - `CyclicContainsPath` (L45): `∃ k, p <+: L.rotate k ∨ p.reverse <+: L.rotate k`. Faithfully encodes intact cyclic segment containment in either direction; `hamiltonPath_of_cycle_with_edge` (L181) extracts a genuine `G.Walk u v` with `w.IsHamiltonian` avoiding the artificial edge `uv`.
   - `exact_multipartite_absorption` (L2085): Bidirectional `↔` matching Theorem 2.2. Truncated `ℕ`-subtraction on both `2 * |A_j| - e_j` and `|P_set| - |𝒲|` is verified non-underflowing (`e_j ≤ |A_j|`, `2 * |𝒲| ≤ |P_set|`, `3 ≤ |P_set|`). Hypothesis `hP_no_extra` faithfully encodes `H = P ∪ ⋃ 𝒲` (allowing length-1 prescribed paths between same-color ports while excluding unrelated intra-part edges).
   - `closure_preserving_matching` (L4720): Proved for *any* edge subset `M ⊆ E(H)` (strictly more general than the paper's matching-only Lemma 3.1).
   - `threeQuarters_dense_cores_absorption` (L5949): `3 * (P i).card ≤ 4 * ((P i).filter (G.Adj v)).card`, matching $\delta(G[P_i]) \ge \lceil 3 n_i / 4 \rceil$ via `induce_degree_eq_card_filter` (L4693). Note: as in the paper, `3 * n ≤ 4 * δ` requires $n \ge 4$ to be satisfiable in a simple graph (at $n = 3$, $\delta \le 2$ gives $9 \le 8$, false), whereas `density_single_core_absorption` (`n + p ≤ 2 * δ`, L5886) is satisfiable already at $n = 3, p = 1$ (`K_3`).

2. **`CyclicBinaryCover.lean`:**
   - `BinaryDigraph` (L297): `E'`, `C'` disjoint, `out_card = 2` on `E'`, `out_sub ⊆ E' ∪ C'`, `out_loopless`, `out_disj` (exact encoding of in-degree $\le 1$ while permitting opposite arcs `x → y, y → x`).
   - `rooted_binary_tree_covers` (L262), `cyclic_binary_digraph_cover` (L2114), `BinaryDigraph.weak_component_dichotomy` (L2158), `cyclic_binary_parity_assembly` (L2960), and `cyclic_binary_endpoint_assembly` (L3171): Completely faithful; in particular `cyclic_binary_endpoint_assembly` certifies `p_uv.verts = pre ++ u :: v :: suf` with `(pre ++ [u]).IsChain G.Adj` and `(v :: suf).IsChain G.Adj`, proving `uv` is the sole potentially artificial edge.

3. **`StarFree.lean`:**
   - `IsStarFree G d` (L46): `∀ v I, (∀ x ∈ I, G.Adj v x) → G.IsIndepSet I → I.card < d`. Irreflexivity guarantees `v ∉ I`; `isStarFree_iff_no_starGraph_embedding` (L112) proves exact equivalence with `¬ Nonempty (starGraph d ↪g G)`.
   - `IsStarPlusIsolateFree G d` (L50): `¬ ∃ v w I, I.card = d ∧ (∀ x ∈ I, G.Adj v x) ∧ G.IsIndepSet I ∧ w ≠ v ∧ ¬ G.Adj w v ∧ ∀ x ∈ I, ¬ G.Adj w x`. Although `w ∉ I` and `v ∉ I` are not written redundantly, both follow automatically (`w ∈ I → G.Adj v w → G.Adj w v`, contradicting `¬ G.Adj w v`; `v ∈ I → G.Adj v v`, contradicting irreflexivity). Verified in Lean 4 during this audit via `isStarPlusIsolateFree_iff_no_embedding : IsStarPlusIsolateFree G d ↔ ¬ Nonempty (starPlusIsolateGraph d ↪g G)`.
   - `IsCoConnected` (`Gᶜ.Connected`, L56), `IsRHamiltonConnected` (L60), `graphJoin` (L64), `hypergraphLineGraph` (L84): Standard textbook definitions; `hypergraphLineGraph_isStarFree` (L368) certifies rank-$r$ hypergraph line graphs are $K_{1, r+1}$-free.

4. **`PathFree.lean`:**
   - `HasInducedPath` / `IsPathFree` (L47–53) and `HasInducedLinearForest` / `IsLinearForestFree` (L57–64): Exact induced embeddings of $P_h$ and $\bigsqcup_k P_{L[k]}$. `isPathFree_of_isLinearForestFree` (L110) embeds every linear forest $L$ into $P_{\sum L + |L| - 1}$.
   - `addMatching` (L213): `G ⊔ SimpleGraph.fromEdgeSet (Set.range (fun j => s((M j).1, (M j).2)))`, with `hM_ne` and `hM_disj` in `linearSingleCore_prescribedMatching` (L437) faithfully enforcing a matching of $r$ vertex-disjoint pairs (edges or non-edges).
   - `pathFreeThreshold` (L2685) and `pathFreeThreshold_six_six` (L2690): Proves `pathFreeThreshold 6 6 h = (6 * h + 2) * (h - 2) ^ 1726` for all $h \ge 4$.

5. **`ForkFree.lean`:**
   - `IsForkFree` (L42): All $\binom{5}{2} = 10$ pairs among `{c, a, b, u, z}` are constrained—4 edges (`ca, cb, cu, uz`, automatically distinct by looplessness) and 6 explicitly distinct non-edges (`ab, au, az, bu, bz, cz`). Verified in Lean 4 during this audit via `isForkFree_iff_no_fork_embedding : IsForkFree G ↔ ¬ Nonempty (ForkG ↪g G)`.
   - `IsClawFree` (L51): Exact induced $K_{1,3}$; proven equivalent to `IsStarFree G 3` in `AllTheorems.lean:40`.
   - `HasInducedPathLen` (L58): Definitionally identical (`Iff.rfl`) to `HasInducedPath`.
   - `IsModule` (L64) & `IsPrimeGraph` (L68): Exact textbook definitions (nonempty `M`, uniform adjacency to `Mᶜ`; prime iff every module has size `1` or equals `Finset.univ`).
   - `ModularPartition` (L672) & `joinClique` (L2136): Faithful; `joinCliqueEquivGraphJoin` (`AllTheorems.lean:52`) proves `joinClique H k ≃g graphJoin H ⊤`.
   - `DJMVPrimeForkFree` (L73): `structure ... : Prop` packaging DJMV (2021) Lemma 3.5 (prime fork-free with claw has a prime induced claw-containing subgraph of order $\le 7$) and Theorem 3.7 (every prime induced subgraph of $G - N_G[v]$ in a prime fork-free graph is claw-free). Passed strictly as an explicit hypothesis `(hDJMV : DJMVPrimeForkFree.{u})`. No small-graph edge case falsifies `DJMVPrimeForkFree`: for $|W| \le 4$, every prime graph is claw-free (since $|W| \le 3$ cannot contain a 4-vertex claw, and the unique 4-vertex prime graph is $P_4$), so both clauses hold on all $|W| \le 4$. An exhaustive Python enumeration over all labeled graphs on $n \in \{4, 5, 6\}$ vertices found:
     - $n = 4$: 12 prime, 12 prime fork-free, 0 with a claw, 0 violations of Clause 2.
     - $n = 5$: 192 prime, 192 prime fork-free, 0 with a claw, 0 violations of Clause 2.
     - $n = 6$: 10,800 prime, 6,840 prime fork-free, **1,980 with a claw** (smallest witness `H6` with edges `{03, 04, 05, 13, 15, 23, 24}`), **0 violations of Clause 2**.

6. **`AllTheorems.lean`:**
   - `FiveVertexForest` (L309) & `IsFiveVertexForestFree` (L315): Enumerates all **10** isomorphism classes of 5-vertex forests (`P5`, `P4_P1`, `P3_P2`, `P3_2P1`, `twoP2_P1`, `P2_3P1`, `fiveP1`, `K14`, `K13_P1`, `Fork`), independently cross-checked by exhaustive enumeration of all acyclic 5-vertex graphs (OEIS A005195(5) = 10).
   - `fiveVertexForestThreshold_eq_forkFreeCommonThreshold` (L350): Proves for all `1 ≤ c_conn` and all `d_conn` that `fiveVertexForestThreshold c_conn d_conn = forkFreeCommonThreshold c_conn d_conn`.
   - `forkFree_tough_{hamiltonian, hamiltonConnected, rHamiltonian, rHamiltonConnected}` and `allTenFiveVertexForests_tough_{hamiltonian, hamiltonConnected, rHamiltonian, rHamiltonConnected}` cleanly wire `StarFree`, `PathFree`, and `ForkFree` with `TConnectorPacker` and `DJMVPrimeForkFree` as explicit hypotheses.

### 5.2 Machine-Checked Non-Vacuity Witnesses (Lean 4 Verification)

An independent Lean 4 audit script (executed via `lake env lean --stdin` against compiled `BoundedTreeAlphaToughness`, exiting with code 0 and zero errors) formally proved:
- Exact embedding equivalences: `IsForkFree G ↔ ¬ Nonempty (ForkG ↪g G)` and `IsStarPlusIsolateFree G d ↔ ¬ Nonempty (starPlusIsolateGraph d ↪g G)`.
- `IsForkFree`: holds for `K_3`, `C_5`, `K_{1,3}`, `P_5`, `H6`; **fails** for `ForkG`.
- `IsClawFree`: holds for `K_3`, `C_5`, `P_5`; **fails** for `K_{1,3}`, `ForkG`, `H6`.
- `IsStarFree`: `IsStarFree K_3 3`, `IsStarFree K_{1,3} 4`; **fails** for `IsStarFree K_{1,3} 3` and `IsStarFree K_{1,4} 4`.
- `IsStarPlusIsolateFree`: holds for `K_{1,3}` (`d = 3`); **fails** for `K_{1,3} ∪ P_1` (`d = 3`).
- `IsPathFree` / `HasInducedPath`: `HasInducedPath P_5 5` holds, `IsPathFree C_5 5` holds.
- `IsFiveVertexForestFree`: `K_3` satisfies **all 10** constructors of `FiveVertexForest`, and **each** of the 10 constructors fails on its own concrete 5-vertex forest (`linForestGraph L` for the 7 linear forests, `K14`, `K13_P1`, `ForkG`).
- `IsPrimeGraph` & `DJMVPrimeForkFree`: `IsPrimeGraph P_4`, `IsPrimeGraph C_5`, `¬ IsPrimeGraph K_3`, `IsPrimeGraph H6 ∧ IsForkFree H6 ∧ ¬ IsClawFree H6`, and BOTH clauses of `DJMVPrimeForkFree` verified explicitly on `H6`.
- `IsCoConnected C_5`, `¬ IsCoConnected K_3`, `IsHamiltonCycleList K_3 [0, 1, 2]`, `CyclicContainsPath [0, 1, 2] [2, 0]`.

---

## 6. Paper-vs-Lean Comparison and Subtle Findings (For Section 8)

### 6.1 Exact Constant Comparison (at `c_conn = 6, d_conn = 6`)

| Theorem / Family | Paper Threshold (`paper/*.tex`) | Lean 4 Threshold (`c_conn = 6, d_conn = 6`) | Relationship |
|---|---|---|---|
| `K_{1, b+1}`-free + `h`-modulator (`starModThreshold`) | $f(b, h) = (18 A_b + 1)(w_b^* + 2h + 2) + h/2$ ($A_b = 2(2b-1)(4b+5)$, $w_b^* = 2304 b A_b$) | Identical (`starModThreshold 6 6 b h`; `b=2,h=0`: `504,993,530`; `b=3,h=0`: `3,596,803,562`) | **Exact match** |
| Rank-$r$ hypergraph line graph (`kaiserVrana_rankR_lineGraph_*`) | $\kappa \ge r f(r, 0) = O(r^6)$ | Identical (`≤ 18,000,000 r^6` certified by `kaiserVrana_rankR_lineGraph_hamiltonian_6_6`) | **Exact match** |
| `P_h`-free & linear forests (`pathFreeThreshold`) | $F(h) = (6h + 2)(h - 2)^{1726}$ ($h \ge 4$) | Identical (`pathFreeThreshold_six_six`) | **Exact match** |
| Linear single-core matching (`linearSingleCore_prescribedMatching`) | $\max\{2, 2q - 1\} + r$ | Identical | **Exact match** |
| Multipartite & dense core absorption (`MultipartiteAbsorption.lean`) | $2a_j - e_j \le n - p$; $\delta \ge \lceil(n+p)/2\rceil$; $\delta \ge \lceil 3n/4 \rceil$ | Identical (`closure_preserving_matching` even generalizes from matchings to arbitrary `M ⊆ E(H)`) | **Exact / stronger in Lean** |
| Clique join `A ∨ K_k`, `A` `K_{1,b+1}`-free (`cliqueJoinThreshold`) | $\Theta(b) = 4608 b B_b (14 B_b + 1) = O(b^7)$ ($B_b = (b+1)A_b$, $k = 7, M_7 = 288$) | `(20 * AStar b + 1) * wJoin 6 6 b = 3456 b A_b (20 A_b + 1) = O(b^5)$ (`M5Join 6 6 = 216`) | **Lean strictly tighter** (3.73× at $b=1$, 8.40× at $b=2$, 75.60× at $b=8$, $O(b^5)$ vs $O(b^7)$) |
| `(K_{1, d} ∪ P_1)`-free (`starPlusIsolateThreshold`) | $\Phi(d) = \Theta(d^2 - 1) = O(d^{14})$ ($d=3$: `51,506,800,680,960`) | `cliqueJoinThreshold 6 6 (d^2 - 1) = O(d^{10})` ($d=3$: `681,332,705,280`) | **Lean strictly tighter** (75.60× at $d=3$, $O(d^{10})$ vs $O(d^{14})$) |
| Fork-free & all 10 5-vertex forests (`AllTheorems.lean`) | $c = 7{,}066{,}994{,}688$, $cf = 1{,}540{,}604{,}841{,}984 \cdot 34^{1726}$, $C_{\mathrm{fork}} = 3{,}081{,}209{,}684{,}404 \cdot 34^{1726} + 14{,}133{,}989{,}377$ | $c_{\mathrm{Lean}} = 841{,}591{,}296$, $c_{\mathrm{Lean}} f = 183{,}466{,}902{,}528 \cdot 34^{1726}$, $C_{\mathrm{fork}}^{\mathrm{Lean}} = 366{,}933{,}805{,}492 \cdot 34^{1726} + 1{,}683{,}182{,}593$ | **Lean strictly tighter** (8.40× tighter) |
| Bounded `tree-α(G) ≤ b` (`MainTheorem.lean`, `Params.lean`) | $g(\beta) = 165{,}888{,}000 w^4 + 72 = O(\lceil\beta\rceil^{16})$, plus Hamilton-connectedness at $g(\beta)+1$ | `toughThreshold 6 6 b = O(b^{16})` (`qParam = 16`, `DParam = 100 w^2 + 100`); Hamiltonicity + `r`-Hamiltonicity + `inducedTree_chvatal_erdos_hamiltonian` | Same degree-16 exponent; slightly larger leading constant; `tree-α` HC & Cor. 1.2(2) not yet in `MainTheorem.lean` |

**Why Lean's `cliqueJoinThreshold` is strictly tighter than the paper's $\Theta(b)$:**
`StarFree.lean` reuses quadratic-connectivity block-partitioned reserves (`exists_block_partitioned_cds`, block size $A_b = 2(2b - 1)(4b + 5) = O(b^2)$) with $k = 5$ trees ($M_5 = 216$ at $c=d=6$, leaving $q' \ge 3$ trees after discarding $\le 2$ anchored trees, $D_0 = 18$, $\eta = 2$), giving $\Theta_{\mathrm{Lean}}(b) = (20 A_b + 1) \cdot 2b \cdot (8 M_5 A_b) = 3456 b A_b (20 A_b + 1) = O(b^5)$ and $\Phi_{\mathrm{Lean}}(d) = O(d^{10})$. By contrast, `paper/sec_stars_joins.tex` (Section 5.3, eq. `(eq:theta-params)`) uses the unpartitioned double reserve $B_b = (b + 1) A_b = O(b^3)$ with $k = 7$ ($M_7 = 288$), giving $O(b^7)$ and $O(d^{14})$. For every $b \ge 1$, $\Theta_{\mathrm{Lean}}(b) < \Theta_{\mathrm{paper}}(b)$, so the Lean theorems strictly imply the paper's stated bounds (via `IsTough.mono`).

### 6.2 Minor Non-Blocking Engineering & Documentation Notes

1. **Section 8 (`paper/sec_formalization.tex`) is stale:** It currently still reports the pre-extension figures (`27,853 lines across 14 modules`) and claims the 5/6 companion modules are not yet kernel-checked. It should be updated to reflect the full **54,945-line / 20-file** kernel-checked development (**51,092 lines** across 19 library files + **3,853 lines** in standalone `SubcubicTConnectors.lean`), explicitly noting the two external theorem hypotheses (`TConnectorPacker` and `DJMVPrimeForkFree`), the tighter $O(b^5) / O(d^{10})$ Lean thresholds in `StarFree.lean` and `AllTheorems.lean`, and the fact that Hamilton-connectedness for bounded `tree-α` (Theorem 1.1(2)) and Corollary 1.2(2) remain outside `MainTheorem.lean` (while Hamilton-connectedness and $r$-Hamilton-connectedness ARE formalized for star/modulator, clique-join, $(K_{1,d} \cup P_1)$-free, $P_h$-free, linear-forest-free, fork-free, and all ten 5-vertex forests).
2. **Duplicate symbol `BoundedTreeAlphaToughness.addEdge` between library and standalone module:** `MultipartiteAbsorption.lean:49` and standalone `SubcubicTConnectors.lean:143` both declare `def addEdge` in the `BoundedTreeAlphaToughness` namespace. While neither build imports the other (so both compile and pass axiom checks cleanly in isolation), importing both `BoundedTreeAlphaToughness` and `BoundedTreeAlphaToughness.SubcubicTConnectors` simultaneously fails with a duplicate declaration error. Renaming or marking one `private` / namespaced would allow simultaneous import if ever desired.
3. **Intra-core edge statement phrasing in `MultipartiteAbsorption.lean`:** Multi-core theorems (`sequential_multipartite_absorption`, `sequential_dense_core_absorption`, etc.) export `IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p` without an explicit extra conjunct stating that edges outside `𝒲` lie strictly in $\bigcup_i G[P_i]$, although the proof constructs `L` strictly from intra-core edges (and for $N = 1$ this holds automatically).
4. **Sharpness / witness propositions:** As expected for a formalization of the main positive theorems, the negative obstruction propositions in the paper (`prop:multipartite-sharpness`, `prop:domination-obstruction`, `prop:broom-column-witness`, `prop:broom-exterior-absorbers`, `prop:forest-column-witness`) and the conditional larger-broom transfer (`prop:conditional-broom`) are not formalized in Lean (though `ForkFree.lean` does formalize `forkFree_twoLayer_modular_partition` for general $h \ge 10$ at $d = 2$ and `modular_cluster_replacement_*` for general $h \ge 4$).

---

## 7. Final Verdict

**CERTIFIED.** Across all **20 `.lean` files** (**54,945 lines** total: **51,092** in the 19-file library + **3,853** in standalone `SubcubicTConnectors.lean`), there are **0 escape hatches**, **0 unexpected axioms** across all **4,102** declarations (and all **105** explicitly printed headline theorems), **20/20 fresh `.olean`s**, strictly explicit `Prop` parameterization of `TConnectorPacker` and `DJMVPrimeForkFree`, and machine-verified definition fidelity and non-vacuity on concrete small graphs.

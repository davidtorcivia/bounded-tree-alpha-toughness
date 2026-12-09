# Independent Hostile Lean 4 Verification Referee Report

**Project:** `BoundedTreeAlphaToughness` (`/Users/david/l2s/bounded-tree-alpha-toughness`)  
**Toolchain:** `leanprover/lean4:v4.33.1` (`commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, `autoImplicit = false`, `relaxedAutoImplicit = false`)  
**Scope Audited:** All 14 `.lean` files (27,853 lines total: root `BoundedTreeAlphaToughness.lean` + 13 modules in `BoundedTreeAlphaToughness/`), `lakefile.toml`, `.github/workflows/ci.yml`, `README.md`, and cross-audit against `paper/main.tex` (+ all included `.tex` sections).

---

## Overall Verdict: **CERTIFIED** *(with explicit scope & packaging notes)*

The Lean 4 formalization passes every adversarial verification test:

- **Zero escape hatches or linter overrides** across all 14 `.lean` files (27,853 lines): 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `implemented_by`, 0 `unsafe`, 0 `extern`, 0 `partial`, 0 `lcProof`, 0 `sorryAx`, 0 `maxHeartbeats`, 0 `set_option`, 0 `@[csimp]`, 0 `opaque`, 0 custom `macro`/`syntax`/`elab` declarations.
- **Strictly standard axioms only:** `#print axioms` on all 34 audited theorems across the full pipeline and `SubcubicTConnectors.lean` reports exclusively `[propext, Classical.choice, Quot.sound]`.
- **Independent fresh-kernel replay passed:**
  - `lake env leanchecker --fresh BoundedTreeAlphaToughness` → **exit code 0**, empty stdout/stderr.
  - `lake env leanchecker --fresh BoundedTreeAlphaToughness.SubcubicTConnectors` → **exit code 0**, empty stdout/stderr.
  - All 14 `.olean` artifacts are strictly newer than their corresponding `.lean` source files.
- **Mathematically faithful & non-vacuous:** Every public definition (`IsTough`, `IsKConnected`, `TreeDecomposition`, `HasTreeAlphaLe`, `MaxInducedTreeLe`, `IsRHamiltonian`, `IsHamiltonConnected`, `IsTConnector`, `TConnectorPacker`, `toughThreshold`) matches standard textbook definitions with zero quantifier flips, zero universe traps, zero `Nat` subtraction underflow under theorem hypotheses, and zero vacuous/contradictory hypotheses (confirmed by 10 live concrete Lean proofs including direct instantiations of all three top-level theorems in `MainTheorem.lean`).
- **One explicit external hypothesis (honestly parameterized, no `axiom`):** All three top-level theorems in `MainTheorem.lean` take `(hPack : TConnectorPacker c_conn d_conn)` (`1 ≤ c_conn`) as an explicit hypothesis rather than declaring a Lean `axiom`. At `c_conn = 6, d_conn = 6`, `TConnectorPacker 6 6` is genuinely implied by **DeVos–McDonald–Pivotto (*JCTB* 119, 2016, Theorem 1.6)**.
- **Honest scope gap vs. `paper/main.tex` (not a soundness bug, must be stated accurately):** Lean formalizes Hamiltonicity (Theorem 1.1(1)), `r`-Hamiltonicity (Corollary 1.3 part 1), and induced-tree Hamiltonicity (Corollary 1.4 part 1) with an explicit $O(b^{16})$ threshold `toughThreshold c_conn d_conn b`. It does **not** yet formalize Hamilton-connectedness at `g(β) + 1` (Theorem 1.1(2) and the Hamilton-connectedness halves of Corollaries 1.3–1.5) or the `(P_h, K_{1,d})`-free corollary (Corollary 1.5 / Lemma 7.1(2)).

---

## 1. File-by-File Inventory, Escape-Hatch Scan, and Kernel Verification

An automated parser stripping nested block comments (`/- ... -/`), line comments (`-- ...`), and string literals scanned all 14 `.lean` files for:
`\bsorry\b`, `\badmit\b`, `\baxiom\b`, `\bnative_decide\b`, `\bimplemented_by\b`, `\bunsafe\b`, `\bextern\b`, `\bpartial\b`, `\blcProof\b`, `\bsorryAx\b`, `\bmaxHeartbeats\b`, `\bset_option\b`, `\bcsimp\b`, `\bopaque\b`, `\bunsafeCast\b`, `\btrustCompiler\b`, `\blocal\s+instance\b`, `\bmacro\b`, `\bsyntax\b`, `\belab\b`, `\bnotation\b`.

| File | Lines | Imported in Root? | `.olean` Fresh? | Escape Hatches (Code) | `Classical.choose` Uses | Axioms Checked | `leanchecker --fresh` |
|---|---:|:---:|:---:|:---:|:---:|---|---|
| `BoundedTreeAlphaToughness.lean` | 12 | root | FRESH | 0 | 0 | (imports 12 modules) | **PASS (exit 0)** |
| `Defs.lean` | 214 | Yes | FRESH | 0 | 0 | standard | PASS (via root) |
| `Params.lean` | 550 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `ChvatalErdos.lean` | 1,157 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `CorePacking.lean` | 1,047 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `ReserveAndHall.lean` | 917 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `FractionalTrees.lean` | 2,138 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `SubcubicRounding.lean` | 5,041 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `ShortcutAndMatroid.lean` | 4,097 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `AlternatingComb.lean` | 2,797 | Yes | FRESH | 0 | 7 (all internal proofs) | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `FlexibleAbsorption.lean` | 3,363 | Yes | FRESH | 0 | 3 (all internal proofs) | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `Corollaries.lean` | 1,230 | Yes | FRESH | 0 | 4 (all internal proofs) | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `MainTheorem.lean` | 1,437 | Yes | FRESH | 0 | 0 | `[propext, Classical.choice, Quot.sound]` | PASS (via root) |
| `SubcubicTConnectors.lean` | 3,853 | **No** *(standalone)* | FRESH | 0 *(2 comment mentions)* | 32 (all internal proofs) | `[propext, Classical.choice, Quot.sound]` | **PASS (exit 0)** |
| **Total** | **27,853** | 12/13 modules | 14/14 FRESH | **0** | 46 (0 in public specs) | **Strictly standard** | **PASS (exit 0)** |

### Additional Mechanical Checks
- **Raw comment-inclusive hits:** Only 2 matches across all 27,853 lines, both harmless English prose in docstrings of `SubcubicTConnectors.lean` (L12: *"axiom-free Lean 4 theorems"*; L802: *"A partial packing of `k` disjoint forests"*).
- **Attributes & instances:** Only two legitimate instance declarations exist in the entire repository: `attribute [instance] TreeDecomposition.instFintype TreeDecomposition.instDecidableEq` (`Defs.lean:88`) and `noncomputable instance FracCorePath.instFintype` (`FractionalTrees.lean:1052`).
- **`Classical.choose` audit:** Zero occurrences in any public `def`/`structure`/`Prop` specification (`Defs.lean`, `Params.lean`, `SubcubicRounding.lean`, `MainTheorem.lean`). Every occurrence is inside proofs paired with `Classical.choose_spec`, fully kernel-checked.
- **Exact `#print axioms` log (all 34 theorems checked):**
  - `MainTheorem.lean`: `bounded_treeAlpha_tough_hamiltonian`, `bounded_treeAlpha_tough_rHamiltonian`, `inducedTree_chvatal_erdos_hamiltonian`
  - `Params.lean`: `toughThreshold_le_poly`, `toughThreshold_pos`
  - `Corollaries.lean`: `rHamiltonian_of_main`, `maxInducedTreeLe_isTough`, `maxInducedTreeLe_hasTreeAlphaLe`, `inducedTree_chvatal_erdos_of_main`
  - `ChvatalErdos.lean`: `isHamiltonian_of_complete`, `isHamiltonian_top`, `isHamiltonConnected_of_complete`, `isHamiltonConnected_top`, `chvatal_erdos_hamiltonian`, `chvatal_erdos_hamiltonConnected`
  - Intermediate pipeline milestones: `exists_core_packing`, `exists_core_packing_of_tough`, `exists_double_reserve`, `exists_hall_pools_disjoint_reserves`, `exists_fractional_core_tree_packing`, `subcubic_terminal_cut_rounding`, `singleton_block_tree_rounding`, `core_clone_preliminary_trees`, `stage1_routing_subgraph`, `stage2_select_two_trees_16`, `alternatingComb_master_reduction`, `flexible_absorption_hamiltonian`
  - `SubcubicTConnectors.lean`: `frank_kiraly_kriesell`, `tutte_nash_williams_multigraph`, `subcubic_even_tconnector_packing`, `subcubic_tconnector_of_even_subgraph`, `even_subgraph_of_tconnector_packing`, `subcubic_indep_nonterminals_tconnector_packing`, `subcubic_two_terminals_tconnector_packing`
  - **Result for every single one of the 34 theorems:** `depends on axioms: [propext, Classical.choice, Quot.sound]`.

---

## 2. Verbatim Top-Level Theorem Signatures (with Universe Levels)

Verified live via `set_option pp.universes true in #check`:

### `MainTheorem.lean`
```lean
theorem bounded_treeAlpha_tough_hamiltonian.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b)) :
    G.IsHamiltonian

theorem bounded_treeAlpha_tough_rHamiltonian.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b r c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b + (r : ℝ) / 2)) :
    IsRHamiltonian G r

theorem inducedTree_chvatal_erdos_hamiltonian.{u}
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t k c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (ht : 2 ≤ t)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hTree : MaxInducedTreeLe G t)
    (hConn : IsKConnected G k)
    (hk : ((t - 1 : ℕ) : ℝ) * toughThreshold c_conn d_conn (t.choose 2) ≤ (k : ℝ)) :
    G.IsHamiltonian
```

### `Params.lean`
```lean
theorem toughThreshold_le_poly (c_conn d_conn : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 1 ≤ b →
      toughThreshold c_conn d_conn b ≤ C * (b : ℝ) ^ 16
```

### `SubcubicRounding.lean` (External Black-Box Interface)
```lean
def IsTConnector {W : Type u} [Fintype W] (F : SimpleGraph W) (Z : Finset W) (H : SimpleGraph W) : Prop :=
  H ≤ F ∧
  (∀ z1 ∈ Z, ∀ z2 ∈ Z, H.Reachable z1 z2) ∧
  (∀ u : W, u ∉ Z → Even (letI := Classical.decRel H.Adj; H.degree u))

def TConnectorPacker (c_conn d_conn : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W), 2 ≤ Z.card →
    ∀ (k : ℕ), 1 ≤ k →
    (∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3) →
    (∀ S : Finset W, IsZSeparating Z S → c_conn * k + d_conn ≤ (cutEdges F S).card) →
    ∃ H : Fin k → SimpleGraph W,
      (∀ j, IsTConnector F Z (H j)) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet)
```

---

## 3. Faithfulness & Non-Vacuity Audit of All Public Definitions

### 3.1 `Defs.lean`
| Definition | Lean Formulation | Textbook / Paper Faithfulness | Edge Cases & Verdict |
|---|---|---|---|
| `deleteVerts G S` | `G.induce {v : V \| v ∉ S}` | Exact vertex-deleted induced subgraph $G - S$. | **PASS** |
| `numComponents H` | `Nat.card H.ConnectedComponent` | Since `[Fintype W]`, `H.ConnectedComponent` is a finite quotient (`Nat.card_eq_fintype_card`); equals $0$ on empty graphs, $1$ on connected nonempty graphs, and $c(H)$ in general. | **PASS** |
| `IsTough G τ` | `∀ S, 2 ≤ numComponents (deleteVerts G S) → τ * c(G - S) ≤ S.card` | Exact Chvátal (1973) toughness: complete graphs (and graphs on $\le 1$ vertex) have no cut with $c \ge 2$ and are vacuously $\tau$-tough ($\tau(K_n) = \infty$); disconnected graphs fail for all $\tau > 0$ at $S = \varnothing$; non-complete connected graphs satisfy $\tau \le |S|/c(G-S)$ with no division-by-zero issue. | **PASS** |
| `IsKConnected G k` | `k < Fintype.card V ∧ ∀ S, S.card < k → (deleteVerts G S).Connected` | Exact Diestel / Bondy–Murty vertex $k$-connectivity: $K_n$ is $k$-connected iff $k < n$, so $\kappa(K_n) = n - 1$; $K_1$ is $0$-connected and not $1$-connected. | **PASS** |
| `TreeDecomposition G` | Finite tree `(I : Type, T : SimpleGraph I)` (`T.IsTree`) + `bag : I → Finset V` satisfying `cover`, `edge_mem`, `running_intersection` | Exact Robertson–Seymour axioms (`T.IsTree` enforces `T.Connected`, hence `Nonempty I`, plus `T.IsAcyclic`; `running_intersection` enforces `(T.induce {i \| v ∈ bag i}).Connected`). Universe check: fixing `I : Type` with `[Fintype I]` loses **zero** generality for finite graphs `V : Type u` because every finite tree in any universe `Type v` is isomorphic to one on `Fin n : Type 0`. | **PASS** |
| `HasTreeAlphaLe G b` | `∃ D : TreeDecomposition G, ∀ i s, s ⊆ D.bag i → G.IsIndepSet s → s.card ≤ b` | Exact equivalence to $\exists D, \forall i, \alpha(G[\mathrm{bag}(i)]) \le b$; `indepNumLe_iff_indepNum_le` formally certifies equivalence with Mathlib's `SimpleGraph.indepNum ≤ b`. | **PASS** |
| `MaxInducedTreeLe G t` | `∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ t` | Exact textbook definition: `SimpleGraph.IsTree` requires `Connected` (hence `Nonempty S`) and `IsAcyclic`. | **PASS** |
| `IsHamiltonConnected G` | `∀ u v, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian` | Exact textbook definition: Mathlib's `p.IsHamiltonian` is `∀ x, List.count x p.support = 1`, i.e., a spanning simple path from `u` to `v`. | **PASS** |
| `IsRHamiltonian G r` | `∀ S : Finset V, S.card ≤ r → (deleteVerts G S).IsHamiltonian` | **Mathlib vacuity check:** Mathlib defines `G.IsHamiltonian` as `Fintype.card α ≠ 1 → ∃ a p, p.IsHamiltonianCycle`. In `bounded_treeAlpha_tough_hamiltonian` (`3 ≤ card V`) and `bounded_treeAlpha_tough_rHamiltonian` (`r + 3 ≤ card V`), every `deleteVerts G S` (`S.card ≤ r`) has `card ≥ 3 ≠ 1`, so `IsHamiltonian` unconditionally yields a genuine `Walk.IsHamiltonianCycle`. *(Standalone note: `IsRHamiltonian` itself does not embed `r + 3 ≤ card V`, so callers must supply `r + 3 ≤ card V`, as `bounded_treeAlpha_tough_rHamiltonian` does.)* | **PASS** |

### 3.2 `SubcubicRounding.lean`: `IsTConnector` and `TConnectorPacker 6 6` vs. DeVos–McDonald–Pivotto (2016)
- **`cutEdges F S` and `IsZSeparating Z S`:** `crosses S s(u, v)` holds iff `(u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)`, and `cutEdges F S` filters `F.edgeFinset` by `crosses S`. Since `F` is a simple graph, `(cutEdges F S).card` counts $|\delta_F(S)|$ exactly. `IsZSeparating Z S` is `(S ∩ Z).Nonempty ∧ (Sᶜ ∩ Z).Nonempty`, exact.
- **Soundness of instantiating `TConnectorPacker 6 6` from DMP (*JCTB* 119, 2016, Theorem 1.6):**
  - DMP Theorem 1.6 proves: for every finite graph $F$, terminal set $Z \subseteq V(F)$, and integer $k \ge 1$, if $|\delta_F(S)| \ge 6k + 6$ for every $Z$-separating cut $S$, then $F$ contains $k$ pairwise edge-disjoint $Z$-connectors (subgraphs transformable into a connected graph on vertex set $Z$ by repeatedly splitting off pairs of edges at nonterminals).
  - Every DMP $Z$-connector $H \subseteq F$ (extended to vertex set $W$ by isolated vertices) satisfies:
    1. `H ≤ F` (subgraph of simple graph $F$),
    2. `∀ u ∉ Z, Even (H.degree u)` (every nonterminal is eliminated by splitting off *pairs* of incident edges, and unused vertices have degree $0$),
    3. `∀ z1 ∈ Z, ∀ z2 ∈ Z, H.Reachable z1 z2` (every walk in the lifted connected graph on $Z$ unlifts back to a walk in $H$, since each split-off edge $xy$ corresponds to a length-$2$ path $x - u - y$ in $H$).
  - Furthermore, `TConnectorPacker 6 6` adds the extra hypothesis `∀ u ∉ Z, F.degree u ≤ 3` (and restricts to simple graphs `F` with `2 ≤ Z.card`), making `TConnectorPacker 6 6` strictly *weaker* than full DMP Theorem 1.6—and therefore **100% faithfully implied by DMP Theorem 1.6**. (Conversely, on subcubic-nonterminal graphs, `Even (H.degree u)` and `H.degree u ≤ 3` force `H.degree u ∈ {0, 2}`, making `IsTConnector` mathematically equivalent to DMP's definition once components disjoint from `Z` are discarded, which `SubcubicRounding.lean` proves internally.)
- **Universe check:** `TConnectorPacker : ℕ → ℕ → Prop` quantifies `W : Type`, and `TConnectorPacker.apply` lifts it cleanly to any finite `W : Type u` via `Fintype.equivFin W`. Zero universe traps.

### 3.3 `Params.lean`: `Nat` Subtraction & Polynomial Bound Audit
- Every `Nat` subtraction in `Params.lean`:
  - `BParam b`: `2 * b - 1` — strictly $\ge 1$ whenever `1 ≤ b` (enforced by all theorems; zero underflow).
  - `aParam c_conn d_conn b`: `(8 * MKParam + mParam - 1) / mParam` — since `mParam = ... + 1 ≥ 1`, `8 * MKParam + mParam ≥ 1` unconditionally (zero underflow), accurately computing $\lceil 8 M_K / m \rceil$.
  - `toughThreshold c_conn d_conn b`: `wParam - 1` inside `max (4 * MKParam) (wParam - 1 + BParam * wParam * DParam)` — since `wParam = 2 * b * mParam ≥ 2` for `1 ≤ b`, zero underflow.
- Exact evaluation at `(c_conn, d_conn, b) = (6, 6, 1)` (confirmed via both Lean `#eval` and Python):
  - `s = 12`, `B = 156`, `q = 16`, `M_q = 612`, `m = 133,660,801`, `w = 267,321,602`,
  - `D = 7,146,083,889,584,640,500` ($\approx 7.15 \times 10^{18}$),
  - `J = 23,091,569,637,448,223,859,984` ($\approx 2.31 \times 10^{22}$),
  - `K = 5,280,457,400,684,498,894,054,757,509,018,790,654,905,088` ($\approx 5.28 \times 10^{42}$),
  - `M_K = 190,096,466,424,641,960,185,971,270,324,676,463,576,583,204` ($\approx 1.90 \times 10^{44}$),
  - `toughThreshold 6 6 1 = 4 * M_K = 760,385,865,698,567,840,743,885,081,298,705,854,306,332,816` ($\approx 7.60 \times 10^{44}$, strictly positive; the Hall branch is $\approx 2.98 \times 10^{29}$).
- `toughThreshold_le_poly` formally proves `∃ C ≥ 0, ∀ b ≥ 1, toughThreshold c_conn d_conn b ≤ C * (b : ℝ) ^ 16`.

### 3.4 Live Non-Vacuity Test Suite (Executed in `lake env lean --stdin`)
All 10 concrete tests compiled with **exit code 0** and **zero `sorry`**:
1. `IsTough (⊤ : SimpleGraph (Fin 3)) τ` (for arbitrary `τ : ℝ`) and `HasTreeAlphaLe (⊤ : SimpleGraph (Fin 3)) 1`.
2. Direct instantiation of `bounded_treeAlpha_tough_hamiltonian` on `K_3` given `(hPack : TConnectorPacker 6 6)`.
3. Direct instantiation of `bounded_treeAlpha_tough_rHamiltonian` on `K_3` (`r = 0`) given `(hPack : TConnectorPacker 6 6)`.
4. Direct instantiation of `inducedTree_chvatal_erdos_hamiltonian` on `K_n` (`t = 2`, `n = max 3 (k + 1)` with `k ≥ toughThreshold 6 6 1`) given `(hPack : TConnectorPacker 6 6)`.
5. `¬ P3.IsHamiltonian` and `¬ IsTough P3 1` for the 3-vertex path $P_3$ (ruling out vacuous Hamiltonicity or toughness predicates).
6. `numComponents (⊥ : SimpleGraph (Fin 3)) = 3`.
7. `IsTough C4 1` **and** `¬ IsTough C4 (3 / 2)` for the non-complete 4-cycle $C_4$ (exact textbook toughness $\tau(C_4) = 1$).
8. `IsTConnector (⊤ : SimpleGraph (Fin 3)) {0, 1} (path 0-2-1)`.
9. `IsKConnected (⊤ : SimpleGraph (Fin 3)) 2` **and** `¬ IsKConnected (⊤ : SimpleGraph (Fin 3)) 3`.
10. `MaxInducedTreeLe (⊤ : SimpleGraph (Fin n)) 2` for every $n$.

---

## 4. Honest Scope Comparison: `paper/main.tex` vs. Lean 4 Formalization

This table is safe to quote verbatim in `paper/main.tex` and `README.md` with 100% integrity:

| Result / Component | Status in `paper/main.tex` | Status in Lean 4 (`BoundedTreeAlphaToughness`) | Exact Notes / Differences |
|---|---|---|---|
| **Theorem 1.1(1): Hamiltonicity** at $O(b^{16})$-toughness for $\treealpha(G) \le b$ | Proved for real $\beta \ge 1$ with $g(\lceil \beta \rceil) = 165{,}888{,}000 w^4 + 72$ ($g(1) \approx 9.24 \times 10^{35}$) | **Proved** (`bounded_treeAlpha_tough_hamiltonian` + `toughThreshold_le_poly`) for `b : ℕ` (`1 ≤ b`), parameterized by `(hPack : TConnectorPacker c_conn d_conn)` | Lean uses a slightly looser explicit $O(b^{16})$ constant hierarchy (`q = 16`, `s = 2(2b+4)`, exterior load `4/τ`, giving `toughThreshold 6 6 1 ≈ 7.60 × 10^{44}`). Integer `b` is equivalent to real `β ≥ 1` on nonempty graphs via `b = ⌊β⌋`. |
| **Theorem 1.1(2): Hamilton-connectedness** at $g(\beta) + 1$ | Proved (via external-anchor Hall pools $c_u, c_v$, deleting $\le 2$ of $7$ trees in Stage 2, compulsory $u$-$v$ path $P_{uv}^*$) | **Not formalized** | `Defs.lean` defines `IsHamiltonConnected` and `ChvatalErdos.lean` proves `chvatal_erdos_hamiltonConnected`, but `MainTheorem.lean` only proves Hamiltonicity. |
| **Corollary 1.3: $r$-Hamiltonicity** (part 1) | Proved at $g(\beta) + r/2$ for $|V| \ge r + 3$ | **Proved** (`bounded_treeAlpha_tough_rHamiltonian`) | Exact match (parameterized by `TConnectorPacker c_conn d_conn`). |
| **Corollary 1.3: $r$-Hamilton-connectedness** (part 2) | Proved at $g(\beta) + r/2 + 1$ | **Not formalized** | Depends on Theorem 1.1(2). |
| **Corollary 1.4: Bounded induced-tree Hamiltonicity** (part 1) | Proved at $\kappa(G) \ge (t - 1) g(\binom{t}{2})$ ($t \ge 2$) | **Proved** (`inducedTree_chvatal_erdos_hamiltonian`, `maxInducedTreeLe_isTough`, `maxInducedTreeLe_hasTreeAlphaLe`) | Exact match (parameterized by `TConnectorPacker c_conn d_conn`). |
| **Corollary 1.4: Bounded induced-tree Hamilton-connectedness** (part 2) | Proved at $\kappa(G) \ge (t - 1)(g(\binom{t}{2}) + 1)$ | **Not formalized** | Depends on Theorem 1.1(2). |
| **Corollary 1.5 & Lemma 7.1(2): $(P_h, K_{1,d})$-free graphs** | Proved ($\treealpha(G) \le (d - 1)(h - 2)$, $\tau \ge \kappa/(d - 1)$, Hamiltonicity & Hamilton-connectedness) | **Not formalized** | Not yet in `Corollaries.lean` or `MainTheorem.lean`. |
| **Remark 1.2 & §7.2: Real polynomial $P(\beta)$ & $\treealpha$ lower bound** | Proved ($P(\beta) \le g(1)\beta^{16}$, contrapositive lower bound, $K_{m_0, \dots, m_0}$ sharpness) | Partially proved (`toughThreshold_le_poly` proves $O(b^{16})$ for `1 ≤ b`) | Real-variable wrapper and multipartite example not formalized. |
| **Chvátal–Erdős (1972)** (both Hamiltonicity & Hamilton-connectedness) | Proved self-containedly (Lemma 2.3) | **Fully proved** (`ChvatalErdos.lean`) | Unconditional, standard axioms only. |
| **Hall's Marriage Theorem (1935)** | Cited as black box | **Fully discharged via Mathlib** (`ReserveAndHall.lean`) | Unconditional. |
| **Farkas's Lemma** | Cited as black box | **Fully proved from scratch** (`FractionalTrees.lean`, Fourier–Motzkin) | Unconditional. |
| **$k$-fold Graphic Matroid Union (Edmonds 1970)** | Proved self-containedly via generic incidence matrix (Lemma 5.3) | **Fully proved from scratch** (`ShortcutAndMatroid.lean`, rank-function matroid union + augmenting paths) | Unconditional. |
| **DeVos–McDonald–Pivotto (2016, Theorem 1.6)** | Cited as black box ($6k + 6$ $T$-connector packing) | **Explicit hypothesis** `(hPack : TConnectorPacker c_conn d_conn)` | Sole external theorem not proved in Lean; no `axiom` declared. |
| **Standalone `SubcubicTConnectors.lean`** | Not in paper (Section 7.2 Open Problem 3 notes subcubic $T$-connectors) | **Fully proved** (`frank_kiraly_kriesell`, `tutte_nash_williams_multigraph`, `subcubic_even_tconnector_packing`, `subcubic_tconnector_of_even_subgraph`, `even_subgraph_of_tconnector_packing`, `subcubic_indep_nonterminals_tconnector_packing`, `subcubic_two_terminals_tconnector_packing`) | Proves Frank–Király–Kriesell, Tutte–Nash-Williams, Menger (`|Z| = 2`), even-nonterminal (`2k`), and independent-nonterminal (`3k`) subcubic cases unconditionally; does **not** yet discharge the general degree-3 adjacent-nonterminal case needed for `TConnectorPacker 6 6`. |

---

## 5. Non-Blocking Polish & Packaging Recommendations

Zero soundness issues exist in any `.lean` file. The following polish items are recommended before public release or manuscript citation:

1. **Document exact Lean scope in `README.md` (and any paper remark):** Explicitly state that:
   - `MainTheorem.lean` verifies Hamiltonicity, `r`-Hamiltonicity, and induced-tree Hamiltonicity parameterized by the explicit hypothesis `TConnectorPacker c_conn d_conn` (discharged mathematically by DeVos–McDonald–Pivotto, *JCTB* 2016, Theorem 1.6 at `c_conn = 6, d_conn = 6`);
   - Hamilton-connectedness (Theorem 1.1(2)) and the `(P_h, K_{1,d})`-free corollary (Corollary 1.5) are proved in `paper/main.tex` and not yet formalized in Lean 4;
   - Lean's `toughThreshold 6 6 b` is an explicit $O(b^{16})$ polynomial (`toughThreshold_le_poly`) with looser constants than the paper's `g(b)`.
2. **Include `SubcubicTConnectors` in CI axiom + `leanchecker` steps (`.github/workflows/ci.yml`):** Currently CI builds `BoundedTreeAlphaToughness.SubcubicTConnectors` (line 59) but only runs `#print axioms` and `lake env leanchecker --fresh` on `BoundedTreeAlphaToughness` (lines 65–88). Extending CI to check axioms and run `leanchecker --fresh` on `BoundedTreeAlphaToughness.SubcubicTConnectors` as well (or importing it from `BoundedTreeAlphaToughness.lean`, optionally proving equivalence between `IsTConnectorSubcubic`/`cutCard` and `IsTConnector`/`(cutEdges F S).card`) keeps CI coverage 100% uniform.
3. **Harden the CI escape-hatch regex (`.github/workflows/ci.yml`, lines 25–43):** Add `set_option`, `maxHeartbeats`, and `csimp` to `bad`, and replace the boolean `in_block` flag with a nesting-depth counter for Lean's nested `/- ... -/` block comments.

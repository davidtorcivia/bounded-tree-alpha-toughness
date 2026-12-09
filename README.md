# Hamiltonian Cycles in Tough Graphs of Bounded Tree-Independence Number

**Author:** David Torcivia *(with full AI assistance from Gemini, Codex, and Claude)*

## Main Result

For every real number $\beta \ge 1$, there exists an explicit polynomial threshold $g(\beta) = O(\lceil\beta\rceil^{16})$ such that every $g(\beta)$-tough graph $G$ on at least $3$ vertices with tree-independence number $\operatorname{tree\text{-}\alpha}(G) \le \beta$ is **Hamiltonian**, and every $(g(\beta) + 1)$-tough such graph is **Hamilton-connected**. As immediate corollaries:
- Every $(g(\beta) + r/2)$-tough graph on at least $r + 3$ vertices with $\operatorname{tree\text{-}\alpha}(G) \le \beta$ is **$r$-Hamiltonian** (and $r$-Hamilton-connected at $+1$).
- Every graph on at least $3$ vertices with maximum induced-tree order $t(G) \le t$ ($t \ge 2$) is Hamiltonian whenever $\kappa(G) \ge (t - 1)\,g(\binom{t}{2})$ (and Hamilton-connected at $+1$).
- Every $(P_h, K_{1,d})$-free graph on at least $3$ vertices ($h \ge 3, d \ge 2$) is Hamiltonian whenever $\tau(G) \ge g((d - 1)(h - 2))$ or $\kappa(G) \ge (d - 1)\,g((d - 1)(h - 2))$.

This establishes Chvátal's Toughness Conjecture across every fixed level of the bounded tree-independence hierarchy—extending the chordal toughness theorem ($\beta = 1$) to arbitrary $\beta \ge 1$.

## Lean 4 Formalization Status

The Hamiltonicity proof is formally verified end to end in **Lean 4 (`leanprover/lean4:v4.33.1` + Mathlib)** across **14 modules (27,853 lines)** with **zero `sorry`, zero `admit`, zero custom `axiom`s, zero compiler/kernel escape hatches, and zero warnings**:

| Theorem | Module | Axioms |
|---|---|---|
| `bounded_treeAlpha_tough_hamiltonian` | `BoundedTreeAlphaToughness/MainTheorem.lean` | `[propext, Classical.choice, Quot.sound]` |
| `bounded_treeAlpha_tough_rHamiltonian` | `BoundedTreeAlphaToughness/MainTheorem.lean` | `[propext, Classical.choice, Quot.sound]` |
| `inducedTree_chvatal_erdos_hamiltonian` | `BoundedTreeAlphaToughness/MainTheorem.lean` | `[propext, Classical.choice, Quot.sound]` |
| `toughThreshold_le_poly` ($O(b^{16})$) | `BoundedTreeAlphaToughness/Params.lean` | `[propext, Classical.choice, Quot.sound]` |

### Explicit Hypothesis & Scope Transparency
- **Single external published theorem as an explicit hypothesis (not an `axiom`):** `bounded_treeAlpha_tough_hamiltonian` takes `(hPack : TConnectorPacker c_conn d_conn)` (`1 ≤ c_conn`) explicitly as a theorem parameter. Instantiating `(c_conn, d_conn) = (6, 6)` corresponds to the subcubic specialization of DeVos, McDonald, and Pivotto (*J. Combin. Theory Ser. B* 119, 2016, Theorem 1.6).
- **Self-contained formalizations included:** Chvátal–Erdős (`ChvatalErdos.lean`, both Hamiltonicity and Hamilton-connectedness), bag-contained core packing & exterior treewidth (`CorePacking.lean`), double CDS reserves & Hall pools (`ReserveAndHall.lean`), Farkas's lemma via Fourier–Motzkin + Kruskal ball-growing fractional core-tree packing (`FractionalTrees.lean`), subcubic terminal-cut laminar rounding + sequential trimming + core cloning (`SubcubicRounding.lean`), bounded-treewidth path shortcutting + Edmonds matroid union + iterative basis rounding + two-stage selection (`ShortcutAndMatroid.lean`), arbitrary-depth alternating-comb parity toggle (`AlternatingComb.lean`), flexible core absorption (`FlexibleAbsorption.lean`), and the Gyárfás $\binom{t}{2}$ bound + corollaries (`Corollaries.lean`).
- **Companion subcubic $T$-connector module (`SubcubicTConnectors.lean`, 3,853 lines):** Independently proves Frank–Király–Kriesell (2003), Tutte–Nash-Williams (1961), Menger's two-terminal packing ($|Z| = 2$), even-nonterminal ($2k$) and independent-nonterminal ($3k$) subcubic $T$-connector packing, and the exact reduction to finding a $2k$-edge-connected even-nonterminal subgraph.
- **Paper-only results (not yet in Lean 4):** Hamilton-connectedness at $g(\beta) + 1$ (Theorem 1.1(2)) and the $(P_h, K_{1,d})$-free corollary (Corollary 1.4). The Lean threshold `toughThreshold` also uses looser explicit $O(b^{16})$ constants than the paper's $g(\beta)$.

### Independent Audit Reports
- `audit/PAPER_REFEREE_REPORT.md` — Line-by-line hostile JCTB referee audit of the manuscript (0 critical findings; all major, minor, and polish items resolved and recompiled into `paper/main.pdf`).
- `audit/LEAN_REFEREE_REPORT.md` — Independent hostile Lean 4 audit verifying escape-hatch freedom, textbook definition faithfulness, 10 concrete non-vacuity checks, `#print axioms`, and `lake env leanchecker --fresh`.

## Repository Layout

- `paper/main.tex` & `paper/main.pdf` — Self-contained 32-page LaTeX manuscript and compiled PDF (plus modular section files and verified `paper/references.bib`).
- `BoundedTreeAlphaToughness/` — Complete Lean 4 formalization (`Defs`, `Params`, `ChvatalErdos`, `CorePacking`, `ReserveAndHall`, `FractionalTrees`, `SubcubicRounding`, `ShortcutAndMatroid`, `AlternatingComb`, `FlexibleAbsorption`, `Corollaries`, `MainTheorem`, `SubcubicTConnectors`).
- `audit/` — Independent paper and Lean 4 referee reports.
- `.github/workflows/ci.yml` — Clean-checkout CI verifying escape-hatch freedom, `lake build`, `#print axioms`, `lake env leanchecker --fresh`, and `tectonic` PDF compilation.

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

This proof, manuscript, and Lean 4 formalization were developed by David Torcivia with full AI assistance from Gemini, Codex, and Claude across proof discovery, simplification, referee auditing, writing, and formal verification.

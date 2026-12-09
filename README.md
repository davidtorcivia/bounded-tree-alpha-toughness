# Hamiltonian Cycles in Tough Graphs of Bounded Tree-Independence Number

**Author:** David Torcivia *(with full AI assistance from Gemini, Codex, and Claude)*

## Acknowledgments

This proof, paper, and Lean 4 formalization were developed by David Torcivia with extensive AI assistance from Gemini, Codex, and Claude across proof discovery, simplification, referee auditing, writing, and formal verification.

## Main Result

For every real number $\beta \ge 1$, there exists an explicit polynomial threshold $g(\beta)$ such that every $g(\beta)$-tough graph $G$ on at least $3$ vertices with tree-independence number $\operatorname{tree\text{-}\alpha}(G) \le \beta$ is **Hamiltonian**. As immediate consequences, $(g(\beta) + r/2)$-tough graphs on at least $r + 3$ vertices with $\operatorname{tree\text{-}\alpha}(G) \le \beta$ are $r$-Hamiltonian, and graphs with largest induced tree order $t(G) \le t$ are Hamiltonian whenever $\kappa(G) \ge (t - 1)\,g(\binom{t}{2})$.

This proves Chvátal's Toughness Conjecture across the entire bounded tree-independence hierarchy—generalizing the chordal toughness theorem ($\beta = 1$) to arbitrary $\beta \ge 1$, and capturing $(P_h, K_{1,d})$-free graphs, bounded induced-tree graphs, and geometric intersection classes of bounded tree-independence number.

## Repository Layout

- `paper/main.tex` / `paper/main.pdf`: Complete, self-contained LaTeX manuscript and compiled PDF.
- `BoundedTreeAlphaToughness/`: Lean 4 formalization (`leanprover/lean4:v4.33.1` + Mathlib).
- `audit/`: Independent referee audit reports for the paper and Lean 4 formalization.

## Building

- **Paper:** `tectonic paper/main.tex`
- **Lean 4:** `lake exe cache get && lake build`

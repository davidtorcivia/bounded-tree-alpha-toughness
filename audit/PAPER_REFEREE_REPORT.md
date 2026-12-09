# Independent JCTB Referee Report

**Manuscript:** *Hamiltonian Cycles in Tough Graphs of Bounded Tree-Independence Number* (David Torcivia, 32 pp.)  
**Files Audited (line-by-line):** `main.tex`, `sec_cores_and_hall.tex`, `sec_rounding.tex`, `sec_shortcut_matroid.tex`, `sec_comb_and_absorption.tex`, `sec_corollaries.tex`, `references.bib` (plus compiled bibliography verification on `main.pdf`).

---

## Overall Verdict: **MINOR REVISION**

This is a remarkable and substantially complete paper establishing Chvátal's toughness conjecture—together with a $+1$ upgrade to Hamilton-connectedness and $r$-Hamiltonicity—at every fixed level of the tree-independence hierarchy, with an explicit polynomial threshold $g(\beta) = O(\lceil \beta \rceil^{16})$.

A hostile, line-by-line verification of the entire proof—including symbolic and exact-rational numerical verification of the parameter hierarchy and inequalities `(I1)–(I12)` for $b \in \{1, 2, 3, 5, 10, 100\}$, stress-testing of every edge case ($N = 0, 1$; $E = \varnothing$; $|V(G)| = 3$; complete $H = G - \{u,v\}$; $u v \in E(G)$ vs. $uv \notin E(G)$; $r_{\mathrm{live}} \in \{0, 1, \ge 2\}$; $d^*(v) = 0$ and $\tilde{\mu}(v) = 0$; revisiting cores in shortest paths; root-top ties; parallel paths across trees; odd/even alternating combs; single-loop absorption; disconnected graphs in Gyárfás pivot-peeling), and verification of all 23 citations—**found zero critical mathematical gaps**. The core proof architecture is sound.

However, the audit uncovered **five MAJOR issues** (hypothesis mismatches in invoking Theorem 4.2 and Proposition 2.1, an omitted self-loop/isolated-vertex case in Theorem 4.2 Step 3, a live symbol collision in Corollary 4.3, and a BibTeX style bug that strips all arXiv IDs from the rendered PDF) plus **twelve MINOR precision/editorial items** and **three concrete polish recommendations** (real-polynomial refinement + explicit $\treealpha$ lower bound, self-contained 8-line matroid-union proof, and prose tightening from 32 pages toward ~20–24 pages). All five major items have surgical 1–3 line fixes.

---

## Section-by-Section Verification Summary

| Component | Audit Result | Notes |
|---|---|---|
| Parameter chain `(2.1)` & Table 1 `(I1)–(I12)` | **PASS** | Exact rational verification passed for $b \in \{1,2,3,5,10,100\}$; $g(1) \approx 9.244 \times 10^{35}$; $t_1 + t_2 < 3/4$ and $t_3 < 4/25$ in `(I11)` hold strictly for all $b \ge 1$. Minor label/reduction nits in `(I5)`, `(I11)`. |
| Intro claim on BBV $(9/4-\varepsilon)$ at $\treealpha = 2$ | **PASS** | Independently verified: the 8-vertex BBV gadget $L$ (a $C_4$ with a triangle on each edge, yielding a triangular prism plus two triangles in $L + uv$) gives $\treealpha(G(L,u,v,\ell,m)) = 2$ with $\tau = (\ell + 4m)/(2m + 1) \to 9/4$. |
| Sec. 2 (Core Packing, Double Reserve, Hall Pools) | **PASS with M2** | Core packing ($|B_u| \le (2b-1)m-(b-1) \le w-1$), double-reserve repair degree ($B - 2 < m$), and Hall pools ($E=\varnothing$ and anchor variants) are completely airtight. Prop. 2.1 needs its `t > 0` / `t - r/2` scope fixed (M2). |
| Sec. 3 (Universal Fractional Packing, Thm. 3.1) | **PASS** | Farkas duality signs, core-revisiting paths, Kruskal finite step-function integral, empty/live ball dichotomy ($r_{\mathrm{live}} \in \{0,1,\ge 2\}$, $c(t)=1$, $\tilde{\mu}(v)=0$, $d^*(v)=0$), and the $2/\tau$ exterior / $8/m$ core loads are 100% rigorous. |
| Sec. 4 (Subcubic Rounding, $T$-Connector Lifting, Cloning) | **PASS with M3, M4** | Lemma 4.1 (uncrossing for both $(A\cap B)\cap Z \ne \varnothing$ and $= \varnothing$, $R_C \le 0$ zeroing, laminar basis, token counting including $R_X - 1/3 \ge 2/3 \implies |A| \ge 3$) is airtight. Step 3 of Thm. 4.2 needs single-terminal cycles/isolated nonterminals noted (M3); Cor. 4.3 has an $a, w$ collision (M4). |
| Sec. 5 (Shortcutting, Matroid Rounding, Two-Stage Selection) | **PASS with M1** | Loop-erasure preserves core endpoints; root-top orientation handles $\topnode(T_P)=\topnode(U_x)$ cleanly without exceeding out-degree $2(w-1)$; Lemma 5.2 contraction and dropped-row excess $u_{r^*} + 2\Delta$ are exact; multiplicity handling in $\tilde{y}_Q$ is exact. Invoking Thm. 4.2 on $H$ needs $H_0 = (C \cup V(H), E(H))$ (M1). |
| Sec. 6 (Alternating Comb, Flexible Absorption, Thm. 1.1) | **PASS** | `COVER_0/COVER_1`, $\ell=1$/odd/even alternating combs, single-loop $N=1$ absorption, and Hamilton-connectedness at $g(\beta)+1$ ($|V(G)|=3$, complete $H$, $N=1$ with $E_H=\varnothing$ or $\ne\varnothing$, $uv \in E(G)$ vs. $\notin E(G)$, disjoint roots $c_u, c_v$, $q' \ge 5$ trees) are 100% airtight. |
| Sec. 7 & `references.bib` | **PASS with M2, M5** | Gyárfás pivot-peeling proof (disconnected graphs, $t \ge 2$, $h \ge 3, d \ge 2$, $m=1$) is airtight; $\kappa(G) = O(t^{33})$ is exact; all 23 citations are cited and accurate in content, but `plain.bst` strips arXiv IDs from `@misc` entries (M5). |

---

## CRITICAL Findings (Must Fix — Mathematical Gaps / Wrong Inequalities)

**None.** No critical mathematical errors were found.

---

## MAJOR Findings (Should Fix — Hypothesis Mismatches, Omitted Cases, Symbol Collisions, Bibliography Bugs)

### M1. Hypothesis mismatch when applying Theorem 4.2 inside $H$ (`sec_shortcut_matroid.tex`, lines 128, 174, 191)
* **Issue:** At line 174, $H := \bigcup_{P \in Z_1} P \subseteq G$ is defined as the union of the paths in $Z_1$. Consequently, $V(H)$ need not contain all of $P_1, \dots, P_N$, and for some $i \in [N]$ the intersection $R_i \cap V(H)$ may even be **empty** (if no path in $Z_1$ visits $R_i$). Yet line 191 invokes Theorem 4.2 (`thm:singleton-block-rounding`) "strictly inside the subgraph $H$ with $k = q = 7$ and blocks $\mathcal{B}_i$", whereas Theorem 4.2 (`sec_rounding.tex`, line 116) explicitly requires $P_1, \dots, P_N \subseteq V(H_0)$ and requires each $\mathcal{B}_i$ to partition $P_i$ into **nonempty** blocks. Similarly, Theorem 5.3's statement (line 128) does not explicitly state that each $R_i$ is nonempty.
* **Exact Fix:**
  1. In `sec_shortcut_matroid.tex`, line 128, write `nonempty reserves $R_i \subseteq P_i$ ($|R_i| \le B$)`.
  2. At line 174 (or line 191), define the auxiliary graph $H_0 := \bigl(C \cup V(H),\, E(H)\bigr)$ (obtained from $H$ by adding $C \setminus V(H)$ as isolated vertices) and apply Theorem 4.2 to $H_0$ with cores $P_1, \dots, P_N$ and blocks $\mathcal{B}_i$. Observe in one clause that because every vertex in $C \setminus V(H)$ is isolated in $H_0$ and every core-to-core path has length at least $1$, the resulting trees $T_1, \dots, T_7$ lie strictly inside $H$ ($V(T_1 \cup \dots \cup T_7) \subseteq V(H)$), so property~(a) still transfers immediately.

### M2. Scope mismatch in Proposition 2.1 vs. its invocation in Lemma 7.1 (`sec_cores_and_hall.tex`, lines 23–38; `sec_corollaries.tex`, lines 11–20)
* **Issue:** Proposition 2.1 (`prop:toughness-basic`, `sec_cores_and_hall.tex` line 24) globally assumes `Let $G$ be a $t$-tough graph with $t > 0$`, which excludes disconnected graphs ($\tau(G) = 0$). However, Lemma 7.1 (`sec_corollaries.tex` lines 12 & 20) assumes only `Let $G$ be a finite nonempty graph` (explicitly allowing disconnected graphs on line 22) and invokes Proposition 2.1(3) directly. In addition, Proposition 2.1(2) states that $G - R$ is `$(t - r/2)$-tough` for *every* integer $r \ge 0$, even though $t$-toughness is only defined for real numbers $\ge 0$ (`sec_cores_and_hall.tex`, line 19).
* **Exact Fix:** Restate Proposition 2.1 without the global hypothesis $t > 0$:
  - `Let $G$ be a graph.`
  - `(1) If $G$ is non-complete, then $\delta(G) \ge \kappa(G) \ge 2\tau(G)$.` (In the proof: if $G$ is disconnected, $\kappa(G) = \tau(G) = 0$ and the inequality holds; if $G$ is connected and non-complete, proceed as written.)
  - `(2) For every integer $r \ge 0$ and every $R \subseteq V(G)$ with $|R| \le r$, if $G$ is $t$-tough ($t \ge 0$), then $G - R$ is $\max\{0, t - r/2\}$-tough` (equivalently, $\tau(G - R) \ge \max\{0, \tau(G) - r/2\}$).
  - `(3) If $G$ is $K_{1, d}$-free for an integer $d \ge 2$, then $\tau(G) \ge \kappa(G)/(d - 1)$.` (The existing proof already works verbatim even when $G$ is disconnected, where $\kappa(G) = 0$.)

### M3. Omitted single-terminal cycles and isolated nonterminals in Theorem 4.2 Step 3 (`sec_rounding.tex`, line 155)
* **Issue:** In Step 3 of Theorem 4.2 (`sec_rounding.tex`, line 155), after discarding connected components of $H_j$ disjoint from $Z$, the proof states: *"Thus the unique way to lift pairs of edges at nonterminals decomposes $H'_j$ into pairwise nonterminal-disjoint simple paths between vertices of $Z$, whose shortcut multigraph $M_j$ on $Z$ is connected by definition of a $Z$-connector."* In fact, a maximal trail in $H'_j$ whose internal vertices lie in $U$ can start and end at the **same** terminal $z_a \in Z$, forming a closed cycle through $z_a$ (which lifts to a self-loop at $z_a$ in $M_j$) rather than a simple path between distinct vertices of $Z$. (Also, components disjoint from $Z$ may be isolated degree-$0$ nonterminals as well as nonterminal cycles.) Since a spanning tree $T'_j$ of $M_j$ never selects self-loops, every tree edge $e = z_a z_b \in E(T'_j)$ ($a \ne b$) is indeed represented by a simple $z_a$-$z_b$ path $Q_e$; the statement just needs to acknowledge these loops cleanly.
* **Exact Fix:** On line 155 of `sec_rounding.tex`, change:
  - `(eliminating isolated nonterminal cycles, if any)` $\to$ `(eliminating isolated nonterminals and nonterminal cycles, if any)`;
  - `into pairwise nonterminal-disjoint simple paths between vertices of $Z$` $\to$ `into pairwise nonterminal-disjoint simple paths between distinct vertices of $Z$ together with possibly cycles meeting $Z$ at a single vertex (which become self-loops in $M_j$ and are discarded upon choosing a spanning tree $T'_j$ of $M_j$)`.

### M4. Live symbol collisions ($a$ and $w$) in Corollary 4.3 (`sec_rounding.tex`, line 185)
* **Issue:** Line 185 reads: *"For each path $P \in \mathcal{P}(G)$ with core endpoints $u \in P_a$ and $w \in P_b$ ($a \ne b$), distribute weight $\tilde{y}_P / a^2$ onto each of the $a^2$ cloned paths joining $u^{(r)}$ to $w^{(s)}$ ($r, s \in [a]$)."* Within a single sentence, $a$ denotes both a core index ($P_a$) and the clone multiplicity ($a = \lceil 8M_K/m \rceil$, appearing in $a^2$ and $[a]$), while $w$ denotes both a vertex ($w \in P_b$) and the global parameter $w = 2bm$.
* **Exact Fix:** Replace line 185's core indices and vertex names by `u \in P_i` and `v \in P_j` ($i \ne j$), joining `u^{(r)}` to `v^{(s)}` ($r, s \in [a]$).

### M5. `\bibliographystyle{plain}` silently omits all arXiv identifiers in the compiled PDF (`main.tex`, line 132; `references.bib`, lines 78–85, 136–143, 194–201)
* **Issue:** Standard `plain.bst` ignores the non-standard BibTeX fields `eprint`, `archivePrefix`, and `primaryClass`. Direct inspection of the compiled `main.pdf` confirms that `arXiv:2402.11222`, `arXiv:2608.10193`, and `arXiv:2611.12519` are completely absent from the rendered References section, leaving `DallardEtAl2024IV`, `Huang2026`, and `Shan2026` with no venue or preprint identifier.
* **Exact Fix:** Add `howpublished = {arXiv:2402.11222 [math.CO]}` (and similarly `arXiv:2608.10193 [math.CO]` and `arXiv:2611.12519 [math.CO]`)—or `note = {Preprint, arXiv:...}`—to those three `@misc` entries in `references.bib` (or switch to an eprint-aware style).

---

## MINOR Findings (Polish — Precision, Notation, and Exposition)

1. **Multigraph ground set notation for $k$-fold graphic matroid union (`main.tex` line 108; `sec_shortcut_matroid.tex` lines 122, 159, 194):** Writing $M_{\mathrm{graphic}}(K_N)^{\vee k}$ "on a finite indexed collection $S$" is mildly imprecise because $E(K_N)$ is simple whereas distinct indexed paths in $S$ may connect the same pair of cores $\{a(P), b(P)\}$ (forming parallel edges). Define the multigraph $G_S := ([N], S)$ and write $M(G_S)^{\vee k}$.
2. **Sign of $\Delta$ when $S = \varnothing$ in Lemma 5.2 (`sec_shortcut_matroid.tex`, lines 64 & 86):** Line 64 defines $\Delta$ only by $\sum_{r \in R} A_{r,e} \le \Delta$ for all $e \in S$; if $S = \varnothing$, $\Delta$ could vacuously be negative, breaking $u_r \le u_r + 2\Delta$ at line 86. State `for some $\Delta \ge 0$`.
3. **Nonempty hypothesis & length-$0$ $Q$ in Lemma 2.3 (`sec_cores_and_hall.tex`, lines 53, 59, 61):** Write `Every nonempty graph $H$...` so $s := \alpha(H) \ge 1$ is indisputable, and note `(of length $0$ if $y_1 = y_2$)` when taking a $y_1$-$y_2$ path $Q$ in $K$.
4. **Empty exterior $E = \varnothing$ in treewidth bound (`sec_cores_and_hall.tex`, lines 13 & 130):** Line 13 defines $\tw(G)$ only for nonempty graphs, whereas Lemma 2.4(3) writes $\tw(G[E]) \le w - 2$ without excluding $E = \varnothing$. Clarify `(when $E \ne \varnothing$)` or note the convention $\tw(\varnothing) = -1$.
5. **Reverse deletion order in Lemma 2.2 (`sec_cores_and_hall.tex`, line 47):** Clarify `(listing vertices in reverse deletion order)` when stating that repeated deletion produces $v_1, \dots, v_n$ with each $v_j$ having $\le w - 1$ neighbors in $\{v_1, \dots, v_{j-1}\}$.
6. **Table 1 minor refinements (`sec_cores_and_hall.tex`, lines 106 & 112):**
   - In `(I5)`, the citation `Where used` lists `Theorem 3.1`, whereas `(I5)` ($g(\beta) \ge m$) is actually invoked in `Corollary 4.3` (`sec_rounding.tex`, line 183) to trigger the parenthetical bound $8/m$ of Theorem 3.1. Change to `Corollary~\ref{cor:core-clones} (via Theorem~\ref{thm:fractional-packing})`.
   - In `(I11)`, `864/1250` is correct ($= 0.6912$) but unreduced; simplify to `432/625`.
7. **Shortest-path length in Lemma 2.5 (`sec_cores_and_hall.tex`, line 158):** A shortest path from $S_k$ to $V(H) \setminus N_H[S_k]$ has length *exactly* $2$ (not just "at least $2$"), since any vertex at distance $2$ from $S_k$ already lies in $V(H) \setminus N_H[S_k]$.
8. **Set-neighborhood notation in Lemma 2.7 (`sec_cores_and_hall.tex`, lines 197 & 224):** Explicitly define $N_{\vec{D}}^{\pm}(I) := \bigcup_{x \in I} N_{\vec{D}}^{\pm}(x)$ and note that independence of $I$ implies $N_G(I) = N_{\vec{D}}^+(I) \cup N_{\vec{D}}^-(I)$, making $|N_{\vec{D}}^+(I)| \ge |N_G(I)| - |N_{\vec{D}}^-(I)|$ immediately transparent.
9. **Indexing clarity in Theorem 4.2 Step 4 (`sec_rounding.tex`, line 160):** Write `let $e = e_r = z_a z_b$ be the $r$-th original edge of $T'_j$ (which remains in $T^{(r-1)}$)` so the reader immediately sees why edges $e_{r+1}, \dots, e_{N-1}$ persist across replacements.
10. **Local symbol reuse across sections:**
    - `sec_shortcut_matroid.tex` lines 43 & 50: $P_1, \dots, P_p$ denote shortcutted paths, visually clashing with cores $P_1, \dots, P_N$; rename to $Q_1, \dots, Q_p$ (with original paths $Q_{j,\mathrm{orig}}$).
    - `sec_comb_and_absorption.tex` lines 165 & 175: $U_1, \dots, U_q$ reuses the global parameter $q = 7$; rename to $U_1, \dots, U_t$.
    - `sec_corollaries.tex` line 24: node depth $m$ reuses the global core-connectivity parameter $m$; rename to $k$ or $\ell$.
11. **Graph-vs.-set subtraction in Lemma 7.1 (`sec_corollaries.tex`, lines 22 & 26):** Write $G[C_u \setminus Y_u]$ (or $G[C_u] - Y_u$) instead of $C_u - Y_u$, since $C_u$ is a vertex subset rather than a graph.
12. **"No splitting-off" phrasing (`main.tex`, line 108):** Immediately after citing DeVos–McDonald–Pivotto [10, Theorem 1.6] (whose own proof relies on splitting-off, and whose definition on line 106 mentions splitting pairs of edges), line 108 says *"uses ... no splitting-off"*. Soften to *"no direct splitting-off arguments (beyond invoking [10, Theorem 1.6] as a black box)"*.

---

## High-Value Editorial & Mathematical Polish Recommendations

### P1. Genuine real polynomial $P(\beta)$ and explicit quantitative $\treealpha$ lower bound
Currently `g(\beta)` in Theorem 1.1 is a step function of $\lceil \beta \rceil$. Adding a crisp 3-line remark right after Theorem 1.1 noticeably strengthens the presentation:
- Because $\treealpha(G) \in \mathbb{Z}_{\ge 1}$, the hypothesis $\treealpha(G) \le \beta$ is equivalent to $\treealpha(G) \le \lfloor \beta \rfloor \le \beta$. Since the real polynomial
  $$P(x) := 165{,}888{,}000\, w(x)^4 + 72, \qquad w(x) := 240{,}000\, x(2x-1)(2x+2)(4x+5),$$
  is strictly increasing on $[1, \infty)$, we have $g(\lfloor \beta \rfloor) = P(\lfloor \beta \rfloor) \le P(\beta)$; hence the ceiling in Theorem 1.1 can be dropped completely to give a genuine degree-$16$ polynomial threshold $P(\beta)$ in the real variable $\beta \ge 1$.
- Furthermore, the exact identity
  $$36 x^3 - (2x - 1)(2x + 2)(4x + 5) = 20x^3 - 28x^2 - 2x + 10 = (x - 1)(20x^2 - 8x - 10) \ge 0 \qquad (\forall x \ge 1),$$
  verified immediately since $20x^2 - 8x - 10 \ge 2 > 0$ for all $x \ge 1$ (positive root $\approx 0.935 < 1$), implies $w(x) \le w(1)x^4$ and hence $P(x) \le g(1) x^{16}$ for all $x \ge 1$. Contrapositively, **every $T$-tough non-Hamiltonian graph $G$ on at least $3$ vertices satisfies the explicit quantitative lower bound**
  $$\treealpha(G) \;>\; \left(\frac{T}{g(1)}\right)^{1/16}.$$
  (Note: $|V(G)| \ge 3$ ensures $\treealpha(G) \ge 1$, so $x = \treealpha(G) \ge 1$ holds unconditionally.)

### P2. Replace the Edmonds (1970) matroid-union citation with an 8-line self-contained proof
In `sec_shortcut_matroid.tex` (lines 121–123), instead of invoking Edmonds's matroid union theorem [12] as a fifth external black box, consider including the following elementary 8-line linear-algebra verification for any finite multigraph $G_S = ([N], S)$:
- Let $b_e \in \mathbb{Q}^N$ be the signed incidence vector of $e \in S$ (one $+1$, one $-1$), introduce algebraically independent indeterminates $\{t_{e, i} : e \in S,\, i \in [k]\}$ over $\mathbb{Q}$, and form the $kN \times |S|$ matrix $M$ over $\mathbb{Q}(t_{e, i})$ whose $e$-th column stacks $t_{e,1} b_e, \dots, t_{e,k} b_e$ vertically.
- A subset $I \subseteq S$ is linearly independent in $M$ iff $I$ partitions into $k$ forests on $[N]$:
  - ($\Leftarrow$) If $I = F_1 \sqcup \dots \sqcup F_k$ is a partition into $k$ forests, specializing $t_{e,i} = \mathbf{1}_{e \in F_i}$ produces a block-diagonal matrix whose blocks $\{b_e : e \in F_i\}$ each have linearly independent columns.
  - ($\Rightarrow$) Conversely, if $A$ is a nonsingular $|I| \times |I|$ submatrix of $M$ with row-block subsets $R_1, \dots, R_k$ ($\sum_i |R_i| = |I|$), generalized Laplace expansion across the $k$ row blocks writes $\det(A) = \sum_{I = I_1 \sqcup \dots \sqcup I_k,\, |I_i| = |R_i|} \pm \prod_{i=1}^k \det(A[R_i, I_i]) \ne 0$, so some partition has $\det(A[R_i, I_i]) \ne 0$ for every $i$, forcing each $I_i$ to be a forest.
- Thus $k$-forest-partitionable subsets form a linear matroid on $S$ (handling parallel edges automatically and cutting external dependencies from five down to four: Chvátal–Erdős, Hall, Farkas, and DeVos–McDonald–Pivotto).

### P3. Tightening the 32-page draft toward crisp ~20–24-page JCTB prose
The proofs themselves are well-paced, but the 32-page length has noticeable structural redundancy that can be trimmed by ~6–10 pages without losing a single line of rigor:
1. **Compress the Introduction's 6-bullet Proof Roadmap (`main.tex`, lines 110–124, ~800 words):** It currently recites nearly every internal parameter (`m = 120,000 B`, `s = 4b + 4`, `2b + 2`, `L = 2w`, `q = 7`, `q' >= 5`, `a = ceil(8 M_K/m)`, `2b + 1 >= 2b`) and duplicates the opening overview paragraph of each subsequent section. Distill the roadmap into 2–3 tight conceptual paragraphs (~250 words) without internal constants, and remove the redundant overview paragraphs at `sec_cores_and_hall.tex` lines 120 & 240, `sec_rounding.tex` line 3, `sec_shortcut_matroid.tex` line 3, and `sec_comb_and_absorption.tex` line 3.
2. **Eliminate repeated numerical trivia:** The remark `$g(1) \approx 9.2 \times 10^{35}$` and "chosen for algebraic transparency rather than tightness" appears **three times** (`main.tex` line 73, `sec_cores_and_hall.tex` line 90, `sec_corollaries.tex` line 42). State it once in Section 1 (or Section 2.2) and cross-reference.
3. **Avoid restating parameter formulas inline:** Once `(2.1)` and Table 1 are stated in Section 2.2, avoid repeating definitions like `$m = 120{,}000\,B$`, `$L = 2w$`, `$M_7 = 288$`, and `$a := \lceil 8M_K / m \rceil$` inside later theorem statements and proofs.
4. **Optional textbook condensation:** Lemma 2.3 (Chvátal–Erdős Hamilton-connectedness) is completely standard (e.g., Diestel) and can be cited directly if aiming strictly for $\le 20$ pages, whereas Lemma 2.2 (short and directly yields the acyclic orientation $\vec{D}_H$) and Lemma 7.1 (unifies $(P_h, K_{1,d})$-free and bounded induced-tree order) are worth keeping self-contained.
5. **Break up dense 15-line proof paragraphs:** In particular, `sec_rounding.tex` lines 67 & 160 and `sec_cores_and_hall.tex` line 329 read more cleanly when split into two short paragraphs or displayed claims, with zero net page cost once the roadmap/intros are trimmed.

# JCTB Targeted Referee Audit: Fork-Free Section and Manuscript Revisions

**Manuscript:** *Core Routing, Absorption, and Hamilton Cycles in Tough Graphs* (49 pages)  
**Target Files Audited:** `paper/sec_fork_free.tex`, `paper/main.tex`, `paper/sec_absorption.tex` (§3.2), `paper/sec_paths_boundary.tex` (§6.3 + reconciled prose), `paper/references.bib` (cross-checked against `sec_routing.tex`, `sec_stars_joins.tex`, `sec_formalization.tex`, `main.log`, `main.blg`)  
**Overall Recommendation:** **Accept after Minor Revisions** (1 Major error in a post-proposition remark, 3 Minor issues, 6 Polish items; **0 Critical** errors in any theorem, lemma, or proof)

---

## Executive Summary

I conducted a line-by-line adversarial verification of all newly added and revised material, stress-testing every theorem, lemma, proposition, edge case, numerical calculation, cross-reference, and bibliographic entry.

**Bottom line:** Every newly proved theorem, lemma, corollary, and proposition—specifically the prime fork-free dichotomy (Theorem 7.4), the two-layer modular decomposition (Theorem 7.9), both ordinary and endpoint-aware path-cover cluster compression lemmas (Lemmas 7.10–7.11), Theorem 1.7 and Corollary 1.8, the co-connected bull witness (Proposition 7.12), the local $B_{3, d}$ closure and conditional transfer (Proposition 7.13), the linear single-core matching-extension theorem (Lemma 3.10 and Theorem 3.11), and the forest-exterior shortest-path column obstruction (Proposition 6.6)—is **mathematically sound**. All explicit numerical constants (`c = \Theta(2)`, `f = F(36)`, `cf`, `C_{\mathrm{fork}}`, `C_{\mathrm{fork}} + 1`, `f(2, 0)`, `f(3, 0)`, `\Phi(3)`, `F(5)–F(9)`, `g(1)`) are **exact**. All 118 labels, cross-references, and 41 citations resolve with zero LaTeX/BibTeX warnings.

However, the audit uncovered **1 MAJOR** mathematical error in a commentary remark (claiming $\treealpha(G) = 2$ for the forest-exterior witness of Proposition 6.6 when the true exact value is $\treealpha(G) = 3$) and **3 MINOR** defects (an outdated "best prior toughness" entry for $5P_1$ in Table 1 missing Bigalke–Jung 1979, an unquantified free variable $M$ in Proposition 6.6's statement, and a missing "of order at least $3$" qualifier in the Introduction's summary of Theorem 3.11), plus **6 POLISH** items.

---

## Summary of Findings by Severity

| Severity | Count | Summary |
|---|---:|---|
| **CRITICAL** | 0 | None found. All main proofs and reductions are sound. |
| **MAJOR** | 1 | **[MJ1]** False equality `$\treealpha(G) = 2$` for Proposition 6.6's witness (`sec_paths_boundary.tex:147`); exact value is `$\treealpha(G) = 3$`. |
| **MINOR** | 3 | **[MN1]** Table 1 Row 7 (`$5P_1$`) cites $2$ (Chvátal–Erdős 1972) instead of $> 4/3$ / $3/2$ via Bigalke–Jung (1979), inconsistent with Row 6 (`main.tex:187–188`); **[MN2]** Unquantified free variable $M$ in Proposition 6.6 (`sec_paths_boundary.tex:117, 119`); **[MN3]** Missing "of order at least $3$" in prose summary of Theorem 3.11 (`main.tex:154`). |
| **POLISH** | 6 | **[P1]** Abstract opening `$+1$` phrasing vs. $cf$ / $2(c+1)(f+1)$ (`main.tex:46`); **[P2]** Mild visual overloading of scalar $c$ and component operator $c(\cdot)$ / $c_i$ (`sec_fork_free.tex:138, 151–173, 177–237`); **[P3]** Explicit `$z + \sum c_i \ge 1$` step in Lemma 7.10 (`sec_fork_free.tex:165`); **[P4]** Bull vertices $a_0, b_0$ vs. clique vertices $a_0', b_0'$ (`sec_fork_free.tex:261, 269`); **[P5]** Eyeball check of published SIAM numbering of DJMV Lemma 3.5 / Theorem 3.7 (`main.tex:207`, `sec_fork_free.tex:41`); **[P6]** Crisp attribution of the $j \ge 3$ anticomplete case in Lemma 7.2 (`sec_fork_free.tex:36`). |

---

## CRITICAL Findings

*None.* No proof-breaking gaps, invalid reductions, unhandled edge cases, or arithmetic errors were found.

---

## MAJOR Findings

### [MJ1] False Tree-Independence Equality `$\treealpha(G) = 2$` in Post-Proposition Commentary
- **Location:** `paper/sec_paths_boundary.tex:147`
- **Issue:** Immediately following Proposition~\ref{prop:forest-column-witness}, line 147 asserts:
  > *"In Proposition~\ref{prop:forest-column-witness}, the exterior $G[E]$ has treewidth $1$ and $G$ itself has $\treealpha(G) = 2$, so Theorem~\ref{thm:tree-alpha} still handles $G$ at sufficiently high toughness..."*

  The claim $\treealpha(G) = 2$ is **mathematically false** for every admissible choice of parameters ($T \ge 1$, $\ell \ge 2$, $L \ge 1$, $b = \max\{3T, \ell + 2\} \ge 4$). The true exact value is **$\treealpha(G) = 3$**:
  - **Upper bound ($\treealpha(G) \le 3$):** Taking a width-$1$ tree decomposition of the forest $G[E]$ (every bag an edge or vertex of $G[E]$) and adding $C_A \cup C_B$ to every bag yields a valid tree decomposition of $G$ in which every bag is covered by three cliques ($C_A$, $C_B$, and an edge of $G[E]$), so $\alpha \le 3$.
  - **Lower bound ($\treealpha(G) \ge 3$):** Suppose for contradiction that $G$ admits a tree decomposition $(\mathcal{T}, \{X_t\})$ with $\alpha(G[X_t]) \le 2$ for every $t \in V(\mathcal{T})$. Pick $a \in C_A$ and $b_0 \in C_B$, with induced subtrees $\mathcal{T}_a, \mathcal{T}_{b_0} \subseteq \mathcal{T}$:
    1. *If $U := \mathcal{T}_a \cap \mathcal{T}_{b_0} \ne \varnothing$:* Since $r_1^A, r_1^B$ are non-adjacent to both $a$ and $b_0$, both $\mathcal{T}_{r_1^A}$ and $\mathcal{T}_{r_1^B}$ are disjoint from $U$ (else a bag would contain an independent triple). Because $r_1^A r_1^B \in E(G)$, $\mathcal{T}_{r_1^A} \cup \mathcal{T}_{r_1^B}$ lies inside a single component $K$ of $\mathcal{T} - U$. Let $t_u t_k$ be the unique edge joining $t_u \in U$ to $t_k \in K$. Since $t_k \notin U$, assume by symmetry that $b_0 \notin X_{t_k}$, so $b_0$ appears in no bag of $K$. Each of the $b \ge 4$ disjoint, pairwise anticomplete subtrees of $T_1^B - r_1^B$ connects a neighbor of $r_1^B$ (in $K$) to a leaf adjacent to $b_0$ (outside $K$), forcing $X_{t_u} \cap X_{t_k}$ to contain a vertex from every such subtree; together with $a \in X_{t_u}$ (anticomplete to $T_1^B$), $X_{t_u}$ contains an independent set of size $b + 1 \ge 5$, contradiction.
    2. *If $\mathcal{T}_a \cap \mathcal{T}_{b_0} = \varnothing$:* Let $P_{\mathrm{dec}} = (t_0, \dots, t_m)$ ($m \ge 1$) be the unique path in $\mathcal{T}$ with $t_0 \in \mathcal{T}_a$, $t_m \in \mathcal{T}_{b_0}$, and interior outside $\mathcal{T}_a \cup \mathcal{T}_{b_0}$. For each $i \in \{1, 2\}$ (since $2T \ge 2$), we must have $\mathcal{T}_{r_i^A} \cap \mathcal{T}_a \ne \varnothing$—otherwise the separator bag on the path between $\mathcal{T}_a$ and $\mathcal{T}_{r_i^A}$ meets all $b \ge 4$ pairwise anticomplete subtrees of $T_i^A - r_i^A$, yielding an independent set of size $b \ge 4$—and symmetrically $\mathcal{T}_{r_i^B} \cap \mathcal{T}_{b_0} \ne \varnothing$. Since $r_i^A r_i^B \in E(G)$, the connected subtree $\mathcal{T}_{r_i^A} \cup \mathcal{T}_{r_i^B}$ meets both $\mathcal{T}_a$ and $\mathcal{T}_{b_0}$, hence contains $P_{\mathrm{dec}}$ and in particular $t_0$. Thus $X_{t_0}$ contains $a$, some $x_1 \in \{r_1^A, r_1^B\}$, and some $x_2 \in \{r_2^A, r_2^B\}$, forming an independent set of size $3$, contradiction.
  - *(Computational check: exact subset-DP on the 14-vertex induced subgraph with $2$ trees and $2$ leaves per side at $L = 1$ independently confirms $\treealpha = 3$.)*
- **Impact & Fix:** No theorem or proposition is affected (the qualitative point that $\treealpha(G)$ is an absolute constant, so Theorem~\ref{thm:tree-alpha} still applies to $G$ at high toughness, remains valid). Replace `$\treealpha(G) = 2$` with `$\treealpha(G) = 3$` (or `$\treealpha(G) \le 3$`, noting the 3-clique bag cover $C_A \cup C_B \cup e$).

---

## MINOR Findings

### [MN1] Outdated "Best Prior Toughness" Entry for $5P_1$ (and Non-Sharp Threshold for $P_2 \cup 3P_1$) in Table 1
- **Location:** `paper/main.tex:187–188` (Table~\ref{tab:five-vertex-forests})
- **Issue:** Row 7 (`$5P_1$`, line 188) lists `$2$~\cite{ChvatalErdos1972} ($\alpha \le 4$)` as the best prior toughness bound. However, **Bigalke and Jung (1979)** (*Über hamiltonsche Kreise und unabhängige Ecken in Graphen*, *Monatsh. Math.* 88, 195–210) proved that every $1$-tough $3$-connected graph with $\alpha(G) \le \kappa(G) + 1$ is Hamiltonian or isomorphic to the Petersen graph. Since the Petersen graph has $\alpha = 4$ and $\tau = 4/3$, every $5P_1$-free ($\alpha \le 4$) graph on at least $3$ vertices with **$\tau(G) > 4/3$** (in particular, every **$3/2$-tough** $5P_1$-free graph) satisfies $\kappa(G) \ge 2\tau(G) > 8/3 \implies \kappa(G) \ge 3$, $\alpha(G) \le 4 \le \kappa(G) + 1$, is $1$-tough, and is not the Petersen graph, hence is Hamiltonian.
  - This discrepancy is especially conspicuous because Row 6 (`$P_2 \cup 3P_1$`, line 187) already derives `$3/2$~\cite{OtaSanka2024}` by the exact same $\kappa \ge 2\tau$ + non-Petersen reduction from Ota–Sanka's theorem ($1$-tough, $k$-connected, $\delta \ge \frac{3(k-1)}{2}$ implies Hamiltonian or Petersen)—which at $k = 3$ likewise yields the sharper sharp bound $\tau > 4/3$ (since the Petersen graph is also $(P_2 \cup 3P_1)$-free with $\tau = 4/3$).
- **Fix:** Add Bigalke–Jung (1979) to `references.bib` and update Row 7 (`$5P_1$`) to `$> 4/3$ (e.g., $3/2$, Bigalke--Jung 1979; $2$ via~\cite{ChvatalErdos1972})` (and optionally write `$> 4/3$ (in particular $3/2$)~\cite{OtaSanka2024}` in Row 6 for full precision and consistency).

### [MN2] Unquantified Free Variable $M$ in the Statement of Proposition 6.6
- **Location:** `paper/sec_paths_boundary.tex:117, 119` (`prop:forest-column-witness`)
- **Issue:** The statement introduces $T, \ell, L, b$ and then asserts *"There exists a graph $G$ with two disjoint clique cores $C_A, C_B$ of order $M$ ... (1) $\tau(G) = T$, and $C_A, C_B$ form a maximal packing of $M$-cliques"*, leaving $M$ completely unquantified. In the proof (line 126), $M$ can be chosen as any integer $M \ge \max\{T(|E| + 1), \ell |E|\}$ (hence arbitrarily large, in particular $M \ge m_0 = 1728$).
- **Fix:** Quantify $M$ explicitly in the statement, e.g., *"and let $M$ be any sufficiently large integer (depending on $T, \ell, L$)"* (or *"there exists an integer $M_0(T, \ell, L)$ such that for every $M \ge M_0$, there exists a graph $G$..."*).

### [MN3] Missing Order Lower Bound in Prose Summary of Theorem 3.11
- **Location:** `paper/main.tex:154`
- **Issue:** Line 154 summarizes Theorem~\ref{thm:linear-single-core} as *"whenever a single $2$-tough complete multipartite core leaves a $q$-colorable exterior, toughness $\max\{2, 2q - 1\} + r$ suffices to extend any matching of $r$ vertex pairs (even non-edges) to a Hamilton cycle."* Because $\tau(K_1) = \tau(K_2) = \infty \ge 2$, a "$2$-tough complete multipartite core" formally includes $K_1$ and $K_2$, whereas Theorem~\ref{thm:linear-single-core} (`sec_absorption.tex:138`) explicitly requires $|C| \ge 3$ (necessary when $E = \varnothing$).
- **Fix:** Change *"a single $2$-tough complete multipartite core"* to *"a single $2$-tough complete multipartite core of order at least $3$"*.

---

## POLISH Suggestions

1. **[P1] Abstract opening `$+1$` phrasing (`main.tex:46`):** The first sentence claims *"together with $+1$ upgrades to Hamilton-connectedness and $+r/2$ extensions to $r$-Hamiltonicity---across four broad families of graphs."* For Theorems 1.1, 1.3, and 1.5, Hamilton-connectedness genuinely adds $+1$ to the Hamiltonicity threshold; for fork-free graphs (Theorem 1.7), the proved thresholds are $cf$ (Hamiltonicity) and $2(c + 1)(f + 1)$ (Hamilton-connectedness), packaged into a $+1$ pair only by inflating the uniform constant to $C_{\mathrm{fork}} := 2(c + 1)(f + 1) - 1$. Although the same abstract transparently states both $cf$ and $2(c + 1)(f + 1)$ later in the paragraph, adjusting the opening phrase to *"together with Hamilton-connectedness upgrades ($+1$ in the first three families) and $+r/2$ extensions..."* prevents any impression of overstatement.
2. **[P2] Mild visual collision between scalar $c := \Theta(b)$ and component operator $c(\cdot)$ / $c_i$ (`sec_fork_free.tex:138, 151–173, 177–237`):** Expressions like `$|W_i| < c \cdot c(J_i - W_i)$` and `$p_i + s_i \le c c_i$` (lines 153, 155) use $c$ both as the toughness constant $\Theta(b)$ and as the connected-component operator $c(\cdot)$ (with $c_i := c(G[M_i] - S_i)$). Unambiguous in context, but renaming the component count $c_i$ to $k_i$ (or the scalar in Lemmas 7.10–7.11 to $\theta, \theta_H$) would read more cleanly.
3. **[P3] Explicit `$z + \sum_{i \in I_0} c_i \ge 1$` step in Lemma 7.10 (`sec_fork_free.tex:165`):** Line 165 establishes $c(G - D^*) \ge 2$ by ruling out `$z + \sum_{i \in I_0} c_i = 1$` without explicitly stating that `$z + \sum_{i \in I_0} c_i \ge 1$` (immediate since $q \ge 2 \implies I_{\mathrm{surv}} \ne \varnothing$ and $c_i \ge 1$). Writing *"if $z + \sum_{i \in I_0} c_i \le 1$, then since $I_{\mathrm{surv}} \ne \varnothing$ (as $q \ge 2$) and each $c_i \ge 1$, either..."* makes the elimination airtight at a glance.
4. **[P4] Vertex naming in Proposition 7.12 (`sec_fork_free.tex:261, 269`):** Line 261 names the bull vertices $a_0, b_0, c_0, d_0, e_0$, and line 269 picks $a_0' \in A, b_0' \in B$ inside $H$ (which is substituted at $c_0$, not at $a_0, b_0$). Renaming $a_0', b_0'$ to $u_A \in A, u_B \in B$ avoids the misleading visual parallel.
5. **[P5] Final verification of published SIAM numbering of DJMV (`main.tex:207`, `sec_fork_free.tex:41`):** The manuscript-numbering citation (`Lemma 14`, `Figure 10`, `Theorem 16` in Section 3.3 of arXiv:1909.03414 / Leeds White Rose eprint) and the mathematical content ($|V(H_i)| \le 7$, exact count 5, no odd-hole-free hypothesis) are fully verified; our independent enumeration of all minimal prime fork-free extensions of a claw up to order 8 confirmed exactly 4 graphs on 6 vertices, 1 on 7 vertices, and 0 on 5 or 8 vertices. Because the published SIAM J. Discrete Math. 35(2) (2021) PDF is paywalled, the author should perform a quick final check directly against the published PDF that Lemma 14 / Figure 10 / Theorem 16 indeed appear as **Lemma 3.5 / Figure 10 / Theorem 3.7**.
6. **[P6] Crisp wording in Step 2 of Lemma 7.2 (`sec_fork_free.tex:36`):** Line 36 writes *"Because $y \in B_{j-1}$ is either mixed on $P$ (when $j = 2$) or anticomplete to $P$ (when $j \ge 3$), Lemma~\ref{lem:fork-mixed-attachment} gives $|N_G(y) \cap V(P)| \le 5$"*. Since Lemma~\ref{lem:fork-mixed-attachment} applies only to the mixed ($j = 2$) case while $j \ge 3$ gives $0 \le 5$ directly, writing *"Lemma~\ref{lem:fork-mixed-attachment} (or anticompleteness when $j \ge 3$)"* is slightly cleaner.

---

## Detailed Verification Matrix

### 1. New Mathematical Results & Edge-Case Audit

| Result & Location | Specific Probes & Edge Cases Checked | Verdict |
|---|---|---|
| **Lemma `lem:fork-mixed-attachment`** (`sec_fork_free.tex:11–17`) | $|V(P)| \ge 2$ forced by mixedness; $|A| \le 4, z \notin N_G(y) \implies |N_G(y) \cap A| \le 3$; $|R| \ge 3 \implies \alpha(P[R]) \ge 2$; induced fork $\{y, c, z, p, q\}$ verified. | **PASS** |
| **Lemma `lem:fork-complete-module`** (`sec_fork_free.tex:19–39`) | $10 \le |B| < |V(G)|$; $j = 1$ gives $|S| \ge 10 - (5 + 3 - 1) = 3 \implies \alpha \ge 2$; $j \ge 2$ gives $|S'| \ge 10 - 5 = 5 \implies \alpha \ge 2$; distinctness & non-edges verified; $(K_1 \vee P_{10})$-freeness of prime fork-free graphs verified. | **PASS** ([P6]) |
| **Lemma `lem:fork-dominating-prime` & Thm `thm:prime-fork-dichotomy`** (`sec_fork_free.tex:47–67`) | Independent Python enumeration confirms DJMV Lemma 3.5 / Fig. 10 has exactly 5 minimal prime fork-free claw extensions (4 on 6 vertices, 1 on 7 vertices; 0 at $n = 5, 8$); $H_i + \{v\} + \{w\}$ extensions confirm DJMV Thm. 3.7 behavior; $h \in V(P)$ ($\le 3$) vs. $h \notin V(P)$ ($\le 5$ via Lemmas 7.1–7.2); $36 \le 5|D| \le 35$. | **PASS** ([P5]) |
| **Lemmas `lem:path-prime`, `lem:fork-substitution`, `lem:endpoint-free-prime`, `lem:claw-free-P10`** (`sec_fork_free.tex:73–109`) | $P_n$ prime ($n \ge 4$); uniqueness of $\{p, q\}$ as nontrivial module of fork; prime $|V(Q)| \ge 4$ iff & clique proof ($N_{\overline{Q}}[u] = N_{\overline{Q}}[v]$ forces nontrivial module $\{u, v\}$); claw-free $P_{10}$ ($v \in V(P) \implies 7$ vertices in $\le 2$ subpaths; $v \notin V(P) \implies |X| \le 4, |Y| \le 5$). | **PASS** |
| **Theorem `thm:two-layer-modular`** (`sec_fork_free.tex:111–131`) | Base case $|V(G)| \le 3$; disconnected & co-disconnected cases ($P_h$ connected and prime for $h \ge 10$); self-contained Gallai maximal-proper-module partition proof ($M_1 \cap M_2 \ne \varnothing$ contradicts connected or co-connected); $k \ge 4$; $P_h$-free quotient refinement; claw-free $Q$ containing $P_h$ forces clique parts via Lemmas 7.7, 7.8, 7.6, hence claw-free $G$. | **PASS** |
| **Lemma `lem:cluster-replace-ordinary`** (`sec_fork_free.tex:137–174`) | $b \ge 1, h \ge 4, t \ge 1, k \ge 2, |V(G)| \ge 3$; $P_h$-freeness; lifting ($p_i \le r_i \le |M_i|$, $r_i - p_i \le |M_i| - p_i$ edges, $m = 2$ non-degenerate since $|V(G)| \ge 3$); $p_i = 1$ vs. $p_i \ge 2$ certificate ($|V(J_i)| \ge 2p_i - 1 \ge 3$, $V(K_{p_i-1}) \subseteq W_i$, integrality of $c = \Theta(b)$); whole-part restoration $D^*$ with $c(G - D^*) \ge 2$; $G$ complete vacuously safe; algebra exact. | **PASS** ([P2], [P3]) |
| **Lemma `lem:cluster-replace-endpoint`** (`sec_fork_free.tex:176–238`) | Types 0, 1, 2; Cases 2A/2B; $d \ge 2$ ($J_i = M \vee K_{d-1}$, $|V(J_i)| \ge 3$, deleting $d-1 \ge 1$ internal vertices forces $p_{\mathrm{sep}} \le d$); $d = 1$ Case 2A ($S_i = \varnothing, c_i = 1$); $d = 1$ Case 2B ($|M_i| \ge 3$ uses $M \vee K_0$, $|M_i| = 2 \implies M \cong I_2$ with $c_i = 2$); lifting in Type 1 (deleting any $r_i - p_i$ edges keeps $u$ an endpoint), Case 2B ($p_i \le r_i \le |M_i|$), Case 2A ($W_1 \ne W_m$ in $V(P_{i,1}) \implies r_i \ge p_i + 1$, deleting 1 edge of $P_{i,1}$ separates $u, v$ cleanly, then $r_i - (p_i + 1)$ more); $\epsilon \le 1$; factor-2 algebra $2t(q - \epsilon) \ge 2t(q - 1) \ge tq$ ($q \ge 2$). | **PASS** ([P2]) |
| **Theorem `thm:fork-free` & Corollary `cor:all-five-vertex-forests`** (`main.tex:160–170`, `sec_fork_free.tex:240–250`) | $k = 1$ (Lemma 5.2 with $K_0$) vs. $k \ge 2$ (Lemmas 7.10–7.11 + Thm 1.5); $cf < C_{\mathrm{fork}}$; $+r/2$ deletion extensions; all 10 five-vertex forests enumerated and bounded by $F(9), f(3,0), \Phi(3) < C_{\mathrm{fork}}$. | **PASS** |
| **Proposition `prop:bull-column-witness`** (`sec_fork_free.tex:256–270`) | $B_{\mathrm{bull}}$ claw-free, self-complementary, $B_{\mathrm{bull}} - N[c_0] = \{d_0, e_0\}$ independent; $G$ co-connected & fork-free (Lemma 7.6); $\tau(G) \ge T$ across 0, 1, 2 of $\{K_a, K_b\}$ in $S$ ($M/2 \ge T$ since $n_H + 2 \ge 14$); maximal $m$-clique packing ($\omega(G[E]) = 3 < m$); genuine disjoint pools; induced path with column $aD = r \to \infty$. | **PASS** ([P4]) |
| **Proposition `prop:conditional-broom`** (`sec_fork_free.tex:274–292`) | Mixed attachment $\le 2d + 1$; local module closure at $4d + 2$ ($j = 1$: $(4d+2) - (2d+3) = 2d - 1 \implies \alpha \ge d$; $j \ge 2$: $2d + 1 \ge 2d - 1$); $K_{1, d+1}$-free $Q$ containing $P_h$ ($h \ge 4d + 2 \ge 10$) $\implies Q - N_Q[v]$ has edge; $\alpha(G[M_i]) \le d - 1$; $G$ is $K_{1, d(d-1)+1}$-free (both $I \cap M_i \ne \varnothing$ and $I \cap M_i = \varnothing$); $b = d(d-1) \ge 2$; transfer via Lemmas 5.2, 7.10, 7.11 & Thm 1.5. | **PASS** |
| **Lemma `lem:linear-single-core-pools` & Theorem `thm:linear-single-core`** (`sec_absorption.tex:117–160`) | Hall condition with $\Gamma_G(X)$ (including internal edges); $E = \varnothing$, $M = \varnothing$, $X \setminus Z = \varnothing$; $a = 1$ ($|X| \le q \le T_q$); $a \ge 2, q = 1$ ($t = 2 + r$); $a \ge 2, q \ge 2$ ($2q - 3 \ge 1, ra \ge 2r$); $G$ complete ($|V(G)| - r \ge 2$, not both singletons since $|V(G)| \ge 3$); non-edges and existing edges in $M$; $R \cap C$ vs. $R \cap E$; length-1 paths and directed 2-cycles via Lemma 2.12 & Corollary 3.7. | **PASS** ([MN3]) |
| **Proposition `prop:forest-column-witness`** (`sec_paths_boundary.tex:116–147`) | All $T \ge 1, \ell \ge 2, L \ge 1$ (including $L = 1$ double stars); $\tau(G) \le T$ via $\{r_i^A\}$; $\tau(G) \ge T$ for $C_A$ or $C_B \subseteq D$, $u = 0$, and $u \ge 1$ (contracting subtrees $U_j$ in a forest yields a simple forest; $h \ge bu + 1 \ge 3Tu + 1 > T(u + 2)$); distance $\ge 2L + 3$; all 5 pool bullets mutually exclusive, exhaustive, and disjoint; column $\ge 2L$. **Post-proof commentary line 147 falsely claims $\treealpha(G) = 2$ (true value is $3$).** | **FAIL on line 147** ([MJ1], [MN2]) |

### 2. Numerical Arithmetic Verification (Exact Integer Python Check)

- $A_2 = 78$, $B_2 = 234$, $c = \Theta(2) = 4608 \cdot 2 \cdot 234 \cdot (14 \cdot 234 + 1) = 7{,}066{,}994{,}688$. **EXACT.**
- $f = F(36) = (6 \cdot 36 + 2)(36 - 2)^{1726} = 218 \cdot 34^{1726}$. **EXACT.**
- $cf = 7{,}066{,}994{,}688 \cdot 218 \cdot 34^{1726} = 1{,}540{,}604{,}841{,}984 \cdot 34^{1726}$. **EXACT.**
- $C_{\mathrm{fork}} = 2(c + 1)(f + 1) - 1 = 3{,}081{,}209{,}684{,}404 \cdot 34^{1726} + 14{,}133{,}989{,}377$. **EXACT.**
- $C_{\mathrm{fork}} + 1 = 2(c + 1)(f + 1) = 3{,}081{,}209{,}684{,}404 \cdot 34^{1726} + 14{,}133{,}989{,}378$. **EXACT.**
- Table 1 & Remark 1.9 values: $F(5) = 32 \cdot 3^{1726}$, $F(6) = 38 \cdot 4^{1726}$, $F(7) = 44 \cdot 5^{1726}$, $F(8) = 50 \cdot 6^{1726}$, $F(9) = 56 \cdot 7^{1726}$, $f(2, 0) = 504{,}993{,}530$, $f(3, 0) = 3{,}596{,}803{,}562$, $\Phi(3) = 51{,}506{,}800{,}680{,}960$, $g(1) \approx 9.24 \times 10^{35}$. **EXACT.**

### 3. Bibliography, Table 1, & Build Checks

- **LaTeX/BibTeX build (`main.log`, `main.blg`):** Zero warnings, zero undefined references, zero duplicate labels (118 labels, 41 citations matching all 41 entries in `references.bib`).
- **New `references.bib` entries verified:** `DyerJerrumMullerVuskovic2021` (SIDMA 35(2), 1503–1524, 2021, doi:10.1137/20M1347747, arXiv:1909.03414), `GaoShan2022` (DM 345(12), 113069, 2022), `LuWuZhou2026` (arXiv:2607.19862, 7-tough $P_4 \cup P_1$), `OtaSanka2024` (DM 347(3), 113841, 2024), `Sanka2026` (arXiv:2605.19508), `Shan2021` (EJC 28(1), #P1.36, 2021, 15-tough $P_2 \cup P_3$), `Shan2026P4P1` (JGT 2026, doi:10.1002/jgt.70090, 23-tough $P_4 \cup P_1$), `XuLiZhou2024` (DM 347(2), 113755, 2024, $(k-1)$-tough for $k \ge 3$), and `ShanTanyel2026` (DM 349(12), 115364, 2026, 11-tough $2P_2 \cup P_1$). All bibliographic metadata accurate; see [MN1] for Table 1 Row 7 ($5P_1$) and [P5] for final SIAM PDF theorem-number verification.
- **Lean 4 caveats (`main.tex:46, 209`, `sec_formalization.tex:3–7`):** Consistently and candidly stated across Abstract, §1.2, and §8; the five listed companion modules exist in `BoundedTreeAlphaToughness/` and are clearly separated from the kernel-checked Theorem 1.1(1) certificate.

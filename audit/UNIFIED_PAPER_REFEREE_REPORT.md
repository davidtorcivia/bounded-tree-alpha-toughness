# JCTB Adversarial Referee Report: Unified Manuscript

**Manuscript:** *Core Routing, Absorption, and Hamilton Cycles in Tough Graphs* (35 pages, `paper/main.tex` and included sections)  
**Target Directory:** `/Users/david/l2s/bounded-tree-alpha-toughness/paper/`  
**Files Audited:** `main.tex`, `sec_routing.tex`, `sec_absorption.tex`, `sec_tree_alpha.tex`, `sec_stars_joins.tex`, `sec_paths_boundary.tex`, `sec_formalization.tex`, `references.bib`, `main.log`, `main.blg`  
**Overall Recommendation:** **Accept after Minor Revisions**

---

## Executive Summary

I have conducted a hostile, line-by-line audit of the entire 35-page unified manuscript, testing every unification seam across the four merged lines of work, every edge case ($N = 1$, $E = \varnothing$, $n = 3$, $k = 0, 1, 2$, $a = n/2$, $e \in \{0, 1, 2\}$, $\ell = 1, 2, 3$, $H$ complete, $h = 3, 4$, $t = 2$, $b = 1$, $d = 2$), every numerical constant and inequality (independently checked in exact rational arithmetic), all cross-references, and every bibliographic citation and theorem number.

**Bottom line:** The mathematical core of the unification is **sound and remarkably tight**. I found **0 CRITICAL** and **0 MAJOR** proof-breaking errors. All four main theorems (Theorems 1.1, 1.3, 1.5, 1.6), both main corollaries (Corollaries 1.2, 1.4), the universal routing/assembly machinery (Section 2), all three absorption interfaces (Section 3), and all numerical evaluations (`g(1)`, Table 2 `(I1)–(I12)`, `f(b, h)`, `f(2, 0)`, `f(3, 0)`, `\nu_{b+1}(G) > T/(6000 b^3)`, `\Phi(3)`, `F(5)`) withstand hostile scrutiny.

However, I identified **7 MINOR** issues—including one genuine mathematical inaccuracy in a remark (`sec_stars_joins.tex:59`), one bare symbol redefinition mid-proof (`W` in `sec_stars_joins.tex:8,25,30`), one small edge-case flaw in the proof wording of sequential density absorption (`sec_absorption.tex:148`), two precision gaps in routing/assembly proof wording (`sec_routing.tex:170,289`), one Abstract-vs-Theorem omission (`main.tex:45,104`), and a leftover coordinator comment plus line-count ambiguity in Section 7 (`sec_formalization.tex:3,5,8`)—along with **7 POLISH / SIMPLIFICATION** suggestions (most notably that applying Lemma 3.2(2) inside Lemma 5.2 lowers the $(K_{1, d} \cup P_1)$-free threshold $\Phi(d)$ from $O(d^{14})$ to $O(d^{10})$).

---

## Summary of Findings by Severity

| Severity | Count | Summary |
|---|---:|---|
| **CRITICAL** | 0 | None found. |
| **MAJOR** | 0 | None found. |
| **MINOR** | 7 | (M1) Mid-proof redefinition of `W` & `A` clashes (`sec_stars_joins.tex:8,25,30,70,84`); (M2) False parenthetical in Remark 3 on separator cliques (`sec_stars_joins.tex:59`); (M3) `N=1`, length-1 path 2-cycle hiccup in Proof of Thm 3.13 (`sec_absorption.tex:148`); (M4) Active vs. isolated nonterminals in Proof of Thm 2.7 (`sec_routing.tex:170`); (M5) Symmetric-difference clarity for even $\ell$ in Proof of Thm 2.13 (`sec_routing.tex:289`); (M6) Missing $+r/2$ $r$-Hamiltonicity clause in Thm 1.3(1) (`main.tex:45,104`); (M7) Leftover `% NOTE FOR COORDINATOR` and Lean line-count ambiguity (`sec_formalization.tex:3,5,8`). |
| **POLISH** | 7 | (P1) Optional $O(d^{10})$ improvement to $\Phi(d)$ via Lemma 3.2(2) in Lemma 5.2; (P2) Acyclicity of $\vec{D}_E$ no longer needed in Section 4; (P3) $\lfloor \beta \rfloor$ vs. $\lceil \beta \rceil$ in Thm 1.1; (P4) $(w-2)$-degeneracy slack in Lemma 4.1(3); (P5) Minor symbol/label/wording cleanups (`sec_routing.tex:308–323`, `sec_absorption.tex:107`, `sec_tree_alpha.tex:181`); (P6) External dependency count (`main.tex:181`); (P7) Minor BibTeX consistency (`references.bib:43,65,297`). |

---

## CRITICAL Findings

*None.* No logical gaps, false theorems, broken unification seams, or invalid inequalities were found.

---

## MAJOR Findings

*None.* Every proof carries through cleanly once the minor precision and notation issues below are addressed.

---

## MINOR Findings

### [M1] Bare Symbol Redefinition (`W`) and Matrix Name Clashes (`A`) in Section 5
- **Locations:** `sec_stars_joins.tex:8, 25, 30` (and `sec_stars_joins.tex:70, 84`)
- **Issue:**
  1. In the proof of Theorem 1.3(1), line 8 defines the integer $W := w + 2h + 2$ (used on lines 13, 16, 18 for $\Delta(H[L]) \le W - 2$ and $W$-colorability). Then line 25 redefines the exact same bare symbol $W$ as the vertex set $W := V(T_1^* \cup T_2^*)$, which is subsequently used on line 30 in $C \setminus (W \cup \bigcup_{x \in E_0} S(x))$. Redefining a live variable with a different mathematical type inside the same proof is unacceptable in a final journal manuscript.
  2. In the same proof, line 8 sets $A := A_b = 2(2b - 1)(4b + 5)$ (used on lines 16–23), and line 25 introduces the matroid-rounding matrix with entries $A_{x, P} := |Q(x) \cap V(P)|$. Similarly, in Lemma 5.2, $A$ denotes the $K_{1, b+1}$-free graph in $J = A \vee K_k$ (line 70), while line 84 defines the matroid-rounding matrix entries $A_{x, P} := |Q(x) \cap V(P)|$.
- **Fix:** In Section 5.1, rename the vertex set $W := V(T_1^* \cup T_2^*)$ to $U := V(T_1^* \cup T_2^*)$ (or rename the integer $W$ to $w'$), and rename the matroid-rounding matrix $A_{x, P}$ to $M_{x, P}$ (or $R_{x, P}$) in both Section 5.1 (line 25) and Lemma 5.2 (line 84).

### [M2] False Parenthetical Claim in Remark 3 (Separator Path-Cover Obstruction)
- **Location:** `sec_stars_joins.tex:59`
- **Issue:** Describing $G := I_{Tk} \vee (k K_n)$ ($T, k \ge 2$, $n > T^2$), line 59 asserts:
  > *"every Hamilton cycle must break the cliques into exactly $Tk$ paths (splitting each clique into $T$ nonempty pieces) to alternate with the independent set $S$."*
  
  The parenthetical is false. Alternating with $S = I_{Tk}$ forces the $k$ cliques to be partitioned into $Tk$ nonempty paths *in total* (an average of $T$ pieces per clique), **not** necessarily $T$ pieces in each clique. For instance, at $k = 2$ and any $T \ge 2$, we have $2T - 1 \le T^2 < n$, so a valid Hamilton cycle can split the first clique $K_n$ into $2T - 1$ nonempty paths and keep the second clique $K_n$ as a single spanning path.
- **Fix:** Replace `"(splitting each clique into $T$ nonempty pieces)"` with `"(an average of $T$ nonempty pieces per clique)"`.

### [M3] Edge-Case Hiccup for $N = 1$, Length-$1$ Path in Proof of Theorem 3.13 (`thm:density-absorption`)
- **Location:** `sec_absorption.tex:148`
- **Issue:** In Theorem 3.8 (`thm:seq-multipartite`, line 104), the proof cleanly handles all $N = 1$ cases up front: *"If $N = 1$, apply Theorem 3.5 directly."* By contrast, Theorem 3.13 (`thm:density-absorption`, line 148) only separates $\mathcal{W} = \varnothing$ and sends $N = 1, \mathcal{W} \ne \varnothing$ into the Euler-tour temporary-edge cyclic sequence. If $N = 1$ and $\mathcal{W} = \{W_1\}$ consists of a single length-$1$ path $W_1 = (u, v)$ in $P_1$ (permitted by the definition of prescribed path family in `sec_absorption.tex:3`), inserting $p_1 = 1$ formal temporary edge between $v$ and $u$ creates a $2$-cycle $(u, v, u)$ rather than a simple cycle, even though Lemma 3.12 (`lem:local-density-absorption`) applies directly without temporary edges whenever $N = 1$.
- **Fix:** Mirror line 104 by writing: *"If $N = 1$, apply Lemma~\ref{lem:local-density-absorption} directly (with $p = |\mathcal{W}| \ge 0$). If $N \ge 2$, form a single formal cyclic sequence..."*

### [M4] Isolated Nonterminals Before Component Pruning in Proof of Theorem 2.7 (`thm:block-routing`)
- **Location:** `sec_routing.tex:170–172`
- **Issue:** Line 170 concludes from $d_{H_j}(u) \in \{0, 2\}$ and $\sum_{j=1}^k d_{H_j}(u) \le 3$ that *"the nonterminal sets $V(H_j) \cap U$ are pairwise disjoint across $j \in [k]$"*, before line 172 discards components disjoint from $Z$. Unless $Z$-connectors are defined to contain no isolated vertices (and the definition on line 145 only says "a subgraph $H \subseteq F$"), $V(H_j) \cap U$ could share degree-$0$ nonterminals across different $j$.
- **Fix:** Either move *"Discard components disjoint from $Z$ (including isolated vertices) in each $H_j$"* ahead of the disjointness conclusion, or state on line 170 that *"the sets $\{u \in U : d_{H_j}(u) = 2\}$ of active nonterminals are pairwise disjoint across $j \in [k]$"*.

### [M5] Parity-Toggle Wording for Even Path Length $\ell$ in Proof of Theorem 2.13 (`thm:binary-assembly`)
- **Location:** `sec_routing.tex:289`
- **Issue:** For a path $P = (v_0, v_1, \dots, v_\ell) \in T_2^*$ ($\ell \ge 2$), line 289 defines $\mathcal{W}_{\OFF}(P)$ using odd-indexed edges $v_{2j-1} v_{2j}$ and $\mathcal{W}_{\ON}(P)$ using even-indexed edges $v_{2j} v_{2j+1}$, and states that switching $P$ between $\OFF$ and $\ON$ *"changes the used core endpoints by exactly $\{v_0, v_\ell\}$"*. This phrasing is slightly misleading when $\ell$ is even (e.g., $\ell = 2$):
  - For **odd** $\ell$, $v_0 v_1$ and $v_{\ell-1} v_\ell$ are both even-indexed, so $\OFF \to \ON$ **adds** both $v_0$ and $v_\ell$.
  - For **even** $\ell$, $v_{\ell-1} v_\ell$ is odd-indexed, so $\mathcal{W}_{\OFF}(P)$ *already uses* $v_\ell$ (leaving $v_0$ unused) while $\mathcal{W}_{\ON}(P)$ uses $v_0$ (leaving $v_\ell$ unused); thus $\OFF \to \ON$ replaces $v_\ell$ by $v_0$.
  
  In both parities, the **symmetric difference** of the used core endpoints is indeed $\{v_0, v_\ell\}$, so the degree parities of $a$ and $b$ in $M(\mathcal{W})$ are both toggled and all proofs remain completely valid—but spelling out "symmetric difference" and the two parities prevents an immediate referee double-take at $\ell = 2$.
- **Fix:** Clarify line 289 as: *"changes the set of used core endpoints by symmetric difference $\{v_0, v_\ell\}$ (adding both when $\ell$ is odd, and replacing $v_\ell$ by $v_0$ when $\ell$ is even)"*, and clarify the earlier parenthetical as *"including $v_0 v_1$, and including $v_{\ell-1} v_\ell$ in $\mathcal{W}_{\ON}(P)$ when $\ell$ is odd or in $\mathcal{W}_{\OFF}(P)$ when $\ell$ is even"*.

### [M6] Abstract vs. Theorem 1.3(1) Asymmetry on $+r/2$ $r$-Hamiltonicity
- **Locations:** `main.tex:45, 104`
- **Issue:** The Abstract (line 45) states that the framework establishes *"$+1$ upgrades to Hamilton-connectedness and $+r/2$ extensions to $r$-Hamiltonicity---across four broad families of graphs"*. Theorems 1.1, 1.3(2), and 1.5 explicitly include the $+r/2$ $r$-Hamiltonicity and $+r/2 + 1$ $r$-Hamilton-connectedness statements, whereas Theorem 1.3(1) ($K_{1, b+1}$-free with an $h$-modulator) omits them—even though deleting any $R \subseteq V(G)$ of size $|R| \le r$ preserves having a modulator $Z \setminus R$ of size at most $h$ and drops toughness by at most $r/2$ (Proposition 2.1(2)).
- **Fix:** Add the one-sentence $+r/2$ / $+r/2 + 1$ $r$-Hamiltonicity and $r$-Hamilton-connectedness extension to Theorem 1.3(1) (and a one-sentence proof at the end of Section 5.1, matching Sections 4 and 5.3).

### [M7] Leftover Internal Comment and Lean Line-Count Ambiguity in Section 7
- **Locations:** `sec_formalization.tex:3, 5, 8`
- **Issue:**
  1. Line 8 contains an internal working comment that must be removed before submission:
     `% NOTE FOR COORDINATOR: Update final verified line counts, module list, and commit hash in the paragraph above once companion Lean 4 modules (MultipartiteAbsorption, CyclicBinaryCover, StarFree, PathFree) pass lake env leanchecker --fresh.`
  2. Line 3 states `"$27{,}853$ lines across $14$ modules"`, and line 5 states `"A companion verified module (SubcubicTConnectors.lean, $3{,}853$ lines) additionally formalizes..."`. Checking the repository shows that the 14 verified modules total 27,853 lines *including* `SubcubicTConnectors.lean` (24,000 lines across the 13 core modules + 3,853 lines in `SubcubicTConnectors.lean`). The word *"additionally"* makes it sound like 3,853 extra lines on top of 27,853.
- **Fix:** Remove line 8 and clarify lines 3 & 5 as `"$27{,}853$ lines across $14$ modules ($24{,}000$ lines in $13$ core modules plus $3{,}853$ lines in \texttt{SubcubicTConnectors.lean})"`. (Note: the phrasing on line 3 *"at an explicit degree-$16$ polynomial threshold"* is commendably accurate, since `Params.lean` uses slightly looser constants than `g(\beta)` in Theorem 1.1.)

---

## POLISH & Simplification Suggestions

### [P1] Optional Asymptotic Improvement: $\Phi(d) = O(d^{10})$ Instead of $O(d^{14})$ in Theorem 1.3(2) / Lemma 5.2
- **Locations:** `main.tex:45, 102, 151, 174`, `sec_stars_joins.tex:64–87`
- **Observation:** Lemma 5.2 currently uses the deterministic cubic-connectivity reserve extraction Lemma 3.2(1) ($m_b = 2304 B_b = \Theta(b^3)$), yielding $\Theta(b) = (14 B_b + 1) w_b = O(b^7)$ and $\Phi(d) = \Theta(d^2 - 1) = O(d^{14})$. If instead Lemma 5.2 invokes the block-partitioned quadratic-connectivity extraction Lemma 3.2(2) ($m_b = 2304 A_b = \Theta(b^2)$, blocks of size $\le A_b$)—which is already proved in Section 3.1 and used in Section 5.1—then in the anchored Hall matching the pools $\{Q(x)\}$ and external anchors $\{c_u, c_v\}$ together touch at most $1$ vertex per block, while $T_1^* \cup T_2^*$ hits each block at most once, still leaving $(4b + 4) - 2(b + 1) = 2b + 2 \ge 2b$ untouched CDSs in every core. This cuts $\Theta(b)$ from $O(b^7)$ to $O(b^5)$ and **$\Phi(d)$ from $O(d^{14})$ to $O(d^{10})$** (reducing $\Phi(3)$ by roughly two orders of magnitude). The sole trade-off is replacing deterministic Lemma 3.2(1) with the elementary union bound of Lemma 3.2(2), which the manuscript already uses in Theorem 1.3(1).

### [P2] Acyclicity of $\vec{D}_E$ Is No Longer Used in Section 4
- **Locations:** `sec_tree_alpha.tex:52, 61, 66`, `sec_routing.tex:223`
- **Observation:** Because the unified framework replaces acyclic binary forest covers with the cyclic binary directed cover (Theorem 2.13), acyclicity of $\vec{D}_E$ is never actually invoked in Section 4—Lemma 4.2 only uses the maximum in-degree bound $|N_{\vec{D}_E}^-(x)| \le w - 1$. Keeping the acyclic orientation from Lemma 2.3 is harmless (and explains the historical connection noted on `sec_routing.tex:223`), or one can drop "acyclic" from Lemma 4.2 to highlight the simplification brought by Theorem 2.13.

### [P3] Floor vs. Ceiling in Theorem 1.1
- **Location:** `main.tex:67`
- **Observation:** Because $\treealpha(G)$ is an integer, $\treealpha(G) \le \beta \iff \treealpha(G) \le \lfloor \beta \rfloor$ for every real $\beta \ge 1$. Defining $b := \lfloor \beta \rfloor$ rather than $\lceil \beta \rceil$ in Theorem 1.1 is strictly sharper for non-integer $\beta$ at zero cost (already remarked conceptually in Remark 1.7, `main.tex:174`).

### [P4] Minor Off-by-One Slack in Lemma 4.1(3)
- **Location:** `sec_tree_alpha.tex:51–52`
- **Observation:** Part (2) proves $|B_u| \le w - 1$, so Lemma 2.3 actually implies that $G[E]$ is $(w - 2)$-degenerate, $(w - 1)$-colorable, and admits an acyclic orientation of maximum in-degree at most $w - 2$ (part (3) states $(w - 1)$-degenerate, $w$-colorable, max in-degree $\le w - 1$). Valid as written, just one unit looser than necessary.

### [P5] Minor Local Notation / Wording / Label Cleanups
- `sec_routing.tex:308, 311, 323` (Theorem 2.14): The letter $A$ is lightly overloaded across partition part $E = A \sqcup B$, representative sets $A_1, A_2$, and matrix entries $A_{x, P}$; renaming the matrix to $M_{x, P}$ or $R_{x, P}$ improves readability.
- `sec_absorption.tex:107` (Corollary 3.9): Carries two labels `\label{cor:2tough-multipartite}\label{cor:clique-absorption}`. Valid LaTeX (zero warnings), though consolidating to one label is cleaner.
- `sec_tree_alpha.tex:181`: In the parenthetical proving $\treealpha(K_{m_0, \dots, m_0}) = m_0$, *"standard edge-orientation toward the unique component containing an uncontained part"* is slightly imprecise (if $X_u \cap X_v$ contains no full part, *every* part meets $V(G) \setminus (X_u \cap X_v)$, and complete multipartiteness forces all of $V(G) \setminus (X_u \cap X_v)$ to lie on the same side of $uv$). Saying *"toward the unique side containing $V(G) \setminus (X_u \cap X_v)$"* makes it exact.

### [P6] External Dependency Count in Section 1.2
- **Location:** `main.tex:179–186`
- **Observation:** Section 1.2 lists four external published theorems, the first of which is Chvátal–Erdős—yet Lemma 2.4 (`sec_routing.tex:50–56`) proves it completely self-containedly! Clarifying that the manuscript relies externally on only **three** published results (Hall, Farkas, and DeVos–McDonald–Pivotto Theorem 1.6) makes its self-containedness even clearer.

### [P7] Minor BibTeX Formatting Consistency
- **Location:** `references.bib:43, 65, 297`
- **Observation:** `BroersmaXiongYoshimoto2007` (line 43) uses lowercase `hamiltonicity` while other titles brace `{H}amiltonian`; `ShanTanyel2026` (line 297) omits `number = {9}` (Discrete Math. 349(9), 115364) and `ChenJacobsonKezdyLehel1998` (line 65) omits `number = {1}`. No missing or unused citations exist, and BibTeX/XeLaTeX compile with zero warnings (`main.log`, `main.blg`).

---

## Detailed Verification Audit Matrix

### 1. Unification Seams & Caller Checks

| Core Interface | Caller | Edge Cases & Hypotheses Checked | Verdict |
|---|---|---|---|
| **Theorem 2.13** (Cyclic Binary Assembly) | Section 4 (Proof of Thm 1.1, `sec_tree_alpha.tex:154–156`) | $N = 1, E = \varnothing$ (cycle: Lemma 2.4 with $m \ge b + 1$; HC: $P_{uv}^*$ makes $\mathcal{W}_{\mathrm{ext}} \ne \varnothing$ and anchored Hall avoids $R_1$); $N = 1, E \ne \varnothing$ ($\mathcal{C}_{\mathrm{rem}} \ne \varnothing$); $N \ge 2, E = \varnothing$ ($T_1^* \cup F$ length-1 core-to-core paths); HC anchors $c_u, c_v$ outside $W \cup \bigcup S(x)$ and avoiding all $R_i$; reserve avoidance provenance: $V(\mathcal{W}) \cap C \subseteq W \cup \bigcup S(x) \cup \{c_u, c_v\}$ leaves $\ge (2b + 2) - 1 = 2b + 1 \ge 2b$ CDSs untouched per core. | **PASS** (minor wording [M5]) |
| **Theorem 2.13** (Cyclic Binary Assembly) | Section 5.1 (Proof of Thm 1.3(1), `sec_stars_joins.tex:30–32`) | $\mathcal{W}_{\mathrm{comp}}$ paths have length $4$ or $5 \ge 2$; endpoints in $S(d) \subseteq Q(d) \setminus W \subseteq C \setminus (W \cup \bigcup_{x \in E_0} S(x))$ are pairwise distinct (disjointness of $\{Q(x) : x \in E_0 \cup D\}$); internal vertices partition $Z' \cup D = V(\widetilde{G}) \setminus V(H_0)$; $H$ complete handled cleanly (gives $N = 1, E_0 = \varnothing, L = D$, $\mathcal{W}_{\mathrm{comp}} \ne \varnothing$); $N = 1, E_0 = \varnothing, \mathcal{W}_{\mathrm{comp}} = \varnothing$ handled by Lemma 2.4; reserve blocks touched $\le 1$ by pools (incl. $Q(d)$) and $\le 1$ by $T_1^* \cup T_2^*$, leaving $\ge (4b+4) - 2(b+1) = 2b + 2 \ge 2b$ CDSs untouched. | **PASS** (minor notation [M1]) |
| **Theorem 2.13** (Cyclic Binary Assembly) | Section 5.3 (Lemma 5.2, `sec_stars_joins.tex:82–86`) | $N = 1, E = \varnothing$ (cycle: Lemma 2.4; HC: $H = J - \{u, v\}$ non-complete, anchored Hall avoids $R_1$, $P_{uv}^*$ nonempty); anchored Hall appends exterior singletons accessible only to $u, v$, so $|N_J(z) \cap V(H)| \ge 2(T + 1) - 1 \ge 2B$ covers $\ge 2$ slots of size $\le B$ for every nonempty $X \subseteq \{u, v\}$; $q' \ge 5 \implies \frac{2}{5}(12) + 4 = 44/5 < 10 = D - 2$ leaves $|S(x)| \ge 2$; reserve survival $\ge 2b + 1 \ge 2b$. | **PASS** |
| **Theorem 2.13** + **Corollary 3.9** | Section 2.6 / Section 6.1 (Thm 2.14, Cor 2.15, Thm 1.5) | $H$ non-complete + clique core $P_1$ forces $E \ne \varnothing$ when $N = 1$; $D = 6\ell + 18$, $T_0 = \max\{1728, a + (6\ell + 20)w\}$, $M_5 = 216 \implies$ core load $\le 8 \cdot 216 / 1728 = 1$, ext load $\le 432 / T_0 \le 1$; induced shortening preserves endpoints, exterior interior, and global disjointness; $q' \ge 3 \implies \frac{2}{3}(6\ell + 18) + 2(\ell + 2) = 6\ell + 16 = D - 2$; $h = 4 \implies \ell = 1, w_4 = 2^{1726} > 1728, T_0 = 26 \cdot 2^{1726} = F(4)$; $h = 3$ handled separately ($P_3$-free connected $\implies$ complete); linear forest $L \subseteq_{\mathrm{ind}} P_{|V(L)| + r - 1} \subseteq_{\mathrm{ind}} P_h$. | **PASS** |
| **Lemma 3.2** (Unified CDS Reserve Extraction) | Sections 4, 5.1, 5.3 | Branch (1) $m > B$: $|(S \setminus \{u\}) \cup W| \le B - 2 < m \le d_H(u)$ verified; connectivity and domination of $D^{(j)}$ verified. Branch (2) $m \ge 5A$: $A = 16b^2 + 12b - 10$, $4A - s^2 = 48b^2 + 16b - 56 \ge 8 > 0$ for all $b \ge 1$; $|N_H(u) \setminus S| \ge m - |S| \ge 4A \ge s^2$; union bound $|S| s (1 - 1/s)^{s^2} \le (2b - 1) s^2 e^{-s} < \frac{s^3}{2} 2^{-s} \le 1$ strict for all $s = 4b + 4 \ge 8$; size $\le (b+1)A = B$ partitions into $\le b+1$ blocks of size $\le A$. | **PASS** (100% airtight) |
| **Lemma 5.3** (Complete-Join Transfer) | Section 5.3 (Proof of Thm 1.3(2)) | Checked $n = 3$ (Hamiltonicity: $a_i \le 1$ or $a = 2, k = 1$ with $Q_1$ of order $2$ having distinct endpoints; HC: $a_i \le 1 = (3 - 1)/2$ uses Lemma 2.4 on $K_3$, or $a = 2, k = 1$ handles $e \in \{1, 2\}$ cleanly, $e = 0$ impossible since $k = 1$); $k = 0$ direct; $a = n/2$ ($n = 2k, k \ge 2$): $t > 1$ rules out independent $A$ or $B$ when $u, v$ lie on the same side; $a_i \le (n-1)/2 \implies \kappa(K) = n - \max a_i \ge \alpha(K) + 1$ holds even when $K = K_n$ ($n \ge 3$); $a_i \le n/2$ matches Thm 3.5 ($p = 0$) exact condition $2a_i \le n$; $e \in \{0, 1, 2\}$ splitting preserves $u, v$ as endpoints and keeps them in distinct paths when $e = 2$ since $k \ge 1$. | **PASS** (100% airtight) |
| **Theorem 1.6 / Section 3.2–3.3** (Multipartite & Density Absorption) | Standalone + Corollary 3.9 | Single-core multipartite (Thm 3.5): $q = n - p \ge 2$, cycle-merging swap valid for all colorings, no duplicate length-1 edges or 2-cycles even at $n = 3, p = 1, q = 2$ or $n = 4, p = 2, q = 2$; necessity for $N = 1$ in Thm 1.6 holds even if $G$ has extra edges outside $G[P_1] \cup \mathcal{W}$ because internal vertices of $\mathcal{W}$ partition $E$ (degree 2 in $\mathcal{W}$). Density closure (Lemma 3.11): $xy \notin E(H)$ forces $1 < i < n - 1$, no duplicate edges. Sharpness Props 3.10 & 3.15 verified exact. | **PASS** (minor edge-case wording [M3]) |

### 2. Numerical Constants & Inequalities Verification (Exact Rational Arithmetic)

All numerical claims were verified via exact integer/rational Python computation:
- **`g(1)`** (`main.tex:69,174`, `sec_tree_alpha.tex:16`): $B(1) = 36$, $m = 4{,}320{,}000$, $w = 8{,}640{,}000$, $D = 40 w^2$, $J = 360 D$, $K = 4 J D = 2{,}304{,}000 w^4$, $g(1) = 165{,}888{,}000 w^4 + 72 = 924{,}421{,}294{,}475{,}182{,}080{,}000{,}000{,}000{,}000{,}000{,}072 \approx 9.2442 \times 10^{35}$ (rounds to $9.24 \times 10^{35}$). **EXACT.**
- **Remark 1.7 polynomial bound** (`main.tex:174`): $36 x^3 - B(x) = (x - 1)(20 x^2 - 8x - 10) \ge 0$ for all $x \ge 1$ (quadratic factor is $2$ at $x = 1$ with derivative $40x - 8 > 0$ on $[1, \infty)$), yielding $g(b) \le g(1) b^{16}$ for all integers $b \ge 1$. **EXACT.**
- **Table 2 `(I1)–(I12)`** (`sec_tree_alpha.tex:29–40`): All 12 inequalities and every intermediate algebraic verification step (including `(I9)` exact identity $\frac{D}{4} + 5(w-1)(2w) + 4 = \frac{D}{2} - (10w - 4) \le \frac{D}{2} - 2$ and `(I11)` exact ratio $\frac{288^2}{120{,}000} = \frac{432}{625} = 0.6912$ and $\frac{576 \Delta_1}{14{,}400 w^2} < \frac{4}{25} = 0.16$) hold for all $b \ge 1$. **EXACT.**
- **`f(b, h)` and explicit values** (`main.tex:102,150,174`, `sec_stars_joins.tex:48–52`):
  - $f(1, 0) = 13{,}479{,}050$; $f(2, 0) = 504{,}993{,}530$; $f(3, 0) = 3{,}596{,}803{,}562$. **EXACT.**
  - $A_b = 16 b^2 + 12 b - 10 \le 20 b^2$ (difference $4(b - 3/2)^2 + 1 > 0$); $f(b, h) \le 361 b^2(46{,}080 b^3 + 2) + (722 b^2 + 1/2)h \le 18{,}000{,}000 b^5 + 1000 b^2 h$. **EXACT.**
  - For $T \ge 36{,}000{,}000$ and $b = \lfloor (T / 36{,}000{,}000)^{1/5} \rfloor \ge 1$: $18{,}000{,}000 b^5 \le T/2$, so $3000 b^3 \nu_{b+1}(G) > T/2 \implies \nu_{b+1}(G) > T / (6000 b^3) = \Omega(T^{2/5})$ with $b + 1 = \Omega(T^{1/5})$ leaves. **EXACT.**
- **`\Phi(d)`** (`main.tex:102,151,174`): $\Theta(b) = 4608 b B_b (14 B_b + 1)$, $\Phi(d) = \Theta(d^2 - 1) = O(d^{14})$, $\Phi(3) = \Theta(8) = 51{,}506{,}800{,}680{,}960$. **EXACT.**
- **`F(h)` and Table 1** (`main.tex:130,145–152`, `sec_paths_boundary.tex:25`): $F(h) = (6h + 2)(h - 2)^{1726}$, $F(5) = 32 \cdot 3^{1726}$, $F(6) = 38 \cdot 4^{1726}$, $F(7) = 44 \cdot 5^{1726}$, $F(8) = 50 \cdot 6^{1726}$, $F(9) = 56 \cdot 7^{1726}$. All 10 five-vertex forests enumerated accurately. **EXACT.**
- **Open Problem 4 exponent** (`sec_paths_boundary.tex:121`): $(t - 1) g(\binom{t}{2}) = O(t \cdot (t^2)^{16}) = O(t^{33})$. **EXACT.**

### 3. Citations & External Theorem Numbers Verification

All 33 entries in `references.bib` are cited, zero citations are missing, and every in-text theorem/lemma/conjecture number was cross-checked against the published/preprint literature:
- **DeVos–McDonald–Pivotto (2016), Theorem 1.6:** Exact ($6k + 6$ cut bound for $k$ edge-disjoint $T$-connectors).
- **Kaiser–Vrána (2022), Conjecture 1.4 & rank-3 result:** Exact (52-connected rank-3 hypergraph line graphs Hamiltonian; Conjecture 1.4 existential $\phi(r)$ and stronger $2r$).
- **Dallard et al. (2024 IV, arXiv:2402.11222), Theorem 1.5:** Exact ($\treealpha(G) \le (d - 1)(s - 2)$ for $(K_{1, d}, P_s)$-free graphs).
- **Gravier–Hoàng–Maffray (2003):** Exact ($\chi(G) \le (h - 2)^{\omega(G) - 1}$, reproved self-containedly in Lemma 6.1).
- **Chudnovsky–Scott–Seymour–Spirkl (2023 VI, arXiv:2202.10412), Lemma 3.4:** Exact, including matching the $(k, s)$-broom vertex-count convention ($k$-vertex path with $s$ leaves at one end) and formula $\max(\omega(G)^{2d}, (2d + 1)(x + 1) + (h - 2)x)$.
- **Liu–Schroeder–Wang–Yu (2023), Theorem 1.2:** Exact ($\chi(G) \le 7\omega(G)^2$ for chair/fork-free graphs).
- **Scott–Seymour–Spirkl (2023 I, arXiv:2104.07927), Theorem 1.5:** Exact (stated for every forest $H$, bounding degeneracy polynomially in largest $K_{t, t}$ subgraph).
- **Scott–Seymour (2024 V, arXiv:2202.05557), Theorem 1.6:** Exact ($\chi(G)$ polynomial in $\tau_d(G)$ for $H$-free graphs excluding a tree $H$ of radius two).
- **Huang (2026, arXiv:2608.10193), Shan (2026, arXiv:2611.12519), Shan–Tanyel (2026, Discrete Math. 349, 115364), Diestel (6th ed., 2025):** All verified accurate.

---

## Final Verdict

This is a substantial, well-structured, and unusually self-contained unification that cleanly merges four lines of toughness-Hamiltonicity research into a single modular engine. All mathematical results and unification seams hold under adversarial scrutiny. Once the seven minor items ([M1]–[M7]) are corrected—especially renaming the clashing `W`/`A` symbols in Section 5, fixing the Remark 3 parenthetical, tightening the $N = 1$ wording in Theorem 3.13, and removing the coordinator note in Section 7—the manuscript is ready for publication in *Journal of Combinatorial Theory, Series B*.

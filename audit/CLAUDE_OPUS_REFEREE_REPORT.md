# Referee report

**Manuscript:** *Core Routing, Absorption, and Hamilton Cycles in Tough Graphs* (D. Torcivia)
**Files reviewed:** all nine files in `paper/`, read in full. Nothing outside `paper/` was opened, so the Lean code itself was not inspected.
**Recommendation:** Major revision. In its present form this is not acceptable at JCTB or Combinatorica, and it is not a candidate for Annals or Advances (reasons in §1).

---

## 1. Overall assessment and significance

**What is claimed.** If correct, the paper proves Chvátal's conjecture for several hereditary classes:
- graphs of bounded tree-independence number (Thm 1.1);
- K₁,b₊₁-free graphs, with or without a bounded modulator (Thm 1.3);
- P_h-free graphs and every linear forest (Thm 1.5);
- fork-free graphs (Thm 1.7).

Together these give "all ten five-vertex forests". The P₅, K₁,₄, K₁,₃∪P₁ and fork cases would be new. Thm 1.5 would settle the existential toughness conjecture for P_h-free graphs for every h. At the level of what can be proved, that is a JCTB/Combinatorica-grade result.

**What I checked, and the outcome.** I went through every proof line by line, including:
- the Farkas/Kruskal ball-growing argument (`sec_routing.tex:61-81`);
- the subcubic laminar rounding with token counting (`:91-99`);
- block routing and trimming (`:113-117`);
- the matroid-union and additive-rounding lemmas (`:133-149`);
- cyclic binary covers and OFF/ON parity toggling (`:163-193`);
- the mixed-pool criterion (`:207-211`);
- all three absorption interfaces (`sec_absorption.tex`);
- the tree-independence chain and all twelve inequalities (I1)–(I12) (`sec_tree_alpha.tex:7-42`);
- shortcutting and the root-top double count (`:94-96`);
- the star, clique-join, complete-join and co-component lemmas (`sec_stars_joins.tex`);
- the Gravier–Hoàng–Maffray (GHM) induction, the broom lemmas and both witness constructions (`sec_paths_boundary.tex`);
- the modular-decomposition and cluster-toughness transfer, including all Type 0/1/2A/2B cases (`sec_fork_free.tex`).

**I did not find a false lemma, a broken parameter chain, or a circular dependency.** The parameter hierarchy is acyclic: m depends only on B, and K cancels in (I11) exactly as claimed at `sec_tree_alpha.tex:18`. I recomputed the following and they agree with the paper: g(1) ≈ 9.24×10³⁵, f(2,0), f(3,0), Θ(2), Φ(3), cf and C_fork.

**Why that is not yet enough.**
1. **Three load-bearing results rest on external theorems that the manuscript does not quote precisely:**
   - DeVos–McDonald–Pivotto (DMP) Thm 1.6 is used by *every* main theorem, including P_h-free and fork-free, through Thm 2.6.
   - Dyer–Jerrum–Müller–Vušković (DJMV) supports the fork theorem and hence the "all ten" claim.
   - Kaiser–Vrána Conj. 1.4 is the target of the "confirms" claim.

   All three must be pinned down (§3).
2. **The proofs are compressed to the point of being hard to audit.** Many of them are single paragraphs carrying four or five nested claims. A referee for these venues would have to rebuild most arguments, as I did.
3. **The paper over-claims in several places:**
   - "sharp" obstructions;
   - "subsumed" table entries;
   - "full modular compression is essential";
   - a Lean certificate with no artifact.

   Skeptical readers will discount the whole paper on these grounds alone.
4. **The constants are astronomical**, e.g. F(5) = 32·3¹⁷²⁶ and g(1) ≈ 10³⁵. The tools are known individually:
   - LP duality and ball growing;
   - iterative rounding in the style of Lau–Naor–Salavatipour–Singh and Király–Lau–Singh;
   - Steiner-connector packing;
   - absorption.

   The contribution is in how they are combined. That suits JCTB or Combinatorica after a rewrite; it is not Annals or Advances material.

---

## 2. CRITICAL issues

**None found** in the arguments as written, subject to the external dependencies in §3, two of which are potentially critical. I state this plainly rather than invent a gap.

---

## 3. MAJOR issues

**M1. The DMP dependency is used everywhere, but its statement is not reproduced.**
- **Where:** `sec_routing.tex:101-105`, `:116`; `main.tex:193`.
- **Why it matters:** The whole routing engine depends on "\|δ_F(S)\| ≥ 6k+6 on Z-separating cuts ⇒ k edge-disjoint Z-connectors". The trimming argument (`:116`) needs, specifically:
  - every nonterminal has degree 0 or 2 in each connector;
  - each connector reduces to a connected graph on Z via Z-paths.
- **What the authors must do:**
  - Quote DMP Theorem 1.6 and DMP's definition of T-connector verbatim, and check that they match the definition at `:101`, including whether F may be a multigraph and whether Z must be independent. Z *is* independent in G⁺, which is good.
  - Explain why West–Wu's 3k S-connector theorem is not used directly. `sec_formalization.tex:5` suggests it needs independent nonterminals, which fails in G⁺ because E-vertices are adjacent. Say so in the paper.
  - Note explicitly that Thm 1.5 (P_h-free), Thm 1.3 and Thm 1.7 all depend on DMP through Thms 2.6 and 2.14, and that none of them is covered by the Lean claim.

**M2. DJMV dependency for the fork theorem; potentially critical.**
- **Where:** `main.tex:194`; `sec_fork_free.tex:23`.
- **Why it matters:** DJMV's paper concerns counting in **(fork, odd hole)-free** graphs. The manuscript asserts that "neither assumes odd-hole-freeness", but gives no quotation. It also cites "Lemma 3.5, Figure 10, Theorem 3.7" for the published version alongside "Lemma 14, Theorem 16 in the accepted manuscript", which is a version mismatch.
- **Consequence if wrong:** If either (a) or (b) holds only under a section-wide odd-hole-free standing assumption, then Thm 6.2 (`sec_fork_free.tex:25-31`) fails, and with it Thm 1.7 and Cor 1.8.
- **What the authors must do:**
  - Reproduce both statements verbatim with the published SIDMA numbering, plus the definition of "prime" used there.
  - Check whether (b) is originally due to Lozin–Milanič (2008, fork-free MWIS). My recollection is that it is; if so, cite the original.

**M3. Kaiser–Vrána Conjecture 1.4.**
- **Where:** `main.tex:108`; `sec_stars_joins.tex:43-49`; `sec_paths_boundary.tex:129`.
- **Issue:** The paper "confirms the existential connectivity statement" while "leaving open their sharper proposed threshold 2r". If the conjecture *as stated* is the 2r version, then this is a weakening, not a confirmation. Quote the conjecture verbatim and reword.

**M4. The Lean claim cannot be verified from the manuscript.**
- **Where:** `sec_formalization.tex:3-7`; `main.tex:46, 196`.
- **Missing items:**
  - no repository URL, commit hash or archive DOI;
  - no displayed Lean statement of the final theorem;
  - no displayed statement of the hypothesis `TConnectorPacker`.
- **Why the hypothesis matters:** If `TConnectorPacker` is stated more strongly than DMP Thm 1.6 (another constant, all multigraphs, or a different connector notion), it could be unsatisfiable and the "certificate" would be vacuous.
- **What the authors must provide:**
  - the hypothesis's exact type;
  - an informal proof that DMP implies it;
  - the Lean definitions of toughness, tree-α and Hamiltonicity;
  - the `#print axioms` output.
- **Ambiguities to resolve:**
  - "At an explicit degree-16 polynomial threshold" (`:3`) does not say whether that threshold equals g(β).
  - "24,000 lines in 13 core modules" is a suspiciously round number.
  - The "16,950-case enumeration" (`:7`) has no code reference.
  - Frank–Király–Kriesell, Tutte–Nash-Williams and Menger are mentioned (`:5`) but are not in `references.bib`.

**M5. Bibliography integrity.**
- Several references are 2026 arXiv preprints I could not check: `Huang2026` (2608.10193), `LuWuZhou2026`, `Sanka2026`, `Shan2026`; `Shan2026P4P1` has no volume.
- **Concrete red flag:** `Huang2026` (`references.bib:219-227`) is titled *"A necessary and sufficient Hall condition for hypergraphs"*, but `main.tex:55, 184` and `sec_paths_boundary.tex:126` cite it for "chordal graphs are 5-tough ⇒ Hamilton-connected". Either the title is wrong or the attribution is.
- Given the disclosed AI assistance (`sec_formalization.tex:11`), every entry must be checked by hand against the source, including theorem numbers:
  - DMP Thm 1.6;
  - DallardEtAl IV Thm 1.5 for (d−1)(h−2) (`main.tex:83`, `sec_tree_alpha.tex:123`);
  - LiuSchroederWangYu Thm 1.2;
  - ChudnovskyScottSeymourSpirkl Lemma 3.4;
  - ScottSeymour Thm 1.6.

**M6. Table 1 and Remark 1.9 are misleading** (`main.tex:161-185`).
- *"Subsumed."* Replacing 2, >4/3, 7 or 11 by 10^(≈1460) does not subsume anything. Write "covered (non-competitive)".
- *P₂∪3P₁ and 5P₁.* The ">4/3" entries are sharp results, since the Petersen graph is a 4/3-tough non-Hamiltonian (P₂∪3P₁)-free and 5P₁-free graph. Listing ">4/3; 2" side by side is confusing. Also check whether Xu–Li–Zhou or Ota–Sanka actually prove something stronger.
- *"Open" for K₁,₄, K₁,₃∪P₁ and fork.* Each needs a citation, e.g. a survey or the Shan–Tanyel discussion, showing that the case was open.
- *Claw-free (`main.tex:184`).* f(2,0) ≈ 5×10⁸ is listed without noting that much stronger claw-free results are known. To my knowledge, Kaiser–Vrána (2012) on 5-connected line graphs with δ ≥ 6, combined with Ryjáček closure and κ = 2τ in claw-free graphs, already gives a threshold of about 3.
- *Chordal / tree-α = 2 (`main.tex:64`).* "Already hosts the (9/4−ε)-tough graphs … at tree-α = 2" is asserted without proof or citation.

**M7. Obstruction results are oversold.**
- **Where:** `main.tex:57` ("pinpoints sharp routing-boundary obstructions"); `sec_paths_boundary.tex:51, 87`; `sec_fork_free.tex:153` ("confirming that full modular compression is essential").
- **The issue:** Props 5.6 and 5.9 only show that *one particular choice* of pools and induced shortest paths yields large columns. They do not show that any routing strategy fails; the trees, or the pools, could be chosen differently. Nothing about them is "sharp" or shows that something is "essential".
- **Further detail:** `sec_paths_boundary.tex:121` asserts tree-α(G) = 3 for the forest witness without proof; I can see ≤ 3, but not = 3.
- **What to do:** Downgrade these to remarks or an appendix, or prove a genuine lower bound against a precisely defined class of strategies.

**M8. Thm 1.5 (P_h-free) is the paper's most important result, yet its proof is buried.**
- The full proof is `sec_routing.tex:197-219` plus `sec_paths_boundary.tex:17-19`, which is under one page.
- A result of this significance cannot hide inside a "mixed-pool criterion" with three opaque hypotheses. Give it a self-contained section with a clean dependency diagram:
  fractional packing → DMP → induced shortening → 2-of-q′ matroid rounding → cyclic covers → clique absorption.
- Skeptical readers will start here.

---

## 4. MINOR issues

**Definitions and terminology**
- **"Routed core trees" is misused.** Cor 2.7 (`sec_routing.tex:120`) and Lemma 4.4 (`sec_tree_alpha.tex:86`) call their outputs "routed core trees". The definition at `sec_routing.tex:107` requires pairwise vertex-disjoint paths, which fails after clone projection and after shortcutting. Use another term, e.g. "routed core skeletons".
- **Lemma 3.3(2)** (`sec_absorption.tex:29`): "which therefore partition into at most b+1 blocks of size at most A" is only true if blocks may split connected dominating sets. That is how it is used at `sec_stars_joins.tex:38`, where each touched vertex kills at most one CDS, and it works. Say so explicitly.

**Attribution**
- **Lemma 2.8** (`sec_routing.tex:129`) is attributed to Király–Lau–Singh, but it proves only an additive +2Δ bound, weaker than theirs. Say "a weak variant of".
- **Lemma 2.9 / matroid union** (`:139`): the attribution should include Edmonds–Fulkerson and Nash-Williams, not only Edmonds 1970.

**Simplifications and cleanups**
- **Thm 2.6** (`sec_routing.tex:110`): hypothesis (1) is used only for bipartitions (`:114`). Weaken it accordingly.
- **Remark 5.6** (`sec_stars_joins.tex:62`): "minimum-order" plays no role; delete it.
- **`sec_stars_joins.tex:69`:** "D := 12" in (eq:theta-params) duplicates D₀ = 12 and is never used.

**Undefined or misplaced items**
- **`sec_paths_boundary.tex:71`:** U₁,…,U_k, k and q are undefined.
- **`sec_paths_boundary.tex:21`:** "including P₅ [ShanTanyel2026]" reads as if Shan–Tanyel proved the P₅ case.
- **Thm 1.5** uses q for vertex deletions (`main.tex:122`); every other theorem uses r.

**Notation collisions** (please add a notation table and rename):
- **D:** pool size (`sec_tree_alpha.tex:13`), anchor set (`sec_stars_joins.tex:34`), deleted set (`:6`), the dominating 7-set (`sec_fork_free.tex:30`), cutset (`sec_paths_boundary.tex:111`), and D^(j); there is also the digraph D⃗ vs 𝒟.
- **B:** reserve bound, bags B_u, blocks, blocked set B_P, brooms B_h,d, BFS layers B_j, the clique in Prop 3.17, and B(x).
- **L:** shortcut threshold, the set E₀∪D, a linear forest, lists L(x), the set in Lemma 5.8, and tree depth.
- **M, c, q, r, a, w, J, K, T:** each overloaded in the same way.
- **α:** independence number vs the dual variables α_Π (`sec_routing.tex:62`).
- **Θ(b):** reads as Big-Θ. "c = Θ(2)" in the abstract (`main.tex:46`) looks like "c is of constant order". Rename it.

**Version and formatting**
- `main.tex:194` gives two inconsistent theorem numberings for DJMV.
- `main.tex:41`: `\date{\today}`.
- `DallardEtAl2024IV` should be checked for a published version.

**Borderline cases requested.** All of these are handled correctly:

| Case | Where handled |
|---|---|
| N = 1, E = ∅ | Thm 2.13 hypothesis `:182`; `sec_tree_alpha.tex:117`; `sec_stars_joins.tex:40, 81`; mixed-pools `:210` (E ≠ ∅ by non-completeness); `sec_absorption.tex:6` (𝒲 = ∅ allowed) |
| 𝒲 = ∅ with E ≠ ∅ | Impossible by definition |
| q = 1 | T₁ = 2; the separate branch at `sec_absorption.tex:122` is correct |
| h = 3 / h = 4 | h = 3 is excluded explicitly (`main.tex:125`); h = 4 satisfies (h−3)a ≥ 1 in GHM (`sec_paths_boundary.tex:12`) |
| 3/4 density | Cor 3.16 (`sec_absorption.tex:183`) is correct, since p ≤ n/2 |
| \|M\| = 2 | Lemma 3.1: the r ≥ 2 matching claim holds; Thm 3.7: n = 2 is excluded (`:82`); Type 2 with \|M_i\| = 2 forces M_i ≅ I₂ (`sec_fork_free.tex:139`); r = 2 in Thm 3.11: the complete case (`:139`) works |
| m = 1 in Lemma 2.2 | The bound gives b, which is correct |
| m = 2 runs in cluster lifting | `sec_fork_free.tex:122`; \|V\| ≥ 3 is the right guard |

---

## 5. Exposition, simplification and editorial suggestions

1. **Split or restructure.** Possible split:
   - (a) the engine plus Thm 1.5 (P_h-free and linear forests): short and striking;
   - (b) bounded tree-independence;
   - (c) stars, clique joins and fork-free.

   If the paper is kept as one, lead with Thm 1.5.
2. **Cut the abstract** (`main.tex:46`) to about 150 words with no explicit constants. Phrase results as "Chvátal's conjecture holds within the class of H-free graphs", not "resolving Chvátal's conjecture for…".
3. **Add an appendix** quoting the external theorems (DMP, DJMV, GHM) verbatim, with definitions.
4. **Replace exact constants by "an explicit constant"** in the theorem statements, and move the arithmetic to a table. Explain where 1728 = 8·M₅ comes from. Precision such as C_fork's 13-digit coefficients (`main.tex:150`) adds nothing.
5. **Add figures** for:
   - the auxiliary graph G⁺ and the trimming step (Thm 2.6);
   - OFF/ON toggling on a spoked path (Thm 2.13);
   - the Euler-tour temporary matching (Lemma 3.1).
6. **Unpack the run-on proofs** (e.g. `sec_routing.tex:96`, `sec_tree_alpha.tex:95, 107-109`) into numbered claims.
7. **Move Props 5.6, 5.8 and 5.9 and Remark 5.7** to a short "limits of the method" appendix, and drop "sharp" and "essential".
8. **Lean.** Give a stable artifact with a DOI, the theorem statement in the paper, and a one-paragraph correspondence between the Lean definitions and the paper's. Until then, remove "formally verified" from the abstract or qualify it heavily.
9. **Citations.** Verify every one against the actual source, starting with Huang2026 and every theorem number cited.

---

**Bottom line.** I found no mathematical error in the arguments as written, and the central engine looks sound. That is not the same as a verified paper. Two load-bearing external statements (DMP Thm 1.6 and DJMV) are not quoted. The Lean claim cannot be checked from the manuscript. Several citations and table entries are unverified or misleading. The exposition is too compressed for the significance of the claims. With M1–M8 addressed, the P_h-free and tree-independence results would be strong candidates for JCTB or Combinatorica.

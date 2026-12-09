import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Subcubic T-Connector Packing Theorems

This file establishes axiom-free Lean 4 theorems for packing edge-disjoint `T`-connectors
in finite graphs with subcubic nonterminals:

1. **Frank–Király–Kriesell (2003) Hypergraph Spanning-Tree Packing Theorem**
   (`frank_kiraly_kriesell`): A finite hypergraph `h : E → Finset V` contains `k` pairwise
   disjoint spanning trees (selecting at most one edge `{u, v} ⊆ h e` per hyperedge `e`)
   whenever every partition `π` of `V` is crossed by at least `k * (|π| - 1)` hyperedges.
2. **Tutte–Nash-Williams (1961) Multigraph Tree-Packing Theorem**
   (`tutte_nash_williams_multigraph`): Every `2k`-edge-connected finite multigraph contains
   `k` pairwise edge-disjoint spanning trees.
3. **Subcubic Even-Nonterminal `T`-Connector Packing** (`subcubic_even_tconnector_packing`)
   and **Exact Even-Subgraph Equivalence** (`subcubic_tconnector_of_even_subgraph`,
   `even_subgraph_of_tconnector_packing`): In a graph `F` with `F.degree u ≤ 3` for all
   `u ∉ Z`, if `F` has an even-nonterminal subgraph `F' ≤ F` in which `Z` is `2k`-edge-connected,
   then `F` contains `k` pairwise edge-disjoint `Z`-connectors (exact `2k` bound).
4. **Subcubic Independent-Nonterminals `T`-Connector Packing**
   (`subcubic_indep_nonterminals_tconnector_packing`): If `W \ Z` is an independent set with
   `F.degree u ≤ 3` for `u ∉ Z` and `Z` is `3k`-edge-connected, then `F` contains `k` pairwise
   edge-disjoint `Z`-connectors (exact `3k` bound).
5. **Two-Terminal `T`-Connector Packing** (`subcubic_two_terminals_tconnector_packing`):
   If `Z.card = 2` and `Z` is `k`-edge-connected, then `F` contains `k` pairwise edge-disjoint
   `Z`-connectors (exact `k` bound via augmenting-path max-flow/min-cut).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset
open scoped Classical

section CoreDefs

/-- A `Z`-connector in a subcubic-nonterminal graph `F`: a subgraph `H ≤ F` connecting all
terminals `Z` such that every nonterminal `u ∉ Z` has even degree in `H`. -/
def IsTConnectorSubcubic {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (H : SimpleGraph W) : Prop :=
  H ≤ F ∧ (∀ z1 ∈ Z, ∀ z2 ∈ Z, H.Reachable z1 z2) ∧ (∀ u : W, u ∉ Z → Even (H.degree u))

/-- Number of edges of `F` crossing the cut `(S, Sᶜ)`. -/
noncomputable def cutCard {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (S : Finset W) : ℕ :=
  (F.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v))).card

/-- The cut cardinality equals the sum over `u ∈ S` of neighbors of `u` outside `S`. -/
lemma cutCard_eq_sum {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (S : Finset W) :
    cutCard F S = ∑ u ∈ S, (F.neighborFinset u \ S).card := by
  unfold cutCard
  let f : W × W → Sym2 W := fun p => s(p.1, p.2)
  let P : Finset (W × W) := S.biUnion (fun u => (F.neighborFinset u \ S).image (fun v => (u, v)))
  have hP_card : P.card = ∑ u ∈ S, (F.neighborFinset u \ S).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [← hP_card]
  symm
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨u, huS, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨v, hv, rfl⟩
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hv
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    exact ⟨hv.1, u, huS, v, Finset.mem_compl.mpr hv.2, rfl⟩
  · intro p1 hp1 p2 hp2 hfeq
    rcases Finset.mem_biUnion.mp hp1 with ⟨u1, hu1S, hp1'⟩
    rcases Finset.mem_image.mp hp1' with ⟨v1, hv1, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨u2, hu2S, hp2'⟩
    rcases Finset.mem_image.mp hp2' with ⟨v2, hv2, rfl⟩
    rw [Finset.mem_sdiff] at hv1 hv2
    rcases Sym2.eq_iff.mp hfeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu2S hv1.2
  · intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨heF, u, huS, v, hvSc, rfl⟩
    have hvS : v ∉ S := Finset.mem_compl.mp hvSc
    refine ⟨(u, v), ?_, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_image.mpr ⟨v, ?_, rfl⟩⟩
    exact Finset.mem_sdiff.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact heF, hvS⟩

lemma cutCard_compl {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (S : Finset W) :
    cutCard F Sᶜ = cutCard F S := by
  unfold cutCard
  congr 1
  ext e
  simp only [Finset.mem_filter, compl_compl]
  constructor
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨he, u, hu, v, hv, rfl⟩
    exact ⟨he, v, hv, u, hu, Sym2.eq_swap⟩

lemma cutCard_mono {W : Type*} [Fintype W] [DecidableEq W]
    {F1 F2 : SimpleGraph W} (h : F1 ≤ F2) (S : Finset W) :
    cutCard F1 S ≤ cutCard F2 S := by
  unfold cutCard
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
  exact ⟨SimpleGraph.edgeSet_mono h he.1, he.2⟩

/-- If `H` connects a vertex in `S` to a vertex in `Sᶜ`, then `cutCard H S ≥ 1`. -/
lemma cutCard_pos_of_reachable {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {S : Finset W} {u v : W}
    (hu : u ∈ S) (hv : v ∈ Sᶜ) (hreach : H.Reachable u v) :
    1 ≤ cutCard H S := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact absurd hu (Finset.mem_compl.mp hv)
  | @cons a b c hab w ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · unfold cutCard
      refine Finset.card_pos.mpr ⟨s(a, b), ?_⟩
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hab, a, hu, b, Finset.mem_compl.mpr hb, rfl⟩

end CoreDefs

section ForestLemmasPure

variable {V : Type*}

/-- Adding a single edge `s(u, v)` to a simple graph `G`. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Deleting a single edge `e` from a simple graph `G`. -/
def delEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  G.deleteEdges {e}

lemma addEdge_adj {G : SimpleGraph V} {u v a b : V} (huv : u ≠ v) :
    (addEdge G u v).Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simp only [addEdge, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩

lemma delEdge_adj {G : SimpleGraph V} {e : Sym2 V} {a b : V} :
    (delEdge G e).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ e := by
  simp [delEdge, SimpleGraph.deleteEdges_adj]

lemma delEdge_le (G : SimpleGraph V) (e : Sym2 V) : delEdge G e ≤ G :=
  SimpleGraph.deleteEdges_le _

lemma addEdge_delEdge_eq {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    addEdge (delEdge G s(u, v)) u v = G := by
  ext a b
  rw [addEdge_adj huv.ne, delEdge_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact huv
    · exact huv.symm
  · intro hab
    by_cases h : s(a, b) = s(u, v)
    · exact Or.inr (Sym2.eq_iff.mp h)
    · exact Or.inl ⟨hab, h⟩

lemma delEdge_comm (G : SimpleGraph V) (e1 e2 : Sym2 V) :
    delEdge (delEdge G e1) e2 = delEdge (delEdge G e2) e1 := by
  ext a b
  simp only [delEdge_adj]
  tauto

lemma delEdge_addEdge_comm {G : SimpleGraph V} {u v : V} {e : Sym2 V}
    (huv : u ≠ v) (hne : s(u, v) ≠ e) :
    delEdge (addEdge G u v) e = addEdge (delEdge G e) u v := by
  ext a b
  rw [delEdge_adj, addEdge_adj huv, addEdge_adj huv, delEdge_adj]
  constructor
  · rintro ⟨hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne'⟩
    · exact Or.inl ⟨hG, hne'⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨hG, hne'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl hG, hne'⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), hne⟩
    · rw [Sym2.eq_swap]
      exact ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), hne⟩

lemma reachable_mono {G1 G2 : SimpleGraph V} (h : G1 ≤ G2) {a b : V}
    (hr : G1.Reachable a b) : G2.Reachable a b :=
  hr.map (SimpleGraph.Hom.ofLE h)

lemma isAcyclic_mono {G1 G2 : SimpleGraph V} (h : G1 ≤ G2) (h2 : G2.IsAcyclic) :
    G1.IsAcyclic := by
  intro v c hc
  exact h2 (c.map (SimpleGraph.Hom.ofLE h)) (hc.map (fun _ _ hxy => hxy))

lemma walk_map_transfer {G1 G2 : SimpleGraph V} (hle : G1 ≤ G2) {a b : V}
    (w : G2.Walk a b) (hsub : ∀ e ∈ w.edges, e ∈ G1.edgeSet) :
    (w.transfer G1 hsub).map (SimpleGraph.Hom.ofLE hle) = w := by
  induction w with
  | nil => rfl
  | @cons x y z hxy w ih =>
    dsimp only [SimpleGraph.Walk.transfer, SimpleGraph.Walk.map]
    congr 1
    exact ih _

/-- Reachability in `addEdge G u v` splits into: already reachable in `G`, or routed through `u-v`. -/
lemma reachable_addEdge_iff {G : SimpleGraph V} {u v a b : V} (huv : u ≠ v) :
    (addEdge G u v).Reachable a b ↔
      G.Reachable a b ∨ (G.Reachable a u ∧ G.Reachable v b) ∨
        (G.Reachable a v ∧ G.Reachable u b) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hxy w ih =>
      rw [addEdge_adj huv] at hxy
      rcases hxy with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hG.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hG.reachable.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hG.reachable.trans h1, h2⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
  · have hle : G ≤ addEdge G u v := le_sup_left
    have huv' : (addEdge G u v).Adj u v := (addEdge_adj huv).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reachable_mono hle h
    · exact (reachable_mono hle h1).trans (huv'.reachable.trans (reachable_mono hle h2))
    · exact (reachable_mono hle h1).trans (huv'.symm.reachable.trans (reachable_mono hle h2))

/-- A walk in `addEdge G u v` avoiding `s(u, v)` yields reachability in `G`. -/
lemma reachable_of_walk_not_mem_edge {G : SimpleGraph V} {u v a b : V} (huv : u ≠ v)
    (w : (addEdge G u v).Walk a b) (hnot : s(u, v) ∉ w.edges) : G.Reachable a b := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    rw [addEdge_adj huv] at hxy
    rcases hxy with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hG.reachable.trans (ih hnot.2)
    · exact absurd rfl hnot.1
    · exact absurd Sym2.eq_swap hnot.1

/-- If a trail `w` in `addEdge G u v` uses `s(u, v)`, then `w` connects its endpoints to `u` and `v`
inside `G`. -/
lemma endpoints_reachable_of_trail_mem_edge {G : SimpleGraph V} {u v a b : V} (huv : u ≠ v)
    (w : (addEdge G u v).Walk a b) (hnodup : w.edges.Nodup) (hmem : s(u, v) ∈ w.edges) :
    (G.Reachable a u ∧ G.Reachable v b) ∨ (G.Reachable a v ∧ G.Reachable u b) := by
  induction w with
  | nil => simp at hmem
  | @cons x y z hxy w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    rcases hmem with heq | hmem'
    · have hrest : G.Reachable y z := reachable_of_walk_not_mem_edge huv w (heq ▸ hnodup.1)
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hrest⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hrest⟩
    · rw [addEdge_adj huv] at hxy
      have hG : G.Adj x y := by
        rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd hmem' hnodup.1
        · rw [Sym2.eq_swap] at hnodup
          exact absurd hmem' hnodup.1
      rcases ih hnodup.2 hmem' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hG.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hG.reachable.trans h1, h2⟩

/-- Adding an edge between two vertices in distinct connected components of an acyclic graph
preserves acyclicity. -/
lemma isAcyclic_addEdge {G : SimpleGraph V} (hG : G.IsAcyclic) {u v : V}
    (hnot : ¬ G.Reachable u v) : (addEdge G u v).IsAcyclic := by
  have huv : u ≠ v := fun h => hnot (h ▸ SimpleGraph.Reachable.refl _)
  intro w c hc
  by_cases huses : s(u, v) ∈ c.edges
  · rcases endpoints_reachable_of_trail_mem_edge huv c hc.isTrail.edges_nodup huses with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnot (h1.symm.trans h2.symm)
    · exact hnot (h2.trans h1)
  · have hsub : ∀ e ∈ c.edges, e ∈ G.edgeSet := by
      intro e he
      have he' := c.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he' ⊢
        rw [addEdge_adj huv] at he'
        rcases he' with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact absurd he huses
        · rw [Sym2.eq_swap] at he
          exact absurd he huses
    let cG : G.Walk w w := c.transfer G (fun e he => hsub e he)
    have hcG : cG.IsCycle := by
      have hmap := walk_map_transfer (le_sup_left : G ≤ addEdge G u v) c hsub
      rw [← hmap] at hc
      exact SimpleGraph.Walk.IsCycle.of_map hc
    exact hG cG hcG

/-- Deleting an edge `s(u, v)` from an acyclic graph disconnects `u` and `v`. -/
lemma not_reachable_delEdge_of_isAcyclic {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u v : V} (huv : F.Adj u v) : ¬ (delEdge F s(u, v)).Reachable u v := by
  intro hr
  obtain ⟨w⟩ := hr
  let p := w.toPath
  have hp_not : s(u, v) ∉ p.1.edges := by
    intro hmem
    have he := p.1.edges_subset_edgeSet hmem
    rw [SimpleGraph.mem_edgeSet, delEdge_adj] at he
    exact he.2 rfl
  let pF : F.Walk u v := p.1.map (SimpleGraph.Hom.ofLE (delEdge_le F s(u, v)))
  have hpF_path : pF.IsPath := p.2.map (fun _ _ h => h)
  have h1 : (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv.ne])
  have heq : pF = SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil :=
    congrArg Subtype.val ((hF.subsingleton_path u v).elim ⟨pF, hpF_path⟩ ⟨_, h1⟩)
  have hmemF : s(u, v) ∈ pF.edges := by rw [heq]; simp
  have hmem_map : s(u, v) ∈ p.1.edges := by
    simpa [pF, SimpleGraph.Walk.edges_map] using hmemF
  exact hp_not hmem_map

/-- Single-edge exchange in a forest: if `x = s(u, v) ∈ F` and `(a, b)` connects the two components
of `F - x` inside the same component of `F`, then `(F - x) + (a, b)` is acyclic and has the exact
same reachability relation as `F`. -/
lemma forest_exchange_one {F : SimpleGraph V} (hF : F.IsAcyclic) {u v a b : V}
    (huv : F.Adj u v) (hFab : F.Reachable a b) (hnot : ¬ (delEdge F s(u, v)).Reachable a b) :
    (addEdge (delEdge F s(u, v)) a b).IsAcyclic ∧
      ∀ p q : V, (addEdge (delEdge F s(u, v)) a b).Reachable p q ↔ F.Reachable p q := by
  set F' := delEdge F s(u, v)
  have hF'_acyc : F'.IsAcyclic := isAcyclic_mono (delEdge_le F _) hF
  have hab : a ≠ b := fun h => hnot (h ▸ SimpleGraph.Reachable.refl _)
  have hF_eq : addEdge F' u v = F := addEdge_delEdge_eq huv
  have hsplit : (F'.Reachable a u ∧ F'.Reachable v b) ∨ (F'.Reachable a v ∧ F'.Reachable u b) := by
    rw [← hF_eq, reachable_addEdge_iff huv.ne] at hFab
    rcases hFab with h | h | h
    · exact absurd h hnot
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨isAcyclic_addEdge hF'_acyc hnot, fun p q => ?_⟩
  rw [reachable_addEdge_iff hab, ← hF_eq, reachable_addEdge_iff huv.ne]
  rcases hsplit with ⟨hau, hvb⟩ | ⟨hav, hub⟩
  · constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1.trans hau, hvb.trans h2⟩)
      · exact Or.inr (Or.inr ⟨h1.trans hvb.symm, hau.symm.trans h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1.trans hau.symm, hvb.symm.trans h2⟩)
      · exact Or.inr (Or.inr ⟨h1.trans hvb, hau.trans h2⟩)
  · constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h1.trans hav, hub.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1.trans hub.symm, hav.symm.trans h2⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h1.trans hub, hav.trans h2⟩)
      · exact Or.inr (Or.inl ⟨h1.trans hav.symm, hub.symm.trans h2⟩)

/-- Triangular multi-edge exchange in a forest: replacing `x_1, ..., x_r` with `y_1, ..., y_r`
when each `y_i` crosses `F - x_i` (inside `F`) and no `y_i` crosses `F - x_j` for `i < j`
yields an acyclic graph with the exact same reachability relation as `F`. -/
lemma forest_triangular_exchange :
    ∀ (r : ℕ) (F : SimpleGraph V) (x : Fin r → V × V) (y : Fin r → V × V),
      F.IsAcyclic →
      (∀ i, F.Adj (x i).1 (x i).2) →
      (∀ i j, i ≠ j → s((x i).1, (x i).2) ≠ s((x j).1, (x j).2)) →
      (∀ i, F.Reachable (y i).1 (y i).2) →
      (∀ i, ¬ (delEdge F s((x i).1, (x i).2)).Reachable (y i).1 (y i).2) →
      (∀ i j, i < j → (delEdge F s((x j).1, (x j).2)).Reachable (y i).1 (y i).2) →
      ((F.deleteEdges (Set.range (fun i => s((x i).1, (x i).2)))) ⊔
          SimpleGraph.fromEdgeSet (Set.range (fun i => s((y i).1, (y i).2)))).IsAcyclic ∧
        (∀ p q : V,
          ((F.deleteEdges (Set.range (fun i => s((x i).1, (x i).2)))) ⊔
            SimpleGraph.fromEdgeSet (Set.range (fun i => s((y i).1, (y i).2)))).Reachable p q ↔
            F.Reachable p q) ∧
        (∀ i j, i ≠ j → s((y i).1, (y i).2) ≠ s((y j).1, (y j).2)) ∧
        (∀ i, s((y i).1, (y i).2) ∉
          (F.deleteEdges (Set.range (fun j => s((x j).1, (x j).2)))).edgeSet) := by
  intro r
  induction r with
  | zero =>
    intro F x y hF _ _ _ _ _
    have hEq :
        (F.deleteEdges (Set.range (fun i : Fin 0 => s((x i).1, (x i).2)))) ⊔
          SimpleGraph.fromEdgeSet
            (Set.range (fun i : Fin 0 => s((y i).1, (y i).2))) = F := by
      ext a b
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEq]; exact hF
    · intro p q; rw [hEq]
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ r ih =>
    intro F x y hF hx_adj hx_inj hy_reach hy_cross hy_tri
    set e0 := s((x 0).1, (x 0).2)
    set F1 := addEdge (delEdge F e0) (y 0).1 (y 0).2
    have h1 := forest_exchange_one hF (hx_adj 0) (hy_reach 0) (hy_cross 0)
    have hy0_ne : (y 0).1 ≠ (y 0).2 := fun h =>
      hy_cross 0 (h ▸ SimpleGraph.Reachable.refl _)
    have hdel_eq : ∀ j : Fin r,
        (∀ p q : V, (delEdge F1 s((x j.succ).1, (x j.succ).2)).Reachable p q ↔
          (delEdge F s((x j.succ).1, (x j.succ).2)).Reachable p q) ∧
        s((y 0).1, (y 0).2) ≠ s((x j.succ).1, (x j.succ).2) := by
      intro j
      set ej := s((x j.succ).1, (x j.succ).2)
      set H := delEdge F ej
      have hH_acyc : H.IsAcyclic := isAcyclic_mono (delEdge_le F ej) hF
      have he0_ne_ej : e0 ≠ ej := hx_inj 0 j.succ (Fin.succ_ne_zero j).symm
      have hx0_H : H.Adj (x 0).1 (x 0).2 := (delEdge_adj).mpr ⟨hx_adj 0, he0_ne_ej⟩
      have hy0_H : H.Reachable (y 0).1 (y 0).2 := hy_tri 0 j.succ (Fin.succ_pos j)
      have hy0_not_del : ¬ (delEdge H e0).Reachable (y 0).1 (y 0).2 := by
        intro hr
        apply hy_cross 0
        exact reachable_mono (by rw [delEdge_comm]; exact delEdge_le _ _) hr
      have hy0_ne_ej : s((y 0).1, (y 0).2) ≠ ej := by
        intro heq
        have hnot_ej := not_reachable_delEdge_of_isAcyclic hF (hx_adj j.succ)
        rcases Sym2.eq_iff.mp heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2'] at hy0_H; exact hnot_ej hy0_H
        · rw [h1', h2'] at hy0_H; exact hnot_ej hy0_H.symm
      have hcomm : delEdge F1 ej = addEdge (delEdge H e0) (y 0).1 (y 0).2 := by
        change delEdge (addEdge (delEdge F e0) (y 0).1 (y 0).2) ej = _
        rw [delEdge_addEdge_comm hy0_ne hy0_ne_ej, delEdge_comm]
      have hex := forest_exchange_one hH_acyc hx0_H hy0_H hy0_not_del
      refine ⟨fun p q => ?_, hy0_ne_ej⟩
      rw [hcomm]
      exact hex.2 p q
    have hx_adj1 : ∀ j : Fin r, F1.Adj (x j.succ).1 (x j.succ).2 := by
      intro j
      have hne : s((x j.succ).1, (x j.succ).2) ≠ e0 :=
        hx_inj j.succ 0 (Fin.succ_ne_zero j)
      exact (addEdge_adj hy0_ne).mpr (Or.inl ((delEdge_adj).mpr ⟨hx_adj j.succ, hne⟩))
    have hIH := ih F1 (fun j => x j.succ) (fun j => y j.succ) h1.1 hx_adj1
      (fun i j hij => hx_inj i.succ j.succ (fun h => hij (Fin.succ_injective _ h)))
      (fun j => (h1.2 _ _).mpr (hy_reach j.succ))
      (fun j hr => hy_cross j.succ ((hdel_eq j).1 _ _ |>.mp hr))
      (fun i j hij => (hdel_eq j).1 _ _ |>.mpr (hy_tri i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)))
    set Xall : Set (Sym2 V) := Set.range (fun i : Fin (r + 1) => s((x i).1, (x i).2))
    set Xtail : Set (Sym2 V) := Set.range (fun j : Fin r => s((x j.succ).1, (x j.succ).2))
    set Yall : Set (Sym2 V) := Set.range (fun i : Fin (r + 1) => s((y i).1, (y i).2))
    set Ytail : Set (Sym2 V) := Set.range (fun j : Fin r => s((y j.succ).1, (y j.succ).2))
    have hXall_eq : Xall = insert e0 Xtail := by
      ext e
      simp only [Xall, Xtail, Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
      tauto
    have hYall_eq : Yall = insert s((y 0).1, (y 0).2) Ytail := by
      ext e
      simp only [Yall, Ytail, Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ]
      tauto
    have hy0_not_Xtail : s((y 0).1, (y 0).2) ∉ Xtail := by
      simp only [Xtail, Set.mem_range, not_exists]
      intro j heq
      exact (hdel_eq j).2 heq.symm
    have hgraph_eq :
        F.deleteEdges Xall ⊔ SimpleGraph.fromEdgeSet Yall =
          F1.deleteEdges Xtail ⊔ SimpleGraph.fromEdgeSet Ytail := by
      ext a b
      simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
        hXall_eq, hYall_eq, Set.mem_insert_iff, not_or]
      have hF1_adj : F1.Adj a b ↔ (F.Adj a b ∧ s(a, b) ≠ e0) ∨
          (a = (y 0).1 ∧ b = (y 0).2) ∨ (a = (y 0).2 ∧ b = (y 0).1) := by
        simp only [F1, addEdge_adj hy0_ne, delEdge_adj]
      rw [hF1_adj]
      constructor
      · rintro (⟨hFab, hne0, hnotX⟩ | ⟨hmemY, hab⟩)
        · exact Or.inl ⟨Or.inl ⟨hFab, hne0⟩, hnotX⟩
        · rcases hmemY with heq | hYtail
          · refine Or.inl ⟨Or.inr (Sym2.eq_iff.mp heq), ?_⟩
            rw [heq]; exact hy0_not_Xtail
          · exact Or.inr ⟨hYtail, hab⟩
      · rintro (⟨⟨hFab, hne0⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hnotX⟩ | ⟨hYtail, hab⟩)
        · exact Or.inl ⟨hFab, hne0, hnotX⟩
        · exact Or.inr ⟨Or.inl rfl, hy0_ne⟩
        · exact Or.inr ⟨Or.inl Sym2.eq_swap, hy0_ne.symm⟩
        · exact Or.inr ⟨Or.inr hYtail, hab⟩
    have hy0_not_F_del : s((y 0).1, (y 0).2) ∉ (F.deleteEdges Xall).edgeSet := by
      intro hmem
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj, hXall_eq] at hmem
      have : (delEdge F e0).Adj (y 0).1 (y 0).2 :=
        (delEdge_adj).mpr ⟨hmem.1, fun h => hmem.2 (Or.inl h)⟩
      exact hy_cross 0 this.reachable
    have hy0_ne_ytail : ∀ j : Fin r, s((y 0).1, (y 0).2) ≠ s((y j.succ).1, (y j.succ).2) := by
      intro j heq
      have hmem : s((y j.succ).1, (y j.succ).2) ∈ (F1.deleteEdges Xtail).edgeSet := by
        rw [← heq, SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
        exact ⟨(addEdge_adj hy0_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hy0_not_Xtail⟩
      exact hIH.2.2.2 j hmem
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgraph_eq]; exact hIH.1
    · intro p q
      rw [hgraph_eq, hIH.2.1 p q, h1.2 p q]
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd rfl hij
        · intro _; exact hy0_ne_ytail j'
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; exact (hy0_ne_ytail i').symm
        · intro hij; exact hIH.2.2.1 i' j' (fun h => hij (congrArg Fin.succ h))
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact hy0_not_F_del
      · intro hmem
        apply hIH.2.2.2 i'
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj] at hmem ⊢
        rw [hXall_eq, Set.mem_insert_iff, not_or] at hmem
        exact ⟨(addEdge_adj hy0_ne).mpr (Or.inl ((delEdge_adj).mpr ⟨hmem.1, hmem.2.1⟩)), hmem.2.2⟩

/-- Deleting a set of edges `S` from an acyclic graph `F` leaves `u, v` reachable iff
deleting each individual edge of `S` leaves `u, v` reachable. -/
lemma reachable_deleteEdges_iff_forall {F : SimpleGraph V} (hF : F.IsAcyclic)
    (S : Set (Sym2 V)) {u v : V} :
    (F.deleteEdges S).Reachable u v ↔
      F.Reachable u v ∧ ∀ e ∈ S, (delEdge F e).Reachable u v := by
  constructor
  · intro hr
    refine ⟨reachable_mono (SimpleGraph.deleteEdges_le S) hr, fun e he => ?_⟩
    exact reachable_mono (SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr he)) hr
  · rintro ⟨⟨w⟩, hall⟩
    let p := w.toPath
    have hp_avoid : ∀ e ∈ p.1.edges, e ∉ S := by
      intro e he heS
      obtain ⟨q⟩ := hall e heS
      let q' := q.toPath
      let qF : F.Walk u v := q'.1.map (SimpleGraph.Hom.ofLE (delEdge_le F e))
      have hqF_path : qF.IsPath := q'.2.map (fun _ _ h => h)
      have heq : qF = p.1 :=
        congrArg Subtype.val ((hF.subsingleton_path u v).elim ⟨qF, hqF_path⟩ p)
      have hmem : e ∈ qF.edges := heq ▸ he
      have hmem' : e ∈ q'.1.edges := by simpa [qF, SimpleGraph.Walk.edges_map] using hmem
      have hsub := q'.1.edges_subset_edgeSet hmem'
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hsub
        exact (delEdge_adj.mp hsub).2 rfl
    have hp_sub : ∀ e ∈ p.1.edges, e ∈ (F.deleteEdges S).edgeSet := by
      intro e he
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
      exact ⟨p.1.edges_subset_edgeSet he, hp_avoid e he⟩
    exact ⟨p.1.transfer (F.deleteEdges S) hp_sub⟩

end ForestLemmasPure

section ForestLemmasFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Deleting one edge from an acyclic graph increases the number of connected components by 1. -/
lemma card_connectedComponent_delEdge {F : SimpleGraph V} (hF : F.IsAcyclic)
    {u v : V} (huv : F.Adj u v) :
    Nat.card (delEdge F s(u, v)).ConnectedComponent = Nat.card F.ConnectedComponent + 1 := by
  set F' := delEdge F s(u, v)
  have hnot : ¬ F'.Reachable u v := not_reachable_delEdge_of_isAcyclic hF huv
  have hF_eq : addEdge F' u v = F := addEdge_delEdge_eq huv
  let φ : F'.ConnectedComponent → F.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (delEdge_le F s(u, v)))
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨w, rfl⟩ := c.exists_rep
    exact ⟨F'.connectedComponentMk w, rfl⟩
  let cv := F'.connectedComponentMk v
  let cu := F'.connectedComponentMk u
  have hcuv : cu ≠ cv := by
    intro h
    exact hnot (SimpleGraph.ConnectedComponent.exact h)
  have hφ_uv : φ cu = φ cv := by
    change F.connectedComponentMk u = F.connectedComponentMk v
    exact SimpleGraph.ConnectedComponent.sound huv.reachable
  have hφ_eq : ∀ c1 c2 : F'.ConnectedComponent,
      φ c1 = φ c2 ↔ c1 = c2 ∨ (c1 = cu ∧ c2 = cv) ∨ (c1 = cv ∧ c2 = cu) := by
    intro c1 c2
    induction c1 using SimpleGraph.ConnectedComponent.ind with
    | _ a =>
      induction c2 using SimpleGraph.ConnectedComponent.ind with
      | _ b =>
        change F.connectedComponentMk a = F.connectedComponentMk b ↔ _
        simp only [cu, cv, SimpleGraph.ConnectedComponent.eq]
        rw [← hF_eq, reachable_addEdge_iff huv.ne]
        constructor
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
        · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
          · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  let e : {c : F'.ConnectedComponent // c ≠ cv} ≃ F.ConnectedComponent :=
    Equiv.ofBijective (fun x => φ x.1) ⟨
      fun x y hxy => by
        apply Subtype.ext
        rcases (hφ_eq x.1 y.1).mp hxy with h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd h2 y.2
        · exact absurd h1 x.2,
      fun c => by
        obtain ⟨c', rfl⟩ := hφ_surj c
        by_cases h : c' = cv
        · exact ⟨⟨cu, hcuv⟩, h ▸ hφ_uv⟩
        · exact ⟨⟨c', h⟩, rfl⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hcard_e := Fintype.card_congr e
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard_e
  have hpos : 1 ≤ Fintype.card F'.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cv⟩
  omega

/-- Deleting a finite set `S ⊆ F.edgeFinset` of edges from an acyclic graph increases the number
of connected components by `S.card`. -/
lemma card_connectedComponent_deleteEdges {F : SimpleGraph V} (hF : F.IsAcyclic)
    (S : Finset (Sym2 V)) (hS : S ⊆ F.edgeFinset) :
    Nat.card (F.deleteEdges (S : Set (Sym2 V))).ConnectedComponent =
      Nat.card F.ConnectedComponent + S.card := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    simp
  | @insert e S' heS' ih =>
    have heF : e ∈ F.edgeFinset := hS (Finset.mem_insert_self e S')
    have hS'sub : S' ⊆ (delEdge F e).edgeFinset := by
      intro e' he'
      have he'F : e' ∈ F.edgeFinset := hS (Finset.mem_insert_of_mem he')
      rw [SimpleGraph.mem_edgeFinset] at he'F ⊢
      rw [delEdge, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨he'F, fun h => heS' (h ▸ he')⟩
    have hdel_eq : F.deleteEdges ((insert e S' : Finset (Sym2 V)) : Set (Sym2 V)) =
        (delEdge F e).deleteEdges (S' : Set (Sym2 V)) := by
      ext a b
      simp [delEdge, SimpleGraph.deleteEdges_adj]
    rw [hdel_eq, ih (isAcyclic_mono (delEdge_le F e) hF) hS'sub, Finset.card_insert_of_notMem heS']
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at heF
      rw [card_connectedComponent_delEdge hF heF]
      omega

/-- Every finite acyclic graph `F` on `V` satisfies `F.edgeFinset.card + c(F) = |V|`. -/
lemma forest_edge_card_add_components {F : SimpleGraph V} (hF : F.IsAcyclic) :
    F.edgeFinset.card + Nat.card F.ConnectedComponent = Fintype.card V := by
  have h := card_connectedComponent_deleteEdges hF F.edgeFinset (Subset.refl _)
  have hbot : F.deleteEdges (F.edgeFinset : Set (Sym2 V)) = ⊥ := by
    ext a b
    simp
  rw [hbot] at h
  have hbot_card : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
    rw [Nat.card_eq_fintype_card]
    symm
    refine Fintype.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩)
    · intro u v heq
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
      cases w with
      | nil => rfl
      | cons hadj _ => exact False.elim hadj
    · intro c
      exact c.exists_rep
  omega

/-- Every finite connected simple graph on `V` has at least `|V| - 1` edges. -/
lemma connected_edge_card_ge {G : SimpleGraph V} (hG : G.Connected) :
    Fintype.card V - 1 ≤ G.edgeFinset.card := by
  let S : Finset (SimpleGraph V) := Finset.univ.filter (fun H => H ≤ G ∧ H.Connected)
  have hS_ne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩⟩
  obtain ⟨T, hTS, hTmin⟩ := S.exists_min_image (fun H => H.edgeFinset.card) hS_ne
  rw [Finset.mem_filter] at hTS
  obtain ⟨_, hTle, hTconn⟩ := hTS
  have hTacyc : T.IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ y _ hxy w =>
      have hw_avoid : s(v, y) ∉ w.edges := by
        have hnod := hc.isTrail.edges_nodup
        rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnod
        exact hnod.1
      have hdel_conn : (delEdge T s(v, y)).Connected := by
        refine { preconnected := fun a b => ?_, nonempty := hG.nonempty }
        have hab : T.Reachable a b := hTconn a b
        rw [← addEdge_delEdge_eq hxy, reachable_addEdge_iff hxy.ne] at hab
        have hyv : (delEdge T s(v, y)).Reachable y v := by
          have hw_sub : ∀ e ∈ w.edges, e ∈ (delEdge T s(v, y)).edgeSet := by
            intro e he
            rw [delEdge, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨w.edges_subset_edgeSet he, fun h => hw_avoid (h ▸ he)⟩
          exact ⟨w.transfer (delEdge T s(v, y)) hw_sub⟩
        rcases hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exact h1.trans (hyv.symm.trans h2)
        · exact h1.trans (hyv.trans h2)
      have hmem : delEdge T s(v, y) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (delEdge_le T _).trans hTle, hdel_conn⟩
      have hle_card := hTmin (delEdge T s(v, y)) hmem
      have hlt_card : (delEdge T s(v, y)).edgeFinset.card < T.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (delEdge_le T _) he
        · have hmemT : s(v, y) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
          rw [← heq, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, delEdge_adj] at hmemT
          exact hmemT.2 rfl
      omega
  have hcomp1 : Nat.card T.ConnectedComponent = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    refine ⟨T.connectedComponentMk hTconn.nonempty.some, fun c => ?_⟩
    obtain ⟨u, rfl⟩ := c.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hTconn u _)
  have hTcard := forest_edge_card_add_components hTacyc
  have hmono : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (fun e he => SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.edgeSet_mono hTle (SimpleGraph.mem_edgeFinset.mp he)))
  omega

end ForestLemmasFinite

section FrankKiralyKriesell

/-- Number of hyperedges crossing the partition induced by `π : V → α`. -/
noncomputable def hyperCrossCount {V E α : Type*} [Fintype E]
    (h : E → Finset V) (π : V → α) : ℕ :=
  (Finset.univ.filter (fun e : E => ∃ u ∈ h e, ∃ v ∈ h e, π u ≠ π v)).card

lemma hyperCrossCount_le_card {V E α : Type*} [Fintype E]
    {h : E → Finset V} {π : V → α} {R : Finset E}
    (hsub : ∀ e : E, e ∉ R → ∀ u ∈ h e, ∀ v ∈ h e, π u = π v) :
    hyperCrossCount h π ≤ R.card := by
  unfold hyperCrossCount
  apply Finset.card_le_card
  intro e he
  rw [Finset.mem_filter] at he
  rcases he.2 with ⟨u, hu, v, hv, hne⟩
  by_contra hnotR
  exact hne (hsub e hnotR u hu v hv)

/-- Frank–Király–Kriesell partition condition for packing `k` spanning trees in hypergraph `h`. -/
def HyperPartitionCond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (h : E → Finset V) (k : ℕ) : Prop :=
  ∀ π : V → V, k * ((Finset.univ.image π).card - 1) ≤ hyperCrossCount h π

/-- Transfer `HyperPartitionCond` to partitions valued in any type `α`. -/
lemma hyperPartitionCond_any {V E α : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq α]
    {h : E → Finset V} {k : ℕ} (hcond : HyperPartitionCond h k) (π : V → α) :
    k * ((Finset.univ.image π).card - 1) ≤ hyperCrossCount h π := by
  let I : Finset α := Finset.univ.image π
  have hcard_le : Fintype.card I ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact Finset.card_image_le
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let π' : V → V := fun v => emb ⟨π v, Finset.mem_image_of_mem π (Finset.mem_univ v)⟩
  have hiff : ∀ u v : V, π' u = π' v ↔ π u = π v := by
    intro u v
    constructor
    · intro heq
      exact congrArg Subtype.val (emb.injective heq)
    · intro heq
      simp only [π', heq]
  have himg : (Finset.univ.image π').card = I.card := by
    have heq : Finset.univ.image π' = I.attach.image emb := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_attach, I]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨⟨π v, Finset.mem_image_of_mem π (Finset.mem_univ v)⟩, rfl⟩
      · rintro ⟨⟨a, ha⟩, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨v, _, rfl⟩
        exact ⟨v, rfl⟩
    rw [heq, Finset.card_image_of_injective _ emb.injective, Finset.card_attach]
  have hcross : hyperCrossCount h π' = hyperCrossCount h π := by
    unfold hyperCrossCount
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hiff]
  have hspec := hcond π'
  rw [himg, hcross] at hspec
  exact hspec

/-- A partial packing of `k` disjoint forests in a hypergraph `h : E → Finset V`. -/
structure HyperPacking {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (h : E → Finset V) (k : ℕ) where
  color : E → Option (Fin k)
  rep : E → V × V
  rep_mem : ∀ e j, color e = some j →
    (rep e).1 ∈ h e ∧ (rep e).2 ∈ h e ∧ (rep e).1 ≠ (rep e).2
  edge_inj : ∀ j e1 e2, color e1 = some j → color e2 = some j →
    s((rep e1).1, (rep e1).2) = s((rep e2).1, (rep e2).2) → e1 = e2
  acyclic : ∀ j : Fin k,
    (SimpleGraph.fromEdgeSet
      {e' : Sym2 V | ∃ e : E, color e = some j ∧ e' = s((rep e).1, (rep e).2)}).IsAcyclic

namespace HyperPacking

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {h : E → Finset V} {k : ℕ}

def forest (P : HyperPacking h k) (j : Fin k) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet
    {e' : Sym2 V | ∃ e : E, P.color e = some j ∧ e' = s((P.rep e).1, (P.rep e).2)}

noncomputable def usedEdges (P : HyperPacking h k) (j : Fin k) : Finset E :=
  Finset.univ.filter (fun e => P.color e = some j)

noncomputable def size (P : HyperPacking h k) : ℕ :=
  (Finset.univ.filter (fun e => (P.color e).isSome)).card

lemma forest_adj_iff (P : HyperPacking h k) (j : Fin k) (a b : V) :
    (P.forest j).Adj a b ↔
      ∃ e : E, P.color e = some j ∧ s(a, b) = s((P.rep e).1, (P.rep e).2) := by
  simp only [forest, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨e, hc, heq⟩, _⟩
    exact ⟨e, hc, heq⟩
  · rintro ⟨e, hc, heq⟩
    refine ⟨⟨e, hc, heq⟩, ?_⟩
    have hne := (P.rep_mem e j hc).2.2
    intro hab
    rw [hab] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (h1.symm.trans h2)
    · exact hne (h2.symm.trans h1)

lemma rep_adj (P : HyperPacking h k) {e : E} {j : Fin k} (hc : P.color e = some j) :
    (P.forest j).Adj (P.rep e).1 (P.rep e).2 :=
  (P.forest_adj_iff j _ _).mpr ⟨e, hc, rfl⟩

lemma edgeFinset_card_eq_usedEdges (P : HyperPacking h k) (j : Fin k) :
    (P.forest j).edgeFinset.card = (P.usedEdges j).card := by
  symm
  refine Finset.card_bij (fun e _ => s((P.rep e).1, (P.rep e).2)) ?_ ?_ ?_
  · intro e he
    rw [usedEdges, Finset.mem_filter] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact P.rep_adj he.2
  · intro e1 he1 e2 he2 heq
    rw [usedEdges, Finset.mem_filter] at he1 he2
    exact P.edge_inj j e1 e2 he1.2 he2.2 heq
  · intro e' he'
    induction e' using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, P.forest_adj_iff] at he'
      rcases he' with ⟨e, hc, heq⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, heq.symm⟩

lemma forest_isAcyclic (P : HyperPacking h k) (j : Fin k) : (P.forest j).IsAcyclic :=
  P.acyclic j

/-- Empty packing with all hyperedges unused. -/
noncomputable def empty [Nonempty V] (h : E → Finset V) (k : ℕ) : HyperPacking h k where
  color := fun _ => none
  rep := fun _ => (Classical.arbitrary V, Classical.arbitrary V)
  rep_mem := fun _ _ hc => by simp at hc
  edge_inj := fun _ _ _ hc => by simp at hc
  acyclic := fun _ => by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hxy _ =>
      simp at hxy

end HyperPacking

/-- Auxiliary Case 1 of Frank–Király–Kriesell: an augmenting chain strictly increases size. -/
private lemma fkk_augment_of_chain {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    {h : E → Finset V} {k : ℕ} (P : HyperPacking h k)
    (haug : ∃ e0 : E, P.color e0 = none ∧
      ∃ t : E,
        Relation.ReflTransGen
          (fun e1 e2 => ∃ j : Fin k, P.color e2 = some j ∧
            ∃ u ∈ h e1, ∃ v ∈ h e1,
              ¬ (delEdge (P.forest j) s((P.rep e2).1, (P.rep e2).2)).Reachable u v) e0 t ∧
        (∃ j : Fin k, ∃ u ∈ h t, ∃ v ∈ h t, ¬ (P.forest j).Reachable u v)) :
    ∃ P' : HyperPacking h k, P'.size = P.size + 1 := by
  let inTarget : E → Prop := fun e =>
    ∃ j : Fin k, ∃ u ∈ h e, ∃ v ∈ h e, ¬ (P.forest j).Reachable u v
  let arrow : E → E → Prop := fun e1 e2 =>
    ∃ j : Fin k, P.color e2 = some j ∧
      ∃ u ∈ h e1, ∃ v ∈ h e1,
        ¬ (delEdge (P.forest j) s((P.rep e2).1, (P.rep e2).2)).Reachable u v
  let ValidChain : List E → Prop := fun L =>
    ∃ hne : L ≠ [],
      P.color (L.head hne) = none ∧
      inTarget (L.getLast hne) ∧
      ∀ i (hi : i + 1 < L.length), arrow (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)
  have hex_chain : ∃ n : ℕ, ∃ L : List E, L.length = n ∧ ValidChain L := by
    rcases haug with ⟨e0, he0_none, t, hrt, ht⟩
    have hlist : ∀ a b, Relation.ReflTransGen arrow a b →
        ∃ L : List E, ∃ hne : L ≠ [], L.head hne = a ∧ L.getLast hne = b ∧
          ∀ i (hi : i + 1 < L.length), arrow (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi) := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        refine ⟨[b], List.cons_ne_nil _ _, rfl, rfl, fun i hi => by simp at hi⟩
      | @head x y hxy _ ih =>
        rcases ih with ⟨L, hne, hhead, hlast, hstep⟩
        refine ⟨x :: L, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · rw [List.getLast_cons hne]; exact hlast
        · intro i hi
          cases i with
          | zero =>
            have h0 : (x :: L)[0] = x := rfl
            have h1 : (x :: L)[1]'(by simpa using hi) = L.head hne := by
              cases L with
              | nil => exact absurd rfl hne
              | cons z zs => rfl
            rw [h0, h1, hhead]
            exact hxy
          | succ i' =>
            exact hstep i' (by simpa using hi)
    rcases hlist e0 t hrt with ⟨L, hne, hhead, hlast, hstep⟩
    exact ⟨L.length, L, rfl, hne, hhead ▸ he0_none, hlast ▸ ht, hstep⟩
  obtain ⟨L, hLlen, hLne, hLhead, hLlast, hLstep⟩ := Nat.find_spec hex_chain
  have hLmin : ∀ L' : List E, ValidChain L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hLlen]
    exact Nat.find_min' hex_chain ⟨L', rfl, hL'⟩
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  let m : ℕ := L.length - 1
  have hLm : m + 1 = L.length := Nat.sub_add_cancel hLpos
  let ev : Fin (m + 1) → E := fun i => L[i.1]'(hLm ▸ i.2)
  have hev0_none : P.color (ev 0) = none := by
    have h0 : ev 0 = L.head hLne := by simp [ev, List.head_eq_getElem_zero]
    rw [h0]; exact hLhead
  have hev_last_T : inTarget (ev (Fin.last m)) := by
    have hl : ev (Fin.last m) = L.getLast hLne := by
      simp [ev, List.getLast_eq_getElem, m]
    rw [hl]; exact hLlast
  have hev_step : ∀ i : Fin m, arrow (ev i.castSucc) (ev i.succ) := fun i =>
    hLstep i.1 (by omega)
  have hev_used : ∀ i : Fin m, (P.color (ev i.succ)).isSome := by
    intro i
    by_contra hnone
    have hcol : P.color (ev i.succ) = none := Option.not_isSome_iff_eq_none.mp hnone
    let L' := L.drop (i.1 + 1)
    have hL'len : L'.length = L.length - (i.1 + 1) := List.length_drop
    have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL'valid : ValidChain L' := by
      refine ⟨hL'ne, ?_, ?_, ?_⟩
      · have : L'.head hL'ne = ev i.succ := by
          simp [L', ev, List.head_eq_getElem_zero]
        rw [this]; exact hcol
      · have : L'.getLast hL'ne = L.getLast hLne := by
          simp [L', List.getLast_drop hL'ne]
        rw [this]; exact hLlast
      · intro j hj
        have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[i.1 + 1 + j]'(by omega) := by simp [L']
        have h2 : L'[j + 1]'hj = L[i.1 + 1 + j + 1]'(by omega) := by simp [L', Nat.add_assoc]
        rw [h1, h2]
        exact hLstep (i.1 + 1 + j) (by omega)
    have hle := hLmin L' hL'valid
    omega
  have hev_not_T : ∀ i : Fin m, ¬ inTarget (ev i.castSucc) := by
    intro i hT
    let L' := L.take (i.1 + 1)
    have hL'len : L'.length = i.1 + 1 := by rw [List.length_take]; omega
    have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL'valid : ValidChain L' := by
      refine ⟨hL'ne, ?_, ?_, ?_⟩
      · have : L'.head hL'ne = L.head hLne := by
          simp [L', List.head_eq_getElem_zero]
        rw [this]; exact hLhead
      · have : L'.getLast hL'ne = ev i.castSucc := by
          simp [L', ev, List.getLast_eq_getElem, hL'len]
        rw [this]; exact hT
      · intro j hj
        have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := List.getElem_take
        have h2 : L'[j + 1]'hj = L[j + 1]'(by omega) := List.getElem_take
        rw [h1, h2]
        exact hLstep j (by omega)
    have hle := hLmin L' hL'valid
    omega
  have hev_no_shortcut : ∀ (a b : Fin (m + 1)), a.1 + 1 < b.1 → ¬ arrow (ev a) (ev b) := by
    intro a b hab harr
    let L' := L.take (a.1 + 1) ++ L.drop b.1
    have hL1len : (L.take (a.1 + 1)).length = a.1 + 1 := by rw [List.length_take]; omega
    have hL2len : (L.drop b.1).length = L.length - b.1 := List.length_drop
    have hL'len : L'.length = (a.1 + 1) + (L.length - b.1) := by
      rw [List.length_append, hL1len, hL2len]
    have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL2ne : L.drop b.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL1ne : L.take (a.1 + 1) ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL'valid : ValidChain L' := by
      refine ⟨hL'ne, ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hL1ne]
        have : (L.take (a.1 + 1)).head hL1ne = L.head hLne := by
          simp [List.head_eq_getElem_zero]
        rw [this]; exact hLhead
      · rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_drop hL2ne]
        exact hLlast
      · intro j hj
        by_cases hja : j + 1 < a.1 + 1
        · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : j < (L.take (a.1 + 1)).length)]
          have h2 : L'[j + 1]'hj = L[j + 1]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : j + 1 < (L.take (a.1 + 1)).length)]
          rw [h1, h2]
          exact hLstep j (by omega)
        · by_cases hjeq : j = a.1
          · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = ev a := by
              subst hjeq
              simp [L', ev, List.getElem_append_left (by omega : a.1 < (L.take (a.1 + 1)).length)]
            have h2 : L'[j + 1]'hj = ev b := by
              subst hjeq
              simp [L', ev, List.getElem_append_right (by omega : (L.take (a.1 + 1)).length ≤ a.1 + 1),
                hL1len]
            rw [h1, h2]
            exact harr
          · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[b.1 + (j - (a.1 + 1))]'(by omega) := by
              simp [L', List.getElem_append_right (by omega : (L.take (a.1 + 1)).length ≤ j),
                hL1len]
            have h2 : L'[j + 1]'hj = L[b.1 + (j - (a.1 + 1)) + 1]'(by omega) := by
              have hsub : j + 1 - (a.1 + 1) = j - (a.1 + 1) + 1 := by omega
              simp [L', List.getElem_append_right (by omega : (L.take (a.1 + 1)).length ≤ j + 1),
                hL1len, hsub, Nat.add_assoc]
            rw [h1, h2]
            exact hLstep (b.1 + (j - (a.1 + 1))) (by omega)
    have hle := hLmin L' hL'valid
    omega
  have hev_no_repeat : ∀ a b : Fin (m + 1), ev a = ev b → a.1 < b.1 → False := by
    intro a b heq hab
    let L' := L.take a.1 ++ L.drop b.1
    have hL1len : (L.take a.1).length = a.1 := by rw [List.length_take]; omega
    have hL2len : (L.drop b.1).length = L.length - b.1 := List.length_drop
    have hL'len : L'.length = a.1 + (L.length - b.1) := by
      rw [List.length_append, hL1len, hL2len]
    have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL2ne : L.drop b.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL'valid : ValidChain L' := by
      refine ⟨hL'ne, ?_, ?_, ?_⟩
      · by_cases ha0 : a.1 = 0
        · have hL1nil : L.take a.1 = [] := by simp [ha0]
          have hhead' : L'.head hL'ne = ev b := by
            simp [L', hL1nil, ev, List.head_eq_getElem_zero]
          rw [hhead', ← heq]
          have : a = 0 := Fin.ext ha0
          rw [this]; exact hev0_none
        · have hL1ne : L.take a.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.head_append_of_ne_nil hL1ne]
          have : (L.take a.1).head hL1ne = L.head hLne := by
            simp [List.head_eq_getElem_zero]
          rw [this]; exact hLhead
      · rw [List.getLast_append_of_ne_nil _ hL2ne, List.getLast_drop hL2ne]
        exact hLlast
      · intro j hj
        by_cases hja : j + 1 < a.1
        · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : j < (L.take a.1).length)]
          have h2 : L'[j + 1]'hj = L[j + 1]'(by omega) := by
            simp [L', List.getElem_append_left (by omega : j + 1 < (L.take a.1).length)]
          rw [h1, h2]
          exact hLstep j (by omega)
        · by_cases hjeq : j + 1 = a.1
          · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := by
              simp [L', List.getElem_append_left (by omega : j < (L.take a.1).length)]
            have h2 : L'[j + 1]'hj = ev b := by
              simp [L', ev, hL1len, hjeq]
            rw [h1, h2, ← heq]
            simpa [ev, hjeq] using hLstep j (by omega)
          · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[b.1 + (j - a.1)]'(by omega) := by
              simp [L', List.getElem_append_right (by omega : (L.take a.1).length ≤ j), hL1len]
            have h2 : L'[j + 1]'hj = L[b.1 + (j - a.1) + 1]'(by omega) := by
              have hsub : j + 1 - a.1 = j - a.1 + 1 := by omega
              simp [L', List.getElem_append_right (by omega : (L.take a.1).length ≤ j + 1),
                hL1len, hsub, Nat.add_assoc]
            rw [h1, h2]
            exact hLstep (b.1 + (j - a.1)) (by omega)
    have hle := hLmin L' hL'valid
    omega
  have hev_inj : Function.Injective ev := by
    intro a b heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hab | hba
    · exact hev_no_repeat a b heq hab
    · exact hev_no_repeat b a heq.symm hba
  -- Extract witnesses
  let jstar : Fin k := Classical.choose hev_last_T
  have hjstar_spec := Classical.choose_spec hev_last_T
  let ustar : V := Classical.choose hjstar_spec
  have hustar_spec := Classical.choose_spec hjstar_spec
  let vstar : V := Classical.choose hustar_spec.2
  have hvstar_spec := Classical.choose_spec hustar_spec.2
  have hustar_mem : ustar ∈ h (ev (Fin.last m)) := hustar_spec.1
  have hvstar_mem : vstar ∈ h (ev (Fin.last m)) := hvstar_spec.1
  have huvstar_not : ¬ (P.forest jstar).Reachable ustar vstar := hvstar_spec.2
  have huvstar_ne : ustar ≠ vstar := fun heq =>
    huvstar_not (heq ▸ SimpleGraph.Reachable.refl _)
  let stepJ : Fin m → Fin k := fun i => Classical.choose (hev_step i)
  have hstepJ_col : ∀ i : Fin m, P.color (ev i.succ) = some (stepJ i) :=
    fun i => (Classical.choose_spec (hev_step i)).1
  let stepU : Fin m → V := fun i =>
    Classical.choose (Classical.choose_spec (hev_step i)).2
  let stepV : Fin m → V := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hev_step i)).2).2
  have hstepU_mem : ∀ i : Fin m, stepU i ∈ h (ev i.castSucc) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hev_step i)).2).1
  have hstepV_mem : ∀ i : Fin m, stepV i ∈ h (ev i.castSucc) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hev_step i)).2).2).1
  have hstep_cross : ∀ i : Fin m,
      ¬ (delEdge (P.forest (stepJ i)) s((P.rep (ev i.succ)).1, (P.rep (ev i.succ)).2)).Reachable
          (stepU i) (stepV i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hev_step i)).2).2).2
  have hstep_ne : ∀ i : Fin m, stepU i ≠ stepV i := fun i heq =>
    hstep_cross i (heq ▸ SimpleGraph.Reachable.refl _)
  have hstep_reach : ∀ i : Fin m, (P.forest (stepJ i)).Reachable (stepU i) (stepV i) := by
    intro i
    by_contra hnr
    exact hev_not_T i ⟨stepJ i, stepU i, hstepU_mem i, stepV i, hstepV_mem i, hnr⟩
  let color' : E → Option (Fin k) := fun e =>
    if h1 : ∃ i : Fin m, e = ev i.castSucc then
      some (stepJ (Classical.choose h1))
    else if e = ev (Fin.last m) then
      some jstar
    else
      P.color e
  let rep' : E → V × V := fun e =>
    if h1 : ∃ i : Fin m, e = ev i.castSucc then
      (stepU (Classical.choose h1), stepV (Classical.choose h1))
    else if e = ev (Fin.last m) then
      (ustar, vstar)
    else
      P.rep e
  have hcol'_cast : ∀ i : Fin m, color' (ev i.castSucc) = some (stepJ i) := by
    intro i
    have hex' : ∃ i' : Fin m, ev i.castSucc = ev i'.castSucc := ⟨i, rfl⟩
    simp only [color', dif_pos hex']
    have hi' : Classical.choose hex' = i :=
      Fin.castSucc_injective m (hev_inj (Classical.choose_spec hex').symm)
    rw [hi']
  have hrep'_cast : ∀ i : Fin m, rep' (ev i.castSucc) = (stepU i, stepV i) := by
    intro i
    have hex' : ∃ i' : Fin m, ev i.castSucc = ev i'.castSucc := ⟨i, rfl⟩
    simp only [rep', dif_pos hex']
    have hi' : Classical.choose hex' = i :=
      Fin.castSucc_injective m (hev_inj (Classical.choose_spec hex').symm)
    rw [hi']
  have hlast_not_cast : ¬ ∃ i : Fin m, ev (Fin.last m) = ev i.castSucc := by
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last i).ne (hev_inj hi).symm
  have hcol'_last : color' (ev (Fin.last m)) = some jstar := by simp [color', hlast_not_cast]
  have hrep'_last : rep' (ev (Fin.last m)) = (ustar, vstar) := by simp [rep', hlast_not_cast]
  have hcol'_other : ∀ e, (∀ i : Fin (m + 1), e ≠ ev i) → color' e = P.color e := by
    intro e hall
    have h1 : ¬ ∃ i : Fin m, e = ev i.castSucc := by rintro ⟨i, rfl⟩; exact hall i.castSucc rfl
    have h2 : e ≠ ev (Fin.last m) := hall (Fin.last m)
    simp [color', h1, h2]
  have hrep'_other : ∀ e, (∀ i : Fin (m + 1), e ≠ ev i) → rep' e = P.rep e := by
    intro e hall
    have h1 : ¬ ∃ i : Fin m, e = ev i.castSucc := by rintro ⟨i, rfl⟩; exact hall i.castSucc rfl
    have h2 : e ≠ ev (Fin.last m) := hall (Fin.last m)
    simp [rep', h1, h2]
  have hrep'_mem : ∀ e j, color' e = some j →
      (rep' e).1 ∈ h e ∧ (rep' e).2 ∈ h e ∧ (rep' e).1 ≠ (rep' e).2 := by
    intro e j hc
    by_cases h1 : ∃ i : Fin m, e = ev i.castSucc
    · rcases h1 with ⟨i, rfl⟩
      rw [hrep'_cast]
      exact ⟨hstepU_mem i, hstepV_mem i, hstep_ne i⟩
    · by_cases h2 : e = ev (Fin.last m)
      · subst h2
        rw [hrep'_last]
        exact ⟨hustar_mem, hvstar_mem, huvstar_ne⟩
      · have hall : ∀ i : Fin (m + 1), e ≠ ev i := fun i =>
          Fin.lastCases h2 (fun i' heq => h1 ⟨i', heq⟩) i
        rw [hcol'_other e hall] at hc
        rw [hrep'_other e hall]
        exact P.rep_mem e j hc
  have hcolor_ok : ∀ j : Fin k,
      (SimpleGraph.fromEdgeSet
        {e' : Sym2 V | ∃ e : E, color' e = some j ∧ e' = s((rep' e).1, (rep' e).2)}).IsAcyclic ∧
      (∀ e1 e2, color' e1 = some j → color' e2 = some j →
        s((rep' e1).1, (rep' e1).2) = s((rep' e2).1, (rep' e2).2) → e1 = e2) := by
    intro j
    let Iset : Finset (Fin m) := Finset.univ.filter (fun i => stepJ i = j)
    let Ilist : List (Fin m) := Iset.sort (· ≤ ·)
    let r : ℕ := Ilist.length
    let idx : Fin r → Fin m := fun t => Ilist[t.1]'t.2
    have hidx_mem : ∀ t : Fin r, stepJ (idx t) = j := by
      intro t
      have hm : idx t ∈ Ilist := List.getElem_mem t.2
      rw [Finset.mem_sort] at hm
      exact (Finset.mem_filter.mp hm).2
    have hidx_mono : ∀ t1 t2 : Fin r, t1 < t2 → idx t1 < idx t2 := by
      intro t1 t2 hlt
      have hsorted := Iset.pairwise_sort (· ≤ ·)
      have hnodup := Iset.sort_nodup (· ≤ ·)
      have hle : idx t1 ≤ idx t2 := List.pairwise_iff_getElem.mp hsorted t1.1 t2.1 t1.2 t2.2 hlt
      have hne : idx t1 ≠ idx t2 := by
        intro heq
        exact hlt.ne ((List.nodup_iff_injective_getElem.mp hnodup) heq)
      exact lt_of_le_of_ne hle hne
    have hidx_surj : ∀ i : Fin m, stepJ i = j → ∃ t : Fin r, idx t = i := by
      intro i hi
      have hm : i ∈ Ilist := (Finset.mem_sort _).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hm
      exact ⟨⟨n, hn⟩, rfl⟩
    let x : Fin r → V × V := fun t => P.rep (ev (idx t).succ)
    let y : Fin r → V × V := fun t => (stepU (idx t), stepV (idx t))
    have hx_col : ∀ t : Fin r, P.color (ev (idx t).succ) = some j := fun t => by
      rw [hstepJ_col, hidx_mem t]
    have hx_adj : ∀ t : Fin r, (P.forest j).Adj (x t).1 (x t).2 := fun t => P.rep_adj (hx_col t)
    have hx_inj : ∀ t1 t2 : Fin r, t1 ≠ t2 → s((x t1).1, (x t1).2) ≠ s((x t2).1, (x t2).2) := by
      intro t1 t2 hne heq
      have hev_eq := P.edge_inj j _ _ (hx_col t1) (hx_col t2) heq
      have hidx_eq : idx t1 = idx t2 := Fin.succ_injective m (hev_inj hev_eq)
      rcases lt_trichotomy t1 t2 with hlt | rfl | hgt
      · exact (hidx_mono t1 t2 hlt).ne hidx_eq
      · exact hne rfl
      · exact (hidx_mono t2 t1 hgt).ne hidx_eq.symm
    have hy_reach : ∀ t : Fin r, (P.forest j).Reachable (y t).1 (y t).2 := fun t => by
      rw [← hidx_mem t]; exact hstep_reach (idx t)
    have hy_cross : ∀ t : Fin r, ¬ (delEdge (P.forest j) s((x t).1, (x t).2)).Reachable (y t).1 (y t).2 :=
      fun t => by rw [← hidx_mem t]; exact hstep_cross (idx t)
    have hy_tri : ∀ t1 t2 : Fin r, t1 < t2 →
        (delEdge (P.forest j) s((x t2).1, (x t2).2)).Reachable (y t1).1 (y t1).2 := by
      intro t1 t2 hlt
      by_contra hnr
      have hidx_lt : (idx t1).1 < (idx t2).1 := hidx_mono t1 t2 hlt
      exact hev_no_shortcut (idx t1).castSucc (idx t2).succ (by simp; omega)
        ⟨j, hx_col t2, stepU (idx t1), hstepU_mem (idx t1), stepV (idx t1), hstepV_mem (idx t1), hnr⟩
    let Xset : Set (Sym2 V) := Set.range (fun t : Fin r => s((x t).1, (x t).2))
    let Yset : Set (Sym2 V) := Set.range (fun t : Fin r => s((y t).1, (y t).2))
    let F_out : SimpleGraph V := (P.forest j).deleteEdges Xset ⊔ SimpleGraph.fromEdgeSet Yset
    have htri := forest_triangular_exchange r (P.forest j) x y (P.forest_isAcyclic j)
      hx_adj hx_inj hy_reach hy_cross hy_tri
    have hkeep_iff : ∀ e : E, (∀ i : Fin (m + 1), e ≠ ev i) → P.color e = some j →
        s((P.rep e).1, (P.rep e).2) ∈ ((P.forest j).deleteEdges Xset).edgeSet := by
      intro e hall hc
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
      refine ⟨by rw [SimpleGraph.mem_edgeSet]; exact P.rep_adj hc, ?_⟩
      simp only [Xset, Set.mem_range, not_exists]
      intro t heq
      have he_eq := P.edge_inj j _ _ (hx_col t) hc heq
      exact hall (idx t).succ he_eq.symm
    have hdel_mem_iff : ∀ e' : Sym2 V, e' ∈ ((P.forest j).deleteEdges Xset).edgeSet ↔
        ∃ e : E, (∀ i : Fin (m + 1), e ≠ ev i) ∧ P.color e = some j ∧
          e' = s((P.rep e).1, (P.rep e).2) := by
      intro e'
      constructor
      · intro he'
        rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he'
        induction e' using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, P.forest_adj_iff] at he'
          rcases he'.1 with ⟨e, hc, heq⟩
          refine ⟨e, ?_, hc, heq⟩
          intro i hcontra
          subst hcontra
          revert hc heq
          refine Fin.cases ?_ (fun i' => ?_) i
          · intro hc _
            rw [hev0_none] at hc; simp at hc
          · intro hc heq
            have hi' : stepJ i' = j := Option.some.inj ((hstepJ_col i').symm.trans hc)
            obtain ⟨t, rfl⟩ := hidx_surj i' hi'
            apply he'.2
            simp only [Xset, Set.mem_range]
            exact ⟨t, heq.symm⟩
      · rintro ⟨e, hall, hc, rfl⟩
        exact hkeep_iff e hall hc
    have hcol'_eq_j : ∀ e : E, color' e = some j ↔
        (∃ t : Fin r, e = ev (idx t).castSucc) ∨
        (j = jstar ∧ e = ev (Fin.last m)) ∨
        ((∀ i : Fin (m + 1), e ≠ ev i) ∧ P.color e = some j) := by
      intro e
      by_cases h1 : ∃ i : Fin m, e = ev i.castSucc
      · rcases h1 with ⟨i, rfl⟩
        rw [hcol'_cast]
        constructor
        · intro hc
          have hi : stepJ i = j := Option.some.inj hc
          obtain ⟨t, rfl⟩ := hidx_surj i hi
          exact Or.inl ⟨t, rfl⟩
        · rintro (⟨t, heq⟩ | ⟨_, heq⟩ | ⟨hall, _⟩)
          · have : i = idx t := Fin.castSucc_injective m (hev_inj heq)
            rw [this, hidx_mem t]
          · exact absurd heq.symm (fun h => hlast_not_cast ⟨i, h⟩)
          · exact absurd rfl (hall i.castSucc)
      · by_cases h2 : e = ev (Fin.last m)
        · subst h2
          rw [hcol'_last]
          constructor
          · intro hc
            exact Or.inr (Or.inl ⟨(Option.some.inj hc).symm, rfl⟩)
          · rintro (⟨t, heq⟩ | ⟨rfl, _⟩ | ⟨hall, _⟩)
            · exact absurd heq (fun h => hlast_not_cast ⟨idx t, h⟩)
            · rfl
            · exact absurd rfl (hall (Fin.last m))
        · have hall : ∀ i : Fin (m + 1), e ≠ ev i := fun i =>
            Fin.lastCases h2 (fun i' heq => h1 ⟨i', heq⟩) i
          rw [hcol'_other e hall]
          constructor
          · intro hc; exact Or.inr (Or.inr ⟨hall, hc⟩)
          · rintro (⟨t, heq⟩ | ⟨_, heq⟩ | ⟨_, hc⟩)
            · exact absurd heq (hall (idx t).castSucc)
            · exact absurd heq h2
            · exact hc
    set G' := SimpleGraph.fromEdgeSet
      {e' : Sym2 V | ∃ e : E, color' e = some j ∧ e' = s((rep' e).1, (rep' e).2)}
    have hG'_adj : ∀ a b : V, G'.Adj a b ↔
        F_out.Adj a b ∨ (j = jstar ∧ (s(a, b) = s(ustar, vstar))) := by
      intro a b
      have hF_out_adj : F_out.Adj a b ↔
          s(a, b) ∈ ((P.forest j).deleteEdges Xset).edgeSet ∨
          (∃ t : Fin r, s(a, b) = s((y t).1, (y t).2)) := by
        simp only [F_out, SimpleGraph.sup_adj, SimpleGraph.mem_edgeSet,
          SimpleGraph.fromEdgeSet_adj, Yset, Set.mem_range]
        constructor
        · rintro (h | ⟨⟨t, ht⟩, _⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t, ht.symm⟩
        · rintro (h | ⟨t, ht⟩)
          · exact Or.inl h
          · refine Or.inr ⟨⟨t, ht.symm⟩, ?_⟩
            intro hab; rw [hab] at ht
            rcases Sym2.eq_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hstep_ne (idx t) (h1.symm.trans h2)
            · exact hstep_ne (idx t) (h2.symm.trans h1)
      rw [hF_out_adj, hdel_mem_iff]
      simp only [G', SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨e, hc, heq⟩, _⟩
        rcases (hcol'_eq_j e).mp hc with ⟨t, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hall, hcP⟩
        · rw [hrep'_cast] at heq
          exact Or.inl (Or.inr ⟨t, heq⟩)
        · rw [hrep'_last] at heq
          exact Or.inr ⟨rfl, heq⟩
        · rw [hrep'_other e hall] at heq
          exact Or.inl (Or.inl ⟨e, hall, hcP, heq⟩)
      · rintro ((⟨e, hall, hcP, heq⟩ | ⟨t, heq⟩) | ⟨rfl, heq⟩)
        · refine ⟨⟨e, (hcol'_eq_j e).mpr (Or.inr (Or.inr ⟨hall, hcP⟩)), ?_⟩, ?_⟩
          · rw [hrep'_other e hall]; exact heq
          · intro hab; rw [hab] at heq
            have hne := (P.rep_mem e j hcP).2.2
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne (h1.symm.trans h2)
            · exact hne (h2.symm.trans h1)
        · refine ⟨⟨ev (idx t).castSucc, (hcol'_eq_j _).mpr (Or.inl ⟨t, rfl⟩), ?_⟩, ?_⟩
          · rw [hrep'_cast]; exact heq
          · intro hab; rw [hab] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hstep_ne (idx t) (h1.symm.trans h2)
            · exact hstep_ne (idx t) (h2.symm.trans h1)
        · refine ⟨⟨ev (Fin.last m), (hcol'_eq_j _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩, ?_⟩
          · rw [hrep'_last]; exact heq
          · intro hab; rw [hab] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact huvstar_ne (h1.symm.trans h2)
            · exact huvstar_ne (h2.symm.trans h1)
    have hG'_acyc : G'.IsAcyclic := by
      by_cases hj : j = jstar
      · subst hj
        have hEq : G' = addEdge F_out ustar vstar := by
          ext a b
          rw [hG'_adj, addEdge_adj huvstar_ne]
          simp
        rw [hEq]
        exact isAcyclic_addEdge htri.1 (fun hr => huvstar_not ((htri.2.1 ustar vstar).mp hr))
      · have hEq : G' = F_out := by
          ext a b
          rw [hG'_adj]
          simp [hj]
        rw [hEq]
        exact htri.1
    have hG'_inj : ∀ e1 e2, color' e1 = some j → color' e2 = some j →
        s((rep' e1).1, (rep' e1).2) = s((rep' e2).1, (rep' e2).2) → e1 = e2 := by
      intro e1 e2 hc1 hc2 heq
      have huvstar_not_F_out : j = jstar → s(ustar, vstar) ∉ F_out.edgeSet := by
        intro rfl hmem
        rw [SimpleGraph.mem_edgeSet] at hmem
        exact huvstar_not ((htri.2.1 ustar vstar).mp hmem.reachable)
      rcases (hcol'_eq_j e1).mp hc1 with ⟨t1, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hall1, hcP1⟩ <;>
      rcases (hcol'_eq_j e2).mp hc2 with ⟨t2, rfl⟩ | ⟨hj2, rfl⟩ | ⟨hall2, hcP2⟩
      · rw [hrep'_cast, hrep'_cast] at heq
        have : t1 = t2 := by
          by_contra hne
          exact htri.2.2.1 t1 t2 hne heq
        rw [this]
      · subst hj2
        rw [hrep'_cast, hrep'_last] at heq
        exfalso
        apply huvstar_not_F_out rfl
        rw [← heq, SimpleGraph.mem_edgeSet]
        refine Or.inr ⟨?_, hstep_ne (idx t1)⟩
        exact ⟨t1, rfl⟩
      · rw [hrep'_cast, hrep'_other e2 hall2] at heq
        exfalso
        apply htri.2.2.2 t1
        rw [heq]
        exact hkeep_iff e2 hall2 hcP2
      · rw [hrep'_last, hrep'_cast] at heq
        exfalso
        apply huvstar_not_F_out rfl
        rw [heq, SimpleGraph.mem_edgeSet]
        refine Or.inr ⟨?_, hstep_ne (idx t2)⟩
        exact ⟨t2, rfl⟩
      · rfl
      · rw [hrep'_last, hrep'_other e2 hall2] at heq
        exfalso
        apply huvstar_not_F_out rfl
        rw [heq]
        exact SimpleGraph.edgeSet_mono le_sup_left (hkeep_iff e2 hall2 hcP2)
      · rw [hrep'_other e1 hall1, hrep'_cast] at heq
        exfalso
        apply htri.2.2.2 t2
        rw [← heq]
        exact hkeep_iff e1 hall1 hcP1
      · subst hj2
        rw [hrep'_other e1 hall1, hrep'_last] at heq
        exfalso
        apply huvstar_not_F_out rfl
        rw [← heq]
        exact SimpleGraph.edgeSet_mono le_sup_left (hkeep_iff e1 hall1 hcP1)
      · rw [hrep'_other e1 hall1, hrep'_other e2 hall2] at heq
        exact P.edge_inj j e1 e2 hcP1 hcP2 heq
    exact ⟨hG'_acyc, hG'_inj⟩
  let P' : HyperPacking h k :=
    { color := color'
      rep := rep'
      rep_mem := hrep'_mem
      edge_inj := fun j => (hcolor_ok j).2
      acyclic := fun j => (hcolor_ok j).1 }
  have hP'_dom : Finset.univ.filter (fun e => (P'.color e).isSome) =
      insert (ev 0) (Finset.univ.filter (fun e => (P.color e).isSome)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, P']
    by_cases h1 : ∃ i : Fin m, e = ev i.castSucc
    · rcases h1 with ⟨i, rfl⟩
      rw [hcol'_cast]
      simp only [Option.isSome_some, true_iff]
      by_cases hi0 : i.1 = 0
      · exact Or.inl (by congr 1; exact Fin.ext hi0)
      · refine Or.inr ?_
        have hprev := hev_used ⟨i.1 - 1, by omega⟩
        have hidx_eq : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i.castSucc :=
          Fin.ext (by simp; omega)
        rwa [hidx_eq] at hprev
    · by_cases h2 : e = ev (Fin.last m)
      · subst h2
        rw [hcol'_last]
        simp only [Option.isSome_some, true_iff]
        by_cases hm0 : m = 0
        · exact Or.inl (by congr 1; exact Fin.ext (by simp [hm0]))
        · refine Or.inr ?_
          have hprev := hev_used ⟨m - 1, by omega⟩
          have hidx_eq : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
            Fin.ext (by simp; omega)
          rwa [hidx_eq] at hprev
      · have hall : ∀ i : Fin (m + 1), e ≠ ev i := fun i =>
          Fin.lastCases h2 (fun i' heq => h1 ⟨i', heq⟩) i
        rw [hcol'_other e hall]
        have hne0 : e ≠ ev 0 := hall 0
        simp [hne0]
  have he0_not_in : ev 0 ∉ Finset.univ.filter (fun e => (P.color e).isSome) := by
    simp [hev0_none]
  refine ⟨P', ?_⟩
  unfold HyperPacking.size
  rw [hP'_dom, Finset.card_insert_of_notMem he0_not_in]

/-- Auxiliary Case 2 of Frank–Király–Kriesell: absence of an augmenting chain yields a partition
violating `HyperPartitionCond`. -/
private lemma fkk_contradiction_of_no_chain {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    {h : E → Finset V} {k : ℕ} (hcond : HyperPartitionCond h k) (P : HyperPacking h k)
    (j0 : Fin k) (hnotconn : ¬ (P.forest j0).Connected)
    (hnoaug : ∀ e0 : E, P.color e0 = none →
      ¬ ∃ t : E,
        Relation.ReflTransGen
          (fun e1 e2 => ∃ j : Fin k, P.color e2 = some j ∧
            ∃ u ∈ h e1, ∃ v ∈ h e1,
              ¬ (delEdge (P.forest j) s((P.rep e2).1, (P.rep e2).2)).Reachable u v) e0 t ∧
        (∃ j : Fin k, ∃ u ∈ h t, ∃ v ∈ h t, ¬ (P.forest j).Reachable u v)) :
    False := by
  let inTarget : E → Prop := fun e =>
    ∃ j : Fin k, ∃ u ∈ h e, ∃ v ∈ h e, ¬ (P.forest j).Reachable u v
  let arrow : E → E → Prop := fun e1 e2 =>
    ∃ j : Fin k, P.color e2 = some j ∧
      ∃ u ∈ h e1, ∃ v ∈ h e1,
        ¬ (delEdge (P.forest j) s((P.rep e2).1, (P.rep e2).2)).Reachable u v
  let R : Finset E := Finset.univ.filter
    (fun e => ∃ t : E, Relation.ReflTransGen arrow e t ∧ inTarget t)
  have hR_used : ∀ e ∈ R, (P.color e).isSome := by
    intro e heR
    by_contra hnone
    exact hnoaug e (Option.not_isSome_iff_eq_none.mp hnone) (Finset.mem_filter.mp heR).2
  have hT_sub_R : ∀ e, inTarget e → e ∈ R := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, Relation.ReflTransGen.refl, he⟩
  have hR_back : ∀ e1 e2, arrow e1 e2 → e2 ∈ R → e1 ∈ R := by
    intro e1 e2 harr he2R
    rcases (Finset.mem_filter.mp he2R).2 with ⟨t, hrt, ht⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, Relation.ReflTransGen.head harr hrt, ht⟩
  let Rj : Fin k → Finset E := fun j => R.filter (fun e => P.color e = some j)
  let Sj : Fin k → Finset (Sym2 V) := fun j => (Rj j).image (fun e => s((P.rep e).1, (P.rep e).2))
  let Gj : Fin k → SimpleGraph V := fun j => (P.forest j).deleteEdges (Sj j : Set (Sym2 V))
  obtain ⟨π₀, hπ₀_rep, hπ₀_eq⟩ :
      ∃ π₀ : V → (Fin k → V),
        (∀ v j, (Gj j).connectedComponentMk (π₀ v j) = (Gj j).connectedComponentMk v) ∧
        (∀ u v, (∀ j, (Gj j).Reachable u v) → π₀ u = π₀ v) := by
    refine ⟨fun v j => Classical.choose ((Gj j).connectedComponentMk v).exists_rep,
      fun v j => Classical.choose_spec ((Gj j).connectedComponentMk v).exists_rep,
      fun u v hall => funext fun j => ?_⟩
    have hcomp_eq : (Gj j).connectedComponentMk u = (Gj j).connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound (hall j)
    simp only [hcomp_eq]
  have hnotR_no_cross : ∀ e, e ∉ R → ∀ u ∈ h e, ∀ v ∈ h e, π₀ u = π₀ v := by
    intro e heR u hu v hv
    apply hπ₀_eq u v
    intro j
    dsimp only [Gj]
    rw [reachable_deleteEdges_iff_forall (P.forest_isAcyclic j)]
    refine ⟨?_, ?_⟩
    · by_contra hnr
      exact heR (hT_sub_R e ⟨j, u, hu, v, hv, hnr⟩)
    · intro e' he'S
      rw [Finset.mem_coe] at he'S
      rcases Finset.mem_image.mp he'S with ⟨e2, he2Rj, rfl⟩
      rw [Finset.mem_filter] at he2Rj
      by_contra hnr
      exact heR (hR_back e e2 ⟨j, he2Rj.2, u, hu, v, hv, hnr⟩ he2Rj.1)
  have hcross_le_R : hyperCrossCount h π₀ ≤ R.card :=
    hyperCrossCount_le_card hnotR_no_cross
  have himg_ge : ∀ j : Fin k,
      Nat.card (Gj j).ConnectedComponent ≤ (Finset.univ.image π₀).card := by
    intro j
    rw [Nat.card_eq_fintype_card]
    let f : (Fin k → V) → (Gj j).ConnectedComponent := fun g => (Gj j).connectedComponentMk (g j)
    have hsurj : Finset.univ ⊆ (Finset.univ.image π₀).image f := by
      intro c _
      obtain ⟨v, rfl⟩ := c.exists_rep
      refine Finset.mem_image.mpr ⟨π₀ v, Finset.mem_image_of_mem π₀ (Finset.mem_univ v), ?_⟩
      exact hπ₀_rep v j
    exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
  have hGj_comp : ∀ j : Fin k,
      Nat.card (Gj j).ConnectedComponent = Nat.card (P.forest j).ConnectedComponent + (Rj j).card := by
    intro j
    have hSj_sub : Sj j ⊆ (P.forest j).edgeFinset := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, heRj, rfl⟩
      rw [Finset.mem_filter] at heRj
      exact SimpleGraph.mem_edgeFinset.mpr (P.rep_adj heRj.2)
    have hSj_card : (Sj j).card = (Rj j).card := by
      refine Finset.card_image_of_injOn fun e1 he1 e2 he2 heq => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
      exact P.edge_inj j e1 e2 he1.2 he2.2 heq
    have hc := card_connectedComponent_deleteEdges (P.forest_isAcyclic j) (Sj j) hSj_sub
    rw [hSj_card] at hc
    exact hc
  have hcomp_pos : ∀ j : Fin k, 1 ≤ Nat.card (P.forest j).ConnectedComponent := fun j => by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨(P.forest j).connectedComponentMk (Classical.arbitrary V)⟩
  have hcomp_j0 : 2 ≤ Nat.card (P.forest j0).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card]
    by_contra hlt
    have hle1 : Fintype.card (P.forest j0).ConnectedComponent ≤ 1 := by omega
    apply hnotconn
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hsub : Subsingleton (P.forest j0).ConnectedComponent :=
      Fintype.card_le_one_iff_subsingleton.mp hle1
    exact SimpleGraph.ConnectedComponent.exact
      (hsub.elim ((P.forest j0).connectedComponentMk u) ((P.forest j0).connectedComponentMk v))
  have hsum_Rj : ∑ j : Fin k, (Rj j).card = R.card := by
    have hpart : R = Finset.univ.biUnion Rj := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Rj, Finset.mem_filter]
      constructor
      · intro heR
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (hR_used e heR)
        exact ⟨j, heR, hj⟩
      · rintro ⟨_, heR, _⟩
        exact heR
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro j1 _ j2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_filter] at he1 he2
    exact hne (Option.some.inj (he1.2.symm.trans he2.2))
  have hbound : R.card + 1 ≤ k * ((Finset.univ.image π₀).card - 1) := by
    have h1 : ∑ j : Fin k, (Nat.card (P.forest j).ConnectedComponent - 1 + (Rj j).card) ≤
        ∑ _j : Fin k, ((Finset.univ.image π₀).card - 1) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hge := himg_ge j
      have hgj := hGj_comp j
      have hpos := hcomp_pos j
      omega
    have h2 : ∑ _j : Fin k, ((Finset.univ.image π₀).card - 1) =
        k * ((Finset.univ.image π₀).card - 1) := by simp
    have h3 : 1 ≤ ∑ j : Fin k, (Nat.card (P.forest j).ConnectedComponent - 1) := by
      calc 1 ≤ Nat.card (P.forest j0).ConnectedComponent - 1 := by omega
        _ ≤ ∑ j : Fin k, (Nat.card (P.forest j).ConnectedComponent - 1) :=
            Finset.single_le_sum (f := fun j => Nat.card (P.forest j).ConnectedComponent - 1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    rw [Finset.sum_add_distrib, hsum_Rj, h2] at h1
    omega
  have hcond_π0 := hyperPartitionCond_any hcond π₀
  omega

/-- **Frank–Király–Kriesell (2003) Hypergraph Spanning-Tree Packing Theorem.**
If every partition `π` of a nonempty finite vertex set `V` is crossed by at least
`k * (|π| - 1)` hyperedges of `h : E → Finset V`, then there exist `k` pairwise disjoint
subsets of hyperedges, each realized by choosing one edge `{u, v} ⊆ h e` per hyperedge,
forming `k` connected spanning trees on `V`. -/
theorem frank_kiraly_kriesell {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    (h : E → Finset V) (k : ℕ) (hcond : HyperPartitionCond h k) :
    ∃ P : HyperPacking h k, ∀ j : Fin k, (P.forest j).Connected := by
  have hex : ∃ n : ℕ, ∃ P : HyperPacking h k, P.size = n := ⟨0, HyperPacking.empty h k, by
    simp [HyperPacking.size, HyperPacking.empty]⟩
  have hbdd : ∀ n, (∃ P : HyperPacking h k, P.size = n) → n ≤ Fintype.card E := by
    rintro n ⟨P, rfl⟩
    exact Finset.card_le_univ _
  let sizes : Finset ℕ := (Finset.range (Fintype.card E + 1)).filter
    (fun n => ∃ P : HyperPacking h k, P.size = n)
  have hsizes_ne : sizes.Nonempty := by
    rcases hex with ⟨n, P, hP⟩
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd n ⟨P, hP⟩)), P, hP⟩⟩
  let m_max := sizes.max' hsizes_ne
  have hm_mem : m_max ∈ sizes := Finset.max'_mem sizes hsizes_ne
  obtain ⟨P, hPsize⟩ := (Finset.mem_filter.mp hm_mem).2
  have hPmax : ∀ P' : HyperPacking h k, P'.size ≤ P.size := by
    intro P'
    rw [hPsize]
    apply Finset.le_max'
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd P'.size ⟨P', rfl⟩)), P', rfl⟩
  refine ⟨P, fun j0 => ?_⟩
  by_contra hnotconn
  by_cases haug : ∃ e0 : E, P.color e0 = none ∧
      ∃ t : E,
        Relation.ReflTransGen
          (fun e1 e2 => ∃ j : Fin k, P.color e2 = some j ∧
            ∃ u ∈ h e1, ∃ v ∈ h e1,
              ¬ (delEdge (P.forest j) s((P.rep e2).1, (P.rep e2).2)).Reachable u v) e0 t ∧
        (∃ j : Fin k, ∃ u ∈ h t, ∃ v ∈ h t, ¬ (P.forest j).Reachable u v)
  · obtain ⟨P', hP'size⟩ := fkk_augment_of_chain P haug
    have hle := hPmax P'
    omega
  · exact fkk_contradiction_of_no_chain hcond P j0 hnotconn (fun e0 h1 h2 => haug ⟨e0, h1, h2⟩)

end FrankKiralyKriesell

section TutteNashWilliamsAndEvenSubcubic

/-- Number of multigraph edges crossing the cut `(S, Sᶜ)`. -/
noncomputable def multigraphCut {V E : Type*} [DecidableEq V] [Fintype E]
    (ends : E → V × V) (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun e : E =>
    ((ends e).1 ∈ S ∧ (ends e).2 ∉ S) ∨ ((ends e).2 ∈ S ∧ (ends e).1 ∉ S))).card

/-- **Tutte–Nash-Williams (1961) Multigraph Tree-Packing Theorem.**
If a finite multigraph `(V, E, ends)` is `2k`-edge-connected, then it contains `k` pairwise
edge-disjoint spanning trees. -/
theorem tutte_nash_williams_multigraph {V E : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype E] [DecidableEq E]
    (ends : E → V × V) (k : ℕ)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → 2 * k ≤ multigraphCut ends S) :
    ∃ P : HyperPacking (fun e => {(ends e).1, (ends e).2}) k,
      ∀ j : Fin k, (P.forest j).Connected := by
  let h : E → Finset V := fun e => {(ends e).1, (ends e).2}
  refine frank_kiraly_kriesell h k ?_
  intro π
  let I : Finset V := Finset.univ.image π
  by_cases hI : I.card ≤ 1
  · have : I.card - 1 = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _
  · have hI2 : 2 ≤ I.card := by omega
    -- Each color class `S c` is a nontrivial cut of size `≥ 2k`
    let Sc : V → Finset V := fun c => Finset.univ.filter (fun v => π v = c)
    have hSc_cut : ∀ c ∈ I, 2 * k ≤ multigraphCut ends (Sc c) := by
      intro c hcI
      apply hcut (Sc c)
      · rcases Finset.mem_image.mp hcI with ⟨v, _, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨c', hc'I, hne⟩ : ∃ c' ∈ I, c' ≠ c := by
          by_contra hall
          push Not at hall
          have hsub : I ⊆ {c} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
          have := Finset.card_le_card hsub
          simp at this
          omega
        rcases Finset.mem_image.mp hc'I with ⟨v', _, rfl⟩
        refine ⟨v', Finset.mem_compl.mpr ?_⟩
        simp [Sc, hne]
    -- Double-counting: `∑ c ∈ I, multigraphCut ends (Sc c) = 2 * hyperCrossCount h π`
    have hsum_cut : ∑ c ∈ I, multigraphCut ends (Sc c) = 2 * hyperCrossCount h π := by
      unfold multigraphCut hyperCrossCount
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases heq : π (ends e).1 = π (ends e).2
      · have hL : ∑ c ∈ I,
            (if ((ends e).1 ∈ Sc c ∧ (ends e).2 ∉ Sc c) ∨
                ((ends e).2 ∈ Sc c ∧ (ends e).1 ∉ Sc c) then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          simp [Sc, heq]
        have hR : ¬ ∃ u ∈ h e, ∃ v ∈ h e, π u ≠ π v := by
          rintro ⟨u, hu, v, hv, hne⟩
          simp only [h, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact hne rfl
          · exact hne heq
          · exact hne heq.symm
          · exact hne rfl
        rw [if_neg hR, mul_zero]
        exact hL
      · have hR : ∃ u ∈ h e, ∃ v ∈ h e, π u ≠ π v :=
          ⟨(ends e).1, by simp [h], (ends e).2, by simp [h], heq⟩
        have h1I : π (ends e).1 ∈ I := Finset.mem_image_of_mem π (Finset.mem_univ _)
        have h2I : π (ends e).2 ∈ I := Finset.mem_image_of_mem π (Finset.mem_univ _)
        have hL : ∑ c ∈ I,
            (if ((ends e).1 ∈ Sc c ∧ (ends e).2 ∉ Sc c) ∨
                ((ends e).2 ∈ Sc c ∧ (ends e).1 ∉ Sc c) then 1 else 0) = 2 := by
          have hcond_c : ∀ c ∈ I,
              (((ends e).1 ∈ Sc c ∧ (ends e).2 ∉ Sc c) ∨
                ((ends e).2 ∈ Sc c ∧ (ends e).1 ∉ Sc c)) ↔
              (c = π (ends e).1 ∨ c = π (ends e).2) := by
            intro c _
            simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact Or.inl h1.symm
              · exact Or.inr h2.symm
            · rintro (rfl | rfl)
              · exact Or.inl ⟨rfl, fun h => heq h.symm⟩
              · exact Or.inr ⟨rfl, heq⟩
          calc ∑ c ∈ I,
                (if ((ends e).1 ∈ Sc c ∧ (ends e).2 ∉ Sc c) ∨
                    ((ends e).2 ∈ Sc c ∧ (ends e).1 ∉ Sc c) then 1 else 0)
              = ∑ c ∈ I, (if c = π (ends e).1 ∨ c = π (ends e).2 then 1 else 0) :=
                Finset.sum_congr rfl fun c hc => by simp [hcond_c c hc]
            _ = (I.filter (fun c => c = π (ends e).1 ∨ c = π (ends e).2)).card := by
                rw [Finset.card_filter]
            _ = ({π (ends e).1, π (ends e).2} : Finset V).card := by
                congr 1; ext c
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · exact And.right
                · rintro (rfl | rfl)
                  · exact ⟨h1I, Or.inl rfl⟩
                  · exact ⟨h2I, Or.inr rfl⟩
            _ = 2 := Finset.card_pair heq
        rw [if_pos hR, mul_one]
        exact hL
    have hsum_lb : 2 * k * I.card ≤ ∑ c ∈ I, multigraphCut ends (Sc c) := by
      calc 2 * k * I.card = ∑ _c ∈ I, (2 * k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ I, multigraphCut ends (Sc c) := Finset.sum_le_sum hSc_cut
    have hle : k * I.card ≤ hyperCrossCount h π := by
      have h2 : 2 * (k * I.card) ≤ 2 * hyperCrossCount h π := by
        calc 2 * (k * I.card) = 2 * k * I.card := (Nat.mul_assoc 2 k I.card).symm
          _ ≤ ∑ c ∈ I, multigraphCut ends (Sc c) := hsum_lb
          _ = 2 * hyperCrossCount h π := hsum_cut
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hsub : k * (I.card - 1) ≤ k * I.card := Nat.mul_le_mul_left k (Nat.sub_le _ _)
    exact le_trans hsub hle

/-- **Subcubic Even-Nonterminal `T`-Connector Packing Theorem (Exact `2k` Bound).**
If every nonterminal `u ∉ Z` of a finite simple graph `F` has even degree at most `3`
(i.e. degree `0` or `2`), and every `Z`-separating edge-cut has size at least `2 * k`,
then `F` contains `k` pairwise edge-disjoint `Z`-connectors. -/
theorem subcubic_even_tconnector_packing {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (k : ℕ)
    (hZ : 2 ≤ Z.card)
    (hdeg : ∀ u : W, u ∉ Z → F.degree u ≤ 3)
    (heven : ∀ u : W, u ∉ Z → Even (F.degree u))
    (hcut : ∀ S : Finset W, (S ∩ Z).Nonempty → (Sᶜ ∩ Z).Nonempty → 2 * k ≤ cutCard F S) :
    ∃ H : Fin k → SimpleGraph W,
      (∀ j : Fin k, IsTConnectorSubcubic F Z (H j)) ∧
      (∀ j1 j2 : Fin k, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
  have hdeg2 : ∀ u : W, u ∉ Z → F.degree u ≤ 2 := by
    intro u hu
    have h3 := hdeg u hu
    rcases heven u hu with ⟨m, hm⟩
    omega
  -- Nonterminal internal graph `F_int`: edges of `F` with both endpoints outside `Z`
  let F_int : SimpleGraph W :=
    { Adj := fun a b => F.Adj a b ∧ a ∉ Z ∧ b ∉ Z
      symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ => h.ne rfl⟩ }
  have hFint_le : F_int ≤ F := fun _ _ h => h.1
  have hFint_reach_notZ : ∀ {a b : W}, F_int.Reachable a b → a ∉ Z → b ∉ Z := by
    intro a b hr ha
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact ha
    | cons hxy _ ih => exact ih hxy.2.2
  let compVerts : F_int.ConnectedComponent → Finset W := fun c =>
    Finset.univ.filter (fun w => F_int.connectedComponentMk w = c)
  let bdryPairs : F_int.ConnectedComponent → Finset (W × W) := fun c =>
    (compVerts c).biUnion (fun u => (F.neighborFinset u ∩ Z).image (fun z => (u, z)))
  have hcompVerts_nonempty : ∀ c : F_int.ConnectedComponent, (compVerts c).Nonempty := by
    intro c
    obtain ⟨u, hu⟩ := c.exists_rep
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hcomp_notZ_of_mem : ∀ {c : F_int.ConnectedComponent} {u : W},
      u ∈ compVerts c → u ∉ Z → ∀ v ∈ compVerts c, v ∉ Z := by
    intro c u hu huZ v hv
    rw [Finset.mem_filter] at hu hv
    have hr : F_int.Reachable u v := SimpleGraph.ConnectedComponent.exact (hu.2.trans hv.2.symm)
    exact hFint_reach_notZ hr huZ
  -- Key structural lemma: every nonterminal component of `F_int` has `0` or `2` boundary edges to `Z`
  have hbdry_zero_or_two : ∀ c : F_int.ConnectedComponent,
      (∀ u ∈ compVerts c, u ∉ Z) → (bdryPairs c).card = 0 ∨ (bdryPairs c).card = 2 := by
    intro c hcU
    set C := compVerts c
    have hC_ne : C.Nonempty := hcompVerts_nonempty c
    have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hC_ne
    -- Split `F.degree u = F_int.degree u + (F.neighborFinset u ∩ Z).card` for `u ∈ C`
    have hdeg_split : ∀ u ∈ C, F.degree u = F_int.degree u + (F.neighborFinset u ∩ Z).card := by
      intro u huC
      have huZ : u ∉ Z := hcU u huC
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hunion : F.neighborFinset u = F_int.neighborFinset u ∪ (F.neighborFinset u ∩ Z) := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_inter, F_int]
        by_cases hv : v ∈ Z <;> tauto
      have hdisj : Disjoint (F_int.neighborFinset u) (F.neighborFinset u ∩ Z) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [SimpleGraph.mem_neighborFinset] at hv1
        rw [Finset.mem_inter] at hv2
        exact hv1.2.2 hv2.2
      conv_lhs => rw [hunion]
      rw [Finset.card_union_of_disjoint hdisj]
    have hbdry_sum : (bdryPairs c).card = ∑ u ∈ C, (F.neighborFinset u ∩ Z).card := by
      unfold bdryPairs
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        exact Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
      · intro u1 _ u2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    -- Induced graph `H_C` on `C` is connected and has `∑ u ∈ C, F_int.degree u = 2 * H_C.edgeFinset.card`
    let H_C : SimpleGraph {w : W // w ∈ C} := F_int.induce (C : Set W)
    have hHC_conn : H_C.Connected := by
      obtain ⟨u0, hu0⟩ := hC_ne
      refine { preconnected := fun a b => ?_, nonempty := ⟨⟨u0, hu0⟩⟩ }
      have haC : F_int.connectedComponentMk a.1 = c := (Finset.mem_filter.mp a.2).2
      have hbC : F_int.connectedComponentMk b.1 = c := (Finset.mem_filter.mp b.2).2
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (haC.trans hbC.symm)
      have hwalk : ∀ {x y : W} (hx : x ∈ C) (hy : y ∈ C), F_int.Walk x y →
          H_C.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro x y hx hy p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p1 p2 p3 hp12 q ih =>
          have hp2C : p2 ∈ C := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hp1C := (Finset.mem_filter.mp hx).2
            exact (SimpleGraph.ConnectedComponent.sound hp12.reachable).symm.trans hp1C
          have hadj : H_C.Adj ⟨p1, hx⟩ ⟨p2, hp2C⟩ := hp12
          exact hadj.reachable.trans (ih hp2C hy)
      exact hwalk a.2 b.2 w
    have hHC_deg : ∀ x : {w : W // w ∈ C}, H_C.degree x = F_int.degree x.1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
      · intro y hy
        rw [SimpleGraph.mem_neighborFinset] at hy ⊢
        exact hy
      · intro y1 _ y2 _ heq
        exact Subtype.ext heq
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        have hvC : v ∈ C := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact (SimpleGraph.ConnectedComponent.sound hv.reachable).symm.trans
            (Finset.mem_filter.mp x.2).2
        exact ⟨⟨v, hvC⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hv, rfl⟩
    have hsum_int : ∑ u ∈ C, F_int.degree u = 2 * H_C.edgeFinset.card := by
      have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges H_C
      rw [← hhs]
      calc ∑ u ∈ C, F_int.degree u
          = ∑ x : {w : W // w ∈ C}, F_int.degree x.1 := (Finset.sum_coe_sort C _).symm
        _ = ∑ x : {w : W // w ∈ C}, H_C.degree x := Finset.sum_congr rfl fun x _ => (hHC_deg x).symm
    have hHC_edges_lb : C.card - 1 ≤ H_C.edgeFinset.card := by
      have hlb := connected_edge_card_ge hHC_conn
      rw [Fintype.card_coe] at hlb
      convert hlb using 2
      ext e
      simp [SimpleGraph.mem_edgeFinset]
    have hsum_F_eq : ∑ u ∈ C, F.degree u = 2 * H_C.edgeFinset.card + (bdryPairs c).card := by
      calc ∑ u ∈ C, F.degree u
          = ∑ u ∈ C, (F_int.degree u + (F.neighborFinset u ∩ Z).card) :=
            Finset.sum_congr rfl hdeg_split
        _ = (∑ u ∈ C, F_int.degree u) + ∑ u ∈ C, (F.neighborFinset u ∩ Z).card :=
            Finset.sum_add_distrib
        _ = 2 * H_C.edgeFinset.card + (bdryPairs c).card := by rw [hsum_int, hbdry_sum]
    have hsum_F_le : ∑ u ∈ C, F.degree u ≤ 2 * C.card := by
      calc ∑ u ∈ C, F.degree u ≤ ∑ _u ∈ C, 2 := Finset.sum_le_sum fun u hu => hdeg2 u (hcU u hu)
        _ = 2 * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_F_even : Even (∑ u ∈ C, F.degree u) := by
      have : ∀ S : Finset W, (∀ u ∈ S, Even (F.degree u)) → Even (∑ u ∈ S, F.degree u) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨0, rfl⟩
        | @insert a s has ih =>
          intro hS
          rw [Finset.sum_insert has]
          exact (hS a (Finset.mem_insert_self a s)).add
            (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))
      exact this C fun u hu => heven u (hcU u hu)
    rcases hsum_F_even with ⟨m, hm⟩
    omega
  -- Build the multigraph on `VZ := {z : W // z ∈ Z}`
  let VZ := {z : W // z ∈ Z}
  have : Nonempty VZ := by
    have hpos : 0 < Z.card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨z, hz⟩⟩
  let E_ZZ := {e : Sym2 W // e ∈ F.edgeFinset ∧ ∀ w ∈ e, w ∈ Z}
  let E_comp := {c : F_int.ConnectedComponent //
    (∀ u ∈ compVerts c, u ∉ Z) ∧ ∃ p1 ∈ bdryPairs c, ∃ p2 ∈ bdryPairs c, p1.2 ≠ p2.2}
  let E_M := E_ZZ ⊕ E_comp
  -- For each `e : E_ZZ`, pick ordered endpoints `(a, b)` with `s(a, b) = e.1`
  have hZZ_ex : ∀ e : E_ZZ, ∃ a : VZ, ∃ b : VZ, s(a.1, b.1) = e.1 := by
    rintro ⟨e, _, heZ⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨⟨a, heZ a (Sym2.mem_mk_left a b)⟩, ⟨b, heZ b (Sym2.mem_mk_right a b)⟩, rfl⟩
  -- For each `c : E_comp`, pick the two distinct boundary pairs `p1, p2`
  have hcomp_two : ∀ c : E_comp,
      ∃ p1 ∈ bdryPairs c.1, ∃ p2 ∈ bdryPairs c.1,
        p1.2 ≠ p2.2 ∧ bdryPairs c.1 = {p1, p2} := by
    rintro ⟨c, hcU, p1, hp1, p2, hp2, hne⟩
    refine ⟨p1, hp1, p2, hp2, hne, ?_⟩
    have hcard : (bdryPairs c).card = 2 := by
      rcases hbdry_zero_or_two c hcU with h0 | h2
      · exfalso
        have := Finset.card_pos.mpr ⟨p1, hp1⟩
        omega
      · exact h2
    have hp12_ne : p1 ≠ p2 := fun h => hne (congrArg Prod.snd h)
    have hsub : ({p1, p2} : Finset (W × W)) ⊆ bdryPairs c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hp12_ne])).symm
  have hbdry_mem_Z : ∀ {c : F_int.ConnectedComponent} {p : W × W},
      p ∈ bdryPairs c → p.1 ∈ compVerts c ∧ F.Adj p.1 p.2 ∧ p.2 ∈ Z := by
    intro c p hp
    rcases Finset.mem_biUnion.mp hp with ⟨u, huC, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨z, hz, rfl⟩
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
    exact ⟨huC, hz.1, hz.2⟩
  let endsZZ : E_ZZ → VZ × VZ := fun e =>
    (Classical.choose (hZZ_ex e), Classical.choose (Classical.choose_spec (hZZ_ex e)))
  have hendsZZ_eq : ∀ e : E_ZZ, s((endsZZ e).1.1, (endsZZ e).2.1) = e.1 :=
    fun e => Classical.choose_spec (Classical.choose_spec (hZZ_ex e))
  let p1Comp : E_comp → W × W := fun c => Classical.choose (hcomp_two c)
  let p2Comp : E_comp → W × W := fun c =>
    Classical.choose (Classical.choose_spec (hcomp_two c)).2
  have hp1_mem : ∀ c : E_comp, p1Comp c ∈ bdryPairs c.1 :=
    fun c => (Classical.choose_spec (hcomp_two c)).1
  have hp2_mem : ∀ c : E_comp, p2Comp c ∈ bdryPairs c.1 :=
    fun c => (Classical.choose_spec (Classical.choose_spec (hcomp_two c)).2).1
  have hp12_ne : ∀ c : E_comp, (p1Comp c).2 ≠ (p2Comp c).2 :=
    fun c => (Classical.choose_spec (Classical.choose_spec (hcomp_two c)).2).2.1
  have hbdry_eq : ∀ c : E_comp, bdryPairs c.1 = {p1Comp c, p2Comp c} :=
    fun c => (Classical.choose_spec (Classical.choose_spec (hcomp_two c)).2).2.2
  let ends : E_M → VZ × VZ := fun e =>
    match e with
    | Sum.inl eZZ => endsZZ eZZ
    | Sum.inr c =>
      (⟨(p1Comp c).2, (hbdry_mem_Z (hp1_mem c)).2.2⟩,
       ⟨(p2Comp c).2, (hbdry_mem_Z (hp2_mem c)).2.2⟩)
  -- Verify `2 * k ≤ multigraphCut ends A` for every nontrivial cut `A` of `VZ`
  have hM_cut : ∀ A : Finset VZ, A.Nonempty → Aᶜ.Nonempty → 2 * k ≤ multigraphCut ends A := by
    intro A hAne hAcne
    let AW : Finset W := A.image Subtype.val
    let S : Finset W := AW ∪ Finset.univ.filter
      (fun u => u ∉ Z ∧ ∀ p ∈ bdryPairs (F_int.connectedComponentMk u), p.2 ∈ AW)
    have hSZ : S ∩ Z = AW := by
      ext w
      simp only [Finset.mem_inter, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hAW | ⟨hnZ, _⟩, hwZ⟩
        · exact hAW
        · exact absurd hwZ hnZ
      · intro hwAW
        rcases Finset.mem_image.mp hwAW with ⟨x, _, rfl⟩
        exact ⟨Or.inl hwAW, x.2⟩
    have hSZ_ne : (S ∩ Z).Nonempty := by
      rw [hSZ]
      rcases hAne with ⟨x, hx⟩
      exact ⟨x.1, Finset.mem_image_of_mem Subtype.val hx⟩
    have hScZ_ne : (Sᶜ ∩ Z).Nonempty := by
      rcases hAcne with ⟨x, hx⟩
      refine ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ?_, x.2⟩⟩
      intro hxS
      have hxAW : x.1 ∈ AW := by rw [← hSZ]; exact Finset.mem_inter.mpr ⟨hxS, x.2⟩
      rcases Finset.mem_image.mp hxAW with ⟨y, hyA, hyx⟩
      have : y = x := Subtype.ext hyx
      exact (Finset.mem_compl.mp hx) (this ▸ hyA)
    have hcutS : 2 * k ≤ cutCard F S := hcut S hSZ_ne hScZ_ne
    -- Inject `F`-edges crossing `S` into `E_M`-edges crossing `A`
    let cutF : Finset (Sym2 W) :=
      F.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v))
    let cutM : Finset E_M := Finset.univ.filter (fun e : E_M =>
      ((ends e).1 ∈ A ∧ (ends e).2 ∉ A) ∨ ((ends e).2 ∈ A ∧ (ends e).1 ∉ A))
    have hmem_AW_iff : ∀ x : VZ, x.1 ∈ AW ↔ x ∈ A := by
      intro x
      simp only [AW, Finset.mem_image]
      exact ⟨fun ⟨y, hyA, hyx⟩ => Subtype.ext hyx ▸ hyA, fun hx => ⟨x, hx, rfl⟩⟩
    -- Helper: every `e ∈ cutF` maps to a unique `eM ∈ cutM`
    have hmap_ex : ∀ e ∈ cutF, ∃ eM ∈ cutM,
        (∃ hZZ : e ∈ F.edgeFinset ∧ ∀ w ∈ e, w ∈ Z, eM = Sum.inl ⟨e, hZZ⟩) ∨
        (∃ c : E_comp, eM = Sum.inr c ∧
          ((e = s((p1Comp c).1, (p1Comp c).2) ∧ (p1Comp c).2 ∈ AW ∧ (p2Comp c).2 ∉ AW) ∨
           (e = s((p2Comp c).1, (p2Comp c).2) ∧ (p2Comp c).2 ∈ AW ∧ (p1Comp c).2 ∉ AW))) := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases he with ⟨heF, u, huS, v, hvSc, rfl⟩
      have hvS : v ∉ S := Finset.mem_compl.mp hvSc
      by_cases huZ : u ∈ Z <;> by_cases hvZ : v ∈ Z
      · -- Both in `Z`
        have huAW : u ∈ AW := by rw [← hSZ]; exact Finset.mem_inter.mpr ⟨huS, huZ⟩
        have hvAW : v ∉ AW := fun h => hvS (Finset.mem_union_left _ h)
        have hZZ : s(u, v) ∈ F.edgeFinset ∧ ∀ w ∈ s(u, v), w ∈ Z := by
          refine ⟨SimpleGraph.mem_edgeFinset.mpr heF, fun w hw => ?_⟩
          rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
        let eZZ : E_ZZ := ⟨s(u, v), hZZ⟩
        refine ⟨Sum.inl eZZ, ?_, Or.inl ⟨hZZ, rfl⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq := hendsZZ_eq eZZ
        dsimp only [eZZ] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          refine ⟨(hmem_AW_iff _).mp (h1.symm ▸ huAW), fun h => hvAW (h2 ▸ (hmem_AW_iff _).mpr h)⟩
        · right
          refine ⟨(hmem_AW_iff _).mp (h2.symm ▸ huAW), fun h => hvAW (h1 ▸ (hmem_AW_iff _).mpr h)⟩
      · -- `u ∈ Z, v ∉ Z`
        have huAW : u ∈ AW := by rw [← hSZ]; exact Finset.mem_inter.mpr ⟨huS, huZ⟩
        set c := F_int.connectedComponentMk v
        have hcU : ∀ w ∈ compVerts c, w ∉ Z :=
          hcomp_notZ_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩) hvZ
        have hvu_bdry : (v, u) ∈ bdryPairs c := by
          refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr
              ⟨by rw [SimpleGraph.mem_neighborFinset]; exact heF.symm, huZ⟩, rfl⟩⟩
        -- Since `v ∉ S`, some `p ∈ bdryPairs c` has `p.2 ∉ AW`
        have hex_out : ∃ p ∈ bdryPairs c, p.2 ∉ AW := by
          by_contra hall
          push Not at hall
          apply hvS
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvZ, hall⟩)
        rcases hex_out with ⟨q, hq_bdry, hq_out⟩
        have hne_uq : u ≠ q.2 := fun h => hq_out (h ▸ huAW)
        let ec : E_comp := ⟨c, hcU, (v, u), hvu_bdry, q, hq_bdry, hne_uq⟩
        have hvu_eq : (v, u) = p1Comp ec ∨ (v, u) = p2Comp ec := by
          have := hbdry_eq ec
          have hmem : (v, u) ∈ ({p1Comp ec, p2Comp ec} : Finset (W × W)) := this ▸ hvu_bdry
          simpa using hmem
        have hq_eq : q = p1Comp ec ∨ q = p2Comp ec := by
          have := hbdry_eq ec
          have hmem : q ∈ ({p1Comp ec, p2Comp ec} : Finset (W × W)) := this ▸ hq_bdry
          simpa using hmem
        refine ⟨Sum.inr ec, ?_, Or.inr ⟨ec, rfl, ?_⟩⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hvu_eq with h1 | h2
          · rcases hq_eq with hq1 | hq2
            · exfalso; exact hne_uq (by rw [← hq1] at h1; exact congrArg Prod.snd h1)
            · left
              refine ⟨(hmem_AW_iff _).mp (by change (p1Comp ec).2 ∈ AW; rw [← h1]; exact huAW),
                fun h => hq_out (by rw [hq2]; exact (hmem_AW_iff _).mpr h)⟩
          · rcases hq_eq with hq1 | hq2
            · right
              refine ⟨(hmem_AW_iff _).mp (by change (p2Comp ec).2 ∈ AW; rw [← h2]; exact huAW),
                fun h => hq_out (by rw [hq1]; exact (hmem_AW_iff _).mpr h)⟩
            · exfalso; exact hne_uq (by rw [← hq2] at h2; exact congrArg Prod.snd h2)
        · rcases hvu_eq with h1 | h2
          · rcases hq_eq with hq1 | hq2
            · exfalso; exact hne_uq (by rw [← hq1] at h1; exact congrArg Prod.snd h1)
            · left
              refine ⟨by rw [← h1, Sym2.eq_swap], by rw [← h1]; exact huAW, by rw [← hq2]; exact hq_out⟩
          · rcases hq_eq with hq1 | hq2
            · right
              refine ⟨by rw [← h2, Sym2.eq_swap], by rw [← h2]; exact huAW, by rw [← hq1]; exact hq_out⟩
            · exfalso; exact hne_uq (by rw [← hq2] at h2; exact congrArg Prod.snd h2)
      · -- `u ∉ Z, v ∈ Z`: impossible since `u ∈ S` forces all boundary endpoints of `u`'s component to be in `AW ⊆ S`!
        exfalso
        have hu_flt : u ∉ Z ∧ ∀ p ∈ bdryPairs (F_int.connectedComponentMk u), p.2 ∈ AW := by
          rcases Finset.mem_union.mp huS with huAW | huF
          · rcases Finset.mem_image.mp huAW with ⟨x, _, rfl⟩
            exact absurd x.2 huZ
          · exact (Finset.mem_filter.mp huF).2
        have huv_bdry : (u, v) ∈ bdryPairs (F_int.connectedComponentMk u) :=
          Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨v, Finset.mem_inter.mpr
              ⟨by rw [SimpleGraph.mem_neighborFinset]; exact heF, hvZ⟩, rfl⟩⟩
        exact hvS (Finset.mem_union_left _ (hu_flt.2 (u, v) huv_bdry))
      · -- Both `u ∉ Z, v ∉ Z`: `F_int.Adj u v`, so `u` and `v` are in the same component, contradiction!
        exfalso
        have hcomp_eq : F_int.connectedComponentMk u = F_int.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable (G := F_int) ⟨heF, huZ, hvZ⟩)
        rcases Finset.mem_union.mp huS with huAW | huF
        · rcases Finset.mem_image.mp huAW with ⟨x, _, rfl⟩
          exact huZ x.2
        · have hall := (Finset.mem_filter.mp huF).2.2
          rw [hcomp_eq] at hall
          exact hvS (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvZ, hall⟩))
    have hle_card : cutF.card ≤ cutM.card := by
      let φ : {e : Sym2 W // e ∈ cutF} → E_M := fun x => Classical.choose (hmap_ex x.1 x.2)
      have hφ_mem : ∀ x : {e : Sym2 W // e ∈ cutF}, φ x ∈ cutM :=
        fun x => (Classical.choose_spec (hmap_ex x.1 x.2)).1
      have hφ_spec : ∀ x : {e : Sym2 W // e ∈ cutF},
          (∃ hZZ : x.1 ∈ F.edgeFinset ∧ ∀ w ∈ x.1, w ∈ Z, φ x = Sum.inl ⟨x.1, hZZ⟩) ∨
          (∃ c : E_comp, φ x = Sum.inr c ∧
            ((x.1 = s((p1Comp c).1, (p1Comp c).2) ∧ (p1Comp c).2 ∈ AW ∧ (p2Comp c).2 ∉ AW) ∨
             (x.1 = s((p2Comp c).1, (p2Comp c).2) ∧ (p2Comp c).2 ∈ AW ∧ (p1Comp c).2 ∉ AW))) :=
        fun x => (Classical.choose_spec (hmap_ex x.1 x.2)).2
      have hφ_inj : Function.Injective φ := by
        intro x1 x2 heq
        apply Subtype.ext
        rcases hφ_spec x1 with ⟨hZZ1, h1⟩ | ⟨c1, h1, h1'⟩ <;>
        rcases hφ_spec x2 with ⟨hZZ2, h2⟩ | ⟨c2, h2, h2'⟩
        · have heq' : (Sum.inl ⟨x1.1, hZZ1⟩ : E_M) = Sum.inl ⟨x2.1, hZZ2⟩ :=
            h1.symm.trans (heq.trans h2)
          have hsub : (⟨x1.1, hZZ1⟩ : E_ZZ) = ⟨x2.1, hZZ2⟩ := Sum.inl.inj heq'
          exact congrArg (Subtype.val : E_ZZ → Sym2 W) hsub
        · exact absurd (h1.symm.trans (heq.trans h2)) (by simp)
        · exact absurd (h1.symm.trans (heq.trans h2)) (by simp)
        · have hc : c1 = c2 := Sum.inr.inj (h1.symm.trans (heq.trans h2))
          subst hc
          rcases h1' with ⟨e1, hp1_in, hp2_out⟩ | ⟨e1, hp2_in, hp1_out⟩ <;>
          rcases h2' with ⟨e2, hp1_in2, _⟩ | ⟨e2, hp2_in2, _⟩
          · exact e1.trans e2.symm
          · exact absurd hp2_in2 hp2_out
          · exact absurd hp1_in2 hp1_out
          · exact e1.trans e2.symm
      calc cutF.card = cutF.attach.card := (Finset.card_attach).symm
        _ = (cutF.attach.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ cutM.card := Finset.card_le_card fun eM heM => by
            rcases Finset.mem_image.mp heM with ⟨x, _, rfl⟩
            exact hφ_mem x
    have hcutF_eq : cutCard F S = cutF.card := by
      unfold cutCard
      congr 1
    have hcutM_eq : multigraphCut ends A = cutM.card := by
      unfold multigraphCut
      convert rfl
    rw [hcutF_eq] at hcutS
    rw [hcutM_eq]
    exact le_trans hcutS hle_card
  -- Apply Tutte–Nash-Williams on the multigraph `(VZ, E_M, ends)`!
  obtain ⟨P, hPconn⟩ := tutte_nash_williams_multigraph ends k hM_cut
  -- Lift each spanning tree `P.forest j` to a `Z`-connector `H j ≤ F`
  let H : Fin k → SimpleGraph W := fun j =>
    { Adj := fun a b =>
        F.Adj a b ∧
        ((∃ hZZ : s(a, b) ∈ F.edgeFinset ∧ ∀ w ∈ s(a, b), w ∈ Z,
            P.color (Sum.inl ⟨s(a, b), hZZ⟩) = some j) ∨
         (∃ c : E_comp, (a ∈ compVerts c.1 ∨ b ∈ compVerts c.1) ∧
            P.color (Sum.inr c) = some j))
      symm := ⟨fun a b ⟨hab, hdisj⟩ => by
        refine ⟨hab.symm, ?_⟩
        rcases hdisj with ⟨hZZ, hcol⟩ | ⟨c, hmem, hcol⟩
        · left
          have hZZ' : s(b, a) ∈ F.edgeFinset ∧ ∀ w ∈ s(b, a), w ∈ Z := by
            simpa [Sym2.eq_swap] using hZZ
          refine ⟨hZZ', ?_⟩
          have heq : (⟨s(b, a), hZZ'⟩ : E_ZZ) = ⟨s(a, b), hZZ⟩ := Subtype.ext Sym2.eq_swap
          rw [heq]; exact hcol
        · exact Or.inr ⟨c, hmem.symm, hcol⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩ }
  refine ⟨H, fun j => ⟨fun _ _ h => h.1, ?_, ?_⟩, ?_⟩
  · -- Connectivity of `Z` in `H j`: lift every edge of `P.forest j`
    intro z1 hz1 z2 hz2
    have hreach_Z : (P.forest j).Reachable (⟨z1, hz1⟩ : VZ) (⟨z2, hz2⟩ : VZ) :=
      hPconn j ⟨z1, hz1⟩ ⟨z2, hz2⟩
    have hlift : ∀ {a b : VZ}, (P.forest j).Reachable a b → (H j).Reachable a.1 b.1 := by
      intro a b hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rw [P.forest_adj_iff] at hxy
        rcases hxy with ⟨eM, hcol, heq⟩
        have hrep_mem := P.rep_mem eM j hcol
        have hxy_ends : (x = (ends eM).1 ∧ y = (ends eM).2) ∨ (x = (ends eM).2 ∧ y = (ends eM).1) := by
          have h1 : (P.rep eM).1 = (ends eM).1 ∨ (P.rep eM).1 = (ends eM).2 := by
            simpa using hrep_mem.1
          have h2 : (P.rep eM).2 = (ends eM).1 ∨ (P.rep eM).2 = (ends eM).2 := by
            simpa using hrep_mem.2.1
          have hne := hrep_mem.2.2
          rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact Or.inl ⟨hx.trans h1, hy.trans h2⟩
          · exact Or.inr ⟨hx.trans h1, hy.trans h2⟩
          · exact absurd (h1.trans h2.symm) hne
          · exact absurd (h1.trans h2.symm) hne
          · exact Or.inr ⟨hx.trans h2, hy.trans h1⟩
          · exact Or.inl ⟨hx.trans h2, hy.trans h1⟩
          · exact absurd (h1.trans h2.symm) hne
        have hends_reach : (H j).Reachable (ends eM).1.1 (ends eM).2.1 := by
          cases eM with
          | inl eZZ =>
            have hse := hendsZZ_eq eZZ
            have hadjF : F.Adj (endsZZ eZZ).1.1 (endsZZ eZZ).2.1 := by
              have := eZZ.2.1
              rw [← hse, SimpleGraph.mem_edgeFinset] at this
              exact this
            have hZZ' : s((endsZZ eZZ).1.1, (endsZZ eZZ).2.1) ∈ F.edgeFinset ∧
                ∀ w ∈ s((endsZZ eZZ).1.1, (endsZZ eZZ).2.1), w ∈ Z := by
              rw [hse]; exact eZZ.2
            have heqZZ : (⟨s((endsZZ eZZ).1.1, (endsZZ eZZ).2.1), hZZ'⟩ : E_ZZ) = eZZ :=
              Subtype.ext hse
            have hadjH : (H j).Adj (endsZZ eZZ).1.1 (endsZZ eZZ).2.1 :=
              ⟨hadjF, Or.inl ⟨hZZ', by rw [heqZZ]; exact hcol⟩⟩
            exact hadjH.reachable
          | inr ec =>
            have hp1 := hbdry_mem_Z (hp1_mem ec)
            have hp2 := hbdry_mem_Z (hp2_mem ec)
            have hstep1 : (H j).Adj (p1Comp ec).2 (p1Comp ec).1 :=
              ⟨hp1.2.1.symm, Or.inr ⟨ec, Or.inr hp1.1, hcol⟩⟩
            have hstep2 : (H j).Adj (p2Comp ec).1 (p2Comp ec).2 :=
              ⟨hp2.2.1, Or.inr ⟨ec, Or.inl hp2.1, hcol⟩⟩
            have hmid : (H j).Reachable (p1Comp ec).1 (p2Comp ec).1 := by
              have hr_int : F_int.Reachable (p1Comp ec).1 (p2Comp ec).1 :=
                SimpleGraph.ConnectedComponent.exact
                  ((Finset.mem_filter.mp hp1.1).2.trans (Finset.mem_filter.mp hp2.1).2.symm)
              obtain ⟨wi⟩ := hr_int
              have hwalk : ∀ {a b : W}, a ∈ compVerts ec.1 → F_int.Walk a b → (H j).Reachable a b := by
                intro a b ha wi'
                induction wi' with
                | nil => exact SimpleGraph.Reachable.refl _
                | @cons a1 a2 a3 ha12 wi'' ih' =>
                  have ha2 : a2 ∈ compVerts ec.1 := Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _,
                      (SimpleGraph.ConnectedComponent.sound ha12.reachable).symm.trans
                        (Finset.mem_filter.mp ha).2⟩
                  have hadjH : (H j).Adj a1 a2 := ⟨ha12.1, Or.inr ⟨ec, Or.inl ha, hcol⟩⟩
                  exact hadjH.reachable.trans (ih' ha2)
              exact hwalk hp1.1 wi
            exact hstep1.reachable.trans (hmid.trans hstep2.reachable)
        rcases hxy_ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hends_reach
        · exact hends_reach.symm
    exact hlift hreach_Z
  · -- Even degree at every nonterminal `u ∉ Z`
    intro u huZ
    set c := F_int.connectedComponentMk u
    have huC : u ∈ compVerts c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hcU : ∀ w ∈ compVerts c, w ∉ Z := hcomp_notZ_of_mem huC huZ
    have hcomp_eq_of_adj : ∀ {v : W} {ec : E_comp},
        F.Adj u v → (u ∈ compVerts ec.1 ∨ v ∈ compVerts ec.1) → ec.1 = c := by
      intro v ec huv hmem
      rcases hmem with hu_ec | hv_ec
      · exact (Finset.mem_filter.mp hu_ec).2.symm
      · have hvZ : v ∉ Z := ec.2.1 v hv_ec
        have hr : F_int.Reachable u v :=
          SimpleGraph.Adj.reachable (G := F_int) ⟨huv, huZ, hvZ⟩
        exact (Finset.mem_filter.mp hv_ec).2.symm.trans
          (SimpleGraph.ConnectedComponent.sound hr).symm
    by_cases hex : ∃ ec : E_comp, ec.1 = c ∧ P.color (Sum.inr ec) = some j
    · rcases hex with ⟨ec, hec_eq, hcol⟩
      have hnb : (H j).neighborFinset u = F.neighborFinset u := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h => h.1
        · intro huv
          exact ⟨huv, Or.inr ⟨ec, Or.inl (hec_eq ▸ huC), hcol⟩⟩
      have hdeg_eq : (H j).degree u = F.degree u := by
        calc (H j).degree u = ((H j).neighborFinset u).card :=
              (SimpleGraph.card_neighborFinset_eq_degree (H j) u).symm
          _ = (F.neighborFinset u).card := by congr 1
          _ = F.degree u := SimpleGraph.card_neighborFinset_eq_degree F u
      convert (hdeg_eq ▸ heven u huZ)
    · have hnb : (H j).neighborFinset u = ∅ := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨huv, ⟨hZZ, _⟩ | ⟨ec, hmem, hcol⟩⟩
        · exact huZ (hZZ.2 u (Sym2.mem_mk_left u v))
        · exact hex ⟨ec, hcomp_eq_of_adj huv hmem, hcol⟩
      have hdeg_eq : (H j).degree u = 0 := by
        calc (H j).degree u = ((H j).neighborFinset u).card :=
              (SimpleGraph.card_neighborFinset_eq_degree (H j) u).symm
          _ = (∅ : Finset W).card := by rw [hnb]
          _ = 0 := Finset.card_empty
      refine ⟨0, ?_⟩
      convert hdeg_eq
  · -- Pairwise edge-disjointness of `H j1` and `H j2` for `j1 ≠ j2`
    intro j1 j2 hjne
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he1 he2
      rcases he1 with ⟨hab, h1⟩
      rcases he2 with ⟨_, h2⟩
      rcases h1 with ⟨hZZ1, hc1⟩ | ⟨ec1, hmem1, hc1⟩ <;>
      rcases h2 with ⟨hZZ2, hc2⟩ | ⟨ec2, hmem2, hc2⟩
      · have heq : (⟨s(a, b), hZZ1⟩ : E_ZZ) = ⟨s(a, b), hZZ2⟩ := rfl
        exact hjne (Option.some.inj (hc1.symm.trans (heq ▸ hc2)))
      · rcases hmem2 with ha | hb
        · exact ec2.2.1 a ha (hZZ1.2 a (Sym2.mem_mk_left a b))
        · exact ec2.2.1 b hb (hZZ1.2 b (Sym2.mem_mk_right a b))
      · rcases hmem1 with ha | hb
        · exact ec1.2.1 a ha (hZZ2.2 a (Sym2.mem_mk_left a b))
        · exact ec1.2.1 b hb (hZZ2.2 b (Sym2.mem_mk_right a b))
      · have heq_c : ec1.1 = ec2.1 := by
          rcases hmem1 with ha1 | hb1 <;> rcases hmem2 with ha2 | hb2
          · exact (Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2
          · have hr : F_int.Reachable a b :=
              SimpleGraph.Adj.reachable (G := F_int) ⟨hab, ec1.2.1 a ha1, ec2.2.1 b hb2⟩
            exact (Finset.mem_filter.mp ha1).2.symm.trans
              ((SimpleGraph.ConnectedComponent.sound hr).trans (Finset.mem_filter.mp hb2).2)
          · have hr : F_int.Reachable b a :=
              SimpleGraph.Adj.reachable (G := F_int) ⟨hab.symm, ec1.2.1 b hb1, ec2.2.1 a ha2⟩
            exact (Finset.mem_filter.mp hb1).2.symm.trans
              ((SimpleGraph.ConnectedComponent.sound hr).trans (Finset.mem_filter.mp ha2).2)
          · exact (Finset.mem_filter.mp hb1).2.symm.trans (Finset.mem_filter.mp hb2).2
        have heq_ec : ec1 = ec2 := Subtype.ext heq_c
        exact hjne (Option.some.inj (hc1.symm.trans (heq_ec ▸ hc2)))

/-- **Exact Even-Subgraph Reduction (Sufficiency):**
To pack `k` pairwise edge-disjoint `Z`-connectors in a subcubic-nonterminal graph `F`,
it suffices to find a single subgraph `F' ≤ F` with even nonterminal degrees in which `Z`
is `2k`-edge-connected. -/
theorem subcubic_tconnector_of_even_subgraph {W : Type*} [Fintype W] [DecidableEq W]
    (F F' : SimpleGraph W) (Z : Finset W) (k : ℕ)
    (hZ : 2 ≤ Z.card)
    (hdeg : ∀ u : W, u ∉ Z → F.degree u ≤ 3)
    (hF'le : F' ≤ F)
    (hF'even : ∀ u : W, u ∉ Z → Even (F'.degree u))
    (hF'cut : ∀ S : Finset W, (S ∩ Z).Nonempty → (Sᶜ ∩ Z).Nonempty → 2 * k ≤ cutCard F' S) :
    ∃ H : Fin k → SimpleGraph W,
      (∀ j : Fin k, IsTConnectorSubcubic F Z (H j)) ∧
      (∀ j1 j2 : Fin k, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
  have hF'deg : ∀ u : W, u ∉ Z → F'.degree u ≤ 3 := fun u hu =>
    le_trans (SimpleGraph.degree_le_of_le hF'le) (hdeg u hu)
  obtain ⟨H, hHconn, hHdisj⟩ := subcubic_even_tconnector_packing F' Z k hZ hF'deg hF'even hF'cut
  exact ⟨H, fun j => ⟨(hHconn j).1.trans hF'le, (hHconn j).2.1, (hHconn j).2.2⟩, hHdisj⟩

/-- **Exact Even-Subgraph Reduction (Necessity):**
Conversely, the union of `m` pairwise edge-disjoint `Z`-connectors in `F` is a subgraph `F' ≤ F`
with even nonterminal degrees in which every `Z`-separating cut has size at least `m`. -/
theorem even_subgraph_of_tconnector_packing {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (m : ℕ)
    (H : Fin m → SimpleGraph W)
    (hH : ∀ j : Fin m, IsTConnectorSubcubic F Z (H j))
    (hdisj : ∀ j1 j2 : Fin m, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) :
    ∃ F' : SimpleGraph W,
      F' ≤ F ∧
      (∀ u : W, u ∉ Z → Even (F'.degree u)) ∧
      (∀ S : Finset W, (S ∩ Z).Nonempty → (Sᶜ ∩ Z).Nonempty → m ≤ cutCard F' S) := by
  let F' : SimpleGraph W := ⨆ j : Fin m, H j
  have hF'_adj : ∀ a b : W, F'.Adj a b ↔ ∃ j : Fin m, (H j).Adj a b := by
    intro a b
    simp [F']
  refine ⟨F', ?_, ?_, ?_⟩
  · intro a b hab
    rcases (hF'_adj a b).mp hab with ⟨j, hj⟩
    exact (hH j).1 hj
  · intro u huZ
    have hnb : F'.neighborFinset u = Finset.univ.biUnion (fun j : Fin m => (H j).neighborFinset u) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, hF'_adj]
    have hdeg_sum : F'.degree u = ∑ j : Fin m, (H j).degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => SimpleGraph.card_neighborFinset_eq_degree (H j) u
      · intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [SimpleGraph.mem_neighborFinset] at hv1 hv2
        exact Set.disjoint_left.mp (hdisj j1 j2 hne)
          (by rw [SimpleGraph.mem_edgeSet]; exact hv1)
          (by rw [SimpleGraph.mem_edgeSet]; exact hv2)
    rw [hdeg_sum]
    have hev : ∀ S : Finset (Fin m), Even (∑ j ∈ S, (H j).degree u) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨0, rfl⟩
      | @insert a s has ih =>
        rw [Finset.sum_insert has]
        exact ((hH a).2.2 u huZ).add ih
    exact hev Finset.univ
  · intro S hSZ hScZ
    let cutOf : SimpleGraph W → Finset (Sym2 W) := fun G =>
      G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ v ∈ Sᶜ, e = s(u, v))
    have hcut_eq : cutOf F' = Finset.univ.biUnion (fun j : Fin m => cutOf (H j)) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [cutOf, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          Finset.mem_biUnion, Finset.mem_univ, true_and, hF'_adj]
        tauto
    have hcut_sum : cutCard F' S = ∑ j : Fin m, cutCard (H j) S := by
      change (cutOf F').card = ∑ j : Fin m, (cutOf (H j)).card
      rw [hcut_eq, Finset.card_biUnion]
      intro j1 _ j2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he1 he2
      exact Set.disjoint_left.mp (hdisj j1 j2 hne) he1.1 he2.1
    rw [hcut_sum]
    rcases hSZ with ⟨z1, hz1⟩
    rcases hScZ with ⟨z2, hz2⟩
    rw [Finset.mem_inter] at hz1 hz2
    calc m = ∑ _j : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, cutCard (H j) S := Finset.sum_le_sum fun j _ =>
          cutCard_pos_of_reachable hz1.1 hz2.1 ((hH j).2.1 z1 hz1.2 z2 hz2.2)

end TutteNashWilliamsAndEvenSubcubic

section IndependentNonterminalsAndTwoTerminals

/-- **Subcubic Independent-Nonterminals `T`-Connector Packing Theorem (Exact `3k` Bound).**
If the nonterminals `W \ Z` form an independent set with `F.degree u ≤ 3` for all `u ∉ Z`,
and every `Z`-separating cut has size at least `3 * k`, then `F` contains `k` pairwise
edge-disjoint `Z`-connectors. -/
theorem subcubic_indep_nonterminals_tconnector_packing {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (k : ℕ)
    (hZ : 2 ≤ Z.card)
    (hdeg : ∀ u : W, u ∉ Z → F.degree u ≤ 3)
    (hindep : ∀ u v : W, u ∉ Z → v ∉ Z → ¬ F.Adj u v)
    (hcut : ∀ S : Finset W, (S ∩ Z).Nonempty → (Sᶜ ∩ Z).Nonempty → 3 * k ≤ cutCard F S) :
    ∃ H : Fin k → SimpleGraph W,
      (∀ j : Fin k, IsTConnectorSubcubic F Z (H j)) ∧
      (∀ j1 j2 : Fin k, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
  let VZ := {z : W // z ∈ Z}
  have : Nonempty VZ := by
    have hpos : 0 < Z.card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨z, hz⟩⟩
  let E_ZZ := {e : Sym2 W // e ∈ F.edgeFinset ∧ ∀ w ∈ e, w ∈ Z}
  let U := {u : W // u ∉ Z}
  let E_H := E_ZZ ⊕ U
  let h : E_H → Finset VZ := fun e =>
    match e with
    | Sum.inl eZZ => Finset.univ.filter (fun z : VZ => z.1 ∈ eZZ.1)
    | Sum.inr u => Finset.univ.filter (fun z : VZ => F.Adj u.1 z.1)
  -- Verify `HyperPartitionCond h k`
  have hcond : HyperPartitionCond h k := by
    intro π
    let I : Finset VZ := Finset.univ.image π
    by_cases hI : I.card ≤ 1
    · have : I.card - 1 = 0 := by omega
      rw [this, mul_zero]
      exact Nat.zero_le _
    · have hI2 : 2 ≤ I.card := by omega
      let Ac : VZ → Finset W := fun c =>
        (Finset.univ.filter (fun z : VZ => π z = c)).image Subtype.val
      let Sc : VZ → Finset W := fun c =>
        Ac c ∪ Finset.univ.filter (fun u : W => u ∉ Z ∧ F.neighborFinset u ⊆ Ac c)
      have hAc_sub : ∀ c, Ac c ⊆ Z := by
        intro c w hw
        rcases Finset.mem_image.mp hw with ⟨z, _, rfl⟩
        exact z.2
      have hAc_mem : ∀ c (z : VZ), z.1 ∈ Ac c ↔ π z = c := by
        intro c z
        simp only [Ac, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨y, hy, hyz⟩ => (Subtype.ext hyz) ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
      have hScZ : ∀ c, Sc c ∩ Z = Ac c := by
        intro c
        ext w
        simp only [Finset.mem_inter, Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hA | ⟨hnZ, _⟩, hwZ⟩
          · exact hA
          · exact absurd hwZ hnZ
        · intro hwA
          exact ⟨Or.inl hwA, hAc_sub c hwA⟩
      have hSc_cut : ∀ c ∈ I, 3 * k ≤ cutCard F (Sc c) := by
        intro c hcI
        apply hcut (Sc c)
        · rw [hScZ]
          rcases Finset.mem_image.mp hcI with ⟨z, _, rfl⟩
          exact ⟨z.1, (hAc_mem (π z) z).mpr rfl⟩
        · obtain ⟨c', hc'I, hne⟩ : ∃ c' ∈ I, c' ≠ c := by
            by_contra hall
            push Not at hall
            have hsub : I ⊆ {c} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
            have := Finset.card_le_card hsub
            simp at this
            omega
          rcases Finset.mem_image.mp hc'I with ⟨z', _, rfl⟩
          refine ⟨z'.1, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr ?_, z'.2⟩⟩
          intro hz'S
          have hz'A : z'.1 ∈ Ac c := by
            rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hz'S, z'.2⟩
          exact hne ((hAc_mem c z').mp hz'A)
      -- Split `cutCard F (Sc c)` into `Z-Z` edges crossing `Sc c` + `U-Z` edges crossing `Sc c`
      let crossZZ : VZ → Finset E_ZZ := fun c =>
        Finset.univ.filter (fun eZZ : E_ZZ => ∃ a ∈ Sc c, ∃ b ∈ (Sc c)ᶜ, eZZ.1 = s(a, b))
      let crossU : VZ → Finset (U × VZ) := fun c =>
        Finset.univ.filter (fun p : U × VZ =>
          F.Adj p.1.1 p.2.1 ∧
            ((p.1.1 ∈ Sc c ∧ p.2.1 ∉ Sc c) ∨ (p.2.1 ∈ Sc c ∧ p.1.1 ∉ Sc c)))
      have hcut_le : ∀ c : VZ, cutCard F (Sc c) ≤ (crossZZ c).card + (crossU c).card := by
        intro c
        unfold cutCard
        let cutF := F.edgeFinset.filter (fun e => ∃ a ∈ Sc c, ∃ b ∈ (Sc c)ᶜ, e = s(a, b))
        let f : E_ZZ ⊕ (U × VZ) → Sym2 W := fun x =>
          match x with
          | Sum.inl eZZ => eZZ.1
          | Sum.inr p => s(p.1.1, p.2.1)
        let dom : Finset (E_ZZ ⊕ (U × VZ)) := (crossZZ c).disjSum (crossU c)
        have hsurj : cutF ⊆ dom.image f := by
          intro e he
          rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
          rcases he with ⟨heF, a, haS, b, hbSc, rfl⟩
          have hbS : b ∉ Sc c := Finset.mem_compl.mp hbSc
          by_cases haZ : a ∈ Z <;> by_cases hbZ : b ∈ Z
          · have hZZ : s(a, b) ∈ F.edgeFinset ∧ ∀ w ∈ s(a, b), w ∈ Z :=
              ⟨SimpleGraph.mem_edgeFinset.mpr heF, fun w hw => by
                rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
            refine Finset.mem_image.mpr ⟨Sum.inl ⟨s(a, b), hZZ⟩, ?_, rfl⟩
            exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, a, haS, b, hbSc, rfl⟩)
          · refine Finset.mem_image.mpr ⟨Sum.inr (⟨b, hbZ⟩, ⟨a, haZ⟩), ?_, Sym2.eq_swap⟩
            exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, heF.symm, Or.inr ⟨haS, hbS⟩⟩)
          · refine Finset.mem_image.mpr ⟨Sum.inr (⟨a, haZ⟩, ⟨b, hbZ⟩), ?_, rfl⟩
            exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, heF, Or.inl ⟨haS, hbS⟩⟩)
          · exact absurd heF (hindep a b haZ hbZ)
        calc cutF.card ≤ (dom.image f).card := Finset.card_le_card hsurj
          _ ≤ dom.card := Finset.card_image_le
          _ = (crossZZ c).card + (crossU c).card := Finset.card_disjSum _ _
      -- Bound `∑ c ∈ I, (crossZZ c).card` by `3 * (# crossing E_ZZ hyperedges)`
      let crossH_ZZ : Finset E_ZZ := Finset.univ.filter
        (fun eZZ : E_ZZ => ∃ u ∈ h (Sum.inl eZZ), ∃ v ∈ h (Sum.inl eZZ), π u ≠ π v)
      let crossH_U : Finset U := Finset.univ.filter
        (fun u : U => ∃ z1 ∈ h (Sum.inr u), ∃ z2 ∈ h (Sum.inr u), π z1 ≠ π z2)
      have hcrossH_eq : hyperCrossCount h π = crossH_ZZ.card + crossH_U.card := by
        unfold hyperCrossCount
        have hdom : Finset.univ.filter (fun e : E_H => ∃ u ∈ h e, ∃ v ∈ h e, π u ≠ π v) =
            crossH_ZZ.disjSum crossH_U := by
          ext e
          cases e with
          | inl eZZ =>
            rw [Finset.mem_filter, Finset.inl_mem_disjSum]
            simp [crossH_ZZ]
          | inr u =>
            rw [Finset.mem_filter, Finset.inr_mem_disjSum]
            simp [crossH_U]
        have hcard : (Finset.univ.filter (fun e : E_H => ∃ u ∈ h e, ∃ v ∈ h e, π u ≠ π v)).card =
            (crossH_ZZ.disjSum crossH_U).card := congrArg Finset.card hdom
        rw [Finset.card_disjSum] at hcard
        convert hcard
      have hsum_ZZ : ∑ c ∈ I, (crossZZ c).card ≤ 3 * crossH_ZZ.card := by
        simp only [crossZZ, Finset.card_filter]
        rw [Finset.sum_comm]
        dsimp only [crossH_ZZ]
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun eZZ _ => ?_
        obtain ⟨e', he'F, he'Z⟩ := eZZ
        induction e' using Sym2.ind with
        | _ a b =>
          let za : VZ := ⟨a, he'Z a (Sym2.mem_mk_left a b)⟩
          let zb : VZ := ⟨b, he'Z b (Sym2.mem_mk_right a b)⟩
          by_cases heq : π za = π zb
          · have hzero : ∀ c ∈ I,
                ¬ (∃ x ∈ Sc c, ∃ y ∈ (Sc c)ᶜ, s(a, b) = s(x, y)) := by
              rintro c _ ⟨x, hxS, y, hySc, hxy⟩
              have hyS : y ∉ Sc c := Finset.mem_compl.mp hySc
              rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · have haA : a ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hxS, za.2⟩
                have hπa : π za = c := (hAc_mem c za).mp haA
                have hbA : b ∈ Ac c := (hAc_mem c zb).mpr (heq.symm.trans hπa)
                exact hyS (Finset.mem_union_left _ hbA)
              · have hbA : b ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hxS, zb.2⟩
                have hπb : π zb = c := (hAc_mem c zb).mp hbA
                have haA : a ∈ Ac c := (hAc_mem c za).mpr (heq.trans hπb)
                exact hyS (Finset.mem_union_left _ haA)
            have hL : ∑ c ∈ I, (if ∃ x ∈ Sc c, ∃ y ∈ (Sc c)ᶜ, s(a, b) = s(x, y) then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun c hc => if_neg (hzero c hc)
            rw [hL]
            exact Nat.zero_le _
          · have hR : ∃ u ∈ h (Sum.inl ⟨s(a, b), he'F, he'Z⟩),
                ∃ v ∈ h (Sum.inl ⟨s(a, b), he'F, he'Z⟩), π u ≠ π v :=
              ⟨za, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left a b⟩,
               zb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_right a b⟩, heq⟩
            rw [if_pos hR, mul_one]
            have hsub : I.filter (fun c => ∃ x ∈ Sc c, ∃ y ∈ (Sc c)ᶜ, s(a, b) = s(x, y)) ⊆
                {π za, π zb} := by
              intro c hc
              rw [Finset.mem_filter] at hc
              rcases hc.2 with ⟨x, hxS, _, _, hxy⟩
              rw [Finset.mem_insert, Finset.mem_singleton]
              rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left
                have haA : a ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hxS, za.2⟩
                exact ((hAc_mem c za).mp haA).symm
              · right
                have hbA : b ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hxS, zb.2⟩
                exact ((hAc_mem c zb).mp hbA).symm
            calc ∑ c ∈ I, (if ∃ x ∈ Sc c, ∃ y ∈ (Sc c)ᶜ, s(a, b) = s(x, y) then 1 else 0)
                = (I.filter (fun c => ∃ x ∈ Sc c, ∃ y ∈ (Sc c)ᶜ, s(a, b) = s(x, y))).card := by
                  rw [Finset.card_filter]
              _ ≤ ({π za, π zb} : Finset VZ).card := Finset.card_le_card hsub
              _ ≤ 2 := Finset.card_le_two
              _ ≤ 3 := by decide
      -- Bound `∑ c ∈ I, (crossU c).card` by `3 * crossH_U.card`
      have hsum_U : ∑ c ∈ I, (crossU c).card ≤ 3 * crossH_U.card := by
        -- Rewrite `∑ c ∈ I, (crossU c).card` as `∑ u : U, ∑ z : VZ, ∑ c ∈ I, [u-z crosses Sc c]`
        have hcrossU_eq : ∀ c : VZ, (crossU c).card =
            ∑ u : U, ∑ z : VZ,
              if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
              then 1 else 0 := by
          intro c
          unfold crossU
          rw [Finset.card_filter, Fintype.sum_prod_type]
        simp_rw [hcrossU_eq]
        rw [Finset.sum_comm]
        dsimp only [crossH_U]
        rw [Finset.card_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hcross : ∃ z1 ∈ h (Sum.inr u), ∃ z2 ∈ h (Sum.inr u), π z1 ≠ π z2
        · -- `u` crosses `π`: `u ∉ Sc c` for EVERY `c ∈ I`, and each neighbor `z` crosses at most `c = π z`
          rw [if_pos hcross, mul_one]
          have hu_not_Sc : ∀ c : VZ, u.1 ∉ Sc c := by
            intro c huS
            rcases Finset.mem_union.mp huS with huA | huF
            · exact u.2 (hAc_sub c huA)
            · have hsub := (Finset.mem_filter.mp huF).2.2
              rcases hcross with ⟨z1, hz1, z2, hz2, hne⟩
              rw [Finset.mem_filter] at hz1 hz2
              have hz1A : z1.1 ∈ Ac c := hsub (by rw [SimpleGraph.mem_neighborFinset]; exact hz1.2)
              have hz2A : z2.1 ∈ Ac c := hsub (by rw [SimpleGraph.mem_neighborFinset]; exact hz2.2)
              exact hne (((hAc_mem c z1).mp hz1A).trans ((hAc_mem c z2).mp hz2A).symm)
          rw [Finset.sum_comm]
          have hinner : ∀ z : VZ,
              (∑ c ∈ I, if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
                then 1 else 0) ≤ if F.Adj u.1 z.1 then 1 else 0 := by
            intro z
            by_cases hadj : F.Adj u.1 z.1
            · rw [if_pos hadj]
              have hsub : I.filter (fun c =>
                  F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))) ⊆ {π z} := by
                intro c hc
                rw [Finset.mem_filter] at hc
                rw [Finset.mem_singleton]
                rcases hc.2.2 with ⟨huS, _⟩ | ⟨hzS, _⟩
                · exact absurd huS (hu_not_Sc c)
                · have hzA : z.1 ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hzS, z.2⟩
                  exact ((hAc_mem c z).mp hzA).symm
              calc ∑ c ∈ I,
                    (if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
                     then 1 else 0)
                  = (I.filter (fun c =>
                      F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c)))).card := by
                    rw [Finset.card_filter]
                _ ≤ ({π z} : Finset VZ).card := Finset.card_le_card hsub
                _ = 1 := Finset.card_singleton _
            · rw [if_neg hadj]
              have h0 : ∑ c ∈ I,
                  (if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
                   then 1 else 0) = 0 :=
                Finset.sum_eq_zero fun c _ => by simp [hadj]
              omega
          calc ∑ z : VZ, ∑ c ∈ I,
                (if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
                 then 1 else 0)
              ≤ ∑ z : VZ, (if F.Adj u.1 z.1 then 1 else 0) := Finset.sum_le_sum fun z _ => hinner z
            _ = (Finset.univ.filter (fun z : VZ => F.Adj u.1 z.1)).card := by rw [Finset.card_filter]
            _ ≤ (F.neighborFinset u.1).card := by
                have hsub : (Finset.univ.filter (fun z : VZ => F.Adj u.1 z.1)).image Subtype.val ⊆
                    F.neighborFinset u.1 := by
                  intro w hw
                  rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
                  rw [SimpleGraph.mem_neighborFinset]
                  exact (Finset.mem_filter.mp hz).2
                rw [← Finset.card_image_of_injective _ Subtype.val_injective]
                exact Finset.card_le_card hsub
            _ = F.degree u.1 := SimpleGraph.card_neighborFinset_eq_degree F u.1
            _ ≤ 3 := hdeg u.1 u.2
        · -- `u` does NOT cross `π`: all neighbors of `u` share one `π`-color, so ZERO edges of `u` cross ANY `Sc c`!
          rw [if_neg hcross, mul_zero]
          have hzero : ∀ c ∈ I, ∀ z : VZ,
              ¬ (F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))) := by
            rintro c _ z ⟨hadj, ⟨huS, hzS⟩ | ⟨hzS, huS⟩⟩
            · rcases Finset.mem_union.mp huS with huA | huF
              · exact u.2 (hAc_sub c huA)
              · have hsub := (Finset.mem_filter.mp huF).2.2
                have hzA : z.1 ∈ Ac c := hsub (by rw [SimpleGraph.mem_neighborFinset]; exact hadj)
                exact hzS (Finset.mem_union_left _ hzA)
            · have hzA : z.1 ∈ Ac c := by rw [← hScZ c]; exact Finset.mem_inter.mpr ⟨hzS, z.2⟩
              have hπz : π z = c := (hAc_mem c z).mp hzA
              apply huS
              refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, ?_⟩)
              intro w hw
              rw [SimpleGraph.mem_neighborFinset] at hw
              have hwZ : w ∈ Z := by
                by_contra hwNotZ
                exact hindep u.1 w u.2 hwNotZ hw
              have hπeq : π ⟨w, hwZ⟩ = π z := by
                by_contra hne
                exact hcross ⟨⟨w, hwZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
                  z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hne⟩
              exact (hAc_mem c ⟨w, hwZ⟩).mpr (hπeq.trans hπz)
          have hL : ∑ c ∈ I, ∑ z : VZ,
              (if F.Adj u.1 z.1 ∧ ((u.1 ∈ Sc c ∧ z.1 ∉ Sc c) ∨ (z.1 ∈ Sc c ∧ u.1 ∉ Sc c))
               then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun z _ => if_neg (hzero c hc z)
          omega
      have hsum_lb : 3 * k * I.card ≤ ∑ c ∈ I, cutCard F (Sc c) := by
        calc 3 * k * I.card = ∑ _c ∈ I, (3 * k) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ c ∈ I, cutCard F (Sc c) := Finset.sum_le_sum hSc_cut
      have hsum_ub : ∑ c ∈ I, cutCard F (Sc c) ≤ 3 * hyperCrossCount h π := by
        calc ∑ c ∈ I, cutCard F (Sc c)
            ≤ ∑ c ∈ I, ((crossZZ c).card + (crossU c).card) :=
              Finset.sum_le_sum fun c _ => hcut_le c
          _ = (∑ c ∈ I, (crossZZ c).card) + (∑ c ∈ I, (crossU c).card) := Finset.sum_add_distrib
          _ ≤ 3 * crossH_ZZ.card + 3 * crossH_U.card := Nat.add_le_add hsum_ZZ hsum_U
          _ = 3 * (crossH_ZZ.card + crossH_U.card) := (Nat.mul_add 3 _ _).symm
          _ = 3 * hyperCrossCount h π := by rw [hcrossH_eq]
      have h3 : 3 * (k * I.card) ≤ 3 * hyperCrossCount h π := by
        calc 3 * (k * I.card) = 3 * k * I.card := (Nat.mul_assoc 3 k I.card).symm
          _ ≤ ∑ c ∈ I, cutCard F (Sc c) := hsum_lb
          _ ≤ 3 * hyperCrossCount h π := hsum_ub
      have hle : k * I.card ≤ hyperCrossCount h π := Nat.le_of_mul_le_mul_left h3 (by decide)
      exact le_trans (Nat.mul_le_mul_left k (Nat.sub_le _ _)) hle
  -- Apply Frank–Király–Kriesell!
  obtain ⟨P, hPconn⟩ := frank_kiraly_kriesell h k hcond
  -- Lift each `P.forest j` to a `Z`-connector `H j ≤ F`
  let H : Fin k → SimpleGraph W := fun j =>
    { Adj := fun a b =>
        F.Adj a b ∧
        ((∃ hZZ : s(a, b) ∈ F.edgeFinset ∧ ∀ w ∈ s(a, b), w ∈ Z,
            P.color (Sum.inl ⟨s(a, b), hZZ⟩) = some j) ∨
         (∃ u : U, P.color (Sum.inr u) = some j ∧
            ((a = u.1 ∧ (b = (P.rep (Sum.inr u)).1.1 ∨ b = (P.rep (Sum.inr u)).2.1)) ∨
             (b = u.1 ∧ (a = (P.rep (Sum.inr u)).1.1 ∨ a = (P.rep (Sum.inr u)).2.1)))))
      symm := ⟨fun a b ⟨hab, hd⟩ => by
        refine ⟨hab.symm, ?_⟩
        rcases hd with ⟨hZZ, hcol⟩ | ⟨u, hcol, hcase⟩
        · left
          have hZZ' : s(b, a) ∈ F.edgeFinset ∧ ∀ w ∈ s(b, a), w ∈ Z := by
            simpa [Sym2.eq_swap] using hZZ
          refine ⟨hZZ', ?_⟩
          have heq : (⟨s(b, a), hZZ'⟩ : E_ZZ) = ⟨s(a, b), hZZ⟩ := Subtype.ext Sym2.eq_swap
          rw [heq]; exact hcol
        · exact Or.inr ⟨u, hcol, hcase.symm⟩⟩
      loopless := ⟨fun _ ⟨hab, _⟩ => hab.ne rfl⟩ }
  refine ⟨H, fun j => ⟨fun _ _ h => h.1, ?_, ?_⟩, ?_⟩
  · -- Connectivity of `Z` in `H j`
    intro z1 hz1 z2 hz2
    have hlift : ∀ {a b : VZ}, (P.forest j).Reachable a b → (H j).Reachable a.1 b.1 := by
      intro a b hr
      obtain ⟨w⟩ := hr
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy q ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rw [P.forest_adj_iff] at hxy
        rcases hxy with ⟨eH, hcol, heq⟩
        have hrm := P.rep_mem eH j hcol
        have hstep : (H j).Reachable (P.rep eH).1.1 (P.rep eH).2.1 := by
          cases eH with
          | inl eZZ =>
            have h1 : (P.rep (Sum.inl eZZ)).1.1 ∈ eZZ.1 := (Finset.mem_filter.mp hrm.1).2
            have h2 : (P.rep (Sum.inl eZZ)).2.1 ∈ eZZ.1 := (Finset.mem_filter.mp hrm.2.1).2
            have hne : (P.rep (Sum.inl eZZ)).1.1 ≠ (P.rep (Sum.inl eZZ)).2.1 :=
              fun he => hrm.2.2 (Subtype.ext he)
            have heZZ_eq : s((P.rep (Sum.inl eZZ)).1.1, (P.rep (Sum.inl eZZ)).2.1) = eZZ.1 := by
              obtain ⟨e', _, _⟩ := eZZ
              induction e' using Sym2.ind with
              | _ p q =>
                rcases Sym2.mem_iff.mp h1 with h1' | h1' <;>
                rcases Sym2.mem_iff.mp h2 with h2' | h2'
                · exact absurd (h1'.trans h2'.symm) hne
                · rw [h1', h2']
                · rw [h1', h2', Sym2.eq_swap]
                · exact absurd (h1'.trans h2'.symm) hne
            have hadjF : F.Adj (P.rep (Sum.inl eZZ)).1.1 (P.rep (Sum.inl eZZ)).2.1 := by
              have := eZZ.2.1
              rw [← heZZ_eq, SimpleGraph.mem_edgeFinset] at this
              exact this
            have hZZ' : s((P.rep (Sum.inl eZZ)).1.1, (P.rep (Sum.inl eZZ)).2.1) ∈ F.edgeFinset ∧
                ∀ w ∈ s((P.rep (Sum.inl eZZ)).1.1, (P.rep (Sum.inl eZZ)).2.1), w ∈ Z := by
              rw [heZZ_eq]; exact eZZ.2
            have hsub : (⟨s((P.rep (Sum.inl eZZ)).1.1, (P.rep (Sum.inl eZZ)).2.1), hZZ'⟩ : E_ZZ) = eZZ :=
              Subtype.ext heZZ_eq
            have hadjH : (H j).Adj (P.rep (Sum.inl eZZ)).1.1 (P.rep (Sum.inl eZZ)).2.1 :=
              ⟨hadjF, Or.inl ⟨hZZ', by rw [hsub]; exact hcol⟩⟩
            exact hadjH.reachable
          | inr u =>
            have hadj1 : F.Adj u.1 (P.rep (Sum.inr u)).1.1 := (Finset.mem_filter.mp hrm.1).2
            have hadj2 : F.Adj u.1 (P.rep (Sum.inr u)).2.1 := (Finset.mem_filter.mp hrm.2.1).2
            have hH1 : (H j).Adj (P.rep (Sum.inr u)).1.1 u.1 :=
              ⟨hadj1.symm, Or.inr ⟨u, hcol, Or.inr ⟨rfl, Or.inl rfl⟩⟩⟩
            have hH2 : (H j).Adj u.1 (P.rep (Sum.inr u)).2.1 :=
              ⟨hadj2, Or.inr ⟨u, hcol, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
            exact hH1.reachable.trans hH2.reachable
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hstep
        · exact hstep.symm
    exact hlift (hPconn j ⟨z1, hz1⟩ ⟨z2, hz2⟩)
  · -- Even degree (`0` or `2`) at every nonterminal `u ∉ Z`
    intro u huZ
    let uU : U := ⟨u, huZ⟩
    by_cases hc : P.color (Sum.inr uU) = some j
    · have hrm := P.rep_mem (Sum.inr uU) j hc
      let z1 := (P.rep (Sum.inr uU)).1.1
      let z2 := (P.rep (Sum.inr uU)).2.1
      have hne : z1 ≠ z2 := fun h => hrm.2.2 (Subtype.ext h)
      have hadj1 : F.Adj u z1 := (Finset.mem_filter.mp hrm.1).2
      have hadj2 : F.Adj u z2 := (Finset.mem_filter.mp hrm.2.1).2
      have hnb : (H j).neighborFinset u = {z1, z2} := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huv, ⟨hZZ, _⟩ | ⟨u', _, ⟨hu1, hv12⟩ | ⟨hv1, _⟩⟩⟩
          · exact absurd (hZZ.2 u (Sym2.mem_mk_left u v)) huZ
          · have : u' = uU := Subtype.ext hu1.symm
            subst this; exact hv12
          · exact absurd huv (hindep u v huZ (hv1.symm ▸ u'.2))
        · rintro (rfl | rfl)
          · exact ⟨hadj1, Or.inr ⟨uU, hc, Or.inl ⟨rfl, Or.inl rfl⟩⟩⟩
          · exact ⟨hadj2, Or.inr ⟨uU, hc, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
      have hdeg2 : (H j).degree u = 2 := by
        calc (H j).degree u = ((H j).neighborFinset u).card :=
              (SimpleGraph.card_neighborFinset_eq_degree (H j) u).symm
          _ = ({z1, z2} : Finset W).card := by rw [hnb]
          _ = 2 := Finset.card_pair hne
      refine ⟨1, ?_⟩
      convert hdeg2
    · have hnb : (H j).neighborFinset u = ∅ := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rintro ⟨huv, ⟨hZZ, _⟩ | ⟨u', hcol', ⟨hu1, _⟩ | ⟨hv1, _⟩⟩⟩
        · exact huZ (hZZ.2 u (Sym2.mem_mk_left u v))
        · have : u' = uU := Subtype.ext hu1.symm
          exact hc (this ▸ hcol')
        · exact hindep u v huZ (hv1.symm ▸ u'.2) huv
      have hdeg0 : (H j).degree u = 0 := by
        calc (H j).degree u = ((H j).neighborFinset u).card :=
              (SimpleGraph.card_neighborFinset_eq_degree (H j) u).symm
          _ = (∅ : Finset W).card := by rw [hnb]
          _ = 0 := Finset.card_empty
      refine ⟨0, ?_⟩
      convert hdeg0
  · -- Pairwise edge-disjointness
    intro j1 j2 hjne
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he1 he2
      rcases he1 with ⟨hab, h1⟩
      rcases he2 with ⟨_, h2⟩
      rcases h1 with ⟨hZZ1, hc1⟩ | ⟨u1, hc1, hcase1⟩ <;>
      rcases h2 with ⟨hZZ2, hc2⟩ | ⟨u2, hc2, hcase2⟩
      · have heq : (⟨s(a, b), hZZ1⟩ : E_ZZ) = ⟨s(a, b), hZZ2⟩ := rfl
        exact hjne (Option.some.inj (hc1.symm.trans (heq ▸ hc2)))
      · rcases hcase2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact u2.2 (hZZ1.2 u2.1 (Sym2.mem_mk_left _ _))
        · exact u2.2 (hZZ1.2 u2.1 (Sym2.mem_mk_right _ _))
      · rcases hcase1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact u1.2 (hZZ2.2 u1.1 (Sym2.mem_mk_left _ _))
        · exact u1.2 (hZZ2.2 u1.1 (Sym2.mem_mk_right _ _))
      · have heq_u : u1 = u2 := by
          rcases hcase1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hcase2 with ⟨h, _⟩ | ⟨h, _⟩
          · exact Subtype.ext h
          · exact absurd hab (hindep u1.1 b u1.2 (h ▸ u2.2))
          · exact absurd hab (hindep a u1.1 (h ▸ u2.2) u1.2)
          · exact Subtype.ext h
        exact hjne (Option.some.inj (hc1.symm.trans (heq_u ▸ hc2)))

/-- A unit-capacity integral `s-t` flow of value `k` in a finite simple graph `F`. -/
structure UnitFlow {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (s t : W) (k : ℕ) where
  fl : W → W → Prop
  sub : ∀ u v, fl u v → F.Adj u v
  antisym : ∀ u v, ¬ (fl u v ∧ fl v u)
  in_s : ∀ u, ¬ fl u s
  out_t : ∀ v, ¬ fl t v
  out_s : (Finset.univ.filter (fun v => fl s v)).card = k
  in_t : (Finset.univ.filter (fun u => fl u t)).card = k
  cons : ∀ u, u ≠ s → u ≠ t →
    (Finset.univ.filter (fun v => fl u v)).card = (Finset.univ.filter (fun v => fl v u)).card

/-- Flow across any `s-t` cut `(S, Sᶜ)` satisfies `flow(S, Sᶜ) = k + flow(Sᶜ, S)`. -/
private lemma unitFlow_cut_balance {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} {s t : W} {k : ℕ} (U : UnitFlow F s t k)
    (S : Finset W) (hs : s ∈ S) (ht : t ∉ S) :
    (∑ u ∈ S, (Finset.univ.filter (fun v => v ∉ S ∧ U.fl u v)).card) =
      k + (∑ u ∈ S, (Finset.univ.filter (fun v => v ∉ S ∧ U.fl v u)).card) := by
  -- For every `u ∈ S`, split out-edges and in-edges by whether the other endpoint is in `S`
  have hout_split : ∀ u : W,
      (Finset.univ.filter (fun v => U.fl u v)).card =
        (Finset.univ.filter (fun v => v ∈ S ∧ U.fl u v)).card +
        (Finset.univ.filter (fun v => v ∉ S ∧ U.fl u v)).card := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v ∈ S <;> simp [hv]
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2.1
  have hin_split : ∀ u : W,
      (Finset.univ.filter (fun v => U.fl v u)).card =
        (Finset.univ.filter (fun v => v ∈ S ∧ U.fl v u)).card +
        (Finset.univ.filter (fun v => v ∉ S ∧ U.fl v u)).card := by
    intro u
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v ∈ S <;> simp [hv]
    · rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (Finset.mem_filter.mp hv2).2.1 (Finset.mem_filter.mp hv1).2.1
  have hS_out_eq_in :
      ∑ u ∈ S, (Finset.univ.filter (fun v => U.fl u v)).card =
        k + ∑ u ∈ S, (Finset.univ.filter (fun v => U.fl v u)).card := by
    rw [← Finset.add_sum_erase _ _ hs, ← Finset.add_sum_erase _ _ hs, U.out_s]
    have hins0 : (Finset.univ.filter (fun v => U.fl v s)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; exact U.in_s v
    rw [hins0, zero_add]
    have hrest : ∑ u ∈ S.erase s, (Finset.univ.filter (fun v => U.fl u v)).card =
        ∑ u ∈ S.erase s, (Finset.univ.filter (fun v => U.fl v u)).card := by
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_erase] at hu
      exact U.cons u hu.1 (fun h => ht (h ▸ hu.2))
    omega
  -- Internal flow sum cancels: `∑ u ∈ S, #{v ∈ S | fl u v} = ∑ u ∈ S, #{v ∈ S | fl v u}`
  have hinternal :
      (∑ u ∈ S, (Finset.univ.filter (fun v => v ∈ S ∧ U.fl u v)).card) =
        (∑ u ∈ S, (Finset.univ.filter (fun v => v ∈ S ∧ U.fl v u)).card) := by
    have h1 : ∀ u : W, (Finset.univ.filter (fun v => v ∈ S ∧ U.fl u v)).card =
        ∑ v ∈ S, if U.fl u v then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1; ext v; simp
    have h2 : ∀ u : W, (Finset.univ.filter (fun v => v ∈ S ∧ U.fl v u)).card =
        ∑ v ∈ S, if U.fl v u then 1 else 0 := by
      intro u
      rw [← Finset.card_filter]
      congr 1; ext v; simp
    simp_rw [h1, h2]
    exact Finset.sum_comm
  simp_rw [hout_split, hin_split, Finset.sum_add_distrib] at hS_out_eq_in
  omega

/-- Augmenting a unit `s-t` flow of value `k` to value `k + 1` when every `s-t` cut has size `≥ k + 1`. -/
private lemma unitFlow_augment {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} {s t : W} {k : ℕ} (hst : s ≠ t)
    (hcut : ∀ S : Finset W, s ∈ S → t ∉ S → k + 1 ≤ cutCard F S)
    (U : UnitFlow F s t k) :
    Nonempty (UnitFlow F s t (k + 1)) := by
  let Res : W → W → Prop := fun u v => F.Adj u v ∧ ¬ U.fl u v
  let S : Finset W := Finset.univ.filter (fun v => Relation.ReflTransGen Res s v)
  have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have htS : t ∈ S := by
    by_contra htNotS
    have hcutS := hcut S hsS htNotS
    have hsat : ∀ u ∈ S, ∀ v, v ∉ S → F.Adj u v → U.fl u v := by
      intro u huS v hvNotS huv
      by_contra hnotfl
      apply hvNotS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp huS).2 ⟨huv, hnotfl⟩⟩
    have hbal := unitFlow_cut_balance U S hsS htNotS
    have hback0 : (∑ u ∈ S, (Finset.univ.filter (fun v => v ∉ S ∧ U.fl v u)).card) = 0 := by
      refine Finset.sum_eq_zero fun u huS => ?_
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v _ ⟨hvNotS, hflvu⟩
      have hfluv : U.fl u v := hsat u huS v hvNotS (U.sub v u hflvu).symm
      exact U.antisym u v ⟨hfluv, hflvu⟩
    have hfwd : (∑ u ∈ S, (Finset.univ.filter (fun v => v ∉ S ∧ U.fl u v)).card) = cutCard F S := by
      rw [cutCard_eq_sum]
      refine Finset.sum_congr rfl fun u huS => ?_
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hv, hfl⟩ => ⟨U.sub u v hfl, hv⟩, fun ⟨hadj, hv⟩ => ⟨hv, hsat u huS v hv hadj⟩⟩
    omega
  -- Pick a shortest residual path `L : List W` from `s` to `t`
  let ValidPath : List W → Prop := fun L =>
    ∃ hne : L ≠ [], L.head hne = s ∧ L.getLast hne = t ∧
      ∀ i (hi : i + 1 < L.length), Res (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)
  have hex_path : ∃ n : ℕ, ∃ L : List W, L.length = n ∧ ValidPath L := by
    have hrt : Relation.ReflTransGen Res s t := (Finset.mem_filter.mp htS).2
    have hlist : ∀ a b, Relation.ReflTransGen Res a b →
        ∃ L : List W, ∃ hne : L ≠ [], L.head hne = a ∧ L.getLast hne = b ∧
          ∀ i (hi : i + 1 < L.length), Res (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi) := by
      intro a b hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[b], List.cons_ne_nil _ _, rfl, rfl, fun _ hi => by simp at hi⟩
      | @head x y hxy _ ih =>
        rcases ih with ⟨L, hne, hhead, hlast, hstep⟩
        refine ⟨x :: L, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · rw [List.getLast_cons hne]; exact hlast
        · intro i hi
          cases i with
          | zero =>
            have h1 : (x :: L)[1]'(by simpa using hi) = L.head hne := by
              cases L with
              | nil => exact absurd rfl hne
              | cons _ _ => rfl
            rw [List.getElem_cons_zero, h1, hhead]; exact hxy
          | succ i' => exact hstep i' (by simpa using hi)
    rcases hlist s t hrt with ⟨L, hne, hh, hl, hs'⟩
    exact ⟨L.length, L, rfl, hne, hh, hl, hs'⟩
  obtain ⟨L, hLlen, hLne, hLhead, hLlast, hLstep⟩ := Nat.find_spec hex_path
  have hLmin : ∀ L' : List W, ValidPath L' → L.length ≤ L'.length := by
    intro L' hL'
    rw [hLlen]
    exact Nat.find_min' hex_path ⟨L', rfl, hL'⟩
  have hLlen2 : 2 ≤ L.length := by
    by_contra hlt
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hLne
    have heq1 : L.length = 1 := by omega
    have h0 : L.head hLne = L.getLast hLne := by
      simp [List.head_eq_getElem_zero, List.getLast_eq_getElem, heq1]
    exact hst (hLhead.symm.trans (h0.trans hLlast))
  have hLnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b heq
    by_contra hne
    have hcut_rep : ∀ x y : Fin L.length, L[x.1] = L[y.1] → x.1 < y.1 → False := by
      intro x y hxy hlt
      let L' := L.take x.1 ++ L.drop y.1
      have h1len : (L.take x.1).length = x.1 := by rw [List.length_take]; omega
      have h2len : (L.drop y.1).length = L.length - y.1 := List.length_drop
      have hL'len : L'.length = x.1 + (L.length - y.1) := by
        rw [List.length_append, h1len, h2len]
      have hL'ne : L' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h2ne : L.drop y.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hL'valid : ValidPath L' := by
        refine ⟨hL'ne, ?_, ?_, ?_⟩
        · by_cases hx0 : x.1 = 0
          · have h1nil : L.take x.1 = [] := by simp [hx0]
            have hh : L'.head hL'ne = L[y.1] := by simp [L', h1nil, List.head_eq_getElem_zero]
            rw [hh, ← hxy]
            have : L[x.1] = L.head hLne := by simp [hx0, List.head_eq_getElem_zero]
            rw [this]; exact hLhead
          · have h1ne : L.take x.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
            rw [List.head_append_of_ne_nil h1ne]
            have : (L.take x.1).head h1ne = L.head hLne := by simp [List.head_eq_getElem_zero]
            rw [this]; exact hLhead
        · rw [List.getLast_append_of_ne_nil _ h2ne, List.getLast_drop h2ne]; exact hLlast
        · intro j hj
          by_cases hja : j + 1 < x.1
          · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := by
              simp [L', List.getElem_append_left (by omega : j < (L.take x.1).length)]
            have h2 : L'[j + 1]'hj = L[j + 1]'(by omega) := by
              simp [L', List.getElem_append_left (by omega : j + 1 < (L.take x.1).length)]
            rw [h1, h2]; exact hLstep j (by omega)
          · by_cases hjeq : j + 1 = x.1
            · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[j]'(by omega) := by
                simp [L', List.getElem_append_left (by omega : j < (L.take x.1).length)]
              have h2 : L'[j + 1]'hj = L[y.1] := by simp [L', h1len, hjeq]
              rw [h1, h2, ← hxy]
              simpa [hjeq] using hLstep j (by omega)
            · have h1 : L'[j]'(Nat.lt_of_succ_lt hj) = L[y.1 + (j - x.1)]'(by omega) := by
                simp [L', List.getElem_append_right (by omega : (L.take x.1).length ≤ j), h1len]
              have h2 : L'[j + 1]'hj = L[y.1 + (j - x.1) + 1]'(by omega) := by
                have hsub : j + 1 - x.1 = j - x.1 + 1 := by omega
                simp [L', List.getElem_append_right (by omega : (L.take x.1).length ≤ j + 1),
                  h1len, hsub, Nat.add_assoc]
              rw [h1, h2]; exact hLstep (y.1 + (j - x.1)) (by omega)
      have := hLmin L' hL'valid
      omega
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hcut_rep a b heq hlt
    · exact hcut_rep b a heq.symm hgt
  -- Define directed edges along the simple path `L`
  let onP : W → W → Prop := fun u v =>
    ∃ (i : ℕ) (hi : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi) = u ∧ L[i + 1]'hi = v
  have honP_res : ∀ u v, onP u v → Res u v := by
    rintro u v ⟨i, hi, rfl, rfl⟩
    exact hLstep i hi
  have honP_antisym : ∀ u v, ¬ (onP u v ∧ onP v u) := by
    rintro u v ⟨⟨i, hi, rfl, rfl⟩, ⟨j, hj, h1, h2⟩⟩
    have hnod := List.nodup_iff_injective_getElem.mp hLnodup
    have hi_eq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin L.length) = ⟨j + 1, hj⟩ := hnod h2.symm
    have hj_eq : (⟨i + 1, hi⟩ : Fin L.length) = ⟨j, Nat.lt_of_succ_lt hj⟩ := hnod h1.symm
    have h1' : i = j + 1 := congrArg Fin.val hi_eq
    have h2' : i + 1 = j := congrArg Fin.val hj_eq
    omega
  have honP_in_s : ∀ u, ¬ onP u s := by
    rintro u ⟨i, hi, _, h2⟩
    have h0 : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
    have hnod := List.nodup_iff_injective_getElem.mp hLnodup
    have heq : (⟨i + 1, hi⟩ : Fin L.length) = ⟨0, by omega⟩ := hnod (h2.trans h0.symm)
    have : i + 1 = 0 := congrArg Fin.val heq
    omega
  have honP_out_t : ∀ v, ¬ onP t v := by
    rintro v ⟨i, hi, h1, _⟩
    have hl : L[L.length - 1]'(by omega) = t := by rw [← List.getLast_eq_getElem]; exact hLlast
    have hnod := List.nodup_iff_injective_getElem.mp hLnodup
    have heq : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin L.length) = ⟨L.length - 1, by omega⟩ :=
      hnod (h1.trans hl.symm)
    have : i = L.length - 1 := congrArg Fin.val heq
    omega
  have hLnod_eq : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j := fun {i j} hi hj h =>
    congrArg Fin.val (List.nodup_iff_injective_getElem.mp hLnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
  have honP_out_card : ∀ u : W,
      (Finset.univ.filter (fun v => onP u v)).card = if u ∈ L ∧ u ≠ t then 1 else 0 := by
    intro u
    by_cases hu : u ∈ L ∧ u ≠ t
    · rw [if_pos hu]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.1
      have hi1 : i + 1 < L.length := by
        by_contra hge
        have heq : i = L.length - 1 := by omega
        apply hu.2
        have hl : L[L.length - 1]'(by omega) = t := by rw [← List.getLast_eq_getElem]; exact hLlast
        simpa [heq] using hl
      have hset : Finset.univ.filter (fun v => onP (L[i]'hi) v) = {L[i + 1]'hi1} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, h1, rfl⟩
          have hij : j = i := hLnod_eq (Nat.lt_of_succ_lt hj) hi h1
          subst hij; rfl
        · rintro rfl; exact ⟨i, hi1, rfl, rfl⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v _ ⟨i, hi, rfl, rfl⟩
      apply hu
      refine ⟨List.getElem_mem (Nat.lt_of_succ_lt hi), fun h => honP_out_t (L[i + 1]'hi) ⟨i, hi, h, rfl⟩⟩
  have honP_in_card : ∀ u : W,
      (Finset.univ.filter (fun v => onP v u)).card = if u ∈ L ∧ u ≠ s then 1 else 0 := by
    intro u
    by_cases hu : u ∈ L ∧ u ≠ s
    · rw [if_pos hu]
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.1
      have hi0 : 0 < i := by
        by_contra h0
        have heq : i = 0 := by omega
        apply hu.2
        have hhd : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
        simpa [heq] using hhd
      have hset : Finset.univ.filter (fun v => onP v (L[i]'hi)) = {L[i - 1]'(by omega)} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hj, rfl, h2⟩
          have hij : j + 1 = i := hLnod_eq hj hi h2
          have hjeq : j = i - 1 := by omega
          subst hjeq; rfl
        · rintro rfl
          refine ⟨i - 1, by omega, rfl, ?_⟩
          have : i - 1 + 1 = i := by omega
          simp [this]
      rw [hset, Finset.card_singleton]
    · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro v _ ⟨i, hi, rfl, rfl⟩
      apply hu
      refine ⟨List.getElem_mem hi, fun h => honP_in_s (L[i]'(Nat.lt_of_succ_lt hi)) ⟨i, hi, rfl, h⟩⟩
  -- Define augmented flow `fl'`
  let fl' : W → W → Prop := fun u v => (U.fl u v ∧ ¬ onP v u) ∨ (onP u v ∧ ¬ U.fl v u)
  -- Unified degree balance identity at every vertex `u`
  have hdeg_bal : ∀ u : W,
      (Finset.univ.filter (fun v => fl' u v)).card +
        (Finset.univ.filter (fun v => U.fl v u)).card +
        (Finset.univ.filter (fun v => onP v u)).card =
      (Finset.univ.filter (fun v => fl' v u)).card +
        (Finset.univ.filter (fun v => U.fl u v)).card +
        (Finset.univ.filter (fun v => onP u v)).card := by
    intro u
    let outU := Finset.univ.filter (fun v => U.fl u v)
    let inU := Finset.univ.filter (fun v => U.fl v u)
    let outP := Finset.univ.filter (fun v => onP u v)
    let inP := Finset.univ.filter (fun v => onP v u)
    have hdisj_out : Disjoint (outU \ inP) (outP \ inU) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv1 hv2
      exact (honP_res u v hv2.1.2).2 hv1.1.2
    have hdisj_in : Disjoint (inU \ outP) (inP \ outU) := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv1 hv2
      exact (honP_res v u hv2.1.2).2 hv1.1.2
    have hout'_eq : Finset.univ.filter (fun v => fl' u v) = (outU \ inP) ∪ (outP \ inU) := by
      ext v; simp [fl', outU, inU, outP, inP]
    have hin'_eq : Finset.univ.filter (fun v => fl' v u) = (inU \ outP) ∪ (inP \ outU) := by
      ext v; simp [fl', outU, inU, outP, inP]
    have h1 := Finset.card_sdiff_add_card_inter outU inP
    have h2 := Finset.card_sdiff_add_card_inter outP inU
    have h3 := Finset.card_sdiff_add_card_inter inU outP
    have h4 := Finset.card_sdiff_add_card_inter inP outU
    have hc1 : (outU ∩ inP).card = (inP ∩ outU).card := by rw [Finset.inter_comm]
    have hc2 : (outP ∩ inU).card = (inU ∩ outP).card := by rw [Finset.inter_comm]
    rw [hout'_eq, hin'_eq, Finset.card_union_of_disjoint hdisj_out,
      Finset.card_union_of_disjoint hdisj_in]
    change (outU \ inP).card + (outP \ inU).card + inU.card + inP.card =
      (inU \ outP).card + (inP \ outU).card + outU.card + outP.card
    omega
  have hs_in_L : s ∈ L := hLhead ▸ List.head_mem hLne
  have ht_in_L : t ∈ L := hLlast ▸ List.getLast_mem hLne
  have hfl'_in_s : ∀ u, ¬ fl' u s := by
    rintro u (⟨h, _⟩ | ⟨h, _⟩)
    · exact U.in_s u h
    · exact honP_in_s u h
  have hfl'_out_t : ∀ v, ¬ fl' t v := by
    rintro v (⟨h, _⟩ | ⟨h, _⟩)
    · exact U.out_t v h
    · exact honP_out_t v h
  refine ⟨{
    fl := fl'
    sub := fun u v h => by
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact U.sub u v h
      · exact (honP_res u v h).1
    antisym := fun u v ⟨h1, h2⟩ => by
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact U.antisym u v ⟨h1a, h2a⟩
      · exact h1b h2a
      · exact h1b h2a
      · exact honP_antisym u v ⟨h1a, h2a⟩
    in_s := hfl'_in_s
    out_t := hfl'_out_t
    out_s := by
      have hb := hdeg_bal s
      have h1 : (Finset.univ.filter (fun v => U.fl v s)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; exact U.in_s v
      have h2 : (Finset.univ.filter (fun v => fl' v s)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; exact hfl'_in_s v
      have hnot : ¬ (s ∈ L ∧ s ≠ s) := fun h => h.2 rfl
      rw [h1, h2, U.out_s, honP_out_card s, honP_in_card s, if_neg hnot, if_pos ⟨hs_in_L, hst⟩] at hb
      have hres : (Finset.univ.filter (fun v => fl' s v)).card = k + 1 := by omega
      convert hres
    in_t := by
      have hb := hdeg_bal t
      have h1 : (Finset.univ.filter (fun v => U.fl t v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; exact U.out_t v
      have h2 : (Finset.univ.filter (fun v => fl' t v)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; exact hfl'_out_t v
      have hnot : ¬ (t ∈ L ∧ t ≠ t) := fun h => h.2 rfl
      rw [h1, h2, U.in_t, honP_out_card t, honP_in_card t, if_pos ⟨ht_in_L, hst.symm⟩, if_neg hnot] at hb
      have hres : (Finset.univ.filter (fun v => fl' v t)).card = k + 1 := by omega
      convert hres
    cons := fun u hus hut => by
      have hb := hdeg_bal u
      rw [U.cons u hus hut, honP_out_card u, honP_in_card u] at hb
      have hres : (Finset.univ.filter (fun v => fl' u v)).card =
          (Finset.univ.filter (fun v => fl' v u)).card := by
        by_cases huL : u ∈ L <;> simp [huL, hus, hut] at hb <;> omega
      convert hres
  }⟩

/-- Extract a simple directed `s-t` path from any unit flow of value `k + 1` (peeling off
directed cycles first by strong induction on the number of active directed edges). -/
private lemma unitFlow_extract_path {W : Type*} [Fintype W] [DecidableEq W]
    {F : SimpleGraph W} {s t : W} {k : ℕ} (hst : s ≠ t) :
    ∀ (m : ℕ) (U : UnitFlow F s t (k + 1)),
      (Finset.univ.filter (fun p : W × W => U.fl p.1 p.2)).card ≤ m →
      ∃ L : List W, ∃ hne : L ≠ [],
        L.Nodup ∧ L.head hne = s ∧ L.getLast hne = t ∧
        (∀ i (hi : i + 1 < L.length), U.fl (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)) ∧
        Nonempty (UnitFlow F s t k) ∧
        ∃ U' : UnitFlow F s t k,
          (∀ u v, U'.fl u v → U.fl u v) ∧
          (∀ u v, U'.fl u v → ¬ ∃ (i : ℕ) (hi : i + 1 < L.length),
            (L[i]'(Nat.lt_of_succ_lt hi) = u ∧ L[i + 1]'hi = v) ∨
            (L[i]'(Nat.lt_of_succ_lt hi) = v ∧ L[i + 1]'hi = u)) := by
  intro m
  induction m with
  | zero =>
    intro U hle
    exfalso
    have hpos : 0 < (Finset.univ.filter (fun v => U.fl s v)).card := by rw [U.out_s]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hmem : (s, v) ∈ Finset.univ.filter (fun p : W × W => U.fl p.1 p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have := Finset.card_pos.mpr ⟨(s, v), hmem⟩
    omega
  | succ m ih =>
    intro U hle
    -- Choose a maximum-length `Nodup` directed path `L` in `U.fl` starting at `s`
    let GoodPath : List W → Prop := fun L =>
      ∃ hne : L ≠ [], L.Nodup ∧ L.head hne = s ∧
        ∀ i (hi : i + 1 < L.length), U.fl (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)
    have hgood_bound : ∀ L, GoodPath L → L.length ≤ Fintype.card W := by
      rintro L ⟨_, hnod, _, _⟩
      exact hnod.length_le_card
    have hex_len : (Finset.range (Fintype.card W + 1)).filter (fun n => ∃ L, L.length = n ∧ GoodPath L) |>.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [s], rfl,
        List.cons_ne_nil _ _, List.nodup_singleton s, rfl, fun _ hi => by simp at hi⟩⟩
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨s⟩
      omega
    let Slen := (Finset.range (Fintype.card W + 1)).filter (fun n => ∃ L, L.length = n ∧ GoodPath L)
    let nmax := Slen.max' hex_len
    obtain ⟨L, hLlen, hLne, hLnodup, hLhead, hLstep⟩ := (Finset.mem_filter.mp (Finset.max'_mem Slen hex_len)).2
    have hLmax : ∀ L', GoodPath L' → L'.length ≤ L.length := by
      intro L' hL'
      rw [hLlen]
      apply Finset.le_max' Slen
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hgood_bound L' hL')), L', rfl, hL'⟩
    have hLlen2 : 2 ≤ L.length := by
      have hpos : 0 < (Finset.univ.filter (fun v => U.fl s v)).card := by rw [U.out_s]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      have hflsv : U.fl s v := (Finset.mem_filter.mp hv).2
      have hne : s ≠ v := (U.sub s v hflsv).ne
      have hgood2 : GoodPath [s, v] := by
        refine ⟨List.cons_ne_nil _ _, by simp [hne], rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hflsv
      exact hLmax [s, v] hgood2
    let w := L.getLast hLne
    have hLnod_eq : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
        L[i]'hi = L[j]'hj → i = j := fun {i j} hi hj h =>
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hLnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
    by_cases hwt : w = t
    · -- `L` ends at `t`: remove `L`'s edges from `U.fl`!
      let onL : W → W → Prop := fun u v =>
        ∃ (i : ℕ) (hi : i + 1 < L.length), L[i]'(Nat.lt_of_succ_lt hi) = u ∧ L[i + 1]'hi = v
      have honL_fl : ∀ u v, onL u v → U.fl u v := by rintro u v ⟨i, hi, rfl, rfl⟩; exact hLstep i hi
      have honL_out : ∀ u : W, (Finset.univ.filter (fun v => onL u v)).card =
          if u ∈ L ∧ u ≠ t then 1 else 0 := by
        intro u
        by_cases hu : u ∈ L ∧ u ≠ t
        · rw [if_pos hu]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.1
          have hi1 : i + 1 < L.length := by
            by_contra hge
            have heq : i = L.length - 1 := by omega
            apply hu.2
            have hl : L[L.length - 1]'(by omega) = t := by
              rw [← List.getLast_eq_getElem]; exact hwt
            simpa [heq] using hl
          have hset : Finset.univ.filter (fun v => onL (L[i]'hi) v) = {L[i + 1]'hi1} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hj, h1, rfl⟩
              have hij : j = i := hLnod_eq (Nat.lt_of_succ_lt hj) hi h1
              subst hij; rfl
            · rintro rfl; exact ⟨i, hi1, rfl, rfl⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro v _ ⟨i, hi, rfl, rfl⟩
          exact hu ⟨List.getElem_mem (Nat.lt_of_succ_lt hi),
            fun h => U.out_t (L[i + 1]'hi) (h ▸ hLstep i hi)⟩
      have honL_in : ∀ u : W, (Finset.univ.filter (fun v => onL v u)).card =
          if u ∈ L ∧ u ≠ s then 1 else 0 := by
        intro u
        by_cases hu : u ∈ L ∧ u ≠ s
        · rw [if_pos hu]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.1
          have hi0 : 0 < i := by
            by_contra h0
            have heq : i = 0 := by omega
            apply hu.2
            have hhd : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
            simpa [heq] using hhd
          have hset : Finset.univ.filter (fun v => onL v (L[i]'hi)) = {L[i - 1]'(by omega)} := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨j, hj, rfl, h2⟩
              have hij : j + 1 = i := hLnod_eq hj hi h2
              have hjeq : j = i - 1 := by omega
              subst hjeq; rfl
            · rintro rfl
              refine ⟨i - 1, by omega, rfl, ?_⟩
              have : i - 1 + 1 = i := by omega
              simp [this]
          rw [hset, Finset.card_singleton]
        · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro v _ ⟨i, hi, rfl, rfl⟩
          exact hu ⟨List.getElem_mem hi, fun h => U.in_s (L[i]'(Nat.lt_of_succ_lt hi)) (h ▸ hLstep i hi)⟩
      have hcard_out_diff : ∀ u : W,
          (Finset.univ.filter (fun v => U.fl u v ∧ ¬ onL u v)).card +
            (Finset.univ.filter (fun v => onL u v)).card =
          (Finset.univ.filter (fun v => U.fl u v)).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left (honL_fl u v), fun h => by by_cases hp : onL u v <;> simp [h, hp]⟩
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_filter.mp hv1).2.2 (Finset.mem_filter.mp hv2).2
      have hcard_in_diff : ∀ u : W,
          (Finset.univ.filter (fun v => U.fl v u ∧ ¬ onL v u)).card +
            (Finset.univ.filter (fun v => onL v u)).card =
          (Finset.univ.filter (fun v => U.fl v u)).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left (honL_fl v u), fun h => by by_cases hp : onL v u <;> simp [h, hp]⟩
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_filter.mp hv1).2.2 (Finset.mem_filter.mp hv2).2
      have hs_mem : s ∈ L := hLhead ▸ List.head_mem hLne
      have ht_mem : t ∈ L := hwt ▸ List.getLast_mem hLne
      let U' : UnitFlow F s t k :=
        { fl := fun u v => U.fl u v ∧ ¬ onL u v
          sub := fun u v h => U.sub u v h.1
          antisym := fun u v ⟨h1, h2⟩ => U.antisym u v ⟨h1.1, h2.1⟩
          in_s := fun u h => U.in_s u h.1
          out_t := fun v h => U.out_t v h.1
          out_s := by
            have h1 := hcard_out_diff s
            rw [U.out_s, honL_out s, if_pos ⟨hs_mem, hst⟩] at h1
            have hres : (Finset.univ.filter (fun v => U.fl s v ∧ ¬ onL s v)).card = k := by omega
            convert hres
          in_t := by
            have h1 := hcard_in_diff t
            rw [U.in_t, honL_in t, if_pos ⟨ht_mem, hst.symm⟩] at h1
            have hres : (Finset.univ.filter (fun v => U.fl v t ∧ ¬ onL v t)).card = k := by omega
            convert hres
          cons := fun u hus hut => by
            have h1 := hcard_out_diff u
            have h2 := hcard_in_diff u
            rw [U.cons u hus hut, honL_out u] at h1
            rw [honL_in u] at h2
            have hres : (Finset.univ.filter (fun v => U.fl u v ∧ ¬ onL u v)).card =
                (Finset.univ.filter (fun v => U.fl v u ∧ ¬ onL v u)).card := by
              by_cases huL : u ∈ L <;> simp [huL, hus, hut] at h1 h2 <;> omega
            convert hres }
      refine ⟨L, hLne, hLnodup, hLhead, hwt, hLstep, ⟨U'⟩, U', fun _ _ h => h.1, fun u v h => ?_⟩
      rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact h.2 ⟨i, hi, rfl, rfl⟩
      · exact U.antisym _ _ ⟨h.1, hLstep i hi⟩
    · -- `w ≠ t`: since `L.length ≥ 2`, `w ≠ s`, so `indeg(w) ≥ 1`, hence `outdeg(w) ≥ 1`!
      have hws : w ≠ s := by
        intro h
        have h0 : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
        have hl : L[L.length - 1]'(by omega) = w := (List.getLast_eq_getElem hLne).symm
        have heq : L.length - 1 = 0 := hLnod_eq (by omega) (by omega) (hl.trans (h.trans h0.symm))
        omega
      have hin_pos : 0 < (Finset.univ.filter (fun v => U.fl v w)).card := by
        refine Finset.card_pos.mpr ⟨L[L.length - 2]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hl : L[L.length - 2 + 1]'(by omega) = w := by
          have : L.length - 2 + 1 = L.length - 1 := by omega
          simpa [this] using (List.getLast_eq_getElem hLne).symm
        rw [← hl]
        exact hLstep (L.length - 2) (by omega)
      have hout_pos : 0 < (Finset.univ.filter (fun v => U.fl w v)).card := by
        rw [U.cons w hws hwt]; exact hin_pos
      obtain ⟨wnext, hwnext_mem⟩ := Finset.card_pos.mp hout_pos
      have hfl_w : U.fl w wnext := (Finset.mem_filter.mp hwnext_mem).2
      have hwnext_in_L : wnext ∈ L := by
        by_contra hnot
        have hgood' : GoodPath (L ++ [wnext]) := by
          refine ⟨by simp, ?_, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hLnodup, List.nodup_singleton wnext, fun a ha b hb heq => by
              rw [List.mem_singleton] at hb; subst hb; exact hnot (heq ▸ ha)⟩
          · rw [List.head_append_of_ne_nil hLne]; exact hLhead
          · intro i hi
            rw [List.length_append, List.length_singleton] at hi
            by_cases hiL : i + 1 < L.length
            · simp [List.getElem_append_left (Nat.lt_of_succ_lt hiL), List.getElem_append_left hiL]
              exact hLstep i hiL
            · have hieq : i = L.length - 1 := by omega
              have h1 : (L ++ [wnext])[i]'(by simp; omega) = w := by
                rw [List.getElem_append_left (by omega)]
                simpa [hieq] using (List.getLast_eq_getElem hLne).symm
              have h2 : (L ++ [wnext])[i + 1]'(by simp; omega) = wnext := by
                have : i + 1 = L.length := by omega
                simp [this]
              rw [h1, h2]; exact hfl_w
        have := hLmax (L ++ [wnext]) hgood'
        simp at this
      -- Extract the simple directed cycle `C = L.drop idx` closed by `(w, wnext)`!
      obtain ⟨idx, hidx, hwnext_eq⟩ := List.getElem_of_mem hwnext_in_L
      let C : List W := L.drop idx
      have hClen : C.length = L.length - idx := List.length_drop
      have hCpos : 2 ≤ C.length := by
        by_contra hlt
        have hieq : idx = L.length - 1 := by omega
        have hw_eq : wnext = w := by
          rw [← hwnext_eq]
          simpa [hieq] using (List.getLast_eq_getElem hLne).symm
        exact (U.sub w wnext hfl_w).ne hw_eq.symm
      have hCnodup : C.Nodup := hLnodup.sublist (List.drop_sublist idx L)
      have hCnod_eq : ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length),
          C[i]'hi = C[j]'hj → i = j := fun {i j} hi hj h =>
        congrArg Fin.val (List.nodup_iff_injective_getElem.mp hCnodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)
      let onC : W → W → Prop := fun u v =>
        (∃ (i : ℕ) (hi : i + 1 < C.length), C[i]'(Nat.lt_of_succ_lt hi) = u ∧ C[i + 1]'hi = v) ∨
        (u = w ∧ v = wnext)
      have hC_last : C[C.length - 1]'(by omega) = w := by
        have h1 : C[C.length - 1]'(by omega) = L[idx + (C.length - 1)]'(by omega) := List.getElem_drop
        have h2 : idx + (C.length - 1) = L.length - 1 := by omega
        rw [h1]; simpa [h2] using (List.getLast_eq_getElem hLne).symm
      have hC_zero : C[0]'(by omega) = wnext := by
        have h1 : C[0]'(by omega) = L[idx + 0]'(by omega) := List.getElem_drop
        simpa [h1] using hwnext_eq
      have honC_fl : ∀ u v, onC u v → U.fl u v := by
        rintro u v (⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have h1 : C[i]'(Nat.lt_of_succ_lt hi) = L[idx + i]'(by omega) := List.getElem_drop
          have h2 : C[i + 1]'hi = L[idx + i + 1]'(by omega) := by
            have hdrop : C[i + 1]'hi = L[idx + (i + 1)]'(by omega) := List.getElem_drop
            have : idx + (i + 1) = idx + i + 1 := by omega
            simpa [this] using hdrop
          rw [h1, h2]; exact hLstep (idx + i) (by omega)
        · exact hfl_w
      have honC_out : ∀ u : W, (Finset.univ.filter (fun v => onC u v)).card = if u ∈ C then 1 else 0 := by
        intro u
        by_cases hu : u ∈ C
        · rw [if_pos hu]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          by_cases hi1 : i + 1 < C.length
          · have hne_w : C[i]'hi ≠ w := by
              intro h
              have := hCnod_eq hi (by omega) (h.trans hC_last.symm)
              omega
            have hset : Finset.univ.filter (fun v => onC (C[i]'hi) v) = {C[i + 1]'hi1} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro (⟨j, hj, h1, rfl⟩ | ⟨hw', _⟩)
                · have hij : j = i := hCnod_eq (Nat.lt_of_succ_lt hj) hi h1
                  subst hij; rfl
                · exact absurd hw' hne_w
              · rintro rfl; exact Or.inl ⟨i, hi1, rfl, rfl⟩
            rw [hset, Finset.card_singleton]
          · have hieq : i = C.length - 1 := by omega
            have hCw : C[i]'hi = w := by simpa [hieq] using hC_last
            have hset : Finset.univ.filter (fun v => onC (C[i]'hi) v) = {wnext} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro (⟨j, hj, h1, _⟩ | ⟨_, rfl⟩)
                · have hij : j = i := hCnod_eq (Nat.lt_of_succ_lt hj) hi h1
                  omega
                · rfl
              · rintro rfl; exact Or.inr ⟨hCw, rfl⟩
            rw [hset, Finset.card_singleton]
        · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro v _ (⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hu (List.getElem_mem (Nat.lt_of_succ_lt hi))
          · exact hu (hC_last ▸ List.getElem_mem (by omega : C.length - 1 < C.length))
      have honC_in : ∀ u : W, (Finset.univ.filter (fun v => onC v u)).card = if u ∈ C then 1 else 0 := by
        intro u
        by_cases hu : u ∈ C
        · rw [if_pos hu]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
          by_cases hi0 : 0 < i
          · have hne_wn : C[i]'hi ≠ wnext := by
              intro h
              have := hCnod_eq hi (by omega) (h.trans hC_zero.symm)
              omega
            have hset : Finset.univ.filter (fun v => onC v (C[i]'hi)) = {C[i - 1]'(by omega)} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro (⟨j, hj, rfl, h2⟩ | ⟨_, hwn⟩)
                · have hij : j + 1 = i := hCnod_eq hj hi h2
                  have hjeq : j = i - 1 := by omega
                  subst hjeq; rfl
                · exact absurd hwn hne_wn
              · rintro rfl
                refine Or.inl ⟨i - 1, by omega, rfl, ?_⟩
                have : i - 1 + 1 = i := by omega
                simp [this]
            rw [hset, Finset.card_singleton]
          · have hieq : i = 0 := by omega
            have hC0 : C[i]'hi = wnext := by simpa [hieq] using hC_zero
            have hset : Finset.univ.filter (fun v => onC v (C[i]'hi)) = {w} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro (⟨j, hj, _, h2⟩ | ⟨rfl, _⟩)
                · have hij : j + 1 = i := hCnod_eq hj hi h2
                  omega
                · rfl
              · rintro rfl; exact Or.inr ⟨rfl, hC0⟩
            rw [hset, Finset.card_singleton]
        · rw [if_neg hu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro v _ (⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hu (List.getElem_mem hi)
          · exact hu (hC_zero ▸ List.getElem_mem (by omega : 0 < C.length))
      have hs_not_C : s ∉ C := by
        intro hsC
        have hpos : 0 < (Finset.univ.filter (fun v => onC v s)).card := by
          rw [honC_in s, if_pos hsC]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact U.in_s v (honC_fl v s (Finset.mem_filter.mp hv).2)
      have ht_not_C : t ∉ C := by
        intro htC
        have hpos : 0 < (Finset.univ.filter (fun v => onC t v)).card := by
          rw [honC_out t, if_pos htC]; omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
        exact U.out_t v (honC_fl t v (Finset.mem_filter.mp hv).2)
      have hcard_out_C : ∀ u : W,
          (Finset.univ.filter (fun v => U.fl u v ∧ ¬ onC u v)).card +
            (Finset.univ.filter (fun v => onC u v)).card =
          (Finset.univ.filter (fun v => U.fl u v)).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left (honC_fl u v), fun h => by by_cases hp : onC u v <;> simp [h, hp]⟩
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_filter.mp hv1).2.2 (Finset.mem_filter.mp hv2).2
      have hcard_in_C : ∀ u : W,
          (Finset.univ.filter (fun v => U.fl v u ∧ ¬ onC v u)).card +
            (Finset.univ.filter (fun v => onC v u)).card =
          (Finset.univ.filter (fun v => U.fl v u)).card := by
        intro u
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.elim And.left (honC_fl v u), fun h => by by_cases hp : onC v u <;> simp [h, hp]⟩
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_filter.mp hv1).2.2 (Finset.mem_filter.mp hv2).2
      let U1 : UnitFlow F s t (k + 1) :=
        { fl := fun u v => U.fl u v ∧ ¬ onC u v
          sub := fun u v h => U.sub u v h.1
          antisym := fun u v ⟨h1, h2⟩ => U.antisym u v ⟨h1.1, h2.1⟩
          in_s := fun u h => U.in_s u h.1
          out_t := fun v h => U.out_t v h.1
          out_s := by
            have h1 := hcard_out_C s
            rw [U.out_s, honC_out s, if_neg hs_not_C] at h1
            have hres : (Finset.univ.filter (fun v => U.fl s v ∧ ¬ onC s v)).card = k + 1 := by omega
            convert hres
          in_t := by
            have h1 := hcard_in_C t
            rw [U.in_t, honC_in t, if_neg ht_not_C] at h1
            have hres : (Finset.univ.filter (fun v => U.fl v t ∧ ¬ onC v t)).card = k + 1 := by omega
            convert hres
          cons := fun u hus hut => by
            have h1 := hcard_out_C u
            have h2 := hcard_in_C u
            rw [U.cons u hus hut, honC_out u] at h1
            rw [honC_in u] at h2
            have hres : (Finset.univ.filter (fun v => U.fl u v ∧ ¬ onC u v)).card =
                (Finset.univ.filter (fun v => U.fl v u ∧ ¬ onC v u)).card := by omega
            convert hres }
      have hlt_edges : (Finset.univ.filter (fun p : W × W => U1.fl p.1 p.2)).card <
          (Finset.univ.filter (fun p : W × W => U.fl p.1 p.2)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩, fun heq => ?_⟩
        have hmem : (w, wnext) ∈ Finset.univ.filter (fun p : W × W => U.fl p.1 p.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl_w⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact hmem.2.2 (Or.inr ⟨rfl, rfl⟩)
      have hle_U1 : (Finset.univ.filter (fun p : W × W => U1.fl p.1 p.2)).card ≤ m := by omega
      obtain ⟨L0, hne0, hnod0, hhd0, hlt0, hst0, hneU', U', hU'sub, hU'disj⟩ :=
        ih U1 (by convert hle_U1)
      exact ⟨L0, hne0, hnod0, hhd0, hlt0, fun i hi => (hst0 i hi).1, hneU', U',
        fun u v h => (hU'sub u v h).1, hU'disj⟩

/-- **Two-Terminal `T`-Connector Packing Theorem (Exact `k` Bound via Edge-Disjoint `s-t` Paths).**
For any finite simple graph `F` and two-element terminal set `Z` (`Z.card = 2`), if every
`Z`-separating edge-cut has size at least `k`, then `F` contains `k` pairwise edge-disjoint
`Z`-connectors (each a simple path between the two terminals). -/
theorem subcubic_two_terminals_tconnector_packing {W : Type*} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (k : ℕ)
    (hZ : Z.card = 2)
    (hcut : ∀ S : Finset W, (S ∩ Z).Nonempty → (Sᶜ ∩ Z).Nonempty → k ≤ cutCard F S) :
    ∃ H : Fin k → SimpleGraph W,
      (∀ j : Fin k, IsTConnectorSubcubic F Z (H j)) ∧
      (∀ j1 j2 : Fin k, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
  obtain ⟨s, t, hst, hZeq⟩ := Finset.card_eq_two.mp hZ
  -- Build a unit `s-t` flow of value `k` by induction on `k`
  have hflow_ex : ∀ m ≤ k, Nonempty (UnitFlow F s t m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨{
        fl := fun _ _ => False
        sub := fun _ _ h => False.elim h
        antisym := fun _ _ h => h.1
        in_s := fun _ h => h
        out_t := fun _ h => h
        out_s := by simp
        in_t := by simp
        cons := fun _ _ _ => by simp }⟩
    | succ m ih =>
      intro hmk
      obtain ⟨U⟩ := ih (Nat.le_of_succ_le hmk)
      refine unitFlow_augment hst (fun S hsS htNotS => ?_) U
      have hSZ : (S ∩ Z).Nonempty := ⟨s, Finset.mem_inter.mpr ⟨hsS, by rw [hZeq]; simp⟩⟩
      have hScZ : (Sᶜ ∩ Z).Nonempty :=
        ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr htNotS, by rw [hZeq]; simp⟩⟩
      exact le_trans hmk (hcut S hSZ hScZ)
  obtain ⟨Uk⟩ := hflow_ex k le_rfl
  -- Decompose any `UnitFlow F s t m` into `m` edge-disjoint `Z`-connectors contained in `U.fl`
  have hdecomp : ∀ (m : ℕ) (U : UnitFlow F s t m),
      ∃ H : Fin m → SimpleGraph W,
        (∀ j : Fin m, IsTConnectorSubcubic F Z (H j)) ∧
        (∀ j : Fin m, ∀ a b, (H j).Adj a b → U.fl a b ∨ U.fl b a) ∧
        (∀ j1 j2 : Fin m, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro U
      obtain ⟨L, hLne, hLnodup, hLhead, hLlast, hLstep, _, U', hU'sub, hU'disj⟩ :=
        unitFlow_extract_path hst (Finset.univ.filter (fun p : W × W => U.fl p.1 p.2)).card U le_rfl
      obtain ⟨H', hH'conn, hH'fl, hH'disj⟩ := ih U'
      -- Graph of the simple path `L`
      let PL : SimpleGraph W :=
        { Adj := fun a b =>
            ∃ (i : ℕ) (hi : i + 1 < L.length),
              (L[i]'(Nat.lt_of_succ_lt hi) = a ∧ L[i + 1]'hi = b) ∨
              (L[i]'(Nat.lt_of_succ_lt hi) = b ∧ L[i + 1]'hi = a)
          symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
          loopless := ⟨fun _ ⟨i, hi, h⟩ => by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (U.sub _ _ (hLstep i hi)).ne (h1.trans h2.symm)
            · exact (U.sub _ _ (hLstep i hi)).ne (h1.trans h2.symm)⟩ }
      have hPL_fl : ∀ a b, PL.Adj a b → U.fl a b ∨ U.fl b a := by
        rintro a b ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl (hLstep i hi)
        · exact Or.inr (hLstep i hi)
      have hPL_le : PL ≤ F := fun a b h => by
        rcases hPL_fl a b h with h1 | h2
        · exact U.sub a b h1
        · exact (U.sub b a h2).symm
      have hPL_st : PL.Reachable s t := by
        have hreach_idx : ∀ j (hj : j < L.length), PL.Reachable s (L[j]'hj) := by
          intro j
          induction j with
          | zero =>
            intro hj
            have h0 : L[0]'hj = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
            rw [h0]
          | succ j ihj =>
            intro hj
            have hadj : PL.Adj (L[j]'(Nat.lt_of_succ_lt hj)) (L[j + 1]'hj) :=
              ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
            exact (ihj (Nat.lt_of_succ_lt hj)).trans hadj.reachable
        have hl : L[L.length - 1]'(by have := List.length_pos_of_ne_nil hLne; omega) = t := by
          rw [← List.getLast_eq_getElem]; exact hLlast
        rw [← hl]
        exact hreach_idx (L.length - 1) _
      have hPL_conn : IsTConnectorSubcubic F Z PL := by
        refine ⟨hPL_le, ?_, ?_⟩
        · intro z1 hz1 z2 hz2
          rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hPL_st
          · exact hPL_st.symm
          · exact SimpleGraph.Reachable.refl _
        · intro u huZ
          have hus : u ≠ s := fun h => huZ (by rw [h, hZeq]; simp)
          have hut : u ≠ t := fun h => huZ (by rw [h, hZeq]; simp)
          by_cases huL : u ∈ L
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem huL
            have hi0 : 0 < i := by
              by_contra h0
              have heq : i = 0 := by omega
              apply hus
              have hhd : L[0]'(by omega) = s := by rw [← List.head_eq_getElem_zero]; exact hLhead
              simpa [heq] using hhd
            have hi1 : i + 1 < L.length := by
              by_contra hge
              have heq : i = L.length - 1 := by omega
              apply hut
              have hlt : L[L.length - 1]'(by omega) = t := by
                rw [← List.getLast_eq_getElem]; exact hLlast
              simpa [heq] using hlt
            have hLnod_eq : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
                L[a]'ha = L[b]'hb → a = b := fun {a b} ha hb h =>
              congrArg Fin.val (List.nodup_iff_injective_getElem.mp hLnodup (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
            have hnb : PL.neighborFinset (L[i]'hi) = {L[i - 1]'(by omega), L[i + 1]'hi1} := by
              ext v
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨j, hj, ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
                · have hij : j = i := hLnod_eq (Nat.lt_of_succ_lt hj) hi h1
                  subst hij; exact Or.inr rfl
                · have hij : j + 1 = i := hLnod_eq hj hi h2
                  have hjeq : j = i - 1 := by omega
                  subst hjeq; exact Or.inl rfl
              · rintro (rfl | rfl)
                · refine ⟨i - 1, by omega, Or.inr ⟨rfl, ?_⟩⟩
                  have : i - 1 + 1 = i := by omega
                  simp [this]
                · exact ⟨i, hi1, Or.inl ⟨rfl, rfl⟩⟩
            have hne_nb : L[i - 1]'(by omega) ≠ L[i + 1]'hi1 := by
              intro h
              have := hLnod_eq (by omega) hi1 h
              omega
            have hdeg2 : PL.degree (L[i]'hi) = 2 := by
              calc PL.degree (L[i]'hi) = (PL.neighborFinset (L[i]'hi)).card :=
                    (SimpleGraph.card_neighborFinset_eq_degree PL _).symm
                _ = ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card := by rw [hnb]
                _ = 2 := Finset.card_pair hne_nb
            refine ⟨1, ?_⟩
            convert hdeg2
          · have hnb : PL.neighborFinset u = ∅ := by
              ext v
              simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
              rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
              · exact huL (List.getElem_mem (Nat.lt_of_succ_lt hi))
              · exact huL (List.getElem_mem hi)
            have hdeg0 : PL.degree u = 0 := by
              calc PL.degree u = (PL.neighborFinset u).card :=
                    (SimpleGraph.card_neighborFinset_eq_degree PL u).symm
                _ = (∅ : Finset W).card := by rw [hnb]
                _ = 0 := Finset.card_empty
            refine ⟨0, ?_⟩
            convert hdeg0
      let H : Fin (m + 1) → SimpleGraph W := Fin.cases PL H'
      have hdisj_PL : ∀ j : Fin m, Disjoint PL.edgeSet (H' j).edgeSet := by
        intro j
        rw [Set.disjoint_left]
        intro e he1 he2
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet] at he1 he2
          rcases hH'fl j a b he2 with hfl | hfl
          · exact hU'disj a b hfl he1
          · exact hU'disj b a hfl he1.symm
      refine ⟨H, fun j => Fin.cases hPL_conn hH'conn j, ?_, ?_⟩
      · intro j
        refine Fin.cases hPL_fl (fun j' a b h => ?_) j
        rcases hH'fl j' a b h with h1 | h2
        · exact Or.inl (hU'sub a b h1)
        · exact Or.inr (hU'sub b a h2)
      · intro j1 j2
        refine Fin.cases ?_ (fun j1' => ?_) j1
        · refine Fin.cases ?_ (fun j2' _ => hdisj_PL j2') j2
          intro h; exact absurd rfl h
        · refine Fin.cases (fun _ => (hdisj_PL j1').symm)
            (fun j2' hne => hH'disj j1' j2' (fun h => hne (congrArg Fin.succ h))) j2
  obtain ⟨H, hHconn, _, hHdisj⟩ := hdecomp k Uk
  exact ⟨H, hHconn, hHdisj⟩

end IndependentNonterminalsAndTwoTerminals

end BoundedTreeAlphaToughness

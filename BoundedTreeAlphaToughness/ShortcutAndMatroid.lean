import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-!
# Bounded-Treewidth Shortcut Lemma, Subtree Orientation, and Matroid Rounding

This file formalizes Links 5 and 6 of the bounded tree-independence toughness proof:
1. Subtree intersection degeneracy & out-degree orientation (`subtree_intersection_orient`,
   `subtree_intersection_edges_lt`) via rooted tree tops.
2. Bounded-treewidth shortcut footprint lemma (`shortcut_preliminary_paths`).
3. Elementary matroid base-polytope rounding (`RankMatroid`, `matroid_base_rounding`).
4. Graphic matroid & `k`-fold matroid union decomposition into `k` spanning trees.
5. Stage 1 routing subgraph (`stage1_routing_subgraph`) and Stage 2 core-rich protection
   (`stage2_select_two_trees`).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u v

/-! ### Part 1: Tree Path Utilities & Subtree Intersection Orientation -/

section TreeOrientation

variable {I : Type u} {T : SimpleGraph I}

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : I) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma treePath_isPath (hT : T.IsTree) (u v : I) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma treePath_unique (hT : T.IsTree) {u v : I} {p : T.Walk u v} (hp : p.IsPath) :
    p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

/-- Tree distance from `r` to `u` as the length of the unique path. -/
noncomputable def treeDist (hT : T.IsTree) (r u : I) : ℕ :=
  (treePath hT r u).length

lemma walk_isPath_of_append_left {a b c : I} {p : T.Walk a b} {q : T.Walk b c}
    (hpq : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_def] at hpq ⊢
  rw [Walk.support_append] at hpq
  exact hpq.of_append_left

lemma walk_isPath_of_append_right {a b c : I} {p : T.Walk a b} {q : T.Walk b c}
    (hpq : (p.append q).IsPath) : q.IsPath := by
  rw [Walk.isPath_def] at hpq ⊢
  rw [Walk.support_append] at hpq
  have h1 : q.support = b :: q.support.tail := by
    cases q <;> simp
  rw [h1]
  refine List.nodup_cons.mpr ⟨?_, hpq.of_append_right⟩
  intro hb
  have hmem : b ∈ p.support := Walk.end_mem_support p
  exact List.disjoint_of_nodup_append hpq hmem hb

lemma walk_append_isPath_of_disjoint {a b c : I} {p : T.Walk a b} {q : T.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ v ∈ p.support, v ∈ q.support → v = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  rw [List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hqmem : x ∈ q.support := List.mem_of_mem_tail hy
  have hxb : x = b := hdisj x hx hqmem
  subst hxb
  have hqnodup := hq.support_nodup
  cases q with
  | nil => simp at hy
  | cons _ _ =>
    simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hy hqnodup
    exact hqnodup.1 hy

/-- Split a walk at its first vertex lying in `S`. -/
lemma walk_first_mem_split [DecidableEq I] (S : Finset I) :
    ∀ {a b : I} (p : T.Walk a b), b ∈ S →
      ∃ (w : I) (_ : w ∈ S) (p1 : T.Walk a w) (p2 : T.Walk w b),
        p = p1.append p2 ∧ ∀ v ∈ p1.support, v ∈ S → v = w
  | a, _, .nil, ha => ⟨a, ha, .nil, .nil, rfl, fun _ hv _ => by simpa using hv⟩
  | a, b, .cons h q, hb => by
    by_cases ha : a ∈ S
    · exact ⟨a, ha, .nil, .cons h q, rfl, fun _ hv _ => by simpa using hv⟩
    · obtain ⟨w, hw, q1, q2, hq, hfirst⟩ := walk_first_mem_split S q hb
      refine ⟨w, hw, .cons h q1, q2, by simp [hq], fun v hv hvS => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact absurd hvS ha
      · exact hfirst v hv' hvS

/-- Split a walk at any vertex in its support. -/
lemma walk_mem_split :
    ∀ {a b w : I} (p : T.Walk a b), w ∈ p.support →
      ∃ (p1 : T.Walk a w) (p2 : T.Walk w b), p = p1.append p2
  | a, _, w, .nil, hw => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨.nil, .nil, rfl⟩
  | a, b, w, .cons h q, hw => by
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨.nil, .cons h q, rfl⟩
    · obtain ⟨q1, q2, hq⟩ := walk_mem_split q hw'
      exact ⟨.cons h q1, q2, by simp [hq]⟩

/-- If `S` induces a connected subgraph of tree `T`, the unique path between two vertices of `S`
stays entirely inside `S`. -/
lemma subtree_unique_path_mem [DecidableEq I] (hT : T.IsTree) {S : Finset I}
    (hS : (T.induce (S : Set I)).Connected) {u v : I} (hu : u ∈ S) (hv : v ∈ S) :
    ∀ w ∈ (treePath hT u v).support, w ∈ S := by
  obtain ⟨q⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩
  let f : T.induce (S : Set I) →g T := ⟨Subtype.val, fun h => h⟩
  let p : T.Walk u v := q.toPath.1.map f
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact q.toPath.2.support_nodup.map Subtype.val_injective
  have heq : p = treePath hT u v := treePath_unique hT hp
  rw [← heq]
  intro w hw
  rw [Walk.support_map, List.mem_map] at hw
  rcases hw with ⟨x, _, rfl⟩
  exact x.2

/-- Existence of a top node `t ∈ S` minimizing `treeDist hT r` and lying on `treePath hT r u`
for every `u ∈ S`. -/
lemma exists_subtree_top [DecidableEq I] (hT : T.IsTree) (r : I) {S : Finset I}
    (hSne : S.Nonempty) (hSconn : (T.induce (S : Set I)).Connected) :
    ∃ t ∈ S, (∀ u ∈ S, treeDist hT r t ≤ treeDist hT r u) ∧
      ∀ u ∈ S, t ∈ (treePath hT r u).support := by
  obtain ⟨t, htS, htmin⟩ := Finset.exists_min_image S (treeDist hT r) hSne
  refine ⟨t, htS, htmin, fun u huS => ?_⟩
  obtain ⟨w, hwS, p1, p2, hp_eq, hfirst⟩ := walk_first_mem_split S (treePath hT r u) huS
  have hp_path : (p1.append p2).IsPath := hp_eq ▸ treePath_isPath hT r u
  have hp1_path : p1.IsPath := walk_isPath_of_append_left hp_path
  have hp1_eq : p1 = treePath hT r w := treePath_unique hT hp1_path
  let q := treePath hT w t
  have hq_mem : ∀ v ∈ q.support, v ∈ S := subtree_unique_path_mem hT hSconn hwS htS
  have hp1q_path : (p1.append q).IsPath :=
    walk_append_isPath_of_disjoint hp1_path (treePath_isPath hT w t)
      (fun v hv1 hvq => hfirst v hv1 (hq_mem v hvq))
  have hp1q_eq : p1.append q = treePath hT r t := treePath_unique hT hp1q_path
  have hlen : treeDist hT r t = treeDist hT r w + q.length := by
    unfold treeDist
    rw [← hp1q_eq, Walk.length_append, hp1_eq]
  have hle : treeDist hT r t ≤ treeDist hT r w := htmin w hwS
  have hq0 : q.length = 0 := by omega
  have hwt : w = t := Walk.eq_of_length_eq_zero hq0
  subst hwt
  rw [hp_eq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support p1)

/-- Canonical top node of a nonempty connected subtree `S` in a tree rooted at `r`. -/
noncomputable def subtreeTop [DecidableEq I] (hT : T.IsTree) (r : I) {S : Finset I}
    (hSne : S.Nonempty) (hSconn : (T.induce (S : Set I)).Connected) : I :=
  (exists_subtree_top hT r hSne hSconn).choose

lemma subtreeTop_mem [DecidableEq I] (hT : T.IsTree) (r : I) {S : Finset I}
    (hSne : S.Nonempty) (hSconn : (T.induce (S : Set I)).Connected) :
    subtreeTop hT r hSne hSconn ∈ S :=
  (exists_subtree_top hT r hSne hSconn).choose_spec.1

lemma subtreeTop_dist_le [DecidableEq I] (hT : T.IsTree) (r : I) {S : Finset I}
    (hSne : S.Nonempty) (hSconn : (T.induce (S : Set I)).Connected) {u : I} (hu : u ∈ S) :
    treeDist hT r (subtreeTop hT r hSne hSconn) ≤ treeDist hT r u :=
  (exists_subtree_top hT r hSne hSconn).choose_spec.2.1 u hu

lemma subtreeTop_mem_treePath [DecidableEq I] (hT : T.IsTree) (r : I) {S : Finset I}
    (hSne : S.Nonempty) (hSconn : (T.induce (S : Set I)).Connected) {u : I} (hu : u ∈ S) :
    subtreeTop hT r hSne hSconn ∈ (treePath hT r u).support :=
  (exists_subtree_top hT r hSne hSconn).choose_spec.2.2 u hu

/-- If a walk splits in two ways `a₁ ++ b₁ = a₂ ++ b₂` with `a₂.length ≤ a₁.length`,
then the first split point lies in `b₂.support`. -/
lemma walk_split_mem_right {r t₁ t₂ u : I}
    {a₁ : T.Walk r t₁} {b₁ : T.Walk t₁ u}
    {a₂ : T.Walk r t₂} {b₂ : T.Walk t₂ u}
    (heq : a₁.append b₁ = a₂.append b₂) (hlen : a₂.length ≤ a₁.length) :
    t₁ ∈ b₂.support := by
  have hsup := congrArg Walk.support heq
  have hlen1 : a₁.length < (a₁.append b₁).support.length := by
    rw [Walk.length_support, Walk.length_append]; omega
  have hlen2 : a₁.length < (a₂.append b₂).support.length := by
    rw [← hsup]; exact hlen1
  have hget1 : (a₁.append b₁).support[a₁.length]'hlen1 = t₁ := by
    have h1 : (a₁.append b₁).support = a₁.support ++ b₁.support.tail := Walk.support_append a₁ b₁
    have ha1 : a₁.length < a₁.support.length := by rw [Walk.length_support]; omega
    rw [List.getElem_of_eq h1, List.getElem_append_left ha1]
    have hlast : a₁.support[a₁.length]'ha1 = a₁.support.getLast (Walk.support_ne_nil a₁) := by
      rw [List.getLast_eq_getElem]
      congr 1
      rw [Walk.length_support]; omega
    rw [hlast, Walk.getLast_support]
  have hget2 : (a₂.append b₂).support[a₁.length]'hlen2 ∈ b₂.support := by
    have h2 : (a₂.append b₂).support = a₂.support.dropLast ++ b₂.support := by
      rw [Walk.support_append]
      have hne2 : a₂.support ≠ [] := Walk.support_ne_nil a₂
      have hb2 : b₂.support = t₂ :: b₂.support.tail := by cases b₂ <;> simp
      have ha2 : a₂.support = a₂.support.dropLast ++ [t₂] := by
        have hdl := (List.dropLast_append_getLast hne2).symm
        rw [Walk.getLast_support] at hdl
        exact hdl
      conv_lhs => rw [ha2]
      rw [List.append_assoc, List.singleton_append, ← hb2]
    have hdl : a₂.support.dropLast.length = a₂.length := by
      rw [List.length_dropLast, Walk.length_support]; omega
    rw [List.getElem_of_eq h2, List.getElem_append_right (by omega)]
    exact List.getElem_mem _
  have hsame : (a₁.append b₁).support[a₁.length]'hlen1 = (a₂.append b₂).support[a₁.length]'hlen2 := by
    congr 1
  rw [← hget1, hsame]
  exact hget2

/-- Key Tree Intersection Lemma: if two connected subtrees `S₁, S₂` intersect and `top(S₂)` is
no deeper than `top(S₁)`, then `top(S₁) ∈ S₂`. -/
lemma subtreeTop_mem_of_not_disjoint [DecidableEq I] (hT : T.IsTree) (r : I) {S₁ S₂ : Finset I}
    (h1ne : S₁.Nonempty) (h1c : (T.induce (S₁ : Set I)).Connected)
    (h2ne : S₂.Nonempty) (h2c : (T.induce (S₂ : Set I)).Connected)
    (hinter : ¬ Disjoint S₁ S₂)
    (hd : treeDist hT r (subtreeTop hT r h2ne h2c) ≤ treeDist hT r (subtreeTop hT r h1ne h1c)) :
    subtreeTop hT r h1ne h1c ∈ S₂ := by
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨u, hu1, hu2⟩ := hinter
  let t₁ := subtreeTop hT r h1ne h1c
  let t₂ := subtreeTop hT r h2ne h2c
  have ht1P : t₁ ∈ (treePath hT r u).support := subtreeTop_mem_treePath hT r h1ne h1c hu1
  have ht2P : t₂ ∈ (treePath hT r u).support := subtreeTop_mem_treePath hT r h2ne h2c hu2
  obtain ⟨a₁, b₁, h1eq⟩ := walk_mem_split (treePath hT r u) ht1P
  obtain ⟨a₂, b₂, h2eq⟩ := walk_mem_split (treePath hT r u) ht2P
  have ha1_eq : a₁ = treePath hT r t₁ :=
    treePath_unique hT (walk_isPath_of_append_left (h1eq ▸ treePath_isPath hT r u))
  have ha2_eq : a₂ = treePath hT r t₂ :=
    treePath_unique hT (walk_isPath_of_append_left (h2eq ▸ treePath_isPath hT r u))
  have hb2_eq : b₂ = treePath hT t₂ u :=
    treePath_unique hT (walk_isPath_of_append_right (h2eq ▸ treePath_isPath hT r u))
  have hlen : a₂.length ≤ a₁.length := by
    rw [ha1_eq, ha2_eq]
    exact hd
  have ht1_b2 : t₁ ∈ b₂.support := walk_split_mem_right (h1eq.symm.trans h2eq) hlen
  rw [hb2_eq] at ht1_b2
  exact subtree_unique_path_mem hT h2c (subtreeTop_mem hT r h2ne h2c) hu2 t₁ ht1_b2

/-- Symmetric version: if two nonempty connected subtrees intersect, at least one contains the
other's top. -/
lemma subtreeTop_mem_or_mem [DecidableEq I] (hT : T.IsTree) (r : I) {S₁ S₂ : Finset I}
    (h1ne : S₁.Nonempty) (h1c : (T.induce (S₁ : Set I)).Connected)
    (h2ne : S₂.Nonempty) (h2c : (T.induce (S₂ : Set I)).Connected)
    (hinter : ¬ Disjoint S₁ S₂) :
    subtreeTop hT r h1ne h1c ∈ S₂ ∨ subtreeTop hT r h2ne h2c ∈ S₁ := by
  rcases le_total (treeDist hT r (subtreeTop hT r h2ne h2c))
      (treeDist hT r (subtreeTop hT r h1ne h1c)) with hle | hle
  · exact Or.inl (subtreeTop_mem_of_not_disjoint hT r h1ne h1c h2ne h2c hinter hle)
  · exact Or.inr (subtreeTop_mem_of_not_disjoint hT r h2ne h2c h1ne h1c
      (fun h => hinter h.symm) hle)

/-- Disjoint Subtree Separator Lemma: given two disjoint nonempty connected subtrees `T₁, T₂`
of a tree `T`, there exists a single node `t₀ ∈ T₁` lying on every path from `T₁` to `T₂`, and
hence belonging to every connected subtree meeting both `T₁` and `T₂`. -/
lemma exists_separator_of_disjoint_subtrees [DecidableEq I] (hT : T.IsTree) {T₁ T₂ : Finset I}
    (h1ne : T₁.Nonempty) (h1c : (T.induce (T₁ : Set I)).Connected)
    (h2ne : T₂.Nonempty) (h2c : (T.induce (T₂ : Set I)).Connected)
    (hdisj : Disjoint T₁ T₂) :
    ∃ t₀ ∈ T₁, ∀ (S : Finset I), (T.induce (S : Set I)).Connected →
      ¬ Disjoint S T₁ → ¬ Disjoint S T₂ → t₀ ∈ S := by
  obtain ⟨a₀, ha₀⟩ := h1ne
  obtain ⟨b₀, hb₀⟩ := h2ne
  obtain ⟨s₀, hs₀, p1, p2, hp_eq, hfirst2⟩ := walk_first_mem_split T₂ (treePath hT a₀ b₀) hb₀
  have hp1_path : p1.IsPath := walk_isPath_of_append_left (hp_eq ▸ treePath_isPath hT a₀ b₀)
  obtain ⟨t₀, ht₀, q1, q2, hq_eq, hfirst1⟩ := walk_first_mem_split T₁ p1.reverse ha₀
  have hq1_path : q1.IsPath := walk_isPath_of_append_left (hq_eq ▸ hp1_path.reverse)
  let bridge : T.Walk t₀ s₀ := q1.reverse
  have hbridge_path : bridge.IsPath := hq1_path.reverse
  have hbridge_T1 : ∀ v ∈ bridge.support, v ∈ T₁ → v = t₀ := by
    intro v hv hv1
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact hfirst1 v hv hv1
  have hbridge_T2 : ∀ v ∈ bridge.support, v ∈ T₂ → v = s₀ := by
    intro v hv hv2
    rw [Walk.support_reverse, List.mem_reverse] at hv
    have hv_p1rev : v ∈ p1.reverse.support := by
      rw [hq_eq, Walk.support_append]
      exact List.mem_append_left _ hv
    rw [Walk.support_reverse, List.mem_reverse] at hv_p1rev
    exact hfirst2 v hv_p1rev hv2
  refine ⟨t₀, ht₀, fun S hSc hST1 hST2 => ?_⟩
  rw [Finset.not_disjoint_iff] at hST1 hST2
  obtain ⟨u₁, hu₁S, hu₁T1⟩ := hST1
  obtain ⟨u₂, hu₂S, hu₂T2⟩ := hST2
  let w1 := treePath hT u₁ t₀
  let w2 := treePath hT s₀ u₂
  have hw1_T1 : ∀ v ∈ w1.support, v ∈ T₁ := subtree_unique_path_mem hT h1c hu₁T1 ht₀
  have hw2_T2 : ∀ v ∈ w2.support, v ∈ T₂ := subtree_unique_path_mem hT h2c hs₀ hu₂T2
  have hbw2_path : (bridge.append w2).IsPath :=
    walk_append_isPath_of_disjoint hbridge_path (treePath_isPath hT s₀ u₂)
      (fun v hvb hvw2 => hbridge_T2 v hvb (hw2_T2 v hvw2))
  have hfull_path : (w1.append (bridge.append w2)).IsPath := by
    refine walk_append_isPath_of_disjoint (treePath_isPath hT u₁ t₀) hbw2_path ?_
    intro v hvw1 hvbw2
    rw [Walk.support_append, List.mem_append] at hvbw2
    rcases hvbw2 with hvb | hvw2
    · exact hbridge_T1 v hvb (hw1_T1 v hvw1)
    · have hv1 : v ∈ T₁ := hw1_T1 v hvw1
      have hv2 : v ∈ T₂ := hw2_T2 v (List.mem_of_mem_tail hvw2)
      exact absurd hv2 (Finset.disjoint_left.mp hdisj hv1)
  have hfull_eq : w1.append (bridge.append w2) = treePath hT u₁ u₂ :=
    treePath_unique hT hfull_path
  have ht0_mem : t₀ ∈ (treePath hT u₁ u₂).support := by
    rw [← hfull_eq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support w1)
  exact subtree_unique_path_mem hT hSc hu₁S hu₂S t₀ ht0_mem

/-- **Subtree Intersection Orientation (`subtree_intersection_orient`):**
Given a finite tree `(I, T)` and a finite indexed family of nonempty connected subtrees
`S : ι → Finset I` with every node belonging to at most `h` subtrees, there exists an
antisymmetric orientation `dir` of the intersection graph (`a ≠ b ∧ ¬ Disjoint (S a) (S b)`)
whose out-degree at every vertex is strictly less than `h`. -/
theorem subtree_intersection_orient [Fintype I] [DecidableEq I] {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (hT : T.IsTree) (S : ι → Finset I)
    (hSne : ∀ a : ι, (S a).Nonempty)
    (hSconn : ∀ a : ι, (T.induce (S a : Set I)).Connected)
    (h : ℕ) (hmult : ∀ i : I, (Finset.univ.filter (fun a : ι => i ∈ S a)).card ≤ h) :
    ∃ (dir : ι → ι → Prop) (_ : DecidableRel dir),
      (∀ a b, dir a b → a ≠ b ∧ ¬ Disjoint (S a) (S b)) ∧
      (∀ a b, dir a b → ¬ dir b a) ∧
      (∀ a b, a ≠ b → ¬ Disjoint (S a) (S b) → dir a b ∨ dir b a) ∧
      (∀ a : ι, (Finset.univ.filter (fun b : ι => dir a b)).card < h) := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨r⟩ := hI
    let e0 : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    let top : ι → I := fun a => subtreeTop hT r (hSne a) (hSconn a)
    let depth : ι → ℕ := fun a => treeDist hT r (top a)
    let ltKey : ι → ι → Prop := fun a b =>
      depth b < depth a ∨ (depth b = depth a ∧ e0 a < e0 b)
    let dir : ι → ι → Prop := fun a b =>
      a ≠ b ∧ ¬ Disjoint (S a) (S b) ∧ ltKey a b
    refine ⟨dir, inferInstance, ?_, ?_, ?_, ?_⟩
    · intro a b hab; exact ⟨hab.1, hab.2.1⟩
    · intro a b hab hba
      rcases hab.2.2 with h1 | ⟨h1, h2⟩ <;> rcases hba.2.2 with h3 | ⟨h3, h4⟩ <;> omega
    · intro a b hab hinter
      rcases lt_trichotomy (depth b) (depth a) with hlt | heq | hgt
      · exact Or.inl ⟨hab, hinter, Or.inl hlt⟩
      · rcases lt_trichotomy (e0 a) (e0 b) with hlt' | heq' | hgt'
        · exact Or.inl ⟨hab, hinter, Or.inr ⟨heq, hlt'⟩⟩
        · exact absurd (e0.injective heq') hab
        · exact Or.inr ⟨hab.symm, fun hd => hinter hd.symm, Or.inr ⟨heq.symm, hgt'⟩⟩
      · exact Or.inr ⟨hab.symm, fun hd => hinter hd.symm, Or.inl hgt⟩
    · intro a
      have hsub : Finset.univ.filter (fun b : ι => dir a b) ⊆
          (Finset.univ.filter (fun b : ι => top a ∈ S b)).erase a := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_erase]
        refine ⟨hb.1.symm, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hle : depth b ≤ depth a := by
          rcases hb.2.2 with h1 | ⟨h1, _⟩ <;> omega
        exact subtreeTop_mem_of_not_disjoint hT r (hSne a) (hSconn a) (hSne b) (hSconn b)
          hb.2.1 hle
      have ha_mem : a ∈ Finset.univ.filter (fun b : ι => top a ∈ S b) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact subtreeTop_mem hT r (hSne a) (hSconn a)
      have hcard_lt : ((Finset.univ.filter (fun b : ι => top a ∈ S b)).erase a).card <
          (Finset.univ.filter (fun b : ι => top a ∈ S b)).card :=
        Finset.card_erase_lt_of_mem ha_mem
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (lt_of_lt_of_le hcard_lt (hmult (top a)))
  · have hι : IsEmpty ι := ⟨fun a => by
      obtain ⟨i, _⟩ := hSne a
      exact hI ⟨i⟩⟩
    exact ⟨fun _ _ => False, inferInstance,
      fun a => hι.elim a, fun a => hι.elim a, fun a => hι.elim a, fun a => hι.elim a⟩

/-- Corollary: In any subtree intersection graph with node multiplicity `≤ h`, the number of
oriented intersecting pairs is at most `(h - 1) * |ι|`. -/
theorem subtree_intersection_edges_lt [Fintype I] [DecidableEq I] {ι : Type v}
    [Fintype ι] [DecidableEq ι]
    (hT : T.IsTree) (S : ι → Finset I)
    (hSne : ∀ a : ι, (S a).Nonempty)
    (hSconn : ∀ a : ι, (T.induce (S a : Set I)).Connected)
    (h : ℕ) (hmult : ∀ i : I, (Finset.univ.filter (fun a : ι => i ∈ S a)).card ≤ h) :
    ∃ (dir : ι → ι → Prop) (_ : DecidableRel dir),
      (∀ a b, dir a b → a ≠ b ∧ ¬ Disjoint (S a) (S b)) ∧
      (∀ a b, dir a b → ¬ dir b a) ∧
      (∀ a b, a ≠ b → ¬ Disjoint (S a) (S b) → dir a b ∨ dir b a) ∧
      (Finset.univ.filter (fun p : ι × ι => dir p.1 p.2)).card ≤ (h - 1) * Fintype.card ι := by
  obtain ⟨dir, hdec, h1, h2, h3, hout⟩ := subtree_intersection_orient hT S hSne hSconn h hmult
  refine ⟨dir, hdec, h1, h2, h3, ?_⟩
  have hcard : (Finset.univ.filter (fun p : ι × ι => dir p.1 p.2)).card =
      ∑ a : ι, (Finset.univ.filter (fun b : ι => dir a b)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  calc ∑ a : ι, (Finset.univ.filter (fun b : ι => dir a b)).card
      ≤ ∑ _a : ι, (h - 1) := Finset.sum_le_sum fun a _ => Nat.le_sub_one_of_lt (hout a)
    _ = (h - 1) * Fintype.card ι := by simp [mul_comm]

end TreeOrientation

/-! ### Part 2: Bounded-Treewidth Shortcut Footprint Lemma -/

section ShortcutLemma

variable {V : Type u}

/-- Exterior trace of a path `p` relative to an exterior vertex set `E`. -/
def extTrace [DecidableEq V] (E : Finset V) (p : List V) : Finset V :=
  p.toFinset ∩ E

/-- A simple path in `G` whose endpoints lie outside `E` and whose internal vertices lie in `E`. -/
def IsExteriorPath (G : SimpleGraph V) (E : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ 2 ≤ p.length ∧
    (∀ h : p ≠ [], p.head h ∉ E) ∧
    (∀ h : p ≠ [], p.getLast h ∉ E) ∧
    (∀ v ∈ p.tail.dropLast, v ∈ E)

lemma isExteriorPath_ne_nil {G : SimpleGraph V} {E : Finset V} {p : List V}
    (hp : IsExteriorPath G E p) : p ≠ [] :=
  List.ne_nil_of_length_pos (by have := hp.2.2.1; omega)

lemma isExteriorPath_decomp {G : SimpleGraph V} {E : Finset V} {p : List V}
    (hp : IsExteriorPath G E p) :
    p = (p.head (isExteriorPath_ne_nil hp) :: p.tail.dropLast) ++
      [p.getLast (isExteriorPath_ne_nil hp)] := by
  have hlen := hp.2.2.1
  cases p with
  | nil => simp at hlen
  | cons a t =>
    have htne : t ≠ [] := by intro ht; simp [ht] at hlen
    simp only [List.head_cons, List.getLast_cons htne, List.tail_cons, List.cons_append]
    congr 1
    exact (List.dropLast_append_getLast htne).symm

lemma mem_extTrace_iff_mem_internal [DecidableEq V] {G : SimpleGraph V} {E : Finset V} {p : List V}
    (hp : IsExteriorPath G E p) (v : V) :
    v ∈ extTrace E p ↔ v ∈ p.tail.dropLast := by
  have hdec := isExteriorPath_decomp hp
  constructor
  · intro hv
    simp only [extTrace, Finset.mem_inter, List.mem_toFinset] at hv
    rcases hv with ⟨hvp, hvE⟩
    conv_lhs at hvp => rw [hdec]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with (rfl | hvmid) | rfl
    · exact absurd hvE (hp.2.2.2.1 _)
    · exact hvmid
    · exact absurd hvE (hp.2.2.2.2.1 _)
  · intro hv
    simp only [extTrace, Finset.mem_inter, List.mem_toFinset]
    refine ⟨?_, hp.2.2.2.2.2 v hv⟩
    rw [hdec]
    simp [hv]

/-- Bags of `D_E` containing a vertex `x : ↥(E : Set V)`. -/
def vertSubtree [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (x : ↥(E : Set V)) : Finset D_E.I :=
  Finset.univ.filter (fun t => x ∈ D_E.bag t)

lemma vertSubtree_nonempty [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (x : ↥(E : Set V)) :
    (vertSubtree D_E x).Nonempty := by
  obtain ⟨t, ht⟩ := D_E.cover x
  exact ⟨t, by simp [vertSubtree, ht]⟩

lemma vertSubtree_connected [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (x : ↥(E : Set V)) :
    (D_E.T.induce (vertSubtree D_E x : Set D_E.I)).Connected := by
  have heq : (vertSubtree D_E x : Set D_E.I) = {t : D_E.I | x ∈ D_E.bag t} := by
    ext t; simp [vertSubtree]
  rw [heq]
  exact D_E.running_intersection x

/-- Tree footprint `T_P` of an exterior trace `S ⊆ E`: all tree nodes whose bag intersects `S`. -/
def traceSubtree [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (S : Finset V) : Finset D_E.I :=
  Finset.univ.filter (fun t => ∃ u ∈ S, ∃ hu : u ∈ E, (⟨u, hu⟩ : ↥(E : Set V)) ∈ D_E.bag t)

/-- Exterior bag hull `A_P = ⋃_{t ∈ T_P} bag(t)` (projected to `V`). -/
def traceHull [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (S : Finset V) : Finset V :=
  (traceSubtree D_E S).biUnion (fun t => (D_E.bag t).image Subtype.val)

lemma mem_traceHull_iff [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (S : Finset V) (v : V) :
    v ∈ traceHull D_E S ↔
      ∃ t ∈ traceSubtree D_E S, ∃ hv : v ∈ E, (⟨v, hv⟩ : ↥(E : Set V)) ∈ D_E.bag t := by
  simp only [traceHull, Finset.mem_biUnion, Finset.mem_image, Subtype.exists]
  constructor
  · rintro ⟨t, ht, w, hw, hwbag, rfl⟩
    exact ⟨t, ht, hw, hwbag⟩
  · rintro ⟨t, ht, hv, hvbag⟩
    exact ⟨t, ht, v, hv, hvbag, rfl⟩

lemma subset_traceHull [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {S : Finset V} (hSE : S ⊆ E) :
    S ⊆ traceHull D_E S := by
  intro v hv
  have hvE : v ∈ E := hSE hv
  obtain ⟨t, ht⟩ := D_E.cover ⟨v, hvE⟩
  rw [mem_traceHull_iff]
  exact ⟨t, by simp only [traceSubtree, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv, hvE, ht⟩, hvE, ht⟩

lemma traceHull_subset_E [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) (S : Finset V) :
    traceHull D_E S ⊆ E := by
  intro v hv
  rw [mem_traceHull_iff] at hv
  rcases hv with ⟨_, _, hvE, _⟩
  exact hvE

/-- Union of two overlapping connected induced subgraphs is connected. -/
lemma connected_induce_union {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {A B : Finset W}
    (hA : (H.induce (A : Set W)).Connected)
    (hB : (H.induce (B : Set W)).Connected)
    (hinter : ¬ Disjoint A B) :
    (H.induce ((A ∪ B : Finset W) : Set W)).Connected := by
  rw [Finset.not_disjoint_iff] at hinter
  obtain ⟨z, hzA, hzB⟩ := hinter
  have hzAB : z ∈ ((A ∪ B : Finset W) : Set W) := Finset.mem_coe.mpr (Finset.mem_union_left _ hzA)
  let embA : H.induce (A : Set W) →g H.induce ((A ∪ B : Finset W) : Set W) :=
    ⟨fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_left _ x.2)⟩, fun h => h⟩
  let embB : H.induce (B : Set W) →g H.induce ((A ∪ B : Finset W) : Set W) :=
    ⟨fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union_right _ x.2)⟩, fun h => h⟩
  have hreach_z : ∀ x : ((A ∪ B : Finset W) : Set W),
      (H.induce ((A ∪ B : Finset W) : Set W)).Reachable x ⟨z, hzAB⟩ := by
    intro x
    rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxA | hxB
    · obtain ⟨w⟩ := hA ⟨x.1, hxA⟩ ⟨z, hzA⟩
      exact ⟨w.map embA⟩
    · obtain ⟨w⟩ := hB ⟨x.1, hxB⟩ ⟨z, hzB⟩
      exact ⟨w.map embB⟩
  have : Nonempty ((A ∪ B : Finset W) : Set W) := ⟨⟨z, hzAB⟩⟩
  exact ⟨fun x y => (hreach_z x).trans (hreach_z y).symm⟩

/-- Connectedness of the tree footprint of a nonempty chain of adjacent exterior vertices. -/
lemma traceSubtree_connected_of_chain [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) :
    ∀ (l : List V), l ≠ [] → l.IsChain G.Adj → (∀ v ∈ l, v ∈ E) →
      (traceSubtree D_E l.toFinset).Nonempty ∧
        (D_E.T.induce (traceSubtree D_E l.toFinset : Set D_E.I)).Connected
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, hE => by
    have haE : a ∈ E := hE a (by simp)
    have heq : traceSubtree D_E ([a].toFinset) = vertSubtree D_E ⟨a, haE⟩ := by
      ext t
      simp only [traceSubtree, vertSubtree, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.notMem_empty,
        or_false]
      constructor
      · rintro ⟨u, rfl, hu, hbag⟩; exact hbag
      · intro hbag; exact ⟨a, rfl, haE, hbag⟩
    rw [heq]
    exact ⟨vertSubtree_nonempty D_E ⟨a, haE⟩, vertSubtree_connected D_E ⟨a, haE⟩⟩
  | a :: b :: rest, _, hchain, hE => by
    have haE : a ∈ E := hE a (by simp)
    have hbE : b ∈ E := hE b (by simp)
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
    have hrest_chain : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
    have hrest_E : ∀ v ∈ b :: rest, v ∈ E := fun v hv => hE v (List.mem_cons_of_mem a hv)
    obtain ⟨_, hrest_conn⟩ := traceSubtree_connected_of_chain D_E (b :: rest) (by simp) hrest_chain hrest_E
    have hunion : traceSubtree D_E (a :: b :: rest).toFinset =
        vertSubtree D_E ⟨a, haE⟩ ∪ traceSubtree D_E (b :: rest).toFinset := by
      ext t
      simp only [traceSubtree, vertSubtree, List.toFinset_cons, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨u, rfl | hu, huE, hbag⟩
        · exact Or.inl hbag
        · exact Or.inr ⟨u, hu, huE, hbag⟩
      · rintro (hbag | ⟨u, hu, huE, hbag⟩)
        · exact ⟨a, Or.inl rfl, haE, hbag⟩
        · exact ⟨u, Or.inr hu, huE, hbag⟩
    rw [hunion]
    obtain ⟨t, hta, htb⟩ := D_E.edge_mem (u := ⟨a, haE⟩) (v := ⟨b, hbE⟩) hab
    have hinter : ¬ Disjoint (vertSubtree D_E ⟨a, haE⟩) (traceSubtree D_E (b :: rest).toFinset) := by
      rw [Finset.not_disjoint_iff]
      refine ⟨t, ?_, ?_⟩
      · simp [vertSubtree, hta]
      · simp only [traceSubtree, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b, by simp, hbE, htb⟩
    exact ⟨⟨t, Finset.mem_union_left _ (by simp [vertSubtree, hta])⟩,
      connected_induce_union (vertSubtree_connected D_E ⟨a, haE⟩) hrest_conn hinter⟩

/-- For an exterior path `p` with nonempty `extTrace E p`, its `traceSubtree` is nonempty and
connected. -/
lemma traceSubtree_exteriorPath_connected [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {p : List V}
    (hp : IsExteriorPath G E p) (hne : (extTrace E p).Nonempty) :
    (traceSubtree D_E (extTrace E p)).Nonempty ∧
      (D_E.T.induce (traceSubtree D_E (extTrace E p) : Set D_E.I)).Connected := by
  have heq : extTrace E p = p.tail.dropLast.toFinset := by
    ext v; simp [mem_extTrace_iff_mem_internal hp]
  rw [heq]
  have hmid_ne : p.tail.dropLast ≠ [] := by
    intro hnil
    rw [heq, hnil, List.toFinset_nil] at hne
    exact Finset.not_nonempty_empty hne
  have hmid_chain : p.tail.dropLast.IsChain G.Adj := by
    rw [List.dropLast_eq_take]
    exact hp.2.1.tail.take _
  exact traceSubtree_connected_of_chain D_E p.tail.dropLast hmid_ne hmid_chain hp.2.2.2.2.2

/-- If `x ∉ traceHull D_E S` (for nonempty connected `traceSubtree D_E S`), then all neighbors of
`x` inside `traceHull D_E S` lie in a single bag `D_E.bag t₀`, hence there are `< w` of them. -/
lemma exists_bag_containing_traceHull_neighbors [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V)))
    {S : Finset V} (hTne : (traceSubtree D_E S).Nonempty)
    (hTconn : (D_E.T.induce (traceSubtree D_E S : Set D_E.I)).Connected)
    (x : ↥(E : Set V)) (hx : x.1 ∉ traceHull D_E S) :
    ∃ t₀ : D_E.I, ∀ y ∈ traceHull D_E S, G.Adj x.1 y → y ∈ (D_E.bag t₀).image Subtype.val := by
  have hdisj : Disjoint (traceSubtree D_E S) (vertSubtree D_E x) := by
    rw [Finset.disjoint_left]
    intro t htS htx
    apply hx
    rw [mem_traceHull_iff]
    exact ⟨t, htS, x.2, by simpa [vertSubtree] using htx⟩
  obtain ⟨t₀, _, hsep⟩ := exists_separator_of_disjoint_subtrees D_E.isTree
    hTne hTconn (vertSubtree_nonempty D_E x) (vertSubtree_connected D_E x) hdisj
  refine ⟨t₀, fun y hyA hadj => ?_⟩
  rw [mem_traceHull_iff] at hyA
  obtain ⟨t₁, ht₁, hyE, hybag₁⟩ := hyA
  obtain ⟨t₂, htx₂, hty₂⟩ := D_E.edge_mem (u := x) (v := ⟨y, hyE⟩) hadj
  have ht₀_y : t₀ ∈ vertSubtree D_E ⟨y, hyE⟩ := by
    refine hsep (vertSubtree D_E ⟨y, hyE⟩) (vertSubtree_connected D_E ⟨y, hyE⟩) ?_ ?_
    · rw [Finset.not_disjoint_iff]
      exact ⟨t₁, by simp [vertSubtree, hybag₁], ht₁⟩
    · rw [Finset.not_disjoint_iff]
      exact ⟨t₂, by simp [vertSubtree, hty₂], by simp [vertSubtree, htx₂]⟩
  simp only [vertSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀_y
  exact Finset.mem_image.mpr ⟨⟨y, hyE⟩, ht₀_y, rfl⟩

/-- Helper: `IsChain` for `a ++ b` when `a` and `b` are nonempty chains and `R (a.getLast _) (b.head _)`. -/
lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {a b : List α}
    (ha : a.IsChain R) (hb : b.IsChain R) (hane : a ≠ []) (hbne : b ≠ [])
    (hlink : R (a.getLast hane) (b.head hbne)) :
    (a ++ b).IsChain R := by
  induction a with
  | nil => exact absurd rfl hane
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => exact absurd rfl hbne
      | cons y ys =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨by simpa using hlink, hb⟩
    | cons x' xs' =>
      have h1 : R x x' := (List.isChain_cons_cons.mp ha).1
      have h2 : (x' :: xs').IsChain R := (List.isChain_cons_cons.mp ha).2
      have hlink' : R ((x' :: xs').getLast (by simp)) (b.head hbne) := by
        simpa [List.getLast_cons] using hlink
      have ih' := ih h2 (by simp) hlink'
      simp only [List.cons_append, List.isChain_cons_cons]
      exact ⟨h1, ih'⟩

/-- Helper: splicing `p.take (i + 1) ++ p.drop j` when `0 < i < j < p.length - 1` and `G.Adj p[i] p[j]`. -/
lemma splice_direct_exteriorPath [DecidableEq V] {G : SimpleGraph V} {E : Finset V} {p : List V}
    (hp : IsExteriorPath G E p) {i j : ℕ}
    (hi0 : 0 < i) (hij : i < j) (hjlast : j < p.length - 1)
    (hadj : G.Adj p[i] p[j]) :
    let q := p.take (i + 1) ++ p.drop j
    IsExteriorPath G E q ∧
      q.length = p.length - (j - i - 1) ∧
      q.toFinset ⊆ p.toFinset ∧
      ∃ (hqne : q ≠ []),
        q.head hqne = p.head (isExteriorPath_ne_nil hp) ∧
        q.getLast hqne = p.getLast (isExteriorPath_ne_nil hp) := by
  intro q
  have hjlt : j < p.length := by omega
  have hilt : i < p.length := by omega
  have htakene : p.take (i + 1) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have hdropne : p.drop j ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have hlen : q.length = p.length - (j - i - 1) := by
    simp only [q, List.length_append, List.length_take, List.length_drop]
    omega
  have hqne : q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnodup : q.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp.1.take, hp.1.drop, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨k1, hk1, hget1⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨k2, hk2, hget2⟩ := List.mem_iff_getElem.mp hy
    simp only [List.length_take] at hk1
    simp only [List.getElem_take] at hget1
    simp only [List.length_drop, List.getElem_drop] at hk2 hget2
    have heq : p[k1]'(by omega) = p[j + k2]'(by omega) := hget1.trans hget2.symm
    have hidx : (⟨k1, by omega⟩ : Fin p.length) = ⟨j + k2, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hp.1 heq
    have : k1 = j + k2 := congrArg Fin.val hidx
    omega
  have hchain : q.IsChain G.Adj := by
    refine isChain_append_of_adj (hp.2.1.take _) (hp.2.1.drop _) htakene hdropne ?_
    have hgl : (p.take (i + 1)).getLast htakene = p[i] := by
      rw [List.getLast_eq_getElem]
      simp only [List.length_take, List.getElem_take]
      congr 1; omega
    have hhd : (p.drop j).head hdropne = p[j] := by
      rw [List.head_eq_getElem_zero]
      simp only [List.getElem_drop, add_zero]
    rw [hgl, hhd]
    exact hadj
  have hqhead : q.head hqne = p.head (isExteriorPath_ne_nil hp) := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    simp only [q, List.getElem_append_left (by simp; omega : 0 < (p.take (i + 1)).length),
      List.getElem_take]
  have hqlast : q.getLast hqne = p.getLast (isExteriorPath_ne_nil hp) := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [q, List.getElem_append_right (by simp; omega : (p.take (i + 1)).length ≤ q.length - 1),
      List.getElem_drop]
    congr 1
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have hsub : q.toFinset ⊆ p.toFinset := by
    intro v hv
    simp only [q, List.mem_toFinset, List.mem_append] at hv ⊢
    rcases hv with h1 | h2
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  have hint : ∀ v ∈ q.tail.dropLast, v ∈ E := by
    intro v hv
    have hvp : v ∈ p := List.mem_toFinset.mp (hsub (List.mem_toFinset.mpr
      (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))))
    have hne_head : v ≠ q.head hqne := by
      intro heq
      have hqnodup := hnodup
      rcases hqeq : q with _ | ⟨a, t⟩
      · exact hqne hqeq
      · simp only [hqeq, List.head_cons, List.tail_cons, List.nodup_cons] at heq hv hqnodup
        subst heq
        exact hqnodup.1 (List.mem_of_mem_dropLast hv)
    have hne_last : v ≠ q.getLast hqne := by
      intro heq
      have hq2 : 2 ≤ q.length := by omega
      rcases hqeq : q with _ | ⟨a, t⟩
      · exact hqne hqeq
      · have htne : t ≠ [] := by intro ht; simp [hqeq, ht] at hq2
        have htd : t = t.dropLast ++ [t.getLast htne] := (List.dropLast_append_getLast htne).symm
        have htnodup : t.Nodup := (List.nodup_cons.mp (hqeq ▸ hnodup)).2
        rw [htd, List.nodup_append] at htnodup
        simp only [hqeq, List.tail_cons, List.getLast_cons htne] at hv heq
        subst heq
        exact htnodup.2.2 _ hv _ (List.mem_singleton_self _) rfl
    have hdec := isExteriorPath_decomp hp
    rw [hdec] at hvp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvp
    rcases hvp with (rfl | hmid) | rfl
    · exact absurd hqhead.symm hne_head
    · exact hp.2.2.2.2.2 v hmid
    · exact absurd hqlast.symm hne_last
  refine ⟨⟨hnodup, hchain, by omega, fun h => ?_, fun h => ?_, hint⟩, hlen, hsub, hqne, hqhead, hqlast⟩
  · rw [hqhead]; exact hp.2.2.2.1 _
  · rw [hqlast]; exact hp.2.2.2.2.1 _

/-- Helper: splicing `p.take (i + 1) ++ [x] ++ p.drop j` when `x` is disjoint from prefix & suffix. -/
lemma splice_via_vertex_exteriorPath [DecidableEq V] {G : SimpleGraph V} {E : Finset V} {p : List V}
    (hp : IsExteriorPath G E p) {i j : ℕ} {x : V}
    (hxE : x ∈ E) (hi0 : 0 < i) (hij : i + 2 ≤ j) (hjlast : j < p.length - 1)
    (h1 : G.Adj p[i] x) (h2 : G.Adj x p[j])
    (hxpre : x ∉ p.take (i + 1)) (hxsuf : x ∉ p.drop j) :
    let q := p.take (i + 1) ++ (x :: p.drop j)
    IsExteriorPath G E q ∧
      q.length = p.length - (j - i - 2) ∧
      q.toFinset ⊆ insert x p.toFinset ∧
      ∃ (hqne : q ≠ []),
        q.head hqne = p.head (isExteriorPath_ne_nil hp) ∧
        q.getLast hqne = p.getLast (isExteriorPath_ne_nil hp) := by
  intro q
  have hjlt : j < p.length := by omega
  have hilt : i < p.length := by omega
  have htakene : p.take (i + 1) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  have hdropne : p.drop j ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
  have hlen : q.length = p.length - (j - i - 2) := by
    simp only [q, List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega
  have hqne : q ≠ [] := by simp [q]
  have hnodup : q.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp.1.take, List.nodup_cons.mpr ⟨hxsuf, hp.1.drop⟩, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb'
    · exact hxpre ha
    · obtain ⟨k1, hk1, hget1⟩ := List.mem_iff_getElem.mp ha
      obtain ⟨k2, hk2, hget2⟩ := List.mem_iff_getElem.mp hb'
      simp only [List.length_take] at hk1
      simp only [List.getElem_take] at hget1
      simp only [List.length_drop, List.getElem_drop] at hk2 hget2
      have heq : p[k1]'(by omega) = p[j + k2]'(by omega) := hget1.trans hget2.symm
      have hidx : (⟨k1, by omega⟩ : Fin p.length) = ⟨j + k2, by omega⟩ :=
        List.nodup_iff_injective_getElem.mp hp.1 heq
      have : k1 = j + k2 := congrArg Fin.val hidx
      omega
  have hchain : q.IsChain G.Adj := by
    have hright : (x :: p.drop j).IsChain G.Adj := by
      cases hd : p.drop j with
      | nil => exact absurd hd hdropne
      | cons y ys =>
        rw [List.isChain_cons_cons]
        have hy : y = p[j] := by
          have h0 : (p.drop j)[0]'(by rw [hd]; simp) = y := by simp [hd]
          simp only [List.getElem_drop, add_zero] at h0
          exact h0.symm
        refine ⟨hy ▸ h2, hd ▸ hp.2.1.drop j⟩
    refine isChain_append_of_adj (hp.2.1.take _) hright htakene (by simp) ?_
    have hgl : (p.take (i + 1)).getLast htakene = p[i] := by
      rw [List.getLast_eq_getElem]
      simp only [List.length_take, List.getElem_take]
      congr 1; omega
    rw [hgl, List.head_cons]
    exact h1
  have hqhead : q.head hqne = p.head (isExteriorPath_ne_nil hp) := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    simp only [q, List.getElem_append_left (by simp; omega : 0 < (p.take (i + 1)).length),
      List.getElem_take]
  have hqlast : q.getLast hqne = p.getLast (isExteriorPath_ne_nil hp) := by
    rw [List.getLast_append_of_ne_nil _ (by simp)]
    rw [List.getLast_cons hdropne]
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [List.length_drop, List.getElem_drop]
    congr 1; omega
  have hsub : q.toFinset ⊆ insert x p.toFinset := by
    intro v hv
    simp only [q, List.mem_toFinset, List.mem_append, List.mem_cons, Finset.mem_insert] at hv ⊢
    rcases hv with h1 | rfl | h2
    · exact Or.inr (List.mem_of_mem_take h1)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h2)
  have hint : ∀ v ∈ q.tail.dropLast, v ∈ E := by
    intro v hv
    have hvq : v ∈ q.toFinset :=
      List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_of_mem_dropLast hv))
    rcases Finset.mem_insert.mp (hsub hvq) with rfl | hvp
    · exact hxE
    · rw [List.mem_toFinset] at hvp
      have hne_head : v ≠ q.head hqne := by
        intro heq
        rcases hqeq : q with _ | ⟨a, t⟩
        · exact hqne hqeq
        · simp only [hqeq, List.head_cons, List.tail_cons] at heq hv
          have hnodup' := hqeq ▸ hnodup
          rw [List.nodup_cons] at hnodup'
          subst heq
          exact hnodup'.1 (List.mem_of_mem_dropLast hv)
      have hne_last : v ≠ q.getLast hqne := by
        intro heq
        have hq2 : 2 ≤ q.length := by omega
        rcases hqeq : q with _ | ⟨a, t⟩
        · exact hqne hqeq
        · have htne : t ≠ [] := by intro ht; simp [hqeq, ht] at hq2
          have htd : t = t.dropLast ++ [t.getLast htne] := (List.dropLast_append_getLast htne).symm
          have htnodup : t.Nodup := (List.nodup_cons.mp (hqeq ▸ hnodup)).2
          rw [htd, List.nodup_append] at htnodup
          simp only [hqeq, List.tail_cons, List.getLast_cons htne] at hv heq
          subst heq
          exact htnodup.2.2 _ hv _ (List.mem_singleton_self _) rfl
      have hdec := isExteriorPath_decomp hp
      rw [hdec] at hvp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with (rfl | hmid) | rfl
      · exact absurd hqhead.symm hne_head
      · exact hp.2.2.2.2.2 v hmid
      · exact absurd hqlast.symm hne_last
  refine ⟨⟨hnodup, hchain, by omega, fun h => ?_, fun h => ?_, hint⟩, hlen, hsub, hqne, hqhead, hqlast⟩
  · rw [hqhead]; exact hp.2.2.2.1 _
  · rw [hqlast]; exact hp.2.2.2.2.1 _

/-- Single-path shortening induction: reduces `p` until every `Q x ∩ E` hits at most `8 * w`
vertices, while preserving endpoints, footprint containment in `A_P`, and the acquisition
certificate. -/
lemma shortcut_single_path [DecidableEq V] {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {w : ℕ}
    (hw : ∀ t : D_E.I, (D_E.bag t).card < w)
    (Q : ↥(E : Set V) → Finset V) (hQadj : ∀ x : ↥(E : Set V), ∀ y ∈ Q x, G.Adj x.1 y)
    {p₀ : List V} (hp₀ : IsExteriorPath G E p₀) :
    ∀ (n : ℕ) (p : List V), p.length ≤ n →
      (hp : IsExteriorPath G E p) →
      p.head (isExteriorPath_ne_nil hp) = p₀.head (isExteriorPath_ne_nil hp₀) →
      p.getLast (isExteriorPath_ne_nil hp) = p₀.getLast (isExteriorPath_ne_nil hp₀) →
      ((extTrace E p₀).Nonempty → extTrace E p ⊆ traceHull D_E (extTrace E p₀)) →
      (extTrace E p₀ = ∅ → p = p₀) →
      (∀ x : ↥(E : Set V), x.1 ∈ extTrace E p →
        x.1 ∈ extTrace E p₀ ∨
        8 * w < ((Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E p₀))).card) →
      ∃ (q : List V) (hq : IsExteriorPath G E q),
        q.head (isExteriorPath_ne_nil hq) = p₀.head (isExteriorPath_ne_nil hp₀) ∧
        q.getLast (isExteriorPath_ne_nil hq) = p₀.getLast (isExteriorPath_ne_nil hp₀) ∧
        (∀ x : ↥(E : Set V), (q.toFinset ∩ (Q x ∩ E)).card ≤ 8 * w) ∧
        ((extTrace E p₀).Nonempty → extTrace E q ⊆ traceHull D_E (extTrace E p₀)) ∧
        (extTrace E p₀ = ∅ → q = p₀) ∧
        (∀ x : ↥(E : Set V), x.1 ∈ extTrace E q →
          x.1 ∈ extTrace E p₀ ∨
          8 * w < ((Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E p₀))).card) := by
  intro n
  induction n with
  | zero =>
    intro p hlen hp
    have := hp.2.2.1; omega
  | succ n ih =>
    intro p hlen hp hhead hlast hfoot hempty hacq
    by_cases hdone : ∀ x : ↥(E : Set V), (p.toFinset ∩ (Q x ∩ E)).card ≤ 8 * w
    · exact ⟨p, hp, hhead, hlast, hdone, hfoot, hempty, hacq⟩
    · push Not at hdone
      obtain ⟨x, hxcard⟩ := hdone
      have hw2 : 2 ≤ w := by
        obtain ⟨t, ht⟩ := D_E.cover x
        have hpos : 0 < (D_E.bag t).card := Finset.card_pos.mpr ⟨x, ht⟩
        have hlt := hw t
        omega
      have hp₀_ne : (extTrace E p₀).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hp_eq := hempty h
        have hsub : p.toFinset ∩ (Q x ∩ E) ⊆ extTrace E p₀ := by
          intro v hv
          rw [← hp_eq]
          simp only [extTrace, Finset.mem_inter] at hv ⊢
          exact ⟨hv.1, hv.2.2⟩
        have hle := Finset.card_le_card hsub
        rw [h, Finset.card_empty] at hle
        omega
      have hfoot_p : extTrace E p ⊆ traceHull D_E (extTrace E p₀) := hfoot hp₀_ne
      have hx_hull : x.1 ∈ traceHull D_E (extTrace E p₀) := by
        by_contra hxnot
        obtain ⟨hTne, hTconn⟩ := traceSubtree_exteriorPath_connected D_E hp₀ hp₀_ne
        obtain ⟨t₀, ht₀⟩ := exists_bag_containing_traceHull_neighbors D_E hTne hTconn x hxnot
        have hsub : p.toFinset ∩ (Q x ∩ E) ⊆ (D_E.bag t₀).image Subtype.val := by
          intro y hy
          simp only [Finset.mem_inter] at hy
          exact ht₀ y (hfoot_p (Finset.mem_inter.mpr ⟨hy.1, hy.2.2⟩)) (hQadj x y hy.2.1)
        have hle : (p.toFinset ∩ (Q x ∩ E)).card ≤ (D_E.bag t₀).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hbag := hw t₀
        omega
      have hx_acq : 8 * w < ((Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E p₀))).card := by
        have hsub : p.toFinset ∩ (Q x ∩ E) ⊆
            (Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E p₀)) := by
          intro y hy
          simp only [Finset.mem_inter, Finset.mem_filter] at hy ⊢
          exact ⟨hy.2, hfoot_p (Finset.mem_inter.mpr ⟨hy.1, hy.2.2⟩)⟩
        exact lt_of_lt_of_le hxcard (Finset.card_le_card hsub)
      let S := p.toFinset ∩ (Q x ∩ E)
      have hScard : 8 * w < S.card := hxcard
      let idxs : Finset (Fin p.length) := Finset.univ.filter (fun i : Fin p.length => p[i] ∈ S)
      have hidxs_card : S.card ≤ idxs.card := by
        have himg : S ⊆ idxs.image (fun i : Fin p.length => p[i]) := by
          intro v hv
          have hvp : v ∈ p := List.mem_toFinset.mp (Finset.mem_inter.mp hv).1
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvp
          exact Finset.mem_image.mpr ⟨⟨k, hk⟩, by simp [idxs, hv], rfl⟩
        exact le_trans (Finset.card_le_card himg) Finset.card_image_le
      have hidxs_ne : idxs.Nonempty := Finset.card_pos.mp (by omega)
      let imin := idxs.min' hidxs_ne
      let imax := idxs.max' hidxs_ne
      have himin_mem : p[imin.1] ∈ S := (Finset.mem_filter.mp (Finset.min'_mem idxs hidxs_ne)).2
      have himax_mem : p[imax.1] ∈ S := (Finset.mem_filter.mp (Finset.max'_mem idxs hidxs_ne)).2
      have hgap : 8 * w < imax.1 - imin.1 + 1 := by
        have hsub : idxs.image Fin.val ⊆ Finset.Icc imin.1 imax.1 := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le idxs i hi, Finset.le_max' idxs i hi⟩
        have h1 : idxs.card = (idxs.image Fin.val).card :=
          (Finset.card_image_of_injective idxs Fin.val_injective).symm
        have h2 := Finset.card_le_card hsub
        rw [Nat.card_Icc] at h2
        omega
      have himin_QE : p[imin.1] ∈ Q x ∩ E := (Finset.mem_inter.mp himin_mem).2
      have himax_QE : p[imax.1] ∈ Q x ∩ E := (Finset.mem_inter.mp himax_mem).2
      have himin_pos : 0 < imin.1 := by
        by_contra h0
        have h0' : imin.1 = 0 := by omega
        have hmemE : p[imin.1] ∈ E := (Finset.mem_inter.mp himin_QE).2
        have hhd : p.head (isExteriorPath_ne_nil hp) = p[imin.1] := by
          rw [List.head_eq_getElem_zero]; simp [h0']
        exact hp.2.2.2.1 (isExteriorPath_ne_nil hp) (hhd ▸ hmemE)
      have himax_last : imax.1 < p.length - 1 := by
        by_contra h0
        have h0' : imax.1 = p.length - 1 := by omega
        have hmemE : p[imax.1] ∈ E := (Finset.mem_inter.mp himax_QE).2
        have hgl : p.getLast (isExteriorPath_ne_nil hp) = p[imax.1] := by
          rw [List.getLast_eq_getElem]; simp [h0']
        exact hp.2.2.2.2.1 (isExteriorPath_ne_nil hp) (hgl ▸ hmemE)
      have hadj_min : G.Adj p[imin.1] x.1 :=
        (hQadj x p[imin.1] (Finset.mem_inter.mp himin_QE).1).symm
      have hadj_max : G.Adj x.1 p[imax.1] :=
        hQadj x p[imax.1] (Finset.mem_inter.mp himax_QE).1
      by_cases hxpre : x.1 ∈ p.take (imin.1 + 1)
      · obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hxpre
        simp only [List.length_take] at hk
        simp only [List.getElem_take] at hgetk
        have hklt : k < p.length := by omega
        have hk_pos : 0 < k := by
          by_contra h0
          have h0' : k = 0 := by omega
          have hhd : p.head (isExteriorPath_ne_nil hp) = x.1 := by
            rw [List.head_eq_getElem_zero]; simpa [h0'] using hgetk
          exact hp.2.2.2.1 (isExteriorPath_ne_nil hp) (hhd ▸ x.2)
        have hki : k < imax.1 := by omega
        have hadj_k : G.Adj p[k] p[imax.1] := hgetk.symm ▸ hadj_max
        obtain ⟨hq, hqlen, hqsub, _, hqhd, hqgl⟩ :=
          splice_direct_exteriorPath hp hk_pos hki himax_last hadj_k
        refine ih _ (by omega) hq (hqhd.trans hhead) (hqgl.trans hlast)
          (fun _ => Finset.Subset.trans (Finset.inter_subset_inter_right hqsub) hfoot_p)
          (fun he => absurd he (Finset.nonempty_iff_ne_empty.mp hp₀_ne))
          (fun y hy => hacq y (Finset.inter_subset_inter_right hqsub hy))
      · by_cases hxsuf : x.1 ∈ p.drop imax.1
        · obtain ⟨k', hk', hgetk'⟩ := List.mem_iff_getElem.mp hxsuf
          simp only [List.length_drop, List.getElem_drop] at hk' hgetk'
          let k := imax.1 + k'
          have hklt : k < p.length := by omega
          have hk_last : k < p.length - 1 := by
            by_contra h0
            have h0' : k = p.length - 1 := by omega
            have hgl : p.getLast (isExteriorPath_ne_nil hp) = x.1 := by
              rw [List.getLast_eq_getElem]; simpa [h0', k] using hgetk'
            exact hp.2.2.2.2.1 (isExteriorPath_ne_nil hp) (hgl ▸ x.2)
          have hik : imin.1 < k := by omega
          have hadj_k : G.Adj p[imin.1] p[k] := by
            have : p[k] = x.1 := hgetk'
            rw [this]; exact hadj_min
          obtain ⟨hq, hqlen, hqsub, _, hqhd, hqgl⟩ :=
            splice_direct_exteriorPath hp himin_pos hik hk_last hadj_k
          refine ih _ (by omega) hq (hqhd.trans hhead) (hqgl.trans hlast)
            (fun _ => Finset.Subset.trans (Finset.inter_subset_inter_right hqsub) hfoot_p)
            (fun he => absurd he (Finset.nonempty_iff_ne_empty.mp hp₀_ne))
            (fun y hy => hacq y (Finset.inter_subset_inter_right hqsub hy))
        · obtain ⟨hq, hqlen, hqsub, _, hqhd, hqgl⟩ :=
            splice_via_vertex_exteriorPath hp x.2 himin_pos (by omega) himax_last
              hadj_min hadj_max hxpre hxsuf
          have hqext : extTrace E (p.take (imin.1 + 1) ++ x.1 :: p.drop imax.1) ⊆
              insert x.1 (extTrace E p) := by
            intro v hv
            simp only [extTrace, Finset.mem_inter, Finset.mem_insert] at hv ⊢
            rcases Finset.mem_insert.mp (hqsub hv.1) with rfl | hvp
            · exact Or.inl rfl
            · exact Or.inr ⟨hvp, hv.2⟩
          refine ih _ (by omega) hq (hqhd.trans hhead) (hqgl.trans hlast)
            (fun _ => Finset.Subset.trans hqext (Finset.insert_subset_iff.mpr ⟨hx_hull, hfoot_p⟩))
            (fun he => absurd he (Finset.nonempty_iff_ne_empty.mp hp₀_ne))
            (fun y hy => ?_)
          rcases Finset.mem_insert.mp (hqext hy) with heq | hyp
          · have hyx : y = x := Subtype.ext heq
            subst hyx
            exact Or.inr hx_acq
          · exact hacq y hyp

/-- **Bounded-Treewidth Shortcut Footprint Lemma (`shortcut_preliminary_paths`):**
Given a family of `M` exterior paths whose original exterior traces are pairwise disjoint,
each path can be shortened independently so that:
1. Each shortened path is a simple exterior path with the exact same first and last vertices.
2. Every path hits every `Q x ∩ E` in at most `8 * w` vertices.
3. Footprint containment: `extTrace E (paths' j) ⊆ traceHull D_E (extTrace E (paths j))` when
   `extTrace E (paths j)` is nonempty, and `paths' j = paths j` when it is empty.
4. Global overlap bound: every `x : ↥(E : Set V)` belongs to at most `D + 1` shortened paths. -/
theorem shortcut_preliminary_paths [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {w D M : ℕ}
    (hw : ∀ t : D_E.I, (D_E.bag t).card < w)
    (Q : ↥(E : Set V) → Finset V)
    (hQcard : ∀ x : ↥(E : Set V), (Q x).card ≤ D)
    (hQadj : ∀ x : ↥(E : Set V), ∀ y ∈ Q x, G.Adj x.1 y)
    (paths : Fin M → List V)
    (hpaths : ∀ j : Fin M, IsExteriorPath G E (paths j))
    (hdisj : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → Disjoint (extTrace E (paths j₁)) (extTrace E (paths j₂))) :
    ∃ paths' : Fin M → List V,
      (∀ j : Fin M, IsExteriorPath G E (paths' j)) ∧
      (∀ j : Fin M, ∃ (h1 : paths' j ≠ []) (h2 : paths j ≠ []),
        (paths' j).head h1 = (paths j).head h2 ∧
        (paths' j).getLast h1 = (paths j).getLast h2) ∧
      (∀ j : Fin M, ∀ x : ↥(E : Set V), ((paths' j).toFinset ∩ (Q x ∩ E)).card ≤ 8 * w) ∧
      (∀ j : Fin M, (extTrace E (paths j)).Nonempty →
        extTrace E (paths' j) ⊆ traceHull D_E (extTrace E (paths j))) ∧
      (∀ j : Fin M, extTrace E (paths j) = ∅ → paths' j = paths j) ∧
      (∀ x : ↥(E : Set V),
        (Finset.univ.filter (fun j : Fin M => x.1 ∈ (paths' j).toFinset)).card ≤ D + 1) := by
  classical
  have hsingle : ∀ j : Fin M,
      ∃ q : List V,
        IsExteriorPath G E q ∧
        (∃ (h1 : q ≠ []) (h2 : paths j ≠ []),
          q.head h1 = (paths j).head h2 ∧ q.getLast h1 = (paths j).getLast h2) ∧
        (∀ x : ↥(E : Set V), (q.toFinset ∩ (Q x ∩ E)).card ≤ 8 * w) ∧
        ((extTrace E (paths j)).Nonempty → extTrace E q ⊆ traceHull D_E (extTrace E (paths j))) ∧
        (extTrace E (paths j) = ∅ → q = paths j) ∧
        (∀ x : ↥(E : Set V), x.1 ∈ extTrace E q →
          x.1 ∈ extTrace E (paths j) ∨
          8 * w < ((Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E (paths j)))).card) := by
    intro j
    obtain ⟨q, hq, hhd, hgl, hcap, hfoot, hempty, hacq⟩ :=
      shortcut_single_path D_E hw Q hQadj (hpaths j) (paths j).length (paths j) le_rfl (hpaths j)
        rfl rfl (fun _ => subset_traceHull D_E Finset.inter_subset_right) (fun _ => rfl)
        (fun _ hx => Or.inl hx)
    exact ⟨q, hq, ⟨isExteriorPath_ne_nil hq, isExteriorPath_ne_nil (hpaths j), hhd, hgl⟩,
      hcap, hfoot, hempty, hacq⟩
  choose paths' hpaths' hends hcap hfoot hempty hacq using hsingle
  refine ⟨paths', hpaths', hends, hcap, hfoot, hempty, ?_⟩
  intro x
  let Jorig : Finset (Fin M) := Finset.univ.filter (fun j => x.1 ∈ extTrace E (paths j))
  let Jnew : Finset (Fin M) := Finset.univ.filter (fun j =>
    x.1 ∈ extTrace E (paths' j) ∧ x.1 ∉ extTrace E (paths j))
  have hcover : Finset.univ.filter (fun j : Fin M => x.1 ∈ (paths' j).toFinset) ⊆
      Jorig ∪ Jnew := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hxext : x.1 ∈ extTrace E (paths' j) := Finset.mem_inter.mpr ⟨hj, x.2⟩
    by_cases ho : x.1 ∈ extTrace E (paths j)
    · exact Finset.mem_union_left _ (by simp [Jorig, ho])
    · exact Finset.mem_union_right _ (by simp [Jnew, hxext, ho])
  have hJorig : Jorig.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro j1 hj1 j2 hj2
    simp only [Jorig, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj j1 j2 hne) hj1 hj2
  have hJnew : Jnew.card ≤ D := by
    by_contra hgt
    push Not at hgt
    have hpos : 0 < Jnew.card := by omega
    have hw2 : 2 ≤ w := by
      obtain ⟨t, ht⟩ := D_E.cover x
      have hp : 0 < (D_E.bag t).card := Finset.card_pos.mpr ⟨x, ht⟩
      have := hw t
      omega
    let Y : Finset ↥(E : Set V) := Finset.univ.filter (fun y : ↥(E : Set V) => y.1 ∈ Q x)
    have hYcard : Y.card ≤ D := by
      have himg : Y.image Subtype.val ⊆ Q x := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        exact (Finset.mem_filter.mp hy).2
      calc Y.card = (Y.image Subtype.val).card :=
            (Finset.card_image_of_injective Y Subtype.val_injective).symm
        _ ≤ (Q x).card := Finset.card_le_card himg
        _ ≤ D := hQcard x
    have hJnew_orig_ne : ∀ j : ↥Jnew, (extTrace E (paths j.1)).Nonempty := by
      intro j
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hmem := (Finset.mem_filter.mp j.2).2
      rw [hempty j.1 hne] at hmem
      exact hmem.2 hmem.1
    let S : (↥Jnew ⊕ ↥Y) → Finset D_E.I := fun a =>
      match a with
      | Sum.inl j => traceSubtree D_E (extTrace E (paths j.1))
      | Sum.inr y => vertSubtree D_E y.1
    have hSne : ∀ a, (S a).Nonempty := by
      rintro (j | y)
      · exact (traceSubtree_exteriorPath_connected D_E (hpaths j.1) (hJnew_orig_ne j)).1
      · exact vertSubtree_nonempty D_E y.1
    have hSconn : ∀ a, (D_E.T.induce (S a : Set D_E.I)).Connected := by
      rintro (j | y)
      · exact (traceSubtree_exteriorPath_connected D_E (hpaths j.1) (hJnew_orig_ne j)).2
      · exact vertSubtree_connected D_E y.1
    have hmult : ∀ t : D_E.I, (Finset.univ.filter (fun a => t ∈ S a)).card ≤ 2 * w := by
      intro t
      let Lset := Finset.univ.filter (fun j : ↥Jnew => t ∈ traceSubtree D_E (extTrace E (paths j.1)))
      let Rset := Finset.univ.filter (fun y : ↥Y => t ∈ vertSubtree D_E y.1)
      have hLcard : Lset.card ≤ (D_E.bag t).card := by
        have hex : ∀ j : ↥Lset, ∃ u : ↥(E : Set V), u.1 ∈ extTrace E (paths j.1.1) ∧ u ∈ D_E.bag t := by
          intro j
          have hj := (Finset.mem_filter.mp j.2).2
          simp only [traceSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rcases hj with ⟨u, hu, huE, hubag⟩
          exact ⟨⟨u, huE⟩, hu, hubag⟩
        choose f hf_tr hf_bag using hex
        have hfinj : Function.Injective f := by
          intro j1 j2 hfeq
          by_contra hne
          have hne1 : j1.1.1 ≠ j2.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
          have h1 := hf_tr j1
          have h2 := hf_tr j2
          rw [← hfeq] at h2
          exact Finset.disjoint_left.mp (hdisj j1.1.1 j2.1.1 hne1) h1 h2
        calc Lset.card = Fintype.card ↥Lset := (Fintype.card_coe Lset).symm
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
          _ ≤ (D_E.bag t).card := Finset.card_le_card (fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩; exact hf_bag j)
      have hRcard : Rset.card ≤ (D_E.bag t).card := by
        have hinj : Function.Injective (fun y : ↥Y => y.1) := Subtype.val_injective
        have himg : Rset.image (fun y : ↥Y => y.1) ⊆ D_E.bag t := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2
        calc Rset.card = (Rset.image (fun y : ↥Y => y.1)).card :=
              (Finset.card_image_of_injective Rset hinj).symm
          _ ≤ (D_E.bag t).card := Finset.card_le_card himg
      have hsplit : (Finset.univ.filter (fun a : ↥Jnew ⊕ ↥Y => t ∈ S a)).card ≤
          Lset.card + Rset.card := by
        have hsub : Finset.univ.filter (fun a : ↥Jnew ⊕ ↥Y => t ∈ S a) ⊆
            Lset.image Sum.inl ∪ Rset.image Sum.inr := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          cases a with
          | inl j => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [Lset, S] at ha ⊢; exact ha))
          | inr y => exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [Rset, S] at ha ⊢; exact ha))
        calc (Finset.univ.filter (fun a : ↥Jnew ⊕ ↥Y => t ∈ S a)).card
            ≤ (Lset.image Sum.inl ∪ Rset.image Sum.inr).card := Finset.card_le_card hsub
          _ ≤ (Lset.image Sum.inl).card + (Rset.image Sum.inr).card := Finset.card_union_le _ _
          _ ≤ Lset.card + Rset.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      have hbag := hw t
      omega
    obtain ⟨dir, hdec, hdir_ne, hdir_asym, hdir_tot, hedges⟩ :=
      subtree_intersection_edges_lt D_E.isTree S hSne hSconn (2 * w) hmult
    let crossPairs : Finset (↥Jnew × ↥Y) :=
      Finset.univ.filter (fun p => ¬ Disjoint (S (Sum.inl p.1)) (S (Sum.inr p.2)))
    have hcross_lb : Jnew.card * (8 * w) < crossPairs.card := by
      have hsum : crossPairs.card = ∑ j : ↥Jnew,
          (Finset.univ.filter (fun y : ↥Y => ¬ Disjoint (S (Sum.inl j)) (S (Sum.inr y)))).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter]
      rw [hsum]
      have hrow : ∀ j : ↥Jnew,
          8 * w < (Finset.univ.filter (fun y : ↥Y => ¬ Disjoint (S (Sum.inl j)) (S (Sum.inr y)))).card := by
        intro j
        have hjmem := (Finset.mem_filter.mp j.2).2
        have hacqj := (hacq j.1 x hjmem.1).resolve_left hjmem.2
        have hsub : (Q x ∩ E).filter (fun y => y ∈ traceHull D_E (extTrace E (paths j.1))) ⊆
            (Finset.univ.filter (fun y : ↥Y => ¬ Disjoint (S (Sum.inl j)) (S (Sum.inr y)))).image
              (fun y : ↥Y => y.1.1) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_inter] at hv
          rcases hv with ⟨⟨hvQ, hvE⟩, hvhull⟩
          have hyY : (⟨v, hvE⟩ : ↥(E : Set V)) ∈ Y := by simp [Y, hvQ]
          rw [Finset.mem_image]
          refine ⟨⟨⟨v, hvE⟩, hyY⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          rw [mem_traceHull_iff] at hvhull
          obtain ⟨t, htP, _, hvbag⟩ := hvhull
          rw [Finset.not_disjoint_iff]
          exact ⟨t, htP, by simp [vertSubtree, hvbag]⟩
        exact lt_of_lt_of_le hacqj (le_trans (Finset.card_le_card hsub) Finset.card_image_le)
      have hsum_gt : ∑ _j : ↥Jnew, (8 * w) < ∑ j : ↥Jnew,
          (Finset.univ.filter (fun y : ↥Y => ¬ Disjoint (S (Sum.inl j)) (S (Sum.inr y)))).card :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨(Finset.card_pos.mp hpos).choose,
          (Finset.card_pos.mp hpos).choose_spec⟩⟩) (fun j _ => hrow j)
      simpa [Fintype.card_coe] using hsum_gt
    let orient : (↥Jnew × ↥Y) → (↥Jnew ⊕ ↥Y) × (↥Jnew ⊕ ↥Y) := fun p =>
      if dir (Sum.inl p.1) (Sum.inr p.2) then (Sum.inl p.1, Sum.inr p.2)
      else (Sum.inr p.2, Sum.inl p.1)
    have horient_mem : ∀ p ∈ crossPairs,
        orient p ∈ Finset.univ.filter (fun q : (↥Jnew ⊕ ↥Y) × (↥Jnew ⊕ ↥Y) => dir q.1 q.2) := by
      intro p hp
      have hinter : ¬ Disjoint (S (Sum.inl p.1)) (S (Sum.inr p.2)) := (Finset.mem_filter.mp hp).2
      have htot := hdir_tot (Sum.inl p.1) (Sum.inr p.2) (by simp) hinter
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, orient]
      split_ifs with h
      · exact h
      · exact htot.resolve_left h
    have horient_inj : Set.InjOn orient (crossPairs : Set (↥Jnew × ↥Y)) := by
      intro p1 _ p2 _ heq
      simp only [orient] at heq
      split_ifs at heq
      · simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq
        exact Prod.ext heq.1 heq.2
      · simp at heq
      · simp at heq
      · simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at heq
        exact Prod.ext heq.2 heq.1
    have hcross_ub : crossPairs.card ≤ (2 * w - 1) * Fintype.card (↥Jnew ⊕ ↥Y) := by
      calc crossPairs.card
          = (crossPairs.image orient).card := (Finset.card_image_of_injOn horient_inj).symm
        _ ≤ (Finset.univ.filter (fun q : (↥Jnew ⊕ ↥Y) × (↥Jnew ⊕ ↥Y) => dir q.1 q.2)).card :=
            Finset.card_le_card (fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact horient_mem p hp)
        _ ≤ (2 * w - 1) * Fintype.card (↥Jnew ⊕ ↥Y) := hedges
    have hcard_sum : Fintype.card (↥Jnew ⊕ ↥Y) = Jnew.card + Y.card := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
    rw [hcard_sum] at hcross_ub
    have hmul_le : (2 * w - 1) * (Jnew.card + Y.card) ≤ 2 * w * (Jnew.card + D) := by
      calc (2 * w - 1) * (Jnew.card + Y.card)
          ≤ (2 * w) * (Jnew.card + Y.card) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * w) * (Jnew.card + D) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  calc (Finset.univ.filter (fun j : Fin M => x.1 ∈ (paths' j).toFinset)).card
      ≤ (Jorig ∪ Jnew).card := Finset.card_le_card hcover
    _ ≤ Jorig.card + Jnew.card := Finset.card_union_le _ _
    _ ≤ 1 + D := Nat.add_le_add hJorig hJnew
    _ = D + 1 := by omega

end ShortcutLemma

/-! ### Part 3: Finite Rank Matroids & Elementary Base-Polytope Rounding (`Eq. (5)`) -/

section MatroidRounding

/-- A finite matroid specified by its rank function on `Finset α`. -/
structure RankMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  rk : Finset α → ℕ
  rk_empty : rk ∅ = 0
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace RankMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Independence in a rank matroid: `∀ T ⊆ S, |T| ≤ rk T`. -/
def IsIndep (M : RankMatroid α) (S : Finset α) : Prop :=
  ∀ T ⊆ S, T.card ≤ M.rk T

/-- A basis of `M`: an independent set of full rank `rk univ`. -/
def IsBasis (M : RankMatroid α) (Z : Finset α) : Prop :=
  Z.card = M.rk Finset.univ ∧ M.IsIndep Z

lemma isIndep_iff_rk_eq_card (M : RankMatroid α) (S : Finset α) :
    M.IsIndep S ↔ M.rk S = S.card := by
  constructor
  · intro hS
    exact le_antisymm (M.rk_le_card S) (hS S Subset.rfl)
  · intro hrk T hTS
    have hunion : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset hTS
    have hinter : T ∩ (S \ T) = ∅ := Finset.inter_sdiff_self T S
    have hsub := M.rk_submod T (S \ T)
    rw [hunion, hinter, M.rk_empty, hrk] at hsub
    have hcard : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
    have hle := M.rk_le_card (S \ T)
    omega

lemma isIndep_empty (M : RankMatroid α) : M.IsIndep ∅ := by
  rw [isIndep_iff_rk_eq_card, M.rk_empty, Finset.card_empty]

lemma isIndep_subset (M : RankMatroid α) {S T : Finset α} (hS : M.IsIndep S) (hTS : T ⊆ S) :
    M.IsIndep T :=
  fun U hUT => hS U (Subset.trans hUT hTS)

lemma rk_insert_le (M : RankMatroid α) (e : α) (S : Finset α) :
    M.rk (insert e S) ≤ M.rk S + 1 := by
  have h1 : insert e S = {e} ∪ S := by ext x; simp
  have hsub := M.rk_submod {e} S
  rw [← h1] at hsub
  have he : M.rk {e} ≤ 1 := by simpa using M.rk_le_card {e}
  omega

/-- Restriction of a matroid to `{e : α // e ≠ e₀}`. -/
def delete (M : RankMatroid α) (e₀ : α) : RankMatroid {e : α // e ≠ e₀} where
  rk S := M.rk (S.map ⟨Subtype.val, Subtype.val_injective⟩)
  rk_empty := by simp [M.rk_empty]
  rk_mono A B hAB := M.rk_mono (Finset.map_subset_map.mpr hAB)
  rk_le_card A := by
    have := M.rk_le_card (A.map ⟨Subtype.val, Subtype.val_injective⟩)
    simpa using this
  rk_submod A B := by
    let emb : {e : α // e ≠ e₀} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub := M.rk_submod (A.map emb) (B.map emb)
    rw [← Finset.map_union, ← Finset.map_inter] at hsub
    exact hsub

/-- Contraction of a non-loop element `e₀` (`M.rk {e₀} = 1`) in `M`. -/
def contract (M : RankMatroid α) (e₀ : α) (he₀ : M.rk {e₀} = 1) :
    RankMatroid {e : α // e ≠ e₀} where
  rk S := M.rk (insert e₀ (S.map ⟨Subtype.val, Subtype.val_injective⟩)) - 1
  rk_empty := by simp [he₀]
  rk_mono A B hAB :=
    Nat.sub_le_sub_right (M.rk_mono (Finset.insert_subset_insert e₀ (Finset.map_subset_map.mpr hAB))) 1
  rk_le_card A := by
    have hnot : e₀ ∉ A.map ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro a _ ha
      exact a.2 ha
    have hle := M.rk_le_card (insert e₀ (A.map ⟨Subtype.val, Subtype.val_injective⟩))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hle
    omega
  rk_submod A B := by
    let emb : {e : α // e ≠ e₀} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
    change M.rk (insert e₀ ((A ∪ B).map emb)) - 1 + (M.rk (insert e₀ ((A ∩ B).map emb)) - 1) ≤
      M.rk (insert e₀ (A.map emb)) - 1 + (M.rk (insert e₀ (B.map emb)) - 1)
    have hA1 : 1 ≤ M.rk (insert e₀ (A.map emb)) := by
      rw [← he₀]; exact M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hB1 : 1 ≤ M.rk (insert e₀ (B.map emb)) := by
      rw [← he₀]; exact M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hU1 : 1 ≤ M.rk (insert e₀ ((A ∪ B).map emb)) := by
      rw [← he₀]; exact M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hI1 : 1 ≤ M.rk (insert e₀ ((A ∩ B).map emb)) := by
      rw [← he₀]; exact M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hu : insert e₀ ((A ∪ B).map emb) = insert e₀ (A.map emb) ∪ insert e₀ (B.map emb) := by
      rw [Finset.map_union]
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    have hi : insert e₀ ((A ∩ B).map emb) = insert e₀ (A.map emb) ∩ insert e₀ (B.map emb) := by
      rw [Finset.map_inter]
      ext x; simp only [Finset.mem_insert, Finset.mem_inter]; tauto
    have hsub := M.rk_submod (insert e₀ (A.map emb)) (insert e₀ (B.map emb))
    rw [← hu, ← hi] at hsub
    omega

end RankMatroid

/-- Every nonempty compact set `P ⊆ (α → ℝ)` contains an extreme point `x ∈ P` (no nonzero
direction `d` has both `x + d ∈ P` and `x - d ∈ P`), obtained by lexicographic coordinate
maximization. -/
private lemma exists_extreme_point_of_compact {α : Type*} [Fintype α]
    {P : Set (α → ℝ)} (hPne : P.Nonempty) (hPcomp : IsCompact P) :
    ∃ x ∈ P, ∀ d : α → ℝ, (x + d) ∈ P → (x - d) ∈ P → d = 0 := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let K : ℕ → Set (α → ℝ) := Nat.rec P (fun k S =>
    if hk : k < Fintype.card α then
      {x ∈ S | ∀ y ∈ S, y (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩)}
    else S)
  have hK : ∀ k, (K k).Nonempty ∧ IsCompact (K k) := by
    intro k
    induction k with
    | zero => exact ⟨hPne, hPcomp⟩
    | succ k ih =>
      show (if hk : k < Fintype.card α then
          {x ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩)} else K k).Nonempty ∧
        IsCompact (if hk : k < Fintype.card α then
          {x ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩)} else K k)
      split_ifs with hk
      · obtain ⟨x₀, hx₀K, hx₀max⟩ :=
          ih.2.exists_isMaxOn ih.1 (continuous_apply (e ⟨k, hk⟩)).continuousOn
        have hEq : {x ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩)} =
            K k ∩ {x : α → ℝ | x (e ⟨k, hk⟩) = x₀ (e ⟨k, hk⟩)} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
          constructor
          · rintro ⟨hxK, hmax⟩
            exact ⟨hxK, le_antisymm (hx₀max hxK) (hmax x₀ hx₀K)⟩
          · rintro ⟨hxK, hxeq⟩
            exact ⟨hxK, fun y hy => hxeq.symm ▸ hx₀max hy⟩
        refine ⟨⟨x₀, hx₀K, fun y hy => hx₀max hy⟩, ?_⟩
        rw [hEq]
        exact ih.2.inter_right (isClosed_eq (continuous_apply (e ⟨k, hk⟩)) continuous_const)
      · exact ih
  have hK_mono : ∀ {j k}, j ≤ k → K k ⊆ K j := by
    intro j k hjk
    induction hjk with
    | refl => exact Set.Subset.rfl
    | @step m _ ih =>
      refine Set.Subset.trans ?_ ih
      intro x hx
      show x ∈ K m
      change x ∈ (if hk : m < Fintype.card α then
        {x ∈ K m | ∀ y ∈ K m, y (e ⟨m, hk⟩) ≤ x (e ⟨m, hk⟩)} else K m) at hx
      split_ifs at hx with hk
      · exact hx.1
      · exact hx
  obtain ⟨x, hx⟩ := (hK (Fintype.card α)).1
  refine ⟨x, hK_mono (Nat.zero_le _) hx, fun d hplus hminus => ?_⟩
  have hind : ∀ (k : ℕ) (hk_le : k ≤ Fintype.card α),
      (x + d) ∈ K k ∧ (x - d) ∈ K k ∧ ∀ j (hj : j < k), d (e ⟨j, by omega⟩) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hplus, hminus, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk_le
      have hk : k < Fintype.card α := by omega
      obtain ⟨hpK, hmK, hzero⟩ := ih (by omega)
      have hx_k1 : x ∈ K (k + 1) := hK_mono hk_le hx
      change x ∈ (if hk' : k < Fintype.card α then
        {x ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk'⟩) ≤ x (e ⟨k, hk'⟩)} else K k) at hx_k1
      rw [dif_pos hk] at hx_k1
      have h1 : (x + d) (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩) := hx_k1.2 (x + d) hpK
      have h2 : (x - d) (e ⟨k, hk⟩) ≤ x (e ⟨k, hk⟩) := hx_k1.2 (x - d) hmK
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      have hdk : d (e ⟨k, hk⟩) = 0 := by linarith
      refine ⟨?_, ?_, ?_⟩
      · change (x + d) ∈ (if hk' : k < Fintype.card α then
          {z ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk'⟩) ≤ z (e ⟨k, hk'⟩)} else K k)
        rw [dif_pos hk]
        refine ⟨hpK, fun y hy => ?_⟩
        simp only [Pi.add_apply, hdk, add_zero]
        exact hx_k1.2 y hy
      · change (x - d) ∈ (if hk' : k < Fintype.card α then
          {z ∈ K k | ∀ y ∈ K k, y (e ⟨k, hk'⟩) ≤ z (e ⟨k, hk'⟩)} else K k)
        rw [dif_pos hk]
        refine ⟨hmK, fun y hy => ?_⟩
        simp only [Pi.sub_apply, hdk, sub_zero]
        exact hx_k1.2 y hy
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hzero j hlt
        · exact hdk
  have hall := (hind (Fintype.card α) le_rfl).2.2
  funext a
  have h1 := hall (e.symm a).1 (e.symm a).2
  simpa using h1

/-- Helper: given finitely many strictly positive slacks `b x > 0`, pick a single `ε > 0` with
`ε * |a x| ≤ b x` for all `x`. -/
lemma exists_pos_mul_le_of_finite {β : Type*} [Fintype β]
    (a b : β → ℝ) (hb : ∀ x, 0 < b x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : β, ε * |a x| ≤ b x := by
  classical
  let f : β → ℝ := fun x => b x / (|a x| + 1)
  have hf_pos : ∀ x, 0 < f x := fun x => div_pos (hb x) (by positivity)
  by_cases hne : (Finset.univ : Finset β).Nonempty
  · obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ f hne
    refine ⟨f x₀, hf_pos x₀, fun x => ?_⟩
    have hle : f x₀ ≤ b x / (|a x| + 1) := hx₀ x (Finset.mem_univ x)
    have hden : 0 < |a x| + 1 := by positivity
    have h1 : f x₀ * (|a x| + 1) ≤ b x := (le_div_iff₀ hden).mp hle
    have h2 : f x₀ * |a x| ≤ f x₀ * (|a x| + 1) := by
      nlinarith [hf_pos x₀]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun x => absurd (hne ▸ Finset.mem_univ x) (Finset.notMem_empty x)⟩

/-- Helper: length of a strictly increasing chain of `Finset α` is at most `Fintype.card α + 1`. -/
lemma length_strict_chain_finset_le {α : Type*} [Fintype α] :
    ∀ (L : List (Finset α)), L.IsChain (· ⊂ ·) → L.length ≤ Fintype.card α + 1 := by
  have haux : ∀ (L : List (Finset α)), (hne : L ≠ []) → L.IsChain (· ⊂ ·) →
      (L.head hne).card + (L.length - 1) ≤ Fintype.card α := by
    intro L
    induction L with
    | nil => intro hne; exact absurd rfl hne
    | cons A rest ih =>
      intro _ hchain
      cases rest with
      | nil =>
        simp only [List.head_cons, List.length_singleton, Nat.sub_self, add_zero]
        exact Finset.card_le_univ A
      | cons B tl =>
        have hAB : A ⊂ B := (List.isChain_cons_cons.mp hchain).1
        have hrest : (B :: tl).IsChain (· ⊂ ·) := (List.isChain_cons_cons.mp hchain).2
        have hcard : A.card < B.card := Finset.card_lt_card hAB
        have hih := ih (by simp) hrest
        simp only [List.head_cons, List.length_cons] at hih ⊢
        omega
  intro L hchain
  cases L with
  | nil => simp
  | cons A rest =>
    have := haux (A :: rest) (by simp) hchain
    simp only [List.head_cons, List.length_cons] at this ⊢
    omega

/-- Helper: in a strictly increasing chain `C`, `i < j → C[i] ⊂ C[j]` (and `i ≤ j → C[i] ⊆ C[j]`). -/
lemma strict_chain_getElem_ssubset {α : Type*} :
    ∀ {C : List (Finset α)}, C.IsChain (· ⊂ ·) →
      ∀ {i j : ℕ} (hi : i < C.length) (hj : j < C.length), i < j → C[i] ⊂ C[j] := by
  intro C
  induction C with
  | nil => intro _ _ _ hi; simp at hi
  | cons A rest ih =>
    intro hchain i j hi hj hij
    cases rest with
    | nil => simp at hj; omega
    | cons B tl =>
      have hAB : A ⊂ B := (List.isChain_cons_cons.mp hchain).1
      have hrest : (B :: tl).IsChain (· ⊂ ·) := (List.isChain_cons_cons.mp hchain).2
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simpa using hAB
          | succ j'' =>
            have hj' : j'' + 1 < (B :: tl).length := by simp only [List.length_cons] at hj ⊢; omega
            have hlt : B ⊂ (B :: tl)[j'' + 1]'hj' :=
              ih hrest (i := 0) (j := j'' + 1) (by simp) hj' (by omega)
            exact lt_trans hAB hlt
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < (B :: tl).length := by simp only [List.length_cons] at hi ⊢; omega
          have hj' : j' < (B :: tl).length := by simp only [List.length_cons] at hj ⊢; omega
          exact ih hrest (i := i') (j := j') hi' hj' (by omega)

/-- Maximal tight chain decomposition: given a family `Tight : Finset α → Prop` containing `∅`
and `univ` and closed under `∪` and `∩`, there exists a partition of `Finset.univ` into `p`
nonempty pairwise disjoint blocks `D : Fin p → Finset α`, each a difference `C[j+1] \ C[j]` of
tight sets `C[j] ⊂ C[j+1]`, such that every tight set is a union of blocks. -/
lemma exists_tight_chain_partition {α : Type*} [Fintype α] [DecidableEq α]
    (Tight : Finset α → Prop)
    (hEmpty : Tight ∅) (hUniv : Tight Finset.univ)
    (hUnion : ∀ S T, Tight S → Tight T → Tight (S ∪ T))
    (hInter : ∀ S T, Tight S → Tight T → Tight (S ∩ T)) :
    ∃ (p : ℕ) (C : Fin (p + 1) → Finset α),
      (∀ j : Fin (p + 1), Tight (C j)) ∧
      C ⟨0, Nat.zero_lt_succ p⟩ = ∅ ∧
      C ⟨p, Nat.lt_succ_self p⟩ = Finset.univ ∧
      (∀ j : Fin p, C ⟨j.1, by omega⟩ ⊂ C ⟨j.1 + 1, by omega⟩) ∧
      (∀ (S : Finset α), Tight S → ∀ j : Fin p,
        (C ⟨j.1 + 1, by omega⟩ \ C ⟨j.1, by omega⟩) ⊆ S ∨
        Disjoint (C ⟨j.1 + 1, by omega⟩ \ C ⟨j.1, by omega⟩) S) := by
  classical
  let valid : ℕ → Prop := fun k =>
    ∃ L : List (Finset α), L.length = k ∧ L.IsChain (· ⊂ ·) ∧ ∀ S ∈ L, Tight S
  let ks : Finset ℕ := (Finset.range (Fintype.card α + 2)).filter valid
  have h1mem : 1 ∈ ks := by
    simp only [ks, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, [∅], rfl, List.isChain_singleton _, fun S hS => ?_⟩
    simp only [List.mem_singleton] at hS
    exact hS ▸ hEmpty
  have hks_ne : ks.Nonempty := ⟨1, h1mem⟩
  let kmax := ks.max' hks_ne
  have hkmax_valid : valid kmax := (Finset.mem_filter.mp (Finset.max'_mem ks hks_ne)).2
  have hkmax_ge : ∀ L : List (Finset α), L.IsChain (· ⊂ ·) → (∀ S ∈ L, Tight S) →
      L.length ≤ kmax := by
    intro L hch hT
    have hlen := length_strict_chain_finset_le L hch
    have hmem : L.length ∈ ks := by
      simp only [ks, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, L, rfl, hch, hT⟩
    exact Finset.le_max' ks L.length hmem
  obtain ⟨L, hLlen, hLch, hLT⟩ := hkmax_valid
  have hLpos : 1 ≤ L.length := by
    have := Finset.le_max' ks 1 h1mem
    omega
  have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hLhead : L.head hLne = ∅ := by
    by_contra hne
    have hss : (∅ : Finset α) ⊂ L.head hLne := Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hch' : (∅ :: L).IsChain (· ⊂ ·) := by
      cases hL : L with
      | nil => exact absurd hL hLne
      | cons A tl =>
        rw [List.isChain_cons_cons]
        exact ⟨by simpa [hL] using hss, hL ▸ hLch⟩
    have hT' : ∀ S ∈ (∅ :: L), Tight S := by
      intro S hS
      rcases List.mem_cons.mp hS with rfl | hSL
      · exact hEmpty
      · exact hLT S hSL
    have hle := hkmax_ge (∅ :: L) hch' hT'
    simp [hLlen] at hle
  have hLlast : L.getLast hLne = Finset.univ := by
    by_contra hne
    have hss : L.getLast hLne ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
    have hch' : (L ++ [(Finset.univ : Finset α)]).IsChain (· ⊂ ·) := by
      refine isChain_append_of_adj hLch ?_ hLne (by simp) (by simpa using hss)
      exact List.isChain_singleton _
    have hT' : ∀ S ∈ (L ++ [Finset.univ]), Tight S := by
      intro S hS
      rcases List.mem_append.mp hS with hSL | hSu
      · exact hLT S hSL
      · simp only [List.mem_singleton] at hSu
        exact hSu ▸ hUniv
    have hle := hkmax_ge (L ++ [Finset.univ]) hch' hT'
    simp [hLlen] at hle
  let p := L.length - 1
  have hp1 : p + 1 = L.length := by omega
  let C : Fin (p + 1) → Finset α := fun j => L[j.1]'(by omega)
  refine ⟨p, C, fun j => hLT _ (List.getElem_mem _), ?_, ?_, ?_, ?_⟩
  · change L[0]'(by omega) = ∅
    rw [← List.head_eq_getElem_zero hLne]
    exact hLhead
  · change L[p]'(by omega) = Finset.univ
    have hgl : L[p]'(by omega) = L.getLast hLne := by
      rw [List.getLast_eq_getElem]
    rw [hgl]
    exact hLlast
  · intro j
    exact strict_chain_getElem_ssubset hLch (by omega) (by omega) (Nat.lt_succ_self j.1)
  · intro S hS j
    let A := C ⟨j.1, by omega⟩
    let B := C ⟨j.1 + 1, by omega⟩
    let T := A ∪ (S ∩ B)
    have hT_tight : Tight T := hUnion A (S ∩ B) (hLT _ (List.getElem_mem _))
      (hInter S B hS (hLT _ (List.getElem_mem _)))
    have hAB : A ⊂ B := strict_chain_getElem_ssubset hLch (by omega) (by omega) (Nat.lt_succ_self j.1)
    have hAT : A ⊆ T := Finset.subset_union_left
    have hTB : T ⊆ B := Finset.union_subset hAB.subset Finset.inter_subset_right
    by_cases h1 : T = A
    · right
      rw [Finset.disjoint_left]
      intro e heD heS
      rw [Finset.mem_sdiff] at heD
      have heT : e ∈ T := Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨heS, heD.1⟩)
      rw [h1] at heT
      exact heD.2 heT
    · by_cases h2 : T = B
      · left
        intro e heD
        rw [Finset.mem_sdiff] at heD
        have heT : e ∈ T := h2.symm ▸ heD.1
        rcases Finset.mem_union.mp heT with heA | heSB
        · exact absurd heA heD.2
        · exact (Finset.mem_inter.mp heSB).1
      · -- Strict intermediate tight set A ⊂ T ⊂ B contradicts maximality of L!
        exfalso
        have hAT_ss : A ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hAT, fun h => h1 h.symm⟩
        have hTB_ss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hTB, h2⟩
        let L' := L.take (j.1 + 1) ++ (T :: L.drop (j.1 + 1))
        have htkne : L.take (j.1 + 1) ≠ [] :=
          List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
        have hdrne : L.drop (j.1 + 1) ≠ [] :=
          List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
        have hright : (T :: L.drop (j.1 + 1)).IsChain (· ⊂ ·) := by
          cases hd : L.drop (j.1 + 1) with
          | nil => exact absurd hd hdrne
          | cons X xs =>
            rw [List.isChain_cons_cons]
            have hXB : X = B := by
              have h0 : (L.drop (j.1 + 1))[0]'(by rw [hd]; simp) = X := by simp [hd]
              simp only [List.getElem_drop, add_zero] at h0
              exact h0.symm
            exact ⟨hXB ▸ hTB_ss, hd ▸ hLch.drop (j.1 + 1)⟩
        have hch' : L'.IsChain (· ⊂ ·) := by
          refine isChain_append_of_adj (hLch.take _) hright htkne (by simp) ?_
          have hgl : (L.take (j.1 + 1)).getLast htkne = A := by
            rw [List.getLast_eq_getElem]
            simp only [List.length_take, List.getElem_take]
            change L[min (j.1 + 1) L.length - 1]'(by omega) = L[j.1]'(by omega)
            congr 1; omega
          rw [hgl, List.head_cons]
          exact hAT_ss
        have hT' : ∀ U ∈ L', Tight U := by
          intro U hU
          simp only [L', List.mem_append, List.mem_cons] at hU
          rcases hU with h1' | rfl | h2'
          · exact hLT U (List.mem_of_mem_take h1')
          · exact hT_tight
          · exact hLT U (List.mem_of_mem_drop h2')
        have hle := hkmax_ge L' hch' hT'
        have hL'len : L'.length = L.length + 1 := by
          simp only [L', List.length_append, List.length_cons, List.length_take, List.length_drop]
          omega
        omega

/-- Core inductive theorem for elementary matroid base-polytope rounding (`Eq. (5)`). -/
lemma matroid_base_rounding_aux :
    ∀ (N : ℕ) {α : Type u} [Fintype α] [DecidableEq α]
      {ι : Type v} [Fintype ι] [DecidableEq ι],
      Fintype.card α + Fintype.card ι = N →
      ∀ (M : RankMatroid α) (z : α → ℝ),
        (∀ e : α, 0 ≤ z e) →
        (∀ S : Finset α, ∑ e ∈ S, z e ≤ (M.rk S : ℝ)) →
        (∑ e : α, z e = (M.rk Finset.univ : ℝ)) →
        ∀ (A : ι → α → ℝ) (u : ι → ℝ) (Δ : ℝ),
          (∀ i e, 0 ≤ A i e) →
          0 ≤ Δ →
          (∀ e : α, ∑ i : ι, A i e ≤ Δ) →
          (∀ i : ι, ∑ e : α, A i e * z e ≤ u i) →
          ∃ Z : Finset α, M.IsBasis Z ∧ ∀ i : ι, ∑ e ∈ Z, A i e ≤ u i + 2 * Δ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro α _ _ ι _ _ hN M z hz0 hz_rk hz_tot A u Δ hA0 hΔ0 hcol hAz
    classical
    -- Base case: α is empty.
    by_cases hα0 : Fintype.card α = 0
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα0
      have huniv : (Finset.univ : Finset α) = ∅ := Finset.univ_eq_empty
      refine ⟨∅, ⟨by rw [huniv, M.rk_empty, Finset.card_empty], M.isIndep_empty⟩, fun i => ?_⟩
      have h0 : ∑ e : α, A i e * z e = 0 := by simp
      have hui : 0 ≤ u i := h0 ▸ hAz i
      simp only [Finset.sum_empty]
      linarith
    -- Inductive case: α is nonempty.
    let P : Set (α → ℝ) := {x : α → ℝ |
      (∀ e : α, 0 ≤ x e) ∧
      (∀ S : Finset α, ∑ e ∈ S, x e ≤ (M.rk S : ℝ)) ∧
      (∑ e : α, x e = (M.rk Finset.univ : ℝ)) ∧
      (∀ i : ι, ∑ e : α, A i e * x e ≤ u i)}
    have hPne : P.Nonempty := ⟨z, hz0, hz_rk, hz_tot, hAz⟩
    have hPsub : P ⊆ Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1) := by
      intro x hx e _
      refine ⟨hx.1 e, ?_⟩
      have h1 := hx.2.1 {e}
      simp only [Finset.sum_singleton] at h1
      have h2 : M.rk {e} ≤ 1 := by simpa using M.rk_le_card {e}
      have h2' : (M.rk {e} : ℝ) ≤ 1 := by exact_mod_cast h2
      linarith
    have hPclosed : IsClosed P := by
      have h1 : IsClosed {x : α → ℝ | ∀ e : α, 0 ≤ x e} := by
        have : {x : α → ℝ | ∀ e : α, 0 ≤ x e} = ⋂ e : α, {x : α → ℝ | 0 ≤ x e} := by
          ext x; simp
        rw [this]
        exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)
      have h2 : IsClosed {x : α → ℝ | ∀ S : Finset α, ∑ e ∈ S, x e ≤ (M.rk S : ℝ)} := by
        have : {x : α → ℝ | ∀ S : Finset α, ∑ e ∈ S, x e ≤ (M.rk S : ℝ)} =
            ⋂ S : Finset α, {x : α → ℝ | ∑ e ∈ S, x e ≤ (M.rk S : ℝ)} := by
          ext x; simp
        rw [this]
        exact isClosed_iInter fun S =>
          isClosed_le (continuous_finsetSum S fun e _ => continuous_apply e) continuous_const
      have h3 : IsClosed {x : α → ℝ | ∑ e : α, x e = (M.rk Finset.univ : ℝ)} :=
        isClosed_eq (continuous_finsetSum Finset.univ fun e _ => continuous_apply e) continuous_const
      have h4 : IsClosed {x : α → ℝ | ∀ i : ι, ∑ e : α, A i e * x e ≤ u i} := by
        have : {x : α → ℝ | ∀ i : ι, ∑ e : α, A i e * x e ≤ u i} =
            ⋂ i : ι, {x : α → ℝ | ∑ e : α, A i e * x e ≤ u i} := by
          ext x; simp
        rw [this]
        exact isClosed_iInter fun i =>
          isClosed_le (continuous_finsetSum Finset.univ fun e _ =>
            continuous_const.mul (continuous_apply e)) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hPcomp : IsCompact P :=
      (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hPclosed hPsub
    obtain ⟨x, hxP, hxExt⟩ := exists_extreme_point_of_compact hPne hPcomp
    -- Case 1: Some coordinate x e₀ = 0. Delete e₀ and recurse.
    by_cases hzero : ∃ e₀ : α, x e₀ = 0
    · obtain ⟨e₀, he₀⟩ := hzero
      let α' := {e : α // e ≠ e₀}
      let emb : α' ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
      let M' : RankMatroid α' := M.delete e₀
      have hcard' : Fintype.card α' + Fintype.card ι < N := by
        have hlt : Fintype.card α' < Fintype.card α := by
          have heq : Fintype.card α' = (Finset.univ.erase e₀).card :=
            Fintype.card_of_subtype (Finset.univ.erase e₀) (fun x => by simp)
          rw [heq]
          exact Finset.card_erase_lt_of_mem (Finset.mem_univ e₀)
        omega
      have huniv_map : (Finset.univ : Finset α').map emb = Finset.univ.erase e₀ := by
        ext e
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨a, rfl⟩; exact a.2
        · intro h; exact ⟨⟨e, h⟩, rfl⟩
      have hsum_erase : ∑ e : α', x e.1 = ∑ e : α, x e := by
        have h1 : ∑ e : α', x e.1 = ∑ e ∈ (Finset.univ : Finset α').map emb, x e := by
          rw [Finset.sum_map]; rfl
        rw [h1, huniv_map]
        have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ e₀)
        linarith
      have hrk_eq : M'.rk Finset.univ = M.rk Finset.univ := by
        have hle1 : M'.rk Finset.univ ≤ M.rk Finset.univ := M.rk_mono (Finset.subset_univ _)
        have hge : (M.rk Finset.univ : ℝ) ≤ (M'.rk Finset.univ : ℝ) := by
          have h := hxP.2.1 ((Finset.univ : Finset α').map emb)
          have hsum_eq : ∑ e ∈ (Finset.univ : Finset α').map emb, x e = (M.rk Finset.univ : ℝ) := by
            rw [Finset.sum_map]
            change ∑ e : α', x e.1 = _
            rw [hsum_erase, hxP.2.2.1]
          change (M.rk Finset.univ : ℝ) ≤ (M.rk ((Finset.univ : Finset α').map emb) : ℝ)
          linarith
        exact le_antisymm hle1 (by exact_mod_cast hge)
      obtain ⟨Z', hZ'bas, hZ'side⟩ := ih (Fintype.card α' + Fintype.card ι) hcard' rfl M'
        (fun e => x e.1) (fun e => hxP.1 e.1)
        (fun S => by
          have := hxP.2.1 (S.map emb)
          simpa [M', RankMatroid.delete, emb, Finset.sum_map] using this)
        (by rw [hsum_erase, hxP.2.2.1, hrk_eq])
        (fun i e => A i e.1) u Δ (fun i e => hA0 i e.1) hΔ0 (fun e => hcol e.1)
        (fun i => by
          have h1 : ∑ e : α', A i e.1 * x e.1 = ∑ e : α, A i e * x e := by
            have hmap : ∑ e : α', A i e.1 * x e.1 =
                ∑ e ∈ (Finset.univ : Finset α').map emb, A i e * x e := by
              rw [Finset.sum_map]; rfl
            rw [hmap, huniv_map]
            have h2 := Finset.add_sum_erase Finset.univ (fun e => A i e * x e) (Finset.mem_univ e₀)
            rw [he₀, mul_zero, zero_add] at h2
            exact h2
          rw [h1]; exact hxP.2.2.2 i)
      let Z : Finset α := Z'.map emb
      refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.card_map, hZ'bas.1, hrk_eq]
      · rw [RankMatroid.isIndep_iff_rk_eq_card]
        have h1 := (M'.isIndep_iff_rk_eq_card Z').mp hZ'bas.2
        simpa [Z, M', RankMatroid.delete, emb] using h1
      · intro i
        simpa [Z, emb, Finset.sum_map] using hZ'side i
    -- Case 2: Some coordinate x e₀ = 1. Contract e₀ and recurse.
    by_cases hone : ∃ e₀ : α, x e₀ = 1
    · obtain ⟨e₀, he₀⟩ := hone
      have hrk1 : M.rk {e₀} = 1 := by
        have h1 : (1 : ℝ) ≤ (M.rk {e₀} : ℝ) := by
          have := hxP.2.1 {e₀}
          simpa [he₀] using this
        have h2 : M.rk {e₀} ≤ 1 := by simpa using M.rk_le_card {e₀}
        have h1' : 1 ≤ M.rk {e₀} := by exact_mod_cast h1
        omega
      let α' := {e : α // e ≠ e₀}
      let emb : α' ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
      let M' : RankMatroid α' := M.contract e₀ hrk1
      have hcard' : Fintype.card α' + Fintype.card ι < N := by
        have hlt : Fintype.card α' < Fintype.card α := by
          have heq : Fintype.card α' = (Finset.univ.erase e₀).card :=
            Fintype.card_of_subtype (Finset.univ.erase e₀) (fun x => by simp)
          rw [heq]
          exact Finset.card_erase_lt_of_mem (Finset.mem_univ e₀)
        omega
      have huniv_ins : insert e₀ ((Finset.univ : Finset α').map emb) = Finset.univ := by
        ext e
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, iff_true, emb,
          Function.Embedding.coeFn_mk]
        by_cases h : e = e₀
        · exact Or.inl h
        · exact Or.inr ⟨⟨e, h⟩, rfl⟩
      have hnotmem : ∀ S : Finset α', e₀ ∉ S.map emb := by
        intro S hmem
        rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
        exact a.2 ha
      have hrk_pos : ∀ S : Finset α', 1 ≤ M.rk (insert e₀ (S.map emb)) := by
        intro S
        rw [← hrk1]
        exact M.rk_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      have hsum_ins : ∀ (f : α → ℝ) (S : Finset α'),
          ∑ e ∈ insert e₀ (S.map emb), f e = f e₀ + ∑ e ∈ S, f e.1 := by
        intro f S
        rw [Finset.sum_insert (hnotmem S), Finset.sum_map]
        rfl
      obtain ⟨Z', hZ'bas, hZ'side⟩ := ih (Fintype.card α' + Fintype.card ι) hcard' rfl M'
        (fun e => x e.1) (fun e => hxP.1 e.1)
        (fun S => by
          have h1 := hxP.2.1 (insert e₀ (S.map emb))
          rw [hsum_ins x S, he₀] at h1
          have hge1 := hrk_pos S
          have hcast : ((M'.rk S : ℕ) : ℝ) = (M.rk (insert e₀ (S.map emb)) : ℝ) - 1 := by
            simp only [M', RankMatroid.contract, emb]
            rw [Nat.cast_sub hge1, Nat.cast_one]
          rw [hcast]
          linarith)
        (by
          have h1 := hxP.2.2.1
          rw [← huniv_ins, hsum_ins x Finset.univ, he₀] at h1
          rw [huniv_ins] at h1
          have hge1 := hrk_pos Finset.univ
          have hcast : ((M'.rk Finset.univ : ℕ) : ℝ) = (M.rk Finset.univ : ℝ) - 1 := by
            simp only [M', RankMatroid.contract, emb, huniv_ins]
            rw [Nat.cast_sub (by rwa [huniv_ins] at hge1), Nat.cast_one]
          rw [hcast]
          linarith)
        (fun i e => A i e.1) (fun i => u i - A i e₀) Δ
        (fun i e => hA0 i e.1) hΔ0 (fun e => hcol e.1)
        (fun i => by
          have h1 := hxP.2.2.2 i
          rw [← huniv_ins, hsum_ins (fun e => A i e * x e) Finset.univ, he₀, mul_one] at h1
          linarith)
      let Z : Finset α := insert e₀ (Z'.map emb)
      refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
      · have hge1 : 1 ≤ M.rk Finset.univ := by
          rw [← hrk1]; exact M.rk_mono (Finset.subset_univ _)
        have hM'univ : M'.rk Finset.univ = M.rk Finset.univ - 1 := by
          simp only [M', RankMatroid.contract, emb, huniv_ins]
        rw [Finset.card_insert_of_notMem (hnotmem Z'), Finset.card_map, hZ'bas.1, hM'univ]
        omega
      · rw [RankMatroid.isIndep_iff_rk_eq_card]
        have h1 : M.rk Z - 1 = Z'.card := (M'.isIndep_iff_rk_eq_card Z').mp hZ'bas.2
        have hge1 : 1 ≤ M.rk Z := hrk_pos Z'
        rw [Finset.card_insert_of_notMem (hnotmem Z'), Finset.card_map]
        omega
      · intro i
        rw [hsum_ins (A i) Z']
        have := hZ'side i
        linarith
    -- Case 3: Every coordinate is strictly fractional: 0 < x e < 1.
    have hfrac : ∀ e : α, 0 < x e ∧ x e < 1 := by
      intro e
      have hge0 : 0 ≤ x e := hxP.1 e
      have hle1 : x e ≤ 1 := (hPsub hxP e (Set.mem_univ e)).2
      have hne0 : x e ≠ 0 := fun h => hzero ⟨e, h⟩
      have hne1 : x e ≠ 1 := fun h => hone ⟨e, h⟩
      exact ⟨lt_of_le_of_ne hge0 (Ne.symm hne0), lt_of_le_of_ne hle1 hne1⟩
    let Tight : Finset α → Prop := fun S => ∑ e ∈ S, x e = (M.rk S : ℝ)
    have hTight_empty : Tight ∅ := by simp [Tight, M.rk_empty]
    have hTight_univ : Tight Finset.univ := hxP.2.2.1
    have hTight_uncross : ∀ S T : Finset α, Tight S → Tight T → Tight (S ∪ T) ∧ Tight (S ∩ T) := by
      intro S T hS hT
      have hsum : (∑ e ∈ S ∪ T, x e) + (∑ e ∈ S ∩ T, x e) = (∑ e ∈ S, x e) + (∑ e ∈ T, x e) :=
        Finset.sum_union_inter
      have h1 := hxP.2.1 (S ∪ T)
      have h2 := hxP.2.1 (S ∩ T)
      have hsub : (M.rk (S ∪ T) : ℝ) + (M.rk (S ∩ T) : ℝ) ≤ (M.rk S : ℝ) + (M.rk T : ℝ) := by
        exact_mod_cast M.rk_submod S T
      exact ⟨by linarith, by linarith⟩
    obtain ⟨p, C, hCTight, hC0, hCp, hCss, hCsplit⟩ :=
      exists_tight_chain_partition Tight hTight_empty hTight_univ
        (fun S T hS hT => (hTight_uncross S T hS hT).1)
        (fun S T hS hT => (hTight_uncross S T hS hT).2)
    let D : Fin p → Finset α := fun j => C ⟨j.1 + 1, by omega⟩ \ C ⟨j.1, by omega⟩
    have hCmono : ∀ {a b : Fin (p + 1)}, a.1 ≤ b.1 → C a ⊆ C b := by
      intro a b hab
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hab
      induction k generalizing b with
      | zero =>
        have : a = b := Fin.ext (by omega)
        subst this; exact Subset.rfl
      | succ k ih =>
        have hlt : a.1 + k < p := by omega
        have h1 : C a ⊆ C ⟨a.1 + k, by omega⟩ := ih (b := ⟨a.1 + k, by omega⟩) (by dsimp; omega) rfl
        have h2 : C ⟨a.1 + k, by omega⟩ ⊆ C ⟨a.1 + k + 1, by omega⟩ :=
          (hCss ⟨a.1 + k, hlt⟩).subset
        have hb : b = ⟨a.1 + k + 1, by omega⟩ := Fin.ext (by omega)
        rw [hb]
        exact Subset.trans h1 h2
    have hDdisj : Pairwise (fun j₁ j₂ : Fin p => Disjoint (D j₁) (D j₂)) := by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have h1 : e ∈ C ⟨j₁.1 + 1, by omega⟩ := (Finset.mem_sdiff.mp he1).1
        have hsub : C ⟨j₁.1 + 1, by omega⟩ ⊆ C ⟨j₂.1, by omega⟩ := hCmono (by dsimp; omega)
        exact (Finset.mem_sdiff.mp he2).2 (hsub h1)
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have h2 : e ∈ C ⟨j₂.1 + 1, by omega⟩ := (Finset.mem_sdiff.mp he2).1
        have hsub : C ⟨j₂.1 + 1, by omega⟩ ⊆ C ⟨j₁.1, by omega⟩ := hCmono (by dsimp; omega)
        exact (Finset.mem_sdiff.mp he1).2 (hsub h2)
    have hDcover : ∀ e : α, ∃ j : Fin p, e ∈ D j := by
      intro e
      let ks : Finset (Fin (p + 1)) := Finset.univ.filter (fun k => e ∈ C k)
      have hkne : ks.Nonempty := ⟨⟨p, Nat.lt_succ_self p⟩, by simp [ks, hCp]⟩
      let kmin := ks.min' hkne
      have hkmin_mem : e ∈ C kmin := (Finset.mem_filter.mp (Finset.min'_mem ks hkne)).2
      have hkmin_pos : 0 < kmin.1 := by
        by_contra h0
        have hk0 : kmin = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext (by dsimp; omega)
        rw [hk0, hC0] at hkmin_mem
        exact Finset.notMem_empty e hkmin_mem
      refine ⟨⟨kmin.1 - 1, by omega⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · convert hkmin_mem using 2
        exact Fin.ext (by dsimp; omega)
      · intro hprev
        have hprev_ks : (⟨kmin.1 - 1, by omega⟩ : Fin (p + 1)) ∈ ks := by
          simp [ks, hprev]
        have hle := Finset.min'_le ks ⟨kmin.1 - 1, by omega⟩ hprev_ks
        have : kmin.1 ≤ kmin.1 - 1 := hle
        omega
    -- Every block D j has card ≥ 2, hence 2 * p ≤ |α|.
    have hDcard2 : ∀ j : Fin p, 2 ≤ (D j).card := by
      intro j
      have hss := hCss j
      have hne : (D j).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hss.not_subset h)
      by_contra hlt
      have hcard1 : (D j).card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨e₀, he₀eq⟩ := Finset.card_eq_one.mp hcard1
      have hsumD : ∑ e ∈ D j, x e =
          (M.rk (C ⟨j.1 + 1, by omega⟩) : ℝ) - (M.rk (C ⟨j.1, by omega⟩) : ℝ) := by
        have h1 := Finset.sum_sdiff hss.subset (f := x)
        have ht1 := hCTight ⟨j.1, by omega⟩
        have ht2 := hCTight ⟨j.1 + 1, by omega⟩
        linarith
      rw [he₀eq, Finset.sum_singleton] at hsumD
      have hrk_le : M.rk (C ⟨j.1, by omega⟩) ≤ M.rk (C ⟨j.1 + 1, by omega⟩) :=
        M.rk_mono hss.subset
      have hdiff : x e₀ = ((M.rk (C ⟨j.1 + 1, by omega⟩) - M.rk (C ⟨j.1, by omega⟩) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hrk_le]; exact hsumD
      have hfrac0 := hfrac e₀
      rcases Nat.eq_zero_or_pos (M.rk (C ⟨j.1 + 1, by omega⟩) - M.rk (C ⟨j.1, by omega⟩)) with h0 | hpos
      · rw [h0, Nat.cast_zero] at hdiff; linarith
      · have hge1 : (1 : ℝ) ≤ ((M.rk (C ⟨j.1 + 1, by omega⟩) - M.rk (C ⟨j.1, by omega⟩) : ℕ) : ℝ) := by
          exact_mod_cast hpos
        linarith
    have h2p_le : 2 * p ≤ Fintype.card α := by
      have huniv_eq : (Finset.univ : Finset α) = Finset.univ.biUnion D := by
        ext e
        simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, true_iff]
        exact hDcover e
      have hcard_eq : Fintype.card α = ∑ j : Fin p, (D j).card := by
        calc Fintype.card α = (Finset.univ : Finset α).card := rfl
          _ = (Finset.univ.biUnion D).card := by rw [huniv_eq]
          _ = ∑ j : Fin p, (D j).card := Finset.card_biUnion (fun a _ b _ h => hDdisj h)
      rw [hcard_eq]
      calc 2 * p = ∑ _j : Fin p, 2 := by simp [mul_comm]
        _ ≤ ∑ j : Fin p, (D j).card := Finset.sum_le_sum fun j _ => hDcard2 j
    -- Define the tight rows and the linear map Φ : (α → ℝ) → (Fin p → ℝ) × (TightRows → ℝ).
    let TightRows : Finset ι := Finset.univ.filter (fun i => ∑ e : α, A i e * x e = u i)
    let Φ : (α → ℝ) →ₗ[ℝ] (Fin p → ℝ) × (↥TightRows → ℝ) :=
      { toFun := fun d => (fun j => ∑ e ∈ D j, d e, fun i => ∑ e : α, A i.1 e * d e)
        map_add' := fun d₁ d₂ => by
          ext j
          · simp [Finset.sum_add_distrib]
          · simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c d => by
          ext j
          · simp [Finset.mul_sum]
          · simp [Finset.mul_sum, mul_left_comm] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      have hdD : ∀ j : Fin p, ∑ e ∈ D j, d e = 0 := fun j =>
        congrFun (congrArg Prod.fst hd) j
      have hdR : ∀ i : ↥TightRows, ∑ e : α, A i.1 e * d e = 0 := fun i =>
        congrFun (congrArg Prod.snd hd) i
      -- Every tight set S has ∑ e ∈ S, d e = 0 because S is a disjoint union of blocks D j.
      have hdTight : ∀ S : Finset α, Tight S → ∑ e ∈ S, d e = 0 := by
        intro S hS
        let J : Finset (Fin p) := Finset.univ.filter (fun j : Fin p => D j ⊆ S)
        have hSeq : S = J.biUnion D := by
          ext e
          simp only [J, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heS
            obtain ⟨j, hej⟩ := hDcover e
            refine ⟨j, ?_, hej⟩
            rcases hCsplit S hS j with hsub | hdisj
            · exact hsub
            · exact absurd heS (Finset.disjoint_left.mp hdisj hej)
          · rintro ⟨j, hsub, hej⟩
            exact hsub hej
        rw [hSeq, Finset.sum_biUnion (fun a _ b _ h => hDdisj h)]
        simp [hdD]
      -- Pick ε > 0 small enough so x ± ε • d ∈ P.
      obtain ⟨ε₁, hε₁, hbd₁⟩ := exists_pos_mul_le_of_finite d x (fun e => (hfrac e).1)
      let NonTightSets := Finset.univ.filter (fun S : Finset α => ¬ Tight S)
      obtain ⟨ε₂, hε₂, hbd₂⟩ := exists_pos_mul_le_of_finite
        (fun S : ↥NonTightSets => ∑ e ∈ S.1, d e)
        (fun S : ↥NonTightSets => (M.rk S.1 : ℝ) - ∑ e ∈ S.1, x e)
        (fun S => by
          have hle := hxP.2.1 S.1
          have hne : ∑ e ∈ S.1, x e ≠ (M.rk S.1 : ℝ) := (Finset.mem_filter.mp S.2).2
          linarith [lt_of_le_of_ne hle hne])
      let NonTightRows := Finset.univ.filter (fun i : ι => i ∉ TightRows)
      obtain ⟨ε₃, hε₃, hbd₃⟩ := exists_pos_mul_le_of_finite
        (fun i : ↥NonTightRows => ∑ e : α, A i.1 e * d e)
        (fun i : ↥NonTightRows => u i.1 - ∑ e : α, A i.1 e * x e)
        (fun i => by
          have hle := hxP.2.2.2 i.1
          have hne : ∑ e : α, A i.1 e * x e ≠ u i.1 := by
            have := (Finset.mem_filter.mp i.2).2
            simpa [TightRows] using this
          linarith [lt_of_le_of_ne hle hne])
      let ε := min ε₁ (min ε₂ ε₃)
      have hεpos : 0 < ε := lt_min hε₁ (lt_min hε₂ hε₃)
      have hε1 : ε ≤ ε₁ := min_le_left _ _
      have hε2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε3 : ε ≤ ε₃ := le_trans (min_le_right _ _) (min_le_right _ _)
      have hpert : ∀ s : ℝ, |s| = 1 → (x + (s * ε) • d) ∈ P := by
        intro s hs
        have hse_abs : |s * ε| = ε := by rw [abs_mul, hs, one_mul, abs_of_pos hεpos]
        refine ⟨fun e => ?_, fun S => ?_, ?_, fun i => ?_⟩
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : |(s * ε) * d e| ≤ x e := by
            rw [abs_mul, hse_abs]
            exact le_trans (mul_le_mul_of_nonneg_right hε1 (abs_nonneg _)) (hbd₁ e)
          linarith [(abs_le.mp h1).1]
        · have hsum : ∑ e ∈ S, (x + (s * ε) • d) e = (∑ e ∈ S, x e) + (s * ε) * (∑ e ∈ S, d e) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsum]
          by_cases hTS : Tight S
          · rw [hdTight S hTS, mul_zero, add_zero]
            exact hxP.2.1 S
          · have hSmem : S ∈ NonTightSets := by simp [NonTightSets, hTS]
            have h1 : |(s * ε) * ∑ e ∈ S, d e| ≤ (M.rk S : ℝ) - ∑ e ∈ S, x e := by
              rw [abs_mul, hse_abs]
              exact le_trans (mul_le_mul_of_nonneg_right hε2 (abs_nonneg _)) (hbd₂ ⟨S, hSmem⟩)
            linarith [(abs_le.mp h1).2]
        · have hsum : ∑ e : α, (x + (s * ε) • d) e = (∑ e : α, x e) + (s * ε) * (∑ e : α, d e) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsum, hdTight Finset.univ hTight_univ, mul_zero, add_zero]
          exact hxP.2.2.1
        · have hsum : ∑ e : α, A i e * (x + (s * ε) • d) e =
              (∑ e : α, A i e * x e) + (s * ε) * (∑ e : α, A i e * d e) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by ring
          rw [hsum]
          by_cases hTi : i ∈ TightRows
          · rw [hdR ⟨i, hTi⟩, mul_zero, add_zero]
            exact hxP.2.2.2 i
          · have himem : i ∈ NonTightRows := by simp [NonTightRows, hTi]
            have h1 : |(s * ε) * ∑ e : α, A i e * d e| ≤ u i - ∑ e : α, A i e * x e := by
              rw [abs_mul, hse_abs]
              exact le_trans (mul_le_mul_of_nonneg_right hε3 (abs_nonneg _)) (hbd₃ ⟨i, himem⟩)
            linarith [(abs_le.mp h1).2]
      have hplus : (x + ε • d) ∈ P := by
        simpa [one_mul] using hpert 1 (by norm_num)
      have hminus : (x - ε • d) ∈ P := by
        have := hpert (-1) (by norm_num)
        convert this using 1
        funext e
        simp [sub_eq_add_neg]
      have hed0 : ε • d = 0 := hxExt (ε • d) hplus hminus
      exact (smul_eq_zero.mp hed0).resolve_left (ne_of_gt hεpos)
    -- Dimension count via injectivity of Φ: |α| ≤ p + |TightRows|.
    have hdim : Fintype.card α ≤ p + TightRows.card := by
      have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
      rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
        Fintype.card_fin, Fintype.card_coe] at h1
      exact h1
    have h2R : Fintype.card α ≤ 2 * TightRows.card := by omega
    have hRne : TightRows.Nonempty := by
      rw [← Finset.card_pos]
      omega
    -- Pigeonhole on TightRows: some i₀ ∈ TightRows has ∑ e, A i₀ e ≤ 2 * Δ.
    have hex_row : ∃ i₀ ∈ TightRows, ∑ e : α, A i₀ e ≤ 2 * Δ := by
      by_contra h
      push Not at h
      have hlt : ∑ _i ∈ TightRows, (2 * Δ) < ∑ i ∈ TightRows, ∑ e : α, A i e :=
        Finset.sum_lt_sum_of_nonempty hRne (fun i hi => h i hi)
      have hsum_ub : ∑ i ∈ TightRows, ∑ e : α, A i e ≤ (Fintype.card α : ℝ) * Δ := by
        rw [Finset.sum_comm]
        calc ∑ e : α, ∑ i ∈ TightRows, A i e
            ≤ ∑ e : α, ∑ i : ι, A i e := Finset.sum_le_sum fun e _ =>
                Finset.sum_le_univ_sum_of_nonneg (fun i => hA0 i e)
          _ ≤ ∑ _e : α, Δ := Finset.sum_le_sum fun e _ => hcol e
          _ = (Fintype.card α : ℝ) * Δ := by simp
      have h2R' : (Fintype.card α : ℝ) ≤ (2 * TightRows.card : ℝ) := by exact_mod_cast h2R
      have hsum_lb : ∑ _i ∈ TightRows, (2 * Δ) = (TightRows.card : ℝ) * (2 * Δ) := by simp
      rw [hsum_lb] at hlt
      nlinarith
    obtain ⟨i₀, hi₀_mem, hi₀_sum⟩ := hex_row
    -- Drop constraint i₀ and recurse on ι' := {i : ι // i ≠ i₀}.
    let ι' := {i : ι // i ≠ i₀}
    have hcard' : Fintype.card α + Fintype.card ι' < N := by
      have hlt : Fintype.card ι' < Fintype.card ι := by
        have heq : Fintype.card ι' = (Finset.univ.erase i₀).card :=
          Fintype.card_of_subtype (Finset.univ.erase i₀) (fun x => by simp)
        rw [heq]
        exact Finset.card_erase_lt_of_mem (Finset.mem_univ i₀)
      omega
    have hcol' : ∀ e : α, ∑ i : ι', A i.1 e ≤ Δ := by
      intro e
      have h1 : ∑ i : ι', A i.1 e = ∑ i ∈ Finset.univ.erase i₀, A i e := by
        refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro b hb
          rcases Finset.mem_erase.mp hb with ⟨hne, _⟩
          exact ⟨⟨b, hne⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h1]
      exact le_trans (Finset.sum_le_univ_sum_of_nonneg (fun i => hA0 i e)) (hcol e)
    obtain ⟨Z, hZbas, hZside⟩ := ih (Fintype.card α + Fintype.card ι') hcard' rfl M x
      hxP.1 hxP.2.1 hxP.2.2.1 (fun i e => A i.1 e) (fun i => u i.1) Δ
      (fun i e => hA0 i.1 e) hΔ0 hcol' (fun i => hxP.2.2.2 i.1)
    refine ⟨Z, hZbas, fun i => ?_⟩
    by_cases hi : i = i₀
    · subst hi
      have hui0 : 0 ≤ u i := by
        have hnonneg : 0 ≤ ∑ e : α, A i e * x e :=
          Finset.sum_nonneg fun e _ => mul_nonneg (hA0 i e) (hxP.1 e)
        linarith [hxP.2.2.2 i]
      have hZle : ∑ e ∈ Z, A i e ≤ ∑ e : α, A i e :=
        Finset.sum_le_univ_sum_of_nonneg (fun e => hA0 i e)
      linarith
    · exact hZside ⟨i, hi⟩

/-- **Elementary Matroid Base-Polytope Rounding Lemma (`matroid_base_rounding`, Eq. (5)):**
Given `z : α → ℝ` in the base polytope of a finite rank matroid `M` and nonnegative side
constraints `A z ≤ u` with column sums bounded by `Δ ≥ 0`, there exists a basis `Z` of `M`
satisfying `∑ e ∈ Z, A i e ≤ u i + 2 * Δ` for every constraint `i`. -/
theorem matroid_base_rounding {α : Type u} [Fintype α] [DecidableEq α]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (M : RankMatroid α) (z : α → ℝ)
    (hz0 : ∀ e : α, 0 ≤ z e)
    (hz_rk : ∀ S : Finset α, ∑ e ∈ S, z e ≤ (M.rk S : ℝ))
    (hz_tot : ∑ e : α, z e = (M.rk Finset.univ : ℝ))
    (A : ι → α → ℝ) (u : ι → ℝ) (Δ : ℝ)
    (hA0 : ∀ i e, 0 ≤ A i e)
    (hΔ0 : 0 ≤ Δ)
    (hcol : ∀ e : α, ∑ i : ι, A i e ≤ Δ)
    (hAz : ∀ i : ι, ∑ e : α, A i e * z e ≤ u i) :
    ∃ Z : Finset α, M.IsBasis Z ∧ ∀ i : ι, ∑ e ∈ Z, A i e ≤ u i + 2 * Δ :=
  matroid_base_rounding_aux (Fintype.card α + Fintype.card ι) rfl M z hz0 hz_rk hz_tot
    A u Δ hA0 hΔ0 hcol hAz

end MatroidRounding

/-! ### Part 4: General Matroid Union (`M₁ ∨ M₂`, `M^{(k)}`) & Graphic Matroid Decomposition -/

section MatroidUnion

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace RankMatroid

/-- Adding elements already in the span of `X` does not increase rank. -/
lemma rk_union_eq_of_forall_rk_insert (M : RankMatroid α) {X Y : Finset α}
    (hY : ∀ e ∈ Y, M.rk (insert e X) = M.rk X) :
    M.rk (X ∪ Y) = M.rk X := by
  induction Y using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hs : M.rk (X ∪ s) = M.rk X := ih (fun e he => hY e (Finset.mem_insert_of_mem he))
    have haX : M.rk (insert a X) = M.rk X := hY a (Finset.mem_insert_self a s)
    have hsub := M.rk_submod (insert a X) (X ∪ s)
    have hu : insert a X ∪ (X ∪ s) = X ∪ insert a s := by
      ext e; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hi : X ⊆ insert a X ∩ (X ∪ s) := by
      intro e he
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem he, Finset.mem_union_left _ he⟩
    have hmono1 : M.rk X ≤ M.rk (insert a X ∩ (X ∪ s)) := M.rk_mono hi
    have hmono2 : M.rk X ≤ M.rk (X ∪ insert a s) := M.rk_mono Finset.subset_union_left
    rw [hu, haX, hs] at hsub
    omega

/-- Fundamental-circuit elimination: if `I` is independent, `K ⊆ I`, `x ∈ K`, `y ∉ I`, `y` is
spanned by `K`, and swapping `x` for `y` in `I` fails to be independent, then `y` is still
spanned by `K.erase x`. -/
lemma rk_insert_erase_eq_of_not_swap (M : RankMatroid α) {I K : Finset α} {x y : α}
    (hI : M.IsIndep I) (hKI : K ⊆ I) (hxK : x ∈ K) (hyI : y ∉ I)
    (hyK : M.rk (insert y K) = M.rk K)
    (hnoswap : ¬ M.IsIndep (insert y (I.erase x))) :
    M.rk (insert y (K.erase x)) = M.rk (K.erase x) := by
  have hxI : x ∈ I := hKI hxK
  have hK : M.IsIndep K := M.isIndep_subset hI hKI
  have hKe : M.IsIndep (K.erase x) := M.isIndep_subset hK (Finset.erase_subset x K)
  have hIe : M.IsIndep (I.erase x) := M.isIndep_subset hI (Finset.erase_subset x I)
  have hrkI : M.rk I = I.card := (M.isIndep_iff_rk_eq_card I).mp hI
  have hrkK : M.rk K = K.card := (M.isIndep_iff_rk_eq_card K).mp hK
  have hrkKe : M.rk (K.erase x) = K.card - 1 := by
    rw [(M.isIndep_iff_rk_eq_card _).mp hKe, Finset.card_erase_of_mem hxK]
  have hyIe : y ∉ I.erase x := fun h => hyI (Finset.mem_of_mem_erase h)
  have hcard_swap : (insert y (I.erase x)).card = I.card := by
    rw [Finset.card_insert_of_notMem hyIe, Finset.card_erase_of_mem hxI]
    have := Finset.card_pos.mpr ⟨x, hxI⟩
    omega
  have hrk_swap_lt : M.rk (insert y (I.erase x)) < I.card := by
    have hle := M.rk_le_card (insert y (I.erase x))
    rw [hcard_swap] at hle
    have hne : M.rk (insert y (I.erase x)) ≠ I.card := by
      intro heq
      apply hnoswap
      rw [M.isIndep_iff_rk_eq_card, hcard_swap]
      exact heq
    omega
  have hsub := M.rk_submod (insert y K) (insert y (I.erase x))
  have hu : I ⊆ insert y K ∪ insert y (I.erase x) := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxK)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz⟩))
  have hi : insert y K ∩ insert y (I.erase x) = insert y (K.erase x) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | hzK, h2⟩
      · exact Or.inl rfl
      · rcases h2 with rfl | ⟨hzx, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzx, hzK⟩
    · rintro (rfl | ⟨hzx, hzK⟩)
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr hzK, Or.inr ⟨hzx, hKI hzK⟩⟩
  have hmono_u : M.rk I ≤ M.rk (insert y K ∪ insert y (I.erase x)) := M.rk_mono hu
  have hmono_l : M.rk (K.erase x) ≤ M.rk (insert y (K.erase x)) := M.rk_mono (Finset.subset_insert y _)
  rw [hi, hyK, hrkK] at hsub
  have hKpos : 1 ≤ K.card := Finset.card_pos.mpr ⟨x, hxK⟩
  omega

/-- If `y` is dependent on independent `I` and every element `x ∈ I` swappable with `y` lies in
`A`, then `y` is already spanned by `I ∩ A`. -/
lemma rk_insert_inter_eq_of_forall_swap (M : RankMatroid α) {I A : Finset α} {y : α}
    (hI : M.IsIndep I) (hyI : y ∉ I) (hdep : ¬ M.IsIndep (insert y I))
    (hswap : ∀ x ∈ I, M.IsIndep (insert y (I.erase x)) → x ∈ A) :
    M.rk (insert y (I ∩ A)) = M.rk (I ∩ A) := by
  have hyI_rk : M.rk (insert y I) = M.rk I := by
    have hle1 := M.rk_le_card (insert y I)
    rw [Finset.card_insert_of_notMem hyI] at hle1
    have hne : M.rk (insert y I) ≠ I.card + 1 := by
      intro heq; apply hdep
      rw [M.isIndep_iff_rk_eq_card, Finset.card_insert_of_notMem hyI]; exact heq
    have hge : M.rk I ≤ M.rk (insert y I) := M.rk_mono (Finset.subset_insert y I)
    have hrkI : M.rk I = I.card := (M.isIndep_iff_rk_eq_card I).mp hI
    omega
  have hind : ∀ (n : ℕ) (K : Finset α), (K \ A).card = n →
      I ∩ A ⊆ K → K ⊆ I → M.rk (insert y K) = M.rk K →
      M.rk (insert y (I ∩ A)) = M.rk (I ∩ A) := by
    intro n
    induction n with
    | zero =>
      intro K hcard hsub1 hsub2 hyK
      have hKA : K \ A = ∅ := Finset.card_eq_zero.mp hcard
      have hK_eq : K = I ∩ A := by
        refine Finset.Subset.antisymm ?_ hsub1
        intro z hz
        refine Finset.mem_inter.mpr ⟨hsub2 hz, ?_⟩
        by_contra hzA
        have : z ∈ K \ A := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
        rw [hKA] at this
        exact Finset.notMem_empty z this
      rwa [← hK_eq]
    | succ n ih =>
      intro K hcard hsub1 hsub2 hyK
      have hne : (K \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      rcases Finset.mem_sdiff.mp hx with ⟨hxK, hxA⟩
      have hnoswap : ¬ M.IsIndep (insert y (I.erase x)) := fun h => hxA (hswap x (hsub2 hxK) h)
      have hyKe := M.rk_insert_erase_eq_of_not_swap hI hsub2 hxK hyI hyK hnoswap
      have hsdiff_eq : (K.erase x) \ A = (K \ A).erase x := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : ((K.erase x) \ A).card = n := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hx, hcard]; omega
      have hsub1' : I ∩ A ⊆ K.erase x := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨?_, hsub1 hz⟩
        rintro rfl
        exact hxA (Finset.mem_inter.mp hz).2
      exact ih (K.erase x) hcard' hsub1' (Subset.trans (Finset.erase_subset x K) hsub2) hyKe
  exact hind (I \ A).card I rfl Finset.inter_subset_left Subset.rfl hyI_rk

omit [Fintype α] in
/-- Exact set-difference cardinality identity used for submodularity of the union rank function. -/
lemma card_sdiff_union_add_card_sdiff_inter {S T A B : Finset α}
    (hAS : A ⊆ S) (hBT : B ⊆ T) :
    ((S ∪ T) \ (A ∪ B)).card + ((S ∩ T) \ (A ∩ B)).card = (S \ A).card + (T \ B).card := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset_union hAS hBT)
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter hAS hBT)
  have h3 := Finset.card_sdiff_add_card_eq_card hAS
  have h4 := Finset.card_sdiff_add_card_eq_card hBT
  have h5 := Finset.card_union_add_card_inter S T
  have h6 := Finset.card_union_add_card_inter A B
  omega

/-- Edmonds matroid union rank function: `min_{A ⊆ S} (M₁.rk A + M₂.rk A + |S \ A|)`. -/
def unionRk (M₁ M₂ : RankMatroid α) (S : Finset α) : ℕ :=
  (S.powerset.image (fun A => M₁.rk A + M₂.rk A + (S \ A).card)).min'
    ⟨M₁.rk ∅ + M₂.rk ∅ + (S \ ∅).card,
      Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset S, rfl⟩⟩

lemma unionRk_le (M₁ M₂ : RankMatroid α) {S A : Finset α} (hAS : A ⊆ S) :
    unionRk M₁ M₂ S ≤ M₁.rk A + M₂.rk A + (S \ A).card :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hAS, rfl⟩)

lemma exists_unionRk_eq (M₁ M₂ : RankMatroid α) (S : Finset α) :
    ∃ A ⊆ S, unionRk M₁ M₂ S = M₁.rk A + M₂.rk A + (S \ A).card := by
  have hmem := Finset.min'_mem
    (S.powerset.image (fun A => M₁.rk A + M₂.rk A + (S \ A).card))
    ⟨M₁.rk ∅ + M₂.rk ∅ + (S \ ∅).card,
      Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset S, rfl⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨A, hA, hEq⟩
  exact ⟨A, Finset.mem_powerset.mp hA, hEq.symm⟩

/-- Binary matroid union `M₁ ∨ M₂` as a `RankMatroid`. -/
def union (M₁ M₂ : RankMatroid α) : RankMatroid α where
  rk := unionRk M₁ M₂
  rk_empty := by
    have hle := unionRk_le M₁ M₂ (S := ∅) (A := ∅) Subset.rfl
    simp [M₁.rk_empty, M₂.rk_empty] at hle
    exact hle
  rk_mono S T hST := by
    obtain ⟨B, hBT, hEq⟩ := exists_unionRk_eq M₁ M₂ T
    have hAB : S ∩ B ⊆ S := Finset.inter_subset_left
    have hle := unionRk_le M₁ M₂ hAB
    have hm1 : M₁.rk (S ∩ B) ≤ M₁.rk B := M₁.rk_mono Finset.inter_subset_right
    have hm2 : M₂.rk (S ∩ B) ≤ M₂.rk B := M₂.rk_mono Finset.inter_subset_right
    have hsd : S \ (S ∩ B) ⊆ T \ B := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨heS, heSB⟩
      exact Finset.mem_sdiff.mpr ⟨hST heS, fun heB => heSB (Finset.mem_inter.mpr ⟨heS, heB⟩)⟩
    have hsd_card := Finset.card_le_card hsd
    omega
  rk_le_card S := by
    have hle := unionRk_le M₁ M₂ (S := S) (A := ∅) (Finset.empty_subset S)
    simpa [M₁.rk_empty, M₂.rk_empty] using hle
  rk_submod S T := by
    obtain ⟨A, hAS, hEqS⟩ := exists_unionRk_eq M₁ M₂ S
    obtain ⟨B, hBT, hEqT⟩ := exists_unionRk_eq M₁ M₂ T
    have hU := unionRk_le M₁ M₂ (Finset.union_subset_union hAS hBT)
    have hI := unionRk_le M₁ M₂ (Finset.inter_subset_inter hAS hBT)
    have h1 := M₁.rk_submod A B
    have h2 := M₂.rk_submod A B
    have hsd := card_sdiff_union_add_card_sdiff_inter hAS hBT
    omega

/-- Easy direction of Edmonds' Matroid Union Theorem: any union of disjoint independent sets
inside `S` has total size at most `(M₁.union M₂).rk S`. -/
lemma union_card_le_rk (M₁ M₂ : RankMatroid α) {S I₁ I₂ : Finset α}
    (hdisj : Disjoint I₁ I₂) (hsub : I₁ ∪ I₂ ⊆ S)
    (h1 : M₁.IsIndep I₁) (h2 : M₂.IsIndep I₂) :
    I₁.card + I₂.card ≤ (M₁.union M₂).rk S := by
  obtain ⟨A, hAS, hEq⟩ := exists_unionRk_eq M₁ M₂ S
  change I₁.card + I₂.card ≤ unionRk M₁ M₂ S
  rw [hEq]
  have h1A : (I₁ ∩ A).card ≤ M₁.rk A := by
    have hi : M₁.IsIndep (I₁ ∩ A) := M₁.isIndep_subset h1 Finset.inter_subset_left
    rw [← (M₁.isIndep_iff_rk_eq_card _).mp hi]
    exact M₁.rk_mono Finset.inter_subset_right
  have h2A : (I₂ ∩ A).card ≤ M₂.rk A := by
    have hi : M₂.IsIndep (I₂ ∩ A) := M₂.isIndep_subset h2 Finset.inter_subset_left
    rw [← (M₂.isIndep_iff_rk_eq_card _).mp hi]
    exact M₂.rk_mono Finset.inter_subset_right
  have hsd : (I₁ \ A).card + (I₂ \ A).card ≤ (S \ A).card := by
    have hdisj' : Disjoint (I₁ \ A) (I₂ \ A) :=
      Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hdisj
    rw [← Finset.card_union_of_disjoint hdisj']
    refine Finset.card_le_card ?_
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_sdiff.mp h with ⟨he1, heA⟩
      exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_left _ he1), heA⟩
    · rcases Finset.mem_sdiff.mp h with ⟨he2, heA⟩
      exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_union_right _ he2), heA⟩
  have hc1 := Finset.card_sdiff_add_card_inter I₁ A
  have hc2 := Finset.card_sdiff_add_card_inter I₂ A
  omega

/-- Auxiliary exchange digraph for binary matroid union augmentation. -/
def unionExchAdj (M₁ M₂ : RankMatroid α) (S I₁ I₂ : Finset α) (u w : α) : Prop :=
  (u ∈ I₁ ∧ w ∈ S \ I₁ ∧ M₁.IsIndep (insert w (I₁.erase u))) ∨
  (u ∈ I₂ ∧ w ∈ S \ I₂ ∧ M₂.IsIndep (insert w (I₂.erase u)))

/-- Single-step persistence of exchange-graph edges when swapping `v₀ ∈ I₂` into `I₁` (the 6-line
submodularity miracle!). -/
lemma unionExchAdj_transfer (M₁ M₂ : RankMatroid α) {S I₁ I₂ : Finset α} {v₀ u w : α}
    (hv0_not1 : v₀ ∉ I₁)
    (hv0_aug : M₁.IsIndep (insert v₀ I₁))
    (hu_ne : u ≠ v₀) (hw_ne : w ≠ v₀)
    (hw_notaug : ¬ (w ∉ I₁ ∧ M₁.IsIndep (insert w I₁)))
    (hedge : unionExchAdj M₁ M₂ S I₁ I₂ u w) :
    unionExchAdj M₁ M₂ S (insert v₀ I₁) (I₂.erase v₀) u w := by
  rcases hedge with ⟨hu1, hwS1, hswap1⟩ | ⟨hu2, hwS2, hswap2⟩
  · left
    rcases Finset.mem_sdiff.mp hwS1 with ⟨hwS, hw_not1⟩
    refine ⟨Finset.mem_insert_of_mem hu1, Finset.mem_sdiff.mpr ⟨hwS, ?_⟩, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | h
      · exact hw_ne rfl
      · exact hw_not1 h
    · -- Submodularity on U = insert v₀ (insert w (I₁.erase u)) and V = insert w I₁.
      have hEq_ins : insert w ((insert v₀ I₁).erase u) = insert v₀ (insert w (I₁.erase u)) := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hzu, rfl | hz1⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hzu, hz1⟩)
        · rintro (rfl | rfl | ⟨hzu, hz1⟩)
          · exact Or.inr ⟨hu_ne.symm, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzu, Or.inr hz1⟩
      rw [hEq_ins, M₁.isIndep_iff_rk_eq_card]
      have hw_not_er : w ∉ I₁.erase u := fun h => hw_not1 (Finset.mem_of_mem_erase h)
      have hv0_not_w_er : v₀ ∉ insert w (I₁.erase u) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | h
        · exact hw_ne rfl
        · exact hv0_not1 (Finset.mem_of_mem_erase h)
      have hcard_er : (insert w (I₁.erase u)).card = I₁.card := by
        rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hu1]
        have := Finset.card_pos.mpr ⟨u, hu1⟩
        omega
      have hcardU : (insert v₀ (insert w (I₁.erase u))).card = I₁.card + 1 := by
        rw [Finset.card_insert_of_notMem hv0_not_w_er, hcard_er]
      have hU_le := M₁.rk_le_card (insert v₀ (insert w (I₁.erase u)))
      have hsub := M₁.rk_submod (insert v₀ (insert w (I₁.erase u))) (insert w I₁)
      have hUV_sup : insert v₀ I₁ ⊆ insert v₀ (insert w (I₁.erase u)) ∪ insert w I₁ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hz1)
      have hUV_inter : insert v₀ (insert w (I₁.erase u)) ∩ insert w I₁ = insert w (I₁.erase u) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | rfl | ⟨hzu, hz1⟩, h2⟩
          · rcases h2 with h2 | h2
            · exact absurd h2.symm hw_ne
            · exact absurd h2 hv0_not1
          · exact Or.inl rfl
          · exact Or.inr ⟨hzu, hz1⟩
        · rintro (rfl | ⟨hzu, hz1⟩)
          · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact ⟨Or.inr (Or.inr ⟨hzu, hz1⟩), Or.inr hz1⟩
      have hrk_v0I : M₁.rk (insert v₀ I₁) = I₁.card + 1 := by
        rw [(M₁.isIndep_iff_rk_eq_card _).mp hv0_aug, Finset.card_insert_of_notMem hv0_not1]
      have hrk_union : I₁.card + 1 ≤ M₁.rk (insert v₀ (insert w (I₁.erase u)) ∪ insert w I₁) := by
        rw [← hrk_v0I]; exact M₁.rk_mono hUV_sup
      have hrk_inter : M₁.rk (insert w (I₁.erase u)) = I₁.card := by
        rw [(M₁.isIndep_iff_rk_eq_card _).mp hswap1, hcard_er]
      have hrk_V_le : M₁.rk (insert w I₁) ≤ I₁.card := by
        have hle := M₁.rk_le_card (insert w I₁)
        rw [Finset.card_insert_of_notMem hw_not1] at hle
        have hne : M₁.rk (insert w I₁) ≠ I₁.card + 1 := by
          intro heq
          apply hw_notaug
          refine ⟨hw_not1, ?_⟩
          rw [M₁.isIndep_iff_rk_eq_card, Finset.card_insert_of_notMem hw_not1]
          exact heq
        omega
      rw [hUV_inter, hrk_inter] at hsub
      omega
  · right
    rcases Finset.mem_sdiff.mp hwS2 with ⟨hwS, hw_not2⟩
    refine ⟨Finset.mem_erase.mpr ⟨hu_ne, hu2⟩,
      Finset.mem_sdiff.mpr ⟨hwS, fun h => hw_not2 (Finset.mem_of_mem_erase h)⟩, ?_⟩
    refine M₂.isIndep_subset hswap2 ?_
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hze
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hze).1, Finset.mem_of_mem_erase (Finset.mem_erase.mp hze).2⟩)

/-- No augmenting path exists from a maximum-size disjoint independent pair `(I₁, I₂)` in `S`. -/
lemma union_no_augment_path (M₁ M₂ : RankMatroid α) (S : Finset α) :
    ∀ (m : ℕ) (I₁ I₂ : Finset α),
      Disjoint I₁ I₂ → I₁ ∪ I₂ ⊆ S → M₁.IsIndep I₁ → M₂.IsIndep I₂ →
      (∀ J₁ J₂ : Finset α, Disjoint J₁ J₂ → J₁ ∪ J₂ ⊆ S →
        M₁.IsIndep J₁ → M₂.IsIndep J₂ → J₁.card + J₂.card ≤ I₁.card + I₂.card) →
      ∀ (p : List α) (hpne : p ≠ []), p.length = m + 1 →
        p.IsChain (unionExchAdj M₁ M₂ S I₁ I₂) →
        (∀ v ∈ p, v ∈ S) →
        p.getLast hpne ∈ S \ (I₁ ∪ I₂) →
        ¬ ((p.head hpne ∉ I₁ ∧ M₁.IsIndep (insert (p.head hpne) I₁)) ∨
           (p.head hpne ∉ I₂ ∧ M₂.IsIndep (insert (p.head hpne) I₂))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro I₁ I₂ hdisj hsub h1 h2 hmax p hpne hlen hchain hpS hlast haug
    cases p with
    | nil => exact hpne rfl
    | cons v₀ rest =>
      cases rest with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hlast haug
        rcases Finset.mem_sdiff.mp hlast with ⟨hv0S, hv0_not12⟩
        have hv0_not1 : v₀ ∉ I₁ := fun h => hv0_not12 (Finset.mem_union_left _ h)
        have hv0_not2 : v₀ ∉ I₂ := fun h => hv0_not12 (Finset.mem_union_right _ h)
        rcases haug with ⟨_, haug1⟩ | ⟨_, haug2⟩
        · have hle := hmax (insert v₀ I₁) I₂
            (Finset.disjoint_insert_left.mpr ⟨hv0_not2, hdisj⟩)
            (Finset.union_subset (Finset.insert_subset hv0S (Subset.trans Finset.subset_union_left hsub))
              (Subset.trans Finset.subset_union_right hsub))
            haug1 h2
          rw [Finset.card_insert_of_notMem hv0_not1] at hle
          omega
        · have hle := hmax I₁ (insert v₀ I₂)
            (Finset.disjoint_insert_right.mpr ⟨hv0_not1, hdisj⟩)
            (Finset.union_subset (Subset.trans Finset.subset_union_left hsub)
              (Finset.insert_subset hv0S (Subset.trans Finset.subset_union_right hsub)))
            h1 haug2
          rw [Finset.card_insert_of_notMem hv0_not2] at hle
          omega
      | cons v₁ tl =>
        have hstep : unionExchAdj M₁ M₂ S I₁ I₂ v₀ v₁ := (List.isChain_cons_cons.mp hchain).1
        have htail_chain : (v₁ :: tl).IsChain (unionExchAdj M₁ M₂ S I₁ I₂) :=
          (List.isChain_cons_cons.mp hchain).2
        have htail_len : (v₁ :: tl).length = m := by simp at hlen; omega
        have hm1 : 1 ≤ m := by simp only [List.length_cons] at htail_len; omega
        have htail_last : (v₁ :: tl).getLast (by simp) ∈ S \ (I₁ ∪ I₂) := by
          simpa [List.getLast_cons] using hlast
        have htail_S : ∀ v ∈ v₁ :: tl, v ∈ S := fun v hv => hpS v (List.mem_cons_of_mem v₀ hv)
        -- Every vertex in the suffix v₁ :: tl is non-augmentable in (I₁, I₂) by IH on shorter tails.
        have htail_notaug : ∀ v ∈ v₁ :: tl,
            ¬ ((v ∉ I₁ ∧ M₁.IsIndep (insert v I₁)) ∨ (v ∉ I₂ ∧ M₂.IsIndep (insert v I₂))) := by
          intro v hv
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
          let suf := (v₁ :: tl).drop k
          have hsuf_ne : suf ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_drop]; omega)
          have hsuf_len : suf.length = (m - 1 - k) + 1 := by
            rw [List.length_drop]; omega
          have hsuf_head : suf.head hsuf_ne = (v₁ :: tl)[k] := by
            rw [List.head_eq_getElem_zero]
            simp only [suf, List.getElem_drop, add_zero]
          have hsuf_last : suf.getLast hsuf_ne ∈ S \ (I₁ ∪ I₂) := by
            have hgl : suf.getLast hsuf_ne = (v₁ :: tl).getLast (by simp) := by
              rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
              simp only [suf, List.length_drop, List.getElem_drop]
              congr 1; omega
            rw [hgl]; exact htail_last
          have := ih (m - 1 - k) (by omega) I₁ I₂ hdisj hsub h1 h2 hmax suf hsuf_ne hsuf_len
            (htail_chain.drop k) (fun w hw => htail_S w (List.mem_of_mem_drop hw)) hsuf_last
          rwa [hsuf_head] at this
        have hv0_not_tail : v₀ ∉ v₁ :: tl := fun hmem => htail_notaug v₀ hmem haug
        simp only [List.head_cons] at haug
        -- Helper to transfer a chain under a vertex swap.
        have hchain_transfer : ∀ {R : α → α → Prop} {l : List α},
            l.IsChain (unionExchAdj M₁ M₂ S I₁ I₂) →
            (∀ u w, u ∈ l → w ∈ l → unionExchAdj M₁ M₂ S I₁ I₂ u w → R u w) →
            l.IsChain R := by
          intro R l
          induction l with
          | nil => intro _ _; exact List.isChain_nil
          | cons a bs ih_l =>
            intro hch htr
            cases bs with
            | nil => exact List.isChain_singleton _
            | cons b cs =>
              rw [List.isChain_cons_cons] at hch ⊢
              exact ⟨htr a b (by simp) (by simp) hch.1,
                ih_l hch.2 (fun u w hu hw => htr u w (List.mem_cons_of_mem a hu) (List.mem_cons_of_mem a hw))⟩
        rcases haug with ⟨hv0_not1, hv0_aug1⟩ | ⟨hv0_not2, hv0_aug2⟩
        · -- v₀ is M₁-augmentable, so edge v₀ → v₁ must be an M₂-swap (v₀ ∈ I₂).
          have hstep2 : v₀ ∈ I₂ ∧ v₁ ∈ S \ I₂ ∧ M₂.IsIndep (insert v₁ (I₂.erase v₀)) :=
            hstep.resolve_left (fun h => hv0_not1 h.1)
          rcases hstep2 with ⟨hv0_in2, hv1_S2, hv1_aug2'⟩
          let I₁' := insert v₀ I₁
          let I₂' := I₂.erase v₀
          have hdisj' : Disjoint I₁' I₂' :=
            Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase v₀ I₂,
              Finset.disjoint_of_subset_right (Finset.erase_subset v₀ I₂) hdisj⟩
          have hunion_eq : I₁' ∪ I₂' = I₁ ∪ I₂ := by
            ext z
            simp only [I₁', I₂', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ((rfl | hz1) | ⟨_, hz2⟩)
              · exact Or.inr hv0_in2
              · exact Or.inl hz1
              · exact Or.inr hz2
            · rintro (hz1 | hz2)
              · exact Or.inl (Or.inr hz1)
              · by_cases hzv : z = v₀
                · exact Or.inl (Or.inl hzv)
                · exact Or.inr ⟨hzv, hz2⟩
          have hcard_eq : I₁'.card + I₂'.card = I₁.card + I₂.card := by
            dsimp only [I₁', I₂']
            rw [Finset.card_insert_of_notMem hv0_not1, Finset.card_erase_of_mem hv0_in2]
            have := Finset.card_pos.mpr ⟨v₀, hv0_in2⟩
            omega
          have hchain' : (v₁ :: tl).IsChain (unionExchAdj M₁ M₂ S I₁' I₂') := by
            refine hchain_transfer htail_chain fun u w hu hw hed => ?_
            exact unionExchAdj_transfer M₁ M₂ hv0_not1 hv0_aug1
              (fun h => hv0_not_tail (h ▸ hu)) (fun h => hv0_not_tail (h ▸ hw))
              (fun h => htail_notaug w hw (Or.inl h)) hed
          have hv1_not2' : v₁ ∉ I₂' := fun h =>
            (Finset.mem_sdiff.mp hv1_S2).2 (Finset.mem_of_mem_erase h)
          exact ih (m - 1) (by omega) I₁' I₂' hdisj' (hunion_eq ▸ hsub) hv0_aug1
            (M₂.isIndep_subset h2 (Finset.erase_subset v₀ I₂))
            (fun J₁ J₂ hd hs j1 j2 => hcard_eq ▸ hmax J₁ J₂ hd hs j1 j2)
            (v₁ :: tl) (by simp) (by omega) hchain' htail_S (hunion_eq ▸ htail_last)
            (Or.inr ⟨hv1_not2', hv1_aug2'⟩)
        · -- Symmetric case: v₀ is M₂-augmentable, so v₀ ∈ I₁ and edge v₀ → v₁ is an M₁-swap.
          have hstep1 : v₀ ∈ I₁ ∧ v₁ ∈ S \ I₁ ∧ M₁.IsIndep (insert v₁ (I₁.erase v₀)) :=
            hstep.resolve_right (fun h => hv0_not2 h.1)
          rcases hstep1 with ⟨hv0_in1, hv1_S1, hv1_aug1'⟩
          let I₁' := I₁.erase v₀
          let I₂' := insert v₀ I₂
          have hdisj' : Disjoint I₁' I₂' :=
            Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase v₀ I₁,
              Finset.disjoint_of_subset_left (Finset.erase_subset v₀ I₁) hdisj⟩
          have hunion_eq : I₁' ∪ I₂' = I₁ ∪ I₂ := by
            ext z
            simp only [I₁', I₂', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (⟨_, hz1⟩ | (rfl | hz2))
              · exact Or.inl hz1
              · exact Or.inl hv0_in1
              · exact Or.inr hz2
            · rintro (hz1 | hz2)
              · by_cases hzv : z = v₀
                · exact Or.inr (Or.inl hzv)
                · exact Or.inl ⟨hzv, hz1⟩
              · exact Or.inr (Or.inr hz2)
          have hcard_eq : I₁'.card + I₂'.card = I₁.card + I₂.card := by
            dsimp only [I₁', I₂']
            rw [Finset.card_erase_of_mem hv0_in1, Finset.card_insert_of_notMem hv0_not2]
            have := Finset.card_pos.mpr ⟨v₀, hv0_in1⟩
            omega
          have hchain' : (v₁ :: tl).IsChain (unionExchAdj M₁ M₂ S I₁' I₂') := by
            refine hchain_transfer htail_chain fun u w hu hw hed => ?_
            have hed_sym : unionExchAdj M₂ M₁ S I₂ I₁ u w := hed.symm
            have htr := unionExchAdj_transfer M₂ M₁ hv0_not2 hv0_aug2
              (fun h => hv0_not_tail (h ▸ hu)) (fun h => hv0_not_tail (h ▸ hw))
              (fun h => htail_notaug w hw (Or.inr h)) hed_sym
            exact htr.symm
          have hv1_not1' : v₁ ∉ I₁' := fun h =>
            (Finset.mem_sdiff.mp hv1_S1).2 (Finset.mem_of_mem_erase h)
          exact ih (m - 1) (by omega) I₁' I₂' hdisj' (hunion_eq ▸ hsub)
            (M₁.isIndep_subset h1 (Finset.erase_subset v₀ I₁)) hv0_aug2
            (fun J₁ J₂ hd hs j1 j2 => hcard_eq ▸ hmax J₁ J₂ hd hs j1 j2)
            (v₁ :: tl) (by simp) (by omega) hchain' htail_S (hunion_eq ▸ htail_last)
            (Or.inl ⟨hv1_not1', hv1_aug1'⟩)

/-- **Edmonds' Binary Matroid Union Theorem:** For every `S`, `(M₁.union M₂).rk S` is attained by
a disjoint pair `(I₁, I₂)` of independent sets inside `S`. -/
theorem exists_union_decomp_of_rk (M₁ M₂ : RankMatroid α) (S : Finset α) :
    ∃ I₁ I₂ : Finset α, Disjoint I₁ I₂ ∧ I₁ ∪ I₂ ⊆ S ∧
      M₁.IsIndep I₁ ∧ M₂.IsIndep I₂ ∧ I₁.card + I₂.card = (M₁.union M₂).rk S := by
  classical
  let valid : Finset (Finset α × Finset α) :=
    (S.powerset ×ˢ S.powerset).filter (fun p =>
      Disjoint p.1 p.2 ∧ M₁.IsIndep p.1 ∧ M₂.IsIndep p.2)
  have hne : valid.Nonempty := ⟨(∅, ∅), by
    simp [valid, M₁.isIndep_empty, M₂.isIndep_empty]⟩
  obtain ⟨⟨I₁, I₂⟩, hmem, hmax_val⟩ :=
    Finset.exists_max_image valid (fun p => p.1.card + p.2.card) hne
  rcases Finset.mem_filter.mp hmem with ⟨hpow, hdisj, h1, h2⟩
  rcases Finset.mem_product.mp hpow with ⟨h1S, h2S⟩
  have hsub : I₁ ∪ I₂ ⊆ S :=
    Finset.union_subset (Finset.mem_powerset.mp h1S) (Finset.mem_powerset.mp h2S)
  have hmax : ∀ J₁ J₂ : Finset α, Disjoint J₁ J₂ → J₁ ∪ J₂ ⊆ S →
      M₁.IsIndep J₁ → M₂.IsIndep J₂ → J₁.card + J₂.card ≤ I₁.card + I₂.card := by
    intro J₁ J₂ hd hs j1 j2
    have hm : (J₁, J₂) ∈ valid := by
      simp only [valid, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
      exact ⟨⟨Subset.trans Finset.subset_union_left hs,
        Subset.trans Finset.subset_union_right hs⟩, hd, j1, j2⟩
    exact hmax_val (J₁, J₂) hm
  refine ⟨I₁, I₂, hdisj, hsub, h1, h2, le_antisymm (union_card_le_rk M₁ M₂ hdisj hsub h1 h2) ?_⟩
  -- Define A := elements of S that can reach S \ (I₁ ∪ I₂) in unionExchAdj.
  let canReach (u : α) : Prop :=
    ∃ (p : List α) (hpne : p ≠ []),
      p.IsChain (unionExchAdj M₁ M₂ S I₁ I₂) ∧ (∀ v ∈ p, v ∈ S) ∧
      p.head hpne = u ∧ p.getLast hpne ∈ S \ (I₁ ∪ I₂)
  let A : Finset α := S.filter canReach
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hFsubA : S \ (I₁ ∪ I₂) ⊆ A := by
    intro f hf
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf).1, [f], by simp,
      List.isChain_singleton _, fun v hv => by
        simp only [List.mem_singleton] at hv
        exact hv ▸ (Finset.mem_sdiff.mp hf).1,
      rfl, by simpa using hf⟩
  have hnoaug_A : ∀ y ∈ A,
      ¬ ((y ∉ I₁ ∧ M₁.IsIndep (insert y I₁)) ∨ (y ∉ I₂ ∧ M₂.IsIndep (insert y I₂))) := by
    intro y hy
    obtain ⟨p, hpne, hch, hpS, hhd, hgl⟩ := (Finset.mem_filter.mp hy).2
    have hpos : 1 ≤ p.length := List.length_pos_of_ne_nil hpne
    have hno := union_no_augment_path M₁ M₂ S (p.length - 1) I₁ I₂ hdisj hsub h1 h2 hmax
      p hpne (by omega) hch hpS hgl
    rwa [hhd] at hno
  have hrk1A : M₁.rk A ≤ (I₁ ∩ A).card := by
    have hunion : (I₁ ∩ A) ∪ (A \ I₁) = A := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hspan : ∀ y ∈ A \ I₁, M₁.rk (insert y (I₁ ∩ A)) = M₁.rk (I₁ ∩ A) := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyA, hy1⟩
      have hydep : ¬ M₁.IsIndep (insert y I₁) := fun hi => hnoaug_A y hyA (Or.inl ⟨hy1, hi⟩)
      refine M₁.rk_insert_inter_eq_of_forall_swap h1 hy1 hydep fun x hx1 hswap => ?_
      have hxS : x ∈ S := hsub (Finset.mem_union_left _ hx1)
      have hyS : y ∈ S := hAS hyA
      obtain ⟨p, hpne, hch, hpS, hhd, hgl⟩ := (Finset.mem_filter.mp hyA).2
      refine Finset.mem_filter.mpr ⟨hxS, x :: p, by simp, ?_, ?_, rfl, ?_⟩
      · cases hp_eq : p with
        | nil => exact absurd hp_eq hpne
        | cons b tl =>
          rw [List.isChain_cons_cons]
          have hby : b = y := by simpa [hp_eq] using hhd
          subst hby
          refine ⟨Or.inl ⟨hx1, Finset.mem_sdiff.mpr ⟨hyS, hy1⟩, hswap⟩, hp_eq ▸ hch⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact hxS
        · exact hpS v hvp
      · simpa [List.getLast_cons hpne] using hgl
    have hrk_eq := M₁.rk_union_eq_of_forall_rk_insert hspan
    rw [hunion] at hrk_eq
    rw [hrk_eq]
    exact M₁.rk_le_card (I₁ ∩ A)
  have hrk2A : M₂.rk A ≤ (I₂ ∩ A).card := by
    have hunion : (I₂ ∩ A) ∪ (A \ I₂) = A := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hspan : ∀ y ∈ A \ I₂, M₂.rk (insert y (I₂ ∩ A)) = M₂.rk (I₂ ∩ A) := by
      intro y hy
      rcases Finset.mem_sdiff.mp hy with ⟨hyA, hy2⟩
      have hydep : ¬ M₂.IsIndep (insert y I₂) := fun hi => hnoaug_A y hyA (Or.inr ⟨hy2, hi⟩)
      refine M₂.rk_insert_inter_eq_of_forall_swap h2 hy2 hydep fun x hx2 hswap => ?_
      have hxS : x ∈ S := hsub (Finset.mem_union_right _ hx2)
      have hyS : y ∈ S := hAS hyA
      obtain ⟨p, hpne, hch, hpS, hhd, hgl⟩ := (Finset.mem_filter.mp hyA).2
      refine Finset.mem_filter.mpr ⟨hxS, x :: p, by simp, ?_, ?_, rfl, ?_⟩
      · cases hp_eq : p with
        | nil => exact absurd hp_eq hpne
        | cons b tl =>
          rw [List.isChain_cons_cons]
          have hby : b = y := by simpa [hp_eq] using hhd
          subst hby
          refine ⟨Or.inr ⟨hx2, Finset.mem_sdiff.mpr ⟨hyS, hy2⟩, hswap⟩, hp_eq ▸ hch⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvp
        · exact hxS
        · exact hpS v hvp
      · simpa [List.getLast_cons hpne] using hgl
    have hrk_eq := M₂.rk_union_eq_of_forall_rk_insert hspan
    rw [hunion] at hrk_eq
    rw [hrk_eq]
    exact M₂.rk_le_card (I₂ ∩ A)
  have hsd_le : (S \ A).card ≤ (I₁ \ A).card + (I₂ \ A).card := by
    have hsub_sd : S \ A ⊆ (I₁ \ A) ∪ (I₂ \ A) := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzA⟩
      have hz12 : z ∈ I₁ ∪ I₂ := by
        by_contra hnot
        exact hzA (hFsubA (Finset.mem_sdiff.mpr ⟨hzS, hnot⟩))
      rcases Finset.mem_union.mp hz12 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hzA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hzA⟩)
    exact le_trans (Finset.card_le_card hsub_sd) (Finset.card_union_le _ _)
  have hle := unionRk_le M₁ M₂ hAS
  have hc1 := Finset.card_sdiff_add_card_inter I₁ A
  have hc2 := Finset.card_sdiff_add_card_inter I₂ A
  change unionRk M₁ M₂ S ≤ I₁.card + I₂.card
  omega

/-- Independence in `M₁ ∨ M₂` is equivalent to partitioning into two disjoint independent sets. -/
theorem isIndep_union_iff (M₁ M₂ : RankMatroid α) (S : Finset α) :
    (M₁.union M₂).IsIndep S ↔
      ∃ I₁ I₂ : Finset α, Disjoint I₁ I₂ ∧ I₁ ∪ I₂ = S ∧ M₁.IsIndep I₁ ∧ M₂.IsIndep I₂ := by
  constructor
  · intro hS
    obtain ⟨I₁, I₂, hdisj, hsub, h1, h2, hcard⟩ := exists_union_decomp_of_rk M₁ M₂ S
    have hSeq : (M₁.union M₂).rk S = S.card := ((M₁.union M₂).isIndep_iff_rk_eq_card S).mp hS
    have hunion_eq : I₁ ∪ I₂ = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisj, hcard, hSeq])
    exact ⟨I₁, I₂, hdisj, hunion_eq, h1, h2⟩
  · rintro ⟨I₁, I₂, hdisj, rfl, h1, h2⟩
    rw [(M₁.union M₂).isIndep_iff_rk_eq_card]
    refine le_antisymm ((M₁.union M₂).rk_le_card _) ?_
    rw [Finset.card_union_of_disjoint hdisj]
    exact union_card_le_rk M₁ M₂ hdisj Subset.rfl h1 h2

/-- Zero rank matroid on `α`. -/
def zero (α : Type*) [Fintype α] [DecidableEq α] : RankMatroid α where
  rk _ := 0
  rk_empty := rfl
  rk_mono _ _ _ := le_rfl
  rk_le_card _ := Nat.zero_le _
  rk_submod _ _ := le_rfl

/-- `k`-fold union `M^{(k)}` of a rank matroid `M`. -/
def kUnion (M : RankMatroid α) : ℕ → RankMatroid α
  | 0 => zero α
  | k + 1 => M.union (M.kUnion k)

lemma kUnion_rk_le (M : RankMatroid α) :
    ∀ (k : ℕ) {S A : Finset α}, A ⊆ S → (M.kUnion k).rk S ≤ k * M.rk A + (S \ A).card
  | 0, S, A, _ => by simp [kUnion, zero]
  | k + 1, S, A, hAS => by
    change unionRk M (M.kUnion k) S ≤ (k + 1) * M.rk A + (S \ A).card
    have h1 := unionRk_le M (M.kUnion k) hAS
    have h2 := kUnion_rk_le M k (S := A) (A := A) Subset.rfl
    simp only [Finset.sdiff_self, Finset.card_empty, add_zero] at h2
    calc unionRk M (M.kUnion k) S
        ≤ M.rk A + (M.kUnion k).rk A + (S \ A).card := h1
      _ ≤ M.rk A + k * M.rk A + (S \ A).card := by omega
      _ = (k + 1) * M.rk A + (S \ A).card := by ring

lemma exists_kUnion_rk_eq (M : RankMatroid α) :
    ∀ (k : ℕ) (S : Finset α), ∃ A ⊆ S, (M.kUnion k).rk S = k * M.rk A + (S \ A).card
  | 0, S => ⟨S, Subset.rfl, by simp [kUnion, zero]⟩
  | k + 1, S => by
    obtain ⟨A, hAS, hEq1⟩ := exists_unionRk_eq M (M.kUnion k) S
    obtain ⟨B, hBA, hEq2⟩ := exists_kUnion_rk_eq M k A
    have hBS : B ⊆ S := Subset.trans hBA hAS
    have hle := kUnion_rk_le M (k + 1) hBS
    have hm : M.rk B ≤ M.rk A := M.rk_mono hBA
    have hsd : (A \ B).card + (S \ A).card = (S \ B).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hBA
      have h2 := Finset.card_sdiff_add_card_eq_card hAS
      have h3 := Finset.card_sdiff_add_card_eq_card hBS
      omega
    refine ⟨B, hBS, le_antisymm hle ?_⟩
    change (k + 1) * M.rk B + (S \ B).card ≤ unionRk M (M.kUnion k) S
    rw [hEq1, hEq2]
    calc (k + 1) * M.rk B + (S \ B).card
        = M.rk B + k * M.rk B + ((A \ B).card + (S \ A).card) := by rw [← hsd]; ring
      _ ≤ M.rk A + (k * M.rk B + (A \ B).card) + (S \ A).card := by omega

/-- Independence in `M.kUnion k` is equivalent to decomposing into `k` pairwise disjoint
independent sets of `M`. -/
theorem isIndep_kUnion_iff (M : RankMatroid α) :
    ∀ (k : ℕ) (S : Finset α),
      (M.kUnion k).IsIndep S ↔
        ∃ F : Fin k → Finset α,
          Pairwise (fun i j => Disjoint (F i) (F j)) ∧
          Finset.univ.biUnion F = S ∧
          ∀ i : Fin k, M.IsIndep (F i)
  | 0, S => by
    constructor
    · intro hS
      have h0 : S.card = 0 := by
        have := ((M.kUnion 0).isIndep_iff_rk_eq_card S).mp hS
        simp [kUnion, zero] at this
        exact this.symm
      rw [Finset.card_eq_zero.mp h0]
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩
    · rintro ⟨_, _, rfl, _⟩
      simp [isIndep_empty]
  | k + 1, S => by
    change (M.union (M.kUnion k)).IsIndep S ↔ _
    rw [isIndep_union_iff]
    constructor
    · rintro ⟨I₁, I₂, hdisj, hunion, h1, h2⟩
      obtain ⟨F', hF'disj, hF'u, hF'ind⟩ := (isIndep_kUnion_iff M k I₂).mp h2
      let F : Fin (k + 1) → Finset α := Fin.cons I₁ F'
      refine ⟨F, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [F, Fin.cons_zero, Fin.cons_succ]
          refine Finset.disjoint_of_subset_right ?_ hdisj
          rw [← hF'u]; exact Finset.subset_biUnion_of_mem F' (Finset.mem_univ j')
        · simp only [F, Fin.cons_zero, Fin.cons_succ]
          refine Finset.disjoint_of_subset_left ?_ hdisj.symm
          rw [← hF'u]; exact Finset.subset_biUnion_of_mem F' (Finset.mem_univ i')
        · simp only [F, Fin.cons_succ]
          exact hF'disj (fun h => hij (congrArg Fin.succ h))
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ, F,
          Fin.cons_zero, Fin.cons_succ]
        rw [← hunion, Finset.mem_union, ← hF'u]
        simp
      · intro i
        refine Fin.cases h1 hF'ind i
    · rintro ⟨F, hFdisj, rfl, hFind⟩
      refine ⟨F 0, Finset.univ.biUnion (fun i : Fin k => F i.succ), ?_, ?_, hFind 0, ?_⟩
      · rw [Finset.disjoint_biUnion_right]
        intro i _
        exact hFdisj (Fin.succ_ne_zero i).symm
      · ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Fin.exists_fin_succ]
      · rw [isIndep_kUnion_iff]
        exact ⟨fun i => F i.succ, fun i j hij => hFdisj (fun h => hij (Fin.succ_inj.mp h)),
          rfl, fun i => hFind i.succ⟩

end RankMatroid

/-! ### Part 4B: Graphic Matroid & `k`-Spanning-Tree Decomposition -/

section GraphicMatroid

variable {W : Type u} [Fintype W] [DecidableEq W]
variable {α : Type v} [Fintype α] [DecidableEq α]

/-- Simple graph on `W` formed by a multigraph edge subset `F : Finset α`. -/
def edgeGraph (src dst : α → W) (F : Finset α) : SimpleGraph W where
  Adj u v := u ≠ v ∧ ∃ e ∈ F, (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨he, h'⟩ => ⟨he, h'.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α] in
lemma edgeGraph_mono (src dst : α → W) {A B : Finset α} (hAB : A ⊆ B) :
    edgeGraph src dst A ≤ edgeGraph src dst B :=
  fun _ _ ⟨hne, e, he, h⟩ => ⟨hne, e, hAB he, h⟩

omit [DecidableEq W] in
lemma numComponents_le_card_verts (H : SimpleGraph W) :
    numComponents H ≤ Fintype.card W := by
  classical
  unfold numComponents
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective H.connectedComponentMk Quot.exists_rep

omit [DecidableEq W] [Fintype α] [DecidableEq α] in
lemma numComponents_bot_eq (src dst : α → W) :
    numComponents (edgeGraph src dst ∅) = Fintype.card W := by
  unfold numComponents
  have hbij : Function.Bijective (edgeGraph src dst ∅).connectedComponentMk := by
    refine ⟨fun u v huv => ?_, Quot.exists_rep⟩
    have hreach : (edgeGraph src dst ∅).Reachable u v :=
      SimpleGraph.ConnectedComponent.exact huv
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => rfl
    | cons hadj _ =>
      rcases hadj.2 with ⟨e, he, _⟩
      exact absurd he (Finset.notMem_empty e)
  simpa [Nat.card_eq_fintype_card] using (Nat.card_congr (Equiv.ofBijective _ hbij)).symm

omit [DecidableEq W] in
lemma numComponents_le_of_le {H₁ H₂ : SimpleGraph W} (h : H₁ ≤ H₂) :
    numComponents H₂ ≤ numComponents H₁ := by
  classical
  unfold numComponents
  let f : H₁.ConnectedComponent → H₂.ConnectedComponent :=
    Quot.lift H₂.connectedComponentMk (fun _ _ hreach =>
      SimpleGraph.ConnectedComponent.sound (hreach.mono h))
  have hsurj : Function.Surjective f := fun c => by
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    exact ⟨H₁.connectedComponentMk u, rfl⟩
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective f hsurj

omit [DecidableEq W] in
private lemma numComponents_eq_one_of_connected {H : SimpleGraph W} (hH : H.Connected) :
    numComponents H = 1 := by
  unfold numComponents
  have hne : Nonempty H.ConnectedComponent := by
    obtain ⟨u₀⟩ := hH.nonempty
    exact ⟨H.connectedComponentMk u₀⟩
  have hsub : Subsingleton H.ConnectedComponent := ⟨fun c₁ c₂ => by
    obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
    exact SimpleGraph.ConnectedComponent.sound (hH u v)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩

omit [DecidableEq W] in
lemma connected_of_numComponents_eq_one [Nonempty W] {H : SimpleGraph W}
    (h1 : numComponents H = 1) : H.Connected := by
  unfold numComponents at h1
  have hsub : Subsingleton H.ConnectedComponent :=
    (Finite.card_le_one_iff_subsingleton).mp (le_of_eq h1)
  exact ⟨fun u v => SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩

omit [Fintype W] [Fintype α] in
/-- Reachability after inserting a single edge `e` into `edgeGraph src dst F`. -/
lemma edgeGraph_insert_reachable_iff (src dst : α → W) (F : Finset α) (e : α) (u v : W) :
    (edgeGraph src dst (insert e F)).Reachable u v ↔
      (edgeGraph src dst F).Reachable u v ∨
      ((edgeGraph src dst F).Reachable u (src e) ∧ (edgeGraph src dst F).Reachable (dst e) v) ∨
      ((edgeGraph src dst F).Reachable u (dst e) ∧ (edgeGraph src dst F).Reachable (src e) v) := by
  let H := edgeGraph src dst F
  let H' := edgeGraph src dst (insert e F)
  have hle : H ≤ H' := edgeGraph_mono src dst (Finset.subset_insert e F)
  have he_reach : H'.Reachable (src e) (dst e) := by
    by_cases hsd : src e = dst e
    · rw [hsd]
    · exact SimpleGraph.Adj.reachable ⟨hsd, e, Finset.mem_insert_self e F, Or.inl ⟨rfl, rfl⟩⟩
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab _ ih =>
      have hstep : H.Reachable a b ∨
          (H.Reachable a (src e) ∧ H.Reachable (dst e) b) ∨
          (H.Reachable a (dst e) ∧ H.Reachable (src e) b) := by
        rcases hab.2 with ⟨e', he', hends⟩
        rcases Finset.mem_insert.mp he' with rfl | he'F
        · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
          · exact Or.inr (Or.inr ⟨.refl _, .refl _⟩)
        · exact Or.inl (SimpleGraph.Adj.reachable ⟨hab.1, e', he'F, hends⟩)
      rcases hstep with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases ih with i1 | ⟨i1, i2⟩ | ⟨i1, i2⟩
      · exact Or.inl (h1.trans i1)
      · exact Or.inr (Or.inl ⟨h1.trans i1, i2⟩)
      · exact Or.inr (Or.inr ⟨h1.trans i1, i2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.trans i1⟩)
      · exact Or.inr (Or.inl ⟨h1, i2⟩)
      · exact Or.inl (h1.trans i2)
      · exact Or.inr (Or.inr ⟨h1, h2.trans i1⟩)
      · exact Or.inl (h1.trans i2)
      · exact Or.inr (Or.inr ⟨h1, i2⟩)
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h1.mono hle
    · exact (h1.mono hle).trans (he_reach.trans (h2.mono hle))
    · exact (h1.mono hle).trans (he_reach.symm.trans (h2.mono hle))

omit [Fintype α] in
/-- Exact effect of inserting a single edge on the number of connected components. -/
lemma numComponents_insert_edge (src dst : α → W) (F : Finset α) (e : α) :
    ((edgeGraph src dst F).Reachable (src e) (dst e) →
      numComponents (edgeGraph src dst (insert e F)) = numComponents (edgeGraph src dst F)) ∧
    (¬ (edgeGraph src dst F).Reachable (src e) (dst e) →
      numComponents (edgeGraph src dst (insert e F)) + 1 = numComponents (edgeGraph src dst F)) := by
  let H := edgeGraph src dst F
  let H' := edgeGraph src dst (insert e F)
  have hle : H ≤ H' := edgeGraph_mono src dst (Finset.subset_insert e F)
  let φ : H.ConnectedComponent → H'.ConnectedComponent :=
    Quot.lift H'.connectedComponentMk (fun _ _ hr =>
      SimpleGraph.ConnectedComponent.sound (hr.mono hle))
  have hφ_surj : Function.Surjective φ := fun c => by
    obtain ⟨u, rfl⟩ := Quot.exists_rep c
    exact ⟨H.connectedComponentMk u, rfl⟩
  constructor
  · intro hreach
    have hφ_inj : Function.Injective φ := by
      intro c₁ c₂ heq
      obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
      have hr' : H'.Reachable u v := SimpleGraph.ConnectedComponent.exact heq
      rw [edgeGraph_insert_reachable_iff] at hr'
      apply SimpleGraph.ConnectedComponent.sound
      rcases hr' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · exact h1.trans (hreach.trans h2)
      · exact h1.trans (hreach.symm.trans h2)
    unfold numComponents
    exact (Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)).symm
  · intro hreach
    let cs : H.ConnectedComponent := H.connectedComponentMk (src e)
    let cd : H.ConnectedComponent := H.connectedComponentMk (dst e)
    have hne_cd : cs ≠ cd := fun h => hreach (SimpleGraph.ConnectedComponent.exact h)
    have hφ_eq : φ cs = φ cd := by
      apply SimpleGraph.ConnectedComponent.sound
      rw [edgeGraph_insert_reachable_iff]
      exact Or.inr (Or.inl ⟨.refl _, .refl _⟩)
    let ψ : {c : H.ConnectedComponent // c ≠ cs} → H'.ConnectedComponent := fun c => φ c.1
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro c₁ c₂ heq
        obtain ⟨u, hu⟩ := Quot.exists_rep c₁.1
        obtain ⟨v, hv⟩ := Quot.exists_rep c₂.1
        have hr' : H'.Reachable u v := by
          apply SimpleGraph.ConnectedComponent.exact
          change φ c₁.1 = φ c₂.1 at heq
          rw [← hu, ← hv] at heq
          exact heq
        rw [edgeGraph_insert_reachable_iff] at hr'
        apply Subtype.ext
        rw [← hu, ← hv]
        rcases hr' with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact SimpleGraph.ConnectedComponent.sound h1
        · exact absurd (hu.symm.trans (SimpleGraph.ConnectedComponent.sound h1)) c₁.2
        · exact absurd (hv.symm.trans (SimpleGraph.ConnectedComponent.sound h2.symm)) c₂.2
      · intro c'
        obtain ⟨c, rfl⟩ := hφ_surj c'
        by_cases hc : c = cs
        · exact ⟨⟨cd, hne_cd.symm⟩, by simp [ψ, hc, hφ_eq]⟩
        · exact ⟨⟨c, hc⟩, rfl⟩
    unfold numComponents
    rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij)]
    classical
    simp only [Nat.card_eq_fintype_card]
    have hsub : Fintype.card {c : H.ConnectedComponent // c ≠ cs} =
        (Finset.univ.erase cs).card :=
      Fintype.card_of_subtype (Finset.univ.erase cs) (fun c => by simp)
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ cs), Finset.card_univ]
    have hpos : 0 < Fintype.card H.ConnectedComponent :=
      Fintype.card_pos_iff.mpr ⟨cs⟩
    dsimp only [H] at hpos ⊢
    omega

omit [Fintype α] in
/-- Supermodularity of connected component counts: `c(A) + c(B) ≤ c(A ∪ B) + c(A ∩ B)`. -/
lemma numComponents_supermod (src dst : α → W) (A B : Finset α) :
    numComponents (edgeGraph src dst A) + numComponents (edgeGraph src dst B) ≤
      numComponents (edgeGraph src dst (A ∪ B)) + numComponents (edgeGraph src dst (A ∩ B)) := by
  have hind : ∀ (n : ℕ) (B : Finset α), (B \ A).card = n →
      numComponents (edgeGraph src dst A) + numComponents (edgeGraph src dst B) ≤
        numComponents (edgeGraph src dst (A ∪ B)) + numComponents (edgeGraph src dst (A ∩ B)) := by
    intro n
    induction n with
    | zero =>
      intro B h0
      have hBA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    | succ n ih =>
      intro B hcard
      have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      rcases Finset.mem_sdiff.mp he with ⟨heB, heA⟩
      let B' := B.erase e
      have hsd_eq : B' \ A = (B \ A).erase e := by
        ext z; simp only [B', Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hcard' : (B' \ A).card = n := by
        rw [hsd_eq, Finset.card_erase_of_mem he, hcard]; omega
      have hih := ih B' hcard'
      have hB_eq : insert e B' = B := Finset.insert_erase heB
      have hU_eq : insert e (A ∪ B') = A ∪ B := by rw [← Finset.union_insert, hB_eq]
      have hI_eq : A ∩ B' = A ∩ B := by
        ext z; simp only [B', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hzA, _, hzB⟩; exact ⟨hzA, hzB⟩
        · rintro ⟨hzA, hzB⟩; exact ⟨hzA, fun h => heA (h ▸ hzA), hzB⟩
      have hins1 := numComponents_insert_edge src dst B' e
      have hins2 := numComponents_insert_edge src dst (A ∪ B') e
      rw [hB_eq] at hins1
      rw [hU_eq] at hins2
      rw [hI_eq] at hih
      by_cases hr1 : (edgeGraph src dst B').Reachable (src e) (dst e)
      · have hr2 : (edgeGraph src dst (A ∪ B')).Reachable (src e) (dst e) :=
          hr1.mono (edgeGraph_mono src dst Finset.subset_union_right)
        have e1 := hins1.1 hr1
        have e2 := hins2.1 hr2
        omega
      · have e1 := hins1.2 hr1
        by_cases hr2 : (edgeGraph src dst (A ∪ B')).Reachable (src e) (dst e)
        · have e2 := hins2.1 hr2; omega
        · have e2 := hins2.2 hr2; omega
  exact hind (B \ A).card B rfl

omit [Fintype α] in
/-- Graphic rank bound: `|W| - c(F) ≤ |F|`. -/
lemma card_verts_sub_numComponents_le (src dst : α → W) (F : Finset α) :
    Fintype.card W - numComponents (edgeGraph src dst F) ≤ F.card := by
  induction F using Finset.induction with
  | empty => rw [numComponents_bot_eq]; omega
  | @insert e s he ih =>
    have hins := numComponents_insert_edge src dst s e
    rw [Finset.card_insert_of_notMem he]
    by_cases hr : (edgeGraph src dst s).Reachable (src e) (dst e)
    · have := hins.1 hr; omega
    · have := hins.2 hr; omega

/-- The graphic matroid on edge index set `α` with endpoints `src, dst : α → W`. -/
noncomputable def graphicMatroid (src dst : α → W) : RankMatroid α where
  rk F := Fintype.card W - numComponents (edgeGraph src dst F)
  rk_empty := by rw [numComponents_bot_eq]; omega
  rk_mono _ _ hAB := Nat.sub_le_sub_left (numComponents_le_of_le (edgeGraph_mono src dst hAB)) _
  rk_le_card := card_verts_sub_numComponents_le src dst
  rk_submod A B := by
    have hsup := numComponents_supermod src dst A B
    have h1 := numComponents_le_card_verts (edgeGraph src dst A)
    have h2 := numComponents_le_card_verts (edgeGraph src dst B)
    have h3 := numComponents_le_card_verts (edgeGraph src dst (A ∪ B))
    have h4 := numComponents_le_card_verts (edgeGraph src dst (A ∩ B))
    omega

/-- A spanning tree of the multigraph `(W, src, dst)` is an edge subset `T : Finset α` of size
`|W| - 1` spanning a connected graph on `W`. -/
def IsSpanningTree (src dst : α → W) (T : Finset α) : Prop :=
  T.card + 1 = Fintype.card W ∧ (edgeGraph src dst T).Connected

lemma isSpanningTree_isIndep (src dst : α → W) {T : Finset α}
    (hT : IsSpanningTree src dst T) :
    (graphicMatroid src dst).IsIndep T := by
  rw [(graphicMatroid src dst).isIndep_iff_rk_eq_card]
  show Fintype.card W - numComponents (edgeGraph src dst T) = T.card
  rw [numComponents_eq_one_of_connected hT.2]
  have := hT.1
  omega

lemma isSpanningTree_of_isIndep_card [Nonempty W] (src dst : α → W) {T : Finset α}
    (hind : (graphicMatroid src dst).IsIndep T) (hcard : T.card + 1 = Fintype.card W) :
    IsSpanningTree src dst T := by
  refine ⟨hcard, connected_of_numComponents_eq_one ?_⟩
  have hrk : Fintype.card W - numComponents (edgeGraph src dst T) = T.card :=
    ((graphicMatroid src dst).isIndep_iff_rk_eq_card T).mp hind
  have hle := numComponents_le_card_verts (edgeGraph src dst T)
  omega

lemma graphicMatroid_rk_le_pred [Nonempty W] (src dst : α → W) (F : Finset α) :
    (graphicMatroid src dst).rk F ≤ Fintype.card W - 1 := by
  show Fintype.card W - numComponents (edgeGraph src dst F) ≤ Fintype.card W - 1
  have hpos : 1 ≤ numComponents (edgeGraph src dst F) := by
    unfold numComponents
    have : Nonempty (edgeGraph src dst F).ConnectedComponent :=
      ⟨(edgeGraph src dst F).connectedComponentMk (Classical.arbitrary W)⟩
    exact Nat.card_pos
  omega

/-- **Spanning-Tree Decomposition & Uniform Base-Polytope Membership for `M_G^{(J)}`:**
If `α` is partitioned into `K` pairwise disjoint spanning trees `T : Fin K → Finset α` on a
nonempty vertex set `W` and `J ≤ K` (`1 ≤ K`), then:
1. The uniform fractional vector `z e = J / K` lies in the base polytope of
   `(graphicMatroid src dst).kUnion J` (whose total rank is `J * (|W| - 1)`).
2. Every basis `Z` of `(graphicMatroid src dst).kUnion J` decomposes into `J` pairwise disjoint
   spanning trees `S : Fin J → Finset α` with `Finset.univ.biUnion S = Z`. -/
theorem graphicMatroid_kUnion_uniform_base [Nonempty W] (src dst : α → W)
    {K J : ℕ} (hK : 1 ≤ K) (hJK : J ≤ K)
    (T : Fin K → Finset α)
    (hT_disj : Pairwise (fun t₁ t₂ => Disjoint (T t₁) (T t₂)))
    (hT_cover : Finset.univ.biUnion T = Finset.univ)
    (hT_tree : ∀ t : Fin K, IsSpanningTree src dst (T t)) :
    let M := (graphicMatroid src dst).kUnion J
    M.rk Finset.univ = J * (Fintype.card W - 1) ∧
    (∀ _e : α, 0 ≤ ((J : ℝ) / (K : ℝ))) ∧
    (∀ S : Finset α, ∑ _e ∈ S, ((J : ℝ) / (K : ℝ)) ≤ (M.rk S : ℝ)) ∧
    (∑ _e : α, ((J : ℝ) / (K : ℝ)) = (M.rk Finset.univ : ℝ)) ∧
    (∀ Z : Finset α, M.IsBasis Z →
      ∃ S : Fin J → Finset α,
        Pairwise (fun j₁ j₂ => Disjoint (S j₁) (S j₂)) ∧
        Finset.univ.biUnion S = Z ∧
        ∀ j : Fin J, IsSpanningTree src dst (S j)) := by
  intro M
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hJK_real : (J : ℝ) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    exact_mod_cast hJK
  have hT_card : ∀ t : Fin K, (T t).card = Fintype.card W - 1 := fun t => by
    have := (hT_tree t).1; omega
  have hα_card : Fintype.card α = K * (Fintype.card W - 1) := by
    calc Fintype.card α = (Finset.univ : Finset α).card := rfl
      _ = (Finset.univ.biUnion T).card := by rw [hT_cover]
      _ = ∑ t : Fin K, (T t).card := Finset.card_biUnion (fun a _ b _ h => hT_disj h)
      _ = ∑ _t : Fin K, (Fintype.card W - 1) := Finset.sum_congr rfl fun t _ => hT_card t
      _ = K * (Fintype.card W - 1) := by simp
  -- Total rank of M = J * (|W| - 1).
  have hrk_univ : M.rk Finset.univ = J * (Fintype.card W - 1) := by
    refine le_antisymm ?_ ?_
    · have hle := (graphicMatroid src dst).kUnion_rk_le J (S := Finset.univ) (A := Finset.univ) Subset.rfl
      simp only [Finset.sdiff_self, Finset.card_empty, add_zero] at hle
      exact le_trans hle (Nat.mul_le_mul_left J (graphicMatroid_rk_le_pred src dst Finset.univ))
    · -- First J trees form an independent set of size J * (|W| - 1).
      let F : Fin J → Finset α := fun j => T ⟨j.1, by omega⟩
      have hF_disj : Pairwise (fun j₁ j₂ => Disjoint (F j₁) (F j₂)) := fun j₁ j₂ hne =>
        hT_disj (fun h => hne (Fin.ext (congrArg (Fin.val : Fin K → ℕ) h)))
      have hF_ind : M.IsIndep (Finset.univ.biUnion F) := by
        rw [(graphicMatroid src dst).isIndep_kUnion_iff]
        exact ⟨F, hF_disj, rfl, fun j => isSpanningTree_isIndep src dst (hT_tree ⟨j.1, by omega⟩)⟩
      have hF_card : (Finset.univ.biUnion F).card = J * (Fintype.card W - 1) := by
        rw [Finset.card_biUnion (fun a _ b _ h => hF_disj h)]
        calc ∑ j : Fin J, (F j).card = ∑ _j : Fin J, (Fintype.card W - 1) :=
              Finset.sum_congr rfl fun j _ => hT_card ⟨j.1, by omega⟩
          _ = J * (Fintype.card W - 1) := by simp
      calc J * (Fintype.card W - 1) = (Finset.univ.biUnion F).card := hF_card.symm
        _ = M.rk (Finset.univ.biUnion F) := ((M.isIndep_iff_rk_eq_card _).mp hF_ind).symm
        _ ≤ M.rk Finset.univ := M.rk_mono (Finset.subset_univ _)
  refine ⟨hrk_univ, fun _ => div_nonneg (Nat.cast_nonneg J) (Nat.cast_nonneg K), ?_, ?_, ?_⟩
  · -- Base polytope rank inequality for every S : Finset α.
    intro S
    obtain ⟨A, hAS, hEq⟩ := (graphicMatroid src dst).exists_kUnion_rk_eq J S
    rw [Finset.sum_const, nsmul_eq_mul, hEq]
    -- Bound A.card ≤ K * (graphicMatroid src dst).rk A using the K trees.
    have hA_le : A.card ≤ K * (graphicMatroid src dst).rk A := by
      have hA_eq : A = Finset.univ.biUnion (fun t : Fin K => A ∩ T t) := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro heA
          have heu : e ∈ Finset.univ.biUnion T := hT_cover ▸ Finset.mem_univ e
          rcases Finset.mem_biUnion.mp heu with ⟨t, _, het⟩
          exact ⟨t, heA, het⟩
        · rintro ⟨_, heA, _⟩; exact heA
      have hA_disj : Pairwise (fun t₁ t₂ : Fin K => Disjoint (A ∩ T t₁) (A ∩ T t₂)) :=
        fun t₁ t₂ hne =>
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hT_disj hne)
      conv_lhs => rw [hA_eq]
      rw [Finset.card_biUnion (fun a _ b _ h => hA_disj h)]
      calc ∑ t : Fin K, (A ∩ T t).card
          ≤ ∑ _t : Fin K, (graphicMatroid src dst).rk A := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hind : (graphicMatroid src dst).IsIndep (A ∩ T t) :=
              (graphicMatroid src dst).isIndep_subset
                (isSpanningTree_isIndep src dst (hT_tree t)) Finset.inter_subset_right
            rw [← ((graphicMatroid src dst).isIndep_iff_rk_eq_card _).mp hind]
            exact (graphicMatroid src dst).rk_mono Finset.inter_subset_left
        _ = K * (graphicMatroid src dst).rk A := by simp
    have hS_split : (S.card : ℝ) = (A.card : ℝ) + ((S \ A).card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card hAS
      exact_mod_cast (by omega : S.card = A.card + (S \ A).card)
    have hA_real : (A.card : ℝ) * ((J : ℝ) / (K : ℝ)) ≤ (J : ℝ) * ((graphicMatroid src dst).rk A : ℝ) := by
      have hA_le' : (A.card : ℝ) ≤ (K : ℝ) * ((graphicMatroid src dst).rk A : ℝ) := by
        exact_mod_cast hA_le
      calc (A.card : ℝ) * ((J : ℝ) / (K : ℝ))
          ≤ ((K : ℝ) * ((graphicMatroid src dst).rk A : ℝ)) * ((J : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_le' (div_nonneg (Nat.cast_nonneg J) (Nat.cast_nonneg K))
        _ = (J : ℝ) * ((graphicMatroid src dst).rk A : ℝ) := by field_simp
    have hsd_real : ((S \ A).card : ℝ) * ((J : ℝ) / (K : ℝ)) ≤ ((S \ A).card : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (S \ A).card]
    push_cast
    rw [hS_split, add_mul]
    linarith
  · -- Total sum = M.rk univ.
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hα_card, hrk_univ]
    push_cast
    field_simp
  · -- Any basis Z decomposes into J pairwise disjoint spanning trees.
    intro Z ⟨hZcard, hZind⟩
    obtain ⟨S, hSdisj, hSu, hSind⟩ := ((graphicMatroid src dst).isIndep_kUnion_iff J Z).mp hZind
    refine ⟨S, hSdisj, hSu, fun j => isSpanningTree_of_isIndep_card src dst (hSind j) ?_⟩
    have hS_le : ∀ i : Fin J, (S i).card ≤ Fintype.card W - 1 := fun i => by
      rw [← ((graphicMatroid src dst).isIndep_iff_rk_eq_card _).mp (hSind i)]
      exact graphicMatroid_rk_le_pred src dst (S i)
    have hsum_eq : ∑ i : Fin J, (S i).card = J * (Fintype.card W - 1) := by
      rw [← Finset.card_biUnion (fun a _ b _ h => hSdisj h), hSu, hZcard, hrk_univ]
    have hcard_j : (S j).card = Fintype.card W - 1 := by
      by_contra hne
      have hlt : (S j).card < Fintype.card W - 1 := lt_of_le_of_ne (hS_le j) hne
      have hsum_lt : ∑ i : Fin J, (S i).card < ∑ _i : Fin J, (Fintype.card W - 1) :=
        Finset.sum_lt_sum (fun i _ => hS_le i) ⟨j, Finset.mem_univ j, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    have hWpos : 1 ≤ Fintype.card W := Fintype.card_pos
    omega

end GraphicMatroid

end MatroidUnion

/-! ### Part 5: Stage 1 Routing Subgraph (`Eq. (6)–(7)`) & Stage 2 Core-Rich Protection (`Eq. (8)`) -/

section Stage1AndStage2

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Number of endpoints (head and getLast) of a nonempty path `p` belonging to a vertex set `P`. -/
def endMult (P : Finset V) (p : List V) (hne : p ≠ []) : ℕ :=
  (if p.head hne ∈ P then 1 else 0) + (if p.getLast hne ∈ P then 1 else 0)

omit [Fintype V] in
lemma endMult_eq_of_same_ends (P : Finset V) {p q : List V} (hp : p ≠ []) (hq : q ≠ [])
    (hhd : p.head hp = q.head hq) (hgl : p.getLast hp = q.getLast hq) :
    endMult P p hp = endMult P q hq := by
  simp [endMult, hhd, hgl]

omit [Fintype V] in
/-- For pairwise disjoint vertex sets `portClass`, the total endpoint multiplicity of a path
across all classes is at most `2`. -/
lemma sum_endMult_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (portClass : ι → Finset V)
    (hdisj : Pairwise (fun c₁ c₂ => Disjoint (portClass c₁) (portClass c₂)))
    (p : List V) (hp : p ≠ []) :
    ∑ c : ι, (endMult (portClass c) p hp : ℝ) ≤ 2 := by
  have h1 : ∀ v : V, (Finset.univ.filter (fun c : ι => v ∈ portClass c)).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr ?_
    intro c₁ hc₁ c₂ hc₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hc₁ hc₂
  have hsum : ∀ v : V, ∑ c : ι, (if v ∈ portClass c then (1 : ℝ) else 0) ≤ 1 := by
    intro v
    have hcard : ∑ c : ι, (if v ∈ portClass c then (1 : ℝ) else 0) =
        ((Finset.univ.filter (fun c : ι => v ∈ portClass c)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hcard]
    exact_mod_cast h1 v
  have hsplit : ∑ c : ι, (endMult (portClass c) p hp : ℝ) =
      (∑ c : ι, (if p.head hp ∈ portClass c then (1 : ℝ) else 0)) +
      (∑ c : ι, (if p.getLast hp ∈ portClass c then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold endMult
    split_ifs <;> norm_num
  rw [hsplit]
  linarith [hsum (p.head hp), hsum (p.getLast hp)]

omit [Fintype V] in
/-- For an exterior path `p` and any core vertex subset `P` disjoint from `E`, the number of
vertices of `p` in `P` equals `endMult P p`. -/
lemma card_inter_core_eq_endMult {G : SimpleGraph V} {E P : Finset V}
    (hPE : Disjoint P E) {p : List V} (hp : IsExteriorPath G E p) :
    (p.toFinset ∩ P).card = endMult P p (isExteriorPath_ne_nil hp) := by
  have hne := isExteriorPath_ne_nil hp
  have hhd_ne_gl : p.head hne ≠ p.getLast hne := by
    have hlen := hp.2.2.1
    intro heq
    have h0 : p[0]'(by omega) = p[p.length - 1]'(by omega) := by
      rw [← List.head_eq_getElem_zero hne, ← List.getLast_eq_getElem hne]
      exact heq
    have hidx : (⟨0, by omega⟩ : Fin p.length) = ⟨p.length - 1, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hp.1 h0
    have : 0 = p.length - 1 := congrArg Fin.val hidx
    omega
  have hinter_eq : p.toFinset ∩ P =
      ({p.head hne, p.getLast hne} : Finset V) ∩ P := by
    ext v
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hvp, hvP⟩
      refine ⟨?_, hvP⟩
      have hdec := isExteriorPath_decomp hp
      rw [hdec] at hvp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hvp
      rcases hvp with (rfl | hmid) | rfl
      · exact Or.inl rfl
      · exact absurd (hp.2.2.2.2.2 v hmid) (Finset.disjoint_left.mp hPE hvP)
      · exact Or.inr rfl
    · rintro ⟨rfl | rfl, hvP⟩
      · exact ⟨List.head_mem hne, hvP⟩
      · exact ⟨List.getLast_mem hne, hvP⟩
  rw [hinter_eq]
  unfold endMult
  by_cases h1 : p.head hne ∈ P <;> by_cases h2 : p.getLast hne ∈ P
  · have : ({p.head hne, p.getLast hne} : Finset V) ∩ P = {p.head hne, p.getLast hne} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv; exact hv.1
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, h1⟩
        · exact ⟨Or.inr rfl, h2⟩
    rw [this, Finset.card_pair hhd_ne_gl, if_pos h1, if_pos h2]
  · have : ({p.head hne, p.getLast hne} : Finset V) ∩ P = {p.head hne} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hvP⟩
        · rfl
        · exact absurd hvP h2
      · rintro rfl; exact ⟨Or.inl rfl, h1⟩
    rw [this, Finset.card_singleton, if_pos h1, if_neg h2]
  · have : ({p.head hne, p.getLast hne} : Finset V) ∩ P = {p.getLast hne} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hvP⟩
        · exact absurd hvP h1
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h2⟩
    rw [this, Finset.card_singleton, if_neg h1, if_pos h2]
  · have : ({p.head hne, p.getLast hne} : Finset V) ∩ P = ∅ := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hvP⟩
      · exact h1 hvP
      · exact h2 hvP
    rw [this, Finset.card_empty, if_neg h1, if_neg h2]

/-- Exterior child subtree `U_x = T_x ∪ ⋃_{y ∈ Q x ∩ E} T_y` of `D_E.T`. -/
def childSubtree {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V)))
    (Q : ↥(E : Set V) → Finset V) (x : ↥(E : Set V)) : Finset D_E.I :=
  vertSubtree D_E x ∪
    (Finset.univ.filter (fun y : ↥(E : Set V) => y.1 ∈ Q x)).biUnion (vertSubtree D_E)

omit [Fintype V] in
lemma childSubtree_nonempty {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V)))
    (Q : ↥(E : Set V) → Finset V) (x : ↥(E : Set V)) :
    (childSubtree D_E Q x).Nonempty :=
  (vertSubtree_nonempty D_E x).mono Finset.subset_union_left

omit [Fintype V] in
lemma childSubtree_connected {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V)))
    (Q : ↥(E : Set V) → Finset V)
    (hQadj : ∀ x : ↥(E : Set V), ∀ y ∈ Q x, G.Adj x.1 y)
    (x : ↥(E : Set V)) :
    (D_E.T.induce (childSubtree D_E Q x : Set D_E.I)).Connected := by
  have haux : ∀ (Y : Finset ↥(E : Set V)), (∀ y ∈ Y, y.1 ∈ Q x) →
      (D_E.T.induce ((vertSubtree D_E x ∪ Y.biUnion (vertSubtree D_E) : Finset D_E.I) : Set D_E.I)).Connected := by
    intro Y
    induction Y using Finset.induction with
    | empty =>
      intro _
      rw [Finset.biUnion_empty, Finset.union_empty]
      exact vertSubtree_connected D_E x
    | @insert y s hy ih =>
      intro hY
      have hconn_s := ih (fun z hz => hY z (Finset.mem_insert_of_mem hz))
      have hunion : vertSubtree D_E x ∪ (insert y s).biUnion (vertSubtree D_E) =
          (vertSubtree D_E x ∪ s.biUnion (vertSubtree D_E)) ∪ vertSubtree D_E y := by
        rw [Finset.biUnion_insert]
        ext t; simp only [Finset.mem_union]; tauto
      rw [hunion]
      have hadj : (G.induce (E : Set V)).Adj x y := hQadj x y.1 (hY y (Finset.mem_insert_self y s))
      obtain ⟨t, htx, hty⟩ := D_E.edge_mem hadj
      refine connected_induce_union hconn_s (vertSubtree_connected D_E y) ?_
      rw [Finset.not_disjoint_iff]
      exact ⟨t, Finset.mem_union_left _ (by simp [vertSubtree, htx]), by simp [vertSubtree, hty]⟩
  exact haux (Finset.univ.filter (fun y : ↥(E : Set V) => y.1 ∈ Q x))
    (fun y hy => (Finset.mem_filter.mp hy).2)

omit [Fintype V] in
/-- Bag multiplicity of `{childSubtree D_E Q x}` is at most `2 * w` when `Q` is pairwise disjoint
and every bag has size `< w`. -/
lemma childSubtree_bag_mult {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {w : ℕ}
    (hw : ∀ t : D_E.I, (D_E.bag t).card < w)
    (Q : ↥(E : Set V) → Finset V)
    (hQdisj : Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)))
    (t : D_E.I) :
    (Finset.univ.filter (fun x : ↥(E : Set V) => t ∈ childSubtree D_E Q x)).card ≤ 2 * w := by
  let S₁ : Finset ↥(E : Set V) := Finset.univ.filter (fun x => t ∈ vertSubtree D_E x)
  let S₂ : Finset ↥(E : Set V) := Finset.univ.filter (fun x =>
    ∃ y : ↥(E : Set V), y.1 ∈ Q x ∧ t ∈ vertSubtree D_E y)
  have hcov : Finset.univ.filter (fun x : ↥(E : Set V) => t ∈ childSubtree D_E Q x) ⊆ S₁ ∪ S₂ := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, childSubtree, Finset.mem_union,
      Finset.mem_biUnion] at hx
    rcases hx with h1 | ⟨y, hy, h2⟩
    · exact Finset.mem_union_left _ (by simp [S₁, h1])
    · exact Finset.mem_union_right _ (by simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y, hy, h2⟩)
  have h1 : S₁.card ≤ (D_E.bag t).card := by
    refine Finset.card_le_card fun x hx => ?_
    have := (Finset.mem_filter.mp hx).2
    simpa [vertSubtree] using this
  have h2 : S₂.card ≤ (D_E.bag t).card := by
    have hex : ∀ x : ↥S₂, ∃ y : ↥(E : Set V), y.1 ∈ Q x.1 ∧ y ∈ D_E.bag t := by
      intro x
      obtain ⟨y, hyQ, hyt⟩ := (Finset.mem_filter.mp x.2).2
      exact ⟨y, hyQ, by simpa [vertSubtree] using hyt⟩
    choose f hfQ hfbag using hex
    have hfinj : Function.Injective f := by
      intro x₁ x₂ hfeq
      by_contra hne
      have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
      have h1' := hfQ x₁
      have h2' := hfQ x₂
      rw [← hfeq] at h2'
      exact Finset.disjoint_left.mp (hQdisj hne') h1' h2'
    calc S₂.card = Fintype.card ↥S₂ := (Fintype.card_coe S₂).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (D_E.bag t).card := Finset.card_le_card fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          exact hfbag x
  have hbag := hw t
  calc (Finset.univ.filter (fun x : ↥(E : Set V) => t ∈ childSubtree D_E Q x)).card
      ≤ (S₁ ∪ S₂).card := Finset.card_le_card hcov
    _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
    _ ≤ 2 * w := by omega

/-- **Stage 1 Routing Subgraph Theorem (`stage1_routing_subgraph`, Link 5 + Link 6 Eq. (6)–(7)):**
Given `K` preliminary core spanning trees (`1 ≤ K`, `J ≤ K`) realized by exterior paths with
pairwise disjoint exterior traces, pairwise disjoint neighbor pools `Q` (`|Q x| ≤ D`), an exterior
tree decomposition `D_E` of bag size `< w`, and pairwise disjoint core port classes `portClass`,
shortening and `J`-fold graphic matroid rounding produce shortened paths `paths'` and `J` pairwise
disjoint spanning trees `S : Fin J → Finset α` (`Z = ⋃_j S j`) such that with `L := 8 * w`:
1. Each `paths' e` is a simple exterior path with the exact same endpoints as `paths e`.
2. **Exterior-child protection (`Eq. (6)`):** For every `x : ↥(E : Set V)`,
   `∑ e ∈ Z, |(paths' e) ∩ (Q x ∩ E)| ≤ (J / K) * D * (D + 1) + 5 * w * L + 4`.
3. **Exterior vertex load (`Eq. (7a)`):** For every `v : ↥(E : Set V)`,
   `#{e ∈ Z | v.1 ∈ paths' e} ≤ D + 1`.
4. **Core port class load (`Eq. (7b)`):** For every core port class `c`,
   `∑ e ∈ Z, endMult (portClass c) (paths' e) ≤ (J / K) * (∑ e : α, endMult (portClass c) (paths e)) + 4 * w * L + 4`. -/
theorem stage1_routing_subgraph
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {α : Type*} [Fintype α] [DecidableEq α]
    {C_port : Type*} [Fintype C_port] [DecidableEq C_port]
    {G : SimpleGraph V} {E : Finset V}
    (D_E : TreeDecomposition (G.induce (E : Set V))) {w D K J : ℕ}
    (hw : ∀ t : D_E.I, (D_E.bag t).card < w)
    (Q : ↥(E : Set V) → Finset V)
    (hQcard : ∀ x : ↥(E : Set V), (Q x).card ≤ D)
    (hQadj : ∀ x : ↥(E : Set V), ∀ y ∈ Q x, G.Adj x.1 y)
    (hQdisj : Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)))
    (hK : 1 ≤ K) (hJK : J ≤ K)
    (src dst : α → W)
    (T : Fin K → Finset α)
    (hT_disj : Pairwise (fun t₁ t₂ => Disjoint (T t₁) (T t₂)))
    (hT_cover : Finset.univ.biUnion T = Finset.univ)
    (hT_tree : ∀ t : Fin K, IsSpanningTree src dst (T t))
    (paths : α → List V)
    (hpaths : ∀ e : α, IsExteriorPath G E (paths e))
    (hpath_disj : Pairwise (fun e₁ e₂ => Disjoint (extTrace E (paths e₁)) (extTrace E (paths e₂))))
    (portClass : C_port → Finset V)
    (hPort_disj : Pairwise (fun c₁ c₂ => Disjoint (portClass c₁) (portClass c₂))) :
    ∃ (paths' : α → List V) (hpaths' : ∀ e : α, IsExteriorPath G E (paths' e))
      (S : Fin J → Finset α),
      (∀ e : α, (paths' e).head (isExteriorPath_ne_nil (hpaths' e)) =
          (paths e).head (isExteriorPath_ne_nil (hpaths e)) ∧
        (paths' e).getLast (isExteriorPath_ne_nil (hpaths' e)) =
          (paths e).getLast (isExteriorPath_ne_nil (hpaths e))) ∧
      Pairwise (fun j₁ j₂ => Disjoint (S j₁) (S j₂)) ∧
      (∀ j : Fin J, IsSpanningTree src dst (S j)) ∧
      let Z := Finset.univ.biUnion S
      (∀ x : ↥(E : Set V),
        ∑ e ∈ Z, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) ≤
          ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) + 5 * (w : ℝ) * ((8 * w : ℕ) : ℝ) + 4) ∧
      (∀ v : ↥(E : Set V),
        (Z.filter (fun e : α => v.1 ∈ (paths' e).toFinset)).card ≤ D + 1) ∧
      (∀ c : C_port,
        ∑ e ∈ Z, (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ) ≤
          ((J : ℝ) / (K : ℝ)) *
            (∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ)) +
          4 * (w : ℝ) * ((8 * w : ℕ) : ℝ) + 4) := by
  classical
  -- Step 1: Apply the Bounded-Treewidth Shortcut Footprint Lemma via Fintype.equivFin α.
  let efin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨paths'_fin, hpaths'_fin, hends_fin, hcap_fin, hfoot_fin, hempty_fin, hover_fin⟩ :=
    shortcut_preliminary_paths D_E hw Q hQcard hQadj (fun j => paths (efin.symm j))
      (fun j => hpaths (efin.symm j))
      (fun j₁ j₂ hne => hpath_disj (fun h => hne (efin.symm.injective h)))
  let paths' : α → List V := fun e => paths'_fin (efin e)
  have hpaths' : ∀ e : α, IsExteriorPath G E (paths' e) := fun e => hpaths'_fin (efin e)
  have hends : ∀ e : α,
      (paths' e).head (isExteriorPath_ne_nil (hpaths' e)) =
        (paths e).head (isExteriorPath_ne_nil (hpaths e)) ∧
      (paths' e).getLast (isExteriorPath_ne_nil (hpaths' e)) =
        (paths e).getLast (isExteriorPath_ne_nil (hpaths e)) := by
    intro e
    obtain ⟨h1, h2, hhd, hgl⟩ := hends_fin (efin e)
    simpa [paths'] using And.intro hhd hgl
  have hcap : ∀ e : α, ∀ x : ↥(E : Set V), ((paths' e).toFinset ∩ (Q x ∩ E)).card ≤ 8 * w := by
    intro e x; exact hcap_fin (efin e) x
  have hfoot : ∀ e : α, (extTrace E (paths e)).Nonempty →
      extTrace E (paths' e) ⊆ traceHull D_E (extTrace E (paths e)) := by
    intro e he
    have := hfoot_fin (efin e) (by simpa using he)
    simpa [paths'] using this
  have hempty : ∀ e : α, extTrace E (paths e) = ∅ → paths' e = paths e := by
    intro e he
    have := hempty_fin (efin e) (by simpa using he)
    simpa [paths'] using this
  have hover : ∀ v : ↥(E : Set V),
      (Finset.univ.filter (fun e : α => v.1 ∈ (paths' e).toFinset)).card ≤ D + 1 := by
    intro v
    have hcard_eq : (Finset.univ.filter (fun e : α => v.1 ∈ (paths' e).toFinset)).card =
        (Finset.univ.filter (fun j : Fin (Fintype.card α) => v.1 ∈ (paths'_fin j).toFinset)).card := by
      refine Finset.card_bij (fun e _ => efin e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he
      · intro e₁ _ e₂ _ heq; exact efin.injective heq
      · intro j hj
        refine ⟨efin.symm j, ?_, efin.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [paths'] using hj
    rw [hcard_eq]
    exact hover_fin v
  -- Step 2: Uniform base-polytope membership in M_G^{(J)}.
  let M := (graphicMatroid src dst).kUnion J
  obtain ⟨_, hz0, hz_rk, hz_tot, hdecomp⟩ :=
    graphicMatroid_kUnion_uniform_base src dst hK hJK T hT_disj hT_cover hT_tree
  let L : ℕ := 8 * w
  let Δ : ℝ := 2 * (w : ℝ) * (L : ℝ) + 2
  have hΔ0 : 0 ≤ Δ := by positivity
  -- Split on whether D_E.I is nonempty (if empty, E is empty so all exterior bounds are vacuous).
  by_cases hI : Nonempty D_E.I
  · obtain ⟨r⟩ := hI
    let topU : ↥(E : Set V) → D_E.I := fun x =>
      subtreeTop D_E.isTree r (childSubtree_nonempty D_E Q x) (childSubtree_connected D_E Q hQadj x)
    let active : ↥(E : Set V) → α → Prop := fun x e =>
      ∃ he : (extTrace E (paths e)).Nonempty,
        subtreeTop D_E.isTree r
          (traceSubtree_exteriorPath_connected D_E (hpaths e) he).1
          (traceSubtree_exteriorPath_connected D_E (hpaths e) he).2 ∈ childSubtree D_E Q x
    let A : (↥(E : Set V) ⊕ C_port) → α → ℝ := fun idx e =>
      match idx with
      | Sum.inl x => if active x e then (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) else 0
      | Sum.inr c => (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ)
    let u : (↥(E : Set V) ⊕ C_port) → ℝ := fun idx =>
      match idx with
      | Sum.inl _ => ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1)
      | Sum.inr c => ((J : ℝ) / (K : ℝ)) *
          ∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ)
    have hA0 : ∀ idx e, 0 ≤ A idx e := by
      rintro (x | c) e
      · dsimp only [A]; split_ifs <;> positivity
      · dsimp only [A]; positivity
    have hcol : ∀ e : α, ∑ idx : ↥(E : Set V) ⊕ C_port, A idx e ≤ Δ := by
      intro e
      rw [Fintype.sum_sum_type]
      have hport_sum : ∑ c : C_port, A (Sum.inr c) e ≤ 2 :=
        sum_endMult_le_two portClass hPort_disj (paths' e) (isExteriorPath_ne_nil (hpaths' e))
      have hext_sum : ∑ x : ↥(E : Set V), A (Sum.inl x) e ≤ 2 * (w : ℝ) * (L : ℝ) := by
        by_cases he : (extTrace E (paths e)).Nonempty
        · let tP := subtreeTop D_E.isTree r
            (traceSubtree_exteriorPath_connected D_E (hpaths e) he).1
            (traceSubtree_exteriorPath_connected D_E (hpaths e) he).2
          calc ∑ x : ↥(E : Set V), A (Sum.inl x) e
              ≤ ∑ x : ↥(E : Set V), (if tP ∈ childSubtree D_E Q x then (L : ℝ) else 0) := by
                refine Finset.sum_le_sum fun x _ => ?_
                dsimp only [A]
                split_ifs with ha ht
                · exact_mod_cast hcap e x
                · obtain ⟨_, hmem⟩ := ha
                  exact absurd hmem ht
                · positivity
                · exact le_rfl
            _ = ((Finset.univ.filter (fun x : ↥(E : Set V) => tP ∈ childSubtree D_E Q x)).card : ℝ) * (L : ℝ) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((2 * w : ℕ) : ℝ) * (L : ℝ) := by
                have hm := childSubtree_bag_mult D_E hw Q hQdisj tP
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg L)
            _ = 2 * (w : ℝ) * (L : ℝ) := by push_cast; ring
        · have hzero : ∀ x : ↥(E : Set V), A (Sum.inl x) e = 0 := fun x => by
            dsimp only [A]
            rw [if_neg (fun ⟨he', _⟩ => he he')]
          simp only [hzero, Finset.sum_const_zero]
          positivity
      dsimp only [Δ]
      linarith
    have hAz : ∀ idx : ↥(E : Set V) ⊕ C_port, ∑ e : α, A idx e * ((J : ℝ) / (K : ℝ)) ≤ u idx := by
      rintro (x | c)
      · dsimp only [u]
        have h1 : ∑ e : α, A (Sum.inl x) e * ((J : ℝ) / (K : ℝ)) ≤
            ((J : ℝ) / (K : ℝ)) * ∑ e : α, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun e _ => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg J) (Nat.cast_nonneg K))
          dsimp only [A]
          split_ifs
          · exact le_rfl
          · positivity
        have hswap_nat : ∑ e : α, ((paths' e).toFinset ∩ (Q x ∩ E)).card ≤ D * (D + 1) := by
          have hdouble : ∑ e : α, ((paths' e).toFinset ∩ (Q x ∩ E)).card =
              ∑ y ∈ Q x ∩ E, (Finset.univ.filter (fun e : α => y ∈ (paths' e).toFinset)).card := by
            have hL : ∀ e : α, ((paths' e).toFinset ∩ (Q x ∩ E)).card =
                ∑ y ∈ Q x ∩ E, if y ∈ (paths' e).toFinset then 1 else 0 := fun e => by
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
            simp_rw [hL]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.card_filter]
          rw [hdouble]
          calc ∑ y ∈ Q x ∩ E, (Finset.univ.filter (fun e : α => y ∈ (paths' e).toFinset)).card
              ≤ ∑ _y ∈ Q x ∩ E, (D + 1) := Finset.sum_le_sum fun y hy =>
                hover ⟨y, (Finset.mem_inter.mp hy).2⟩
            _ = (Q x ∩ E).card * (D + 1) := by simp
            _ ≤ D * (D + 1) := Nat.mul_le_mul_right _
                (le_trans (Finset.card_le_card Finset.inter_subset_left) (hQcard x))
        have hswap : ∑ e : α, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) ≤ (D : ℝ) * ((D : ℝ) + 1) := by
          exact_mod_cast hswap_nat
        calc ∑ e : α, A (Sum.inl x) e * ((J : ℝ) / (K : ℝ))
            ≤ ((J : ℝ) / (K : ℝ)) * ∑ e : α, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) := h1
          _ ≤ ((J : ℝ) / (K : ℝ)) * ((D : ℝ) * ((D : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hswap (div_nonneg (Nat.cast_nonneg J) (Nat.cast_nonneg K))
          _ = ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) := by ring
      · dsimp only [A, u]
        rw [← Finset.sum_mul, mul_comm]
        have heq : ∑ e : α, (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ) =
            ∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [endMult_eq_of_same_ends _ _ _ (hends e).1 (hends e).2]
        rw [heq]
    obtain ⟨Z, hZbas, hZside⟩ := matroid_base_rounding M (fun _ => (J : ℝ) / (K : ℝ))
      hz0 hz_rk hz_tot A u Δ hA0 hΔ0 hcol hAz
    obtain ⟨S, hSdisj, hSu, hStree⟩ := hdecomp Z hZbas
    refine ⟨paths', hpaths', S, hends, hSdisj, hStree, ?_, ?_, ?_⟩
    · -- Eq. (6): exterior children bound for every x : ↥(E : Set V).
      intro x
      rw [hSu]
      let Zact := Z.filter (active x)
      let Zomit := Z.filter (fun e => ¬ active x e)
      have hsplit : ∑ e ∈ Z, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) =
          (∑ e ∈ Zact, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ)) +
          (∑ e ∈ Zomit, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not Z (active x) _).symm
      rw [hsplit]
      have hact_le : ∑ e ∈ Zact, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) ≤
          ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) + 2 * Δ := by
        have heq : ∑ e ∈ Zact, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) =
            ∑ e ∈ Z, A (Sum.inl x) e := by
          dsimp only [A, Zact]
          rw [Finset.sum_filter]
        rw [heq]
        exact hZside (Sum.inl x)
      -- Every e ∈ Zomit with nonempty hit on Q x ∩ E must have topU x ∈ traceSubtree(paths e).
      let Zhit := Zomit.filter (fun e => ((paths' e).toFinset ∩ (Q x ∩ E)).Nonempty)
      have hhit_topU : ∀ e ∈ Zhit, topU x ∈ traceSubtree D_E (extTrace E (paths e)) := by
        intro e hehit
        rcases Finset.mem_filter.mp hehit with ⟨heom, hne_hit⟩
        have hnotact : ¬ active x e := (Finset.mem_filter.mp heom).2
        obtain ⟨y, hy⟩ := hne_hit
        rcases Finset.mem_inter.mp hy with ⟨hyp', hyQE⟩
        rcases Finset.mem_inter.mp hyQE with ⟨hyQ, hyE⟩
        have he_orig_ne : (extTrace E (paths e)).Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty] at h0
          have heq := hempty e h0
          have hyext : y ∈ extTrace E (paths e) := by
            rw [← heq]; exact Finset.mem_inter.mpr ⟨hyp', hyE⟩
          rw [h0] at hyext
          exact Finset.notMem_empty y hyext
        have hy_hull : y ∈ traceHull D_E (extTrace E (paths e)) :=
          hfoot e he_orig_ne (Finset.mem_inter.mpr ⟨hyp', hyE⟩)
        rw [mem_traceHull_iff] at hy_hull
        obtain ⟨t, htP, _, hybag⟩ := hy_hull
        have htU : t ∈ childSubtree D_E Q x := by
          refine Finset.mem_union_right _ ?_
          rw [Finset.mem_biUnion]
          exact ⟨⟨y, hyE⟩, by simp [hyQ], by simp [vertSubtree, hybag]⟩
        have hinter : ¬ Disjoint (traceSubtree D_E (extTrace E (paths e))) (childSubtree D_E Q x) :=
          Finset.not_disjoint_iff.mpr ⟨t, htP, htU⟩
        have hor := subtreeTop_mem_or_mem D_E.isTree r
          (traceSubtree_exteriorPath_connected D_E (hpaths e) he_orig_ne).1
          (traceSubtree_exteriorPath_connected D_E (hpaths e) he_orig_ne).2
          (childSubtree_nonempty D_E Q x) (childSubtree_connected D_E Q hQadj x) hinter
        exact hor.resolve_left (fun hmem => hnotact ⟨he_orig_ne, hmem⟩)
      have hhit_card : Zhit.card ≤ w := by
        have hex : ∀ e : ↥Zhit, ∃ u : ↥(E : Set V),
            u.1 ∈ extTrace E (paths e.1) ∧ u ∈ D_E.bag (topU x) := by
          intro e
          have hmem := hhit_topU e.1 e.2
          simp only [traceSubtree, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨u, hu, huE, hubag⟩
          exact ⟨⟨u, huE⟩, hu, hubag⟩
        choose f hftr hfbag using hex
        have hfinj : Function.Injective f := by
          intro e₁ e₂ hfeq
          by_contra hne
          have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
          have h1 := hftr e₁
          have h2 := hftr e₂
          rw [← hfeq] at h2
          exact Finset.disjoint_left.mp (hpath_disj hne') h1 h2
        have hle : Zhit.card ≤ (D_E.bag (topU x)).card := by
          calc Zhit.card = Fintype.card ↥Zhit := (Fintype.card_coe Zhit).symm
            _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
            _ ≤ (D_E.bag (topU x)).card := Finset.card_le_card fun u hu => by
                rcases Finset.mem_image.mp hu with ⟨e, _, rfl⟩; exact hfbag e
        exact le_of_lt (lt_of_le_of_lt hle (hw (topU x)))
      have homit_le : ∑ e ∈ Zomit, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) ≤ (w : ℝ) * (L : ℝ) := by
        have hsum_eq : ∑ e ∈ Zomit, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) =
            ∑ e ∈ Zhit, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun e heom henot => ?_
          have hnotne : ¬ ((paths' e).toFinset ∩ (Q x ∩ E)).Nonempty := fun h =>
            henot (Finset.mem_filter.mpr ⟨heom, h⟩)
          rw [Finset.not_nonempty_iff_eq_empty.mp hnotne, Finset.card_empty, Nat.cast_zero]
        rw [hsum_eq]
        calc ∑ e ∈ Zhit, (((paths' e).toFinset ∩ (Q x ∩ E)).card : ℝ)
            ≤ ∑ _e ∈ Zhit, (L : ℝ) := Finset.sum_le_sum fun e _ => by exact_mod_cast hcap e x
          _ = (Zhit.card : ℝ) * (L : ℝ) := by simp
          _ ≤ (w : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hhit_card) (Nat.cast_nonneg L)
      dsimp only [Δ, L] at hact_le homit_le ⊢
      linarith
    · -- Eq. (7a): exterior vertex load ≤ D + 1.
      intro v
      rw [hSu]
      exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ Z))) (hover v)
    · -- Eq. (7b): core port class load.
      intro c
      rw [hSu]
      have h1 := hZside (Sum.inr c)
      dsimp only [A, u, Δ, L] at h1
      linarith
  · -- Degenerate case: D_E.I is empty, so E is empty.
    have hE_empty : IsEmpty ↥(E : Set V) := ⟨fun x => by
      obtain ⟨t, _⟩ := D_E.cover x
      exact hI ⟨t⟩⟩
    let A : C_port → α → ℝ := fun c e =>
      (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ)
    let u : C_port → ℝ := fun c =>
      ((J : ℝ) / (K : ℝ)) *
        ∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ)
    obtain ⟨Z, hZbas, hZside⟩ := matroid_base_rounding M (fun _ => (J : ℝ) / (K : ℝ))
      hz0 hz_rk hz_tot A u 2 (fun _ _ => Nat.cast_nonneg _) (by norm_num)
      (fun e => sum_endMult_le_two portClass hPort_disj (paths' e) (isExteriorPath_ne_nil (hpaths' e)))
      (fun c => by
        dsimp only [A, u]
        rw [← Finset.sum_mul, mul_comm]
        have heq : ∑ e : α, (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ) =
            ∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ) :=
          Finset.sum_congr rfl fun e _ => by
            rw [endMult_eq_of_same_ends _ _ _ (hends e).1 (hends e).2]
        rw [heq])
    obtain ⟨S, hSdisj, hSu, hStree⟩ := hdecomp Z hZbas
    refine ⟨paths', hpaths', S, hends, hSdisj, hStree, fun x => hE_empty.elim x,
      fun v => hE_empty.elim v, fun c => ?_⟩
    rw [hSu]
    have h1 := hZside c
    dsimp only [A, u] at h1
    have hnn : (0 : ℝ) ≤ 4 * (w : ℝ) * ((8 * w : ℕ) : ℝ) := by positivity
    linarith

omit [Fintype V] in
/-- **Stage 2 Core-Rich Protection Theorem (`stage2_select_two_trees`, Link 6 Eq. (8)):**
Given `q ≥ 2` pairwise disjoint spanning trees realized by globally pairwise vertex-disjoint
exterior paths `paths : α → List V` and pairwise disjoint neighbor pools `Q` (`|Q x| ≤ D`),
rounding in the `2`-fold graphic matroid union `M_G^{(2)}` selects two pairwise disjoint spanning
trees `T₁, T₂ ⊆ α` such that for every `x : ↥(E : Set V)`, the number of core children in
`Q x \ E` hit by `T₁ ∪ T₂` is at most `(2 / q) * D + 4`. -/
theorem stage2_select_two_trees
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {E : Finset V} {D q : ℕ}
    (hq : 2 ≤ q)
    (Q : ↥(E : Set V) → Finset V)
    (hQcard : ∀ x : ↥(E : Set V), (Q x).card ≤ D)
    (hQdisj : Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)))
    (src dst : α → W)
    (T : Fin q → Finset α)
    (hT_disj : Pairwise (fun t₁ t₂ => Disjoint (T t₁) (T t₂)))
    (hT_cover : Finset.univ.biUnion T = Finset.univ)
    (hT_tree : ∀ t : Fin q, IsSpanningTree src dst (T t))
    (paths : α → List V)
    (hpaths : ∀ e : α, IsExteriorPath G E (paths e))
    (hpath_vdisj : Pairwise (fun e₁ e₂ => Disjoint (paths e₁).toFinset (paths e₂).toFinset)) :
    ∃ T₁ T₂ : Finset α,
      Disjoint T₁ T₂ ∧
      IsSpanningTree src dst T₁ ∧
      IsSpanningTree src dst T₂ ∧
      ∀ x : ↥(E : Set V),
        ((((T₁ ∪ T₂).biUnion (fun e => (paths e).toFinset)) ∩ (Q x \ E)).card : ℝ) ≤
          ((2 : ℝ) / (q : ℝ)) * (D : ℝ) + 4 := by
  classical
  let M := (graphicMatroid src dst).kUnion 2
  obtain ⟨_, hz0, hz_rk, hz_tot, hdecomp⟩ :=
    graphicMatroid_kUnion_uniform_base src dst (by omega : 1 ≤ q) hq T hT_disj hT_cover hT_tree
  let A : ↥(E : Set V) → α → ℝ := fun x e =>
    (endMult (Q x \ E) (paths e) (isExteriorPath_ne_nil (hpaths e)) : ℝ)
  let u : ↥(E : Set V) → ℝ := fun _ => ((2 : ℝ) / (q : ℝ)) * (D : ℝ)
  have hQdiff_disj : Pairwise (fun x₁ x₂ : ↥(E : Set V) => Disjoint (Q x₁ \ E) (Q x₂ \ E)) :=
    fun x₁ x₂ hne => Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset (hQdisj hne)
  have hcol : ∀ e : α, ∑ x : ↥(E : Set V), A x e ≤ 2 := fun e =>
    sum_endMult_le_two (fun x => Q x \ E) hQdiff_disj (paths e) (isExteriorPath_ne_nil (hpaths e))
  have hhit_eq : ∀ (S : Finset α) (x : ↥(E : Set V)),
      ((S.biUnion (fun e => (paths e).toFinset)) ∩ (Q x \ E)).card =
        ∑ e ∈ S, endMult (Q x \ E) (paths e) (isExteriorPath_ne_nil (hpaths e)) := by
    intro S x
    have hbi : (S.biUnion (fun e => (paths e).toFinset)) ∩ (Q x \ E) =
        S.biUnion (fun e => (paths e).toFinset ∩ (Q x \ E)) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨e, he, hv⟩, hQ⟩ => ⟨e, he, hv, hQ⟩, fun ⟨e, he, hv, hQ⟩ => ⟨⟨e, he, hv⟩, hQ⟩⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun e _ =>
        card_inter_core_eq_endMult Finset.sdiff_disjoint (hpaths e)
    · intro e₁ _ e₂ _ hne
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hpath_vdisj hne)
  have hAz : ∀ x : ↥(E : Set V), ∑ e : α, A x e * ((2 : ℝ) / (q : ℝ)) ≤ u x := by
    intro x
    dsimp only [A, u]
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_nat : ∑ e : α, endMult (Q x \ E) (paths e) (isExteriorPath_ne_nil (hpaths e)) ≤ D := by
      rw [← hhit_eq Finset.univ x]
      exact le_trans (Finset.card_le_card Finset.inter_subset_right)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) (hQcard x))
    exact_mod_cast hsum_nat
  obtain ⟨Z, hZbas, hZside⟩ := matroid_base_rounding M (fun _ => (2 : ℝ) / (q : ℝ))
    hz0 hz_rk hz_tot A u 2 (fun _ _ => Nat.cast_nonneg _) (by norm_num) hcol hAz
  obtain ⟨S, hSdisj, hSu, hStree⟩ := hdecomp Z hZbas
  have hZeq : S 0 ∪ S 1 = Z := by
    rw [← hSu]
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_two]
  refine ⟨S 0, S 1, hSdisj (by decide), hStree 0, hStree 1, fun x => ?_⟩
  rw [hZeq, hhit_eq Z x, Nat.cast_sum]
  have h1 := hZside x
  dsimp only [A, u] at h1
  linarith

omit [Fintype V] in
/-- Specialization of `stage2_select_two_trees` to `16` globally vertex-disjoint trees (`16 → 2`),
yielding at most `D / 8 + 4` used core children per exterior vertex (strictly `< D / 2 - 3` for
all `D ≥ 24`). -/
theorem stage2_select_two_trees_16
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph V} {E : Finset V} {D : ℕ}
    (Q : ↥(E : Set V) → Finset V)
    (hQcard : ∀ x : ↥(E : Set V), (Q x).card ≤ D)
    (hQdisj : Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)))
    (src dst : α → W)
    (T : Fin 16 → Finset α)
    (hT_disj : Pairwise (fun t₁ t₂ => Disjoint (T t₁) (T t₂)))
    (hT_cover : Finset.univ.biUnion T = Finset.univ)
    (hT_tree : ∀ t : Fin 16, IsSpanningTree src dst (T t))
    (paths : α → List V)
    (hpaths : ∀ e : α, IsExteriorPath G E (paths e))
    (hpath_vdisj : Pairwise (fun e₁ e₂ => Disjoint (paths e₁).toFinset (paths e₂).toFinset)) :
    ∃ T₁ T₂ : Finset α,
      Disjoint T₁ T₂ ∧
      IsSpanningTree src dst T₁ ∧
      IsSpanningTree src dst T₂ ∧
      ∀ x : ↥(E : Set V),
        ((((T₁ ∪ T₂).biUnion (fun e => (paths e).toFinset)) ∩ (Q x \ E)).card : ℝ) ≤
          (D : ℝ) / 8 + 4 := by
  obtain ⟨T₁, T₂, hdisj, h1, h2, hbd⟩ :=
    stage2_select_two_trees (by omega : 2 ≤ 16) Q hQcard hQdisj src dst T hT_disj hT_cover
      hT_tree paths hpaths hpath_vdisj
  refine ⟨T₁, T₂, hdisj, h1, h2, fun x => ?_⟩
  have hx := hbd x
  norm_num at hx ⊢
  linarith

end Stage1AndStage2

end BoundedTreeAlphaToughness

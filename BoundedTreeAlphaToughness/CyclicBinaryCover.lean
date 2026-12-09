import BoundedTreeAlphaToughness.AlternatingComb
import BoundedTreeAlphaToughness.MultipartiteAbsorption

/-!
# Cyclic Binary Digraph Covers and Parity Assembly

Formalization of Sections 6.3–6.4 (Lemmas 6.6, 6.7, and the path-family assembly of Lemma 6.8):
1. Path lifting utilities (`CorePath.mono`, `CorePath.castGraphCore`, `OpenPath.mono`,
   `OpenPath.castGraphCore`, `OpenPath.extendList`, `addEdge`).
2. **Lemma 6.6** (`rooted_binary_tree_covers`): closed and open covers of a finite rooted binary
   tree with exterior nonleaves and core leaves.
3. **Lemma 6.7** (`cyclic_binary_digraph_cover`): structural decomposition of a finite loopless
   binary digraph with indegree `≤ 1` (allowing opposite arcs) into rooted binary trees and
   unicyclic directed components, together with open covers at any chosen subset `R` of
   indegree-0 vertices and closed covers on all remaining components (handling cycles of length
   `k ≥ 3` and `k = 2` uniformly).
4. **Lemma 6.8 — Path-Family Assembly**:
   - `cyclic_binary_parity_assembly`: ordinary prescribed core-to-core path family with connected,
     even core multigraph and explicit core-port provenance.
   - `cyclic_binary_endpoint_assembly`: endpoint version on `addEdge G u v` with a compulsory
     `u`–`v` path whose only possibly-artificial edge is `uv`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

/-! ## Section 0: Path Lifting, Extension, and Graph Utilities -/

section PathUtilities

variable {V : Type*}

/-- Lift a `CorePath` along a subgraph inclusion `G₁ ≤ G₂`. -/
def CorePath.mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : CorePath G₂ C where
  verts := p.verts
  nodup := p.nodup
  chain := p.chain.imp fun _ _ hadj => h hadj
  two_le_length := p.two_le_length
  head_mem := p.head_mem
  last_mem := p.last_mem
  internal_not_mem := p.internal_not_mem

@[simp] lemma CorePath.mono_verts {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).verts = p.verts := rfl

@[simp] lemma CorePath.mono_startVert {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).startVert = p.startVert := rfl

@[simp] lemma CorePath.mono_endVert {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).endVert = p.endVert := rfl

/-- Lift an `OpenPath` along a subgraph inclusion `G₁ ≤ G₂`. -/
def OpenPath.mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : OpenPath G₁ C) : OpenPath G₂ C where
  verts := p.verts
  nodup := p.nodup
  chain := p.chain.imp fun _ _ hadj => h hadj
  ne_nil := p.ne_nil
  head_mem := p.head_mem
  tail_not_mem := p.tail_not_mem

@[simp] lemma OpenPath.mono_verts {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : OpenPath G₁ C) : (p.mono h).verts = p.verts := rfl

@[simp] lemma OpenPath.mono_startVert {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : OpenPath G₁ C) : (p.mono h).startVert = p.startVert := rfl

@[simp] lemma OpenPath.mono_endVert {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : OpenPath G₁ C) : (p.mono h).endVert = p.endVert := rfl

lemma addEdge_adj_uv (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (addEdge G u v).Adj u v :=
  Or.inr ⟨by simp, huv⟩

lemma addEdge_adj_iff (G : SimpleGraph V) {u v x y : V} (huv : u ≠ v) :
    (addEdge G u v).Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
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

section DecEq

variable [DecidableEq V]

@[simp] lemma CorePath.mono_vertSet {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).vertSet = p.vertSet := rfl

@[simp] lemma CorePath.mono_internalSet {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).internalSet = p.internalSet := rfl

@[simp] lemma CorePath.mono_endpoints {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : CorePath G₁ C) : (p.mono h).endpoints = p.endpoints := rfl

@[simp] lemma OpenPath.mono_vertSet {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (p : OpenPath G₁ C) : (p.mono h).vertSet = p.vertSet := rfl

/-- Lift a `CorePath` to a larger graph `G₂` and larger core set `C₂` when its internals avoid `C₂`. -/
def CorePath.castGraphCore {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : CorePath G₁ C₁)
    (hint : Disjoint p.internalSet C₂) : CorePath G₂ C₂ where
  verts := p.verts
  nodup := p.nodup
  chain := p.chain.imp fun _ _ hadj => hG hadj
  two_le_length := p.two_le_length
  head_mem := hC p.head_mem
  last_mem := hC p.last_mem
  internal_not_mem := fun _ hv =>
    Finset.disjoint_left.mp hint (List.mem_toFinset.mpr hv)

@[simp] lemma CorePath.castGraphCore_vertSet {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : CorePath G₁ C₁) (hint : Disjoint p.internalSet C₂) :
    (p.castGraphCore hG hC hint).vertSet = p.vertSet := rfl

@[simp] lemma CorePath.castGraphCore_internalSet {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : CorePath G₁ C₁) (hint : Disjoint p.internalSet C₂) :
    (p.castGraphCore hG hC hint).internalSet = p.internalSet := rfl

@[simp] lemma CorePath.castGraphCore_endpoints {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : CorePath G₁ C₁) (hint : Disjoint p.internalSet C₂) :
    (p.castGraphCore hG hC hint).endpoints = p.endpoints := rfl

/-- Lift an `OpenPath` to a larger graph `G₂` and larger core set `C₂` when its tail avoids `C₂`. -/
def OpenPath.castGraphCore {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : OpenPath G₁ C₁)
    (htail : ∀ v ∈ p.verts.tail, v ∉ C₂) : OpenPath G₂ C₂ where
  verts := p.verts
  nodup := p.nodup
  chain := p.chain.imp fun _ _ hadj => hG hadj
  ne_nil := p.ne_nil
  head_mem := hC p.head_mem
  tail_not_mem := htail

@[simp] lemma OpenPath.castGraphCore_vertSet {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) (p : OpenPath G₁ C₁)
    (htail : ∀ v ∈ p.verts.tail, v ∉ C₂) :
    (p.castGraphCore hG hC htail).vertSet = p.vertSet := rfl

@[simp] lemma pathListVerts_map_mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (L : List (CorePath G₁ C)) :
    pathListVerts (L.map (CorePath.mono h)) = pathListVerts L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ih]

@[simp] lemma pathListInternals_map_mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (L : List (CorePath G₁ C)) :
    pathListInternals (L.map (CorePath.mono h)) = pathListInternals L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ih]

@[simp] lemma pathListEndpoints_map_mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    (L : List (CorePath G₁ C)) :
    pathListEndpoints (L.map (CorePath.mono h)) = pathListEndpoints L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp [ih]

lemma pairwise_disj_map_mono {G₁ G₂ : SimpleGraph V} {C : Finset V} (h : G₁ ≤ G₂)
    {L : List (CorePath G₁ C)}
    (hpw : L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)) :
    (L.map (CorePath.mono h)).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
  rw [List.pairwise_map]
  exact hpw.imp fun hdisj => by simpa using hdisj

/-- Extend an `OpenPath` by appending a nonempty `Nodup` `G.Adj`-chain of non-core vertices. -/
def OpenPath.extendList {G : SimpleGraph V} {C : Finset V}
    (p : OpenPath G C) (L : List V) (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hnotC : ∀ v ∈ L, v ∉ C)
    (hdisj : Disjoint p.vertSet L.toFinset)
    (hadj : G.Adj p.endVert (L.head hne)) : OpenPath G C where
  verts := p.verts ++ L
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, hnd, ?_⟩
    intro a ha b hb hab
    subst hab
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  chain := by
    refine p.chain.append hch ?_
    intro u hu v hv
    rw [List.getLast?_eq_some_getLast p.ne_nil] at hu
    rw [List.head?_eq_some_head hne] at hv
    simp only [Option.mem_def, Option.some.injEq] at hu hv
    subst hu hv
    exact hadj
  ne_nil := by simp [p.ne_nil]
  head_mem := by
    rw [List.head_append_of_ne_nil p.ne_nil]
    exact p.head_mem
  tail_not_mem := by
    intro v hv
    rw [List.tail_append_of_ne_nil p.ne_nil, List.mem_append] at hv
    rcases hv with hp | hL
    · exact p.tail_not_mem v hp
    · exact hnotC v hL

@[simp] lemma OpenPath.extendList_startVert {G : SimpleGraph V} {C : Finset V}
    (p : OpenPath G C) (L : List V) (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (hnotC : ∀ v ∈ L, v ∉ C)
    (hdisj : Disjoint p.vertSet L.toFinset) (hadj : G.Adj p.endVert (L.head hne)) :
    (p.extendList L hne hnd hch hnotC hdisj hadj).startVert = p.startVert := by
  simp [extendList, startVert, List.head_append_of_ne_nil p.ne_nil]

@[simp] lemma OpenPath.extendList_endVert {G : SimpleGraph V} {C : Finset V}
    (p : OpenPath G C) (L : List V) (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (hnotC : ∀ v ∈ L, v ∉ C)
    (hdisj : Disjoint p.vertSet L.toFinset) (hadj : G.Adj p.endVert (L.head hne)) :
    (p.extendList L hne hnd hch hnotC hdisj hadj).endVert = L.getLast hne := by
  simp [extendList, endVert, List.getLast_append_of_ne_nil _ hne]

@[simp] lemma OpenPath.extendList_vertSet {G : SimpleGraph V} {C : Finset V}
    (p : OpenPath G C) (L : List V) (hne : L ≠ [])
    (hnd : L.Nodup) (hch : L.IsChain G.Adj) (hnotC : ∀ v ∈ L, v ∉ C)
    (hdisj : Disjoint p.vertSet L.toFinset) (hadj : G.Adj p.endVert (L.head hne)) :
    (p.extendList L hne hnd hch hnotC hdisj hadj).vertSet = p.vertSet ∪ L.toFinset := by
  ext v
  simp [extendList, vertSet]

/-- Lifting an `ExtBinTree.Valid` predicate along `G₁ ≤ G₂` and `C₁ ⊆ C₂` when internal vertices
avoid `C₂`. -/
lemma ExtBinTree.Valid.castGraphCore {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) :
    ∀ {T : ExtBinTree V}, T.Valid G₁ C₁ → Disjoint T.internalVerts C₂ → T.Valid G₂ C₂
  | .leaf _, hc, _ => hC hc
  | .node _ l r, h, hdisj => by
    rcases h with ⟨_, hadjL, hadjR, hxL, hxR, hLR, hl, hr⟩
    rw [ExtBinTree.internalVerts, Finset.disjoint_insert_left, Finset.disjoint_union_left] at hdisj
    exact ⟨hdisj.1, hG hadjL, hG hadjR, hxL, hxR, hLR,
      hl.castGraphCore hG hC hdisj.2.1, hr.castGraphCore hG hC hdisj.2.2⟩

end DecEq

end PathUtilities

/-! ## Section 1: Lemma 6.6 — Rooted Binary Tree Covers -/

section Lemma6_6

variable {V : Type*} [DecidableEq V]

/-- **Lemma 6.6** (Closed and open covers of a finite rooted binary tree):
Given a valid finite rooted binary tree `T` in `G` whose nonleaves are exterior vertices (`∉ C`)
with two children and whose leaves lie in the core `C`:
1. There is a **closed cover** `closedPaths` of pairwise vertex-disjoint core-to-core simple paths
   inside `T.vertSet` whose internal vertices are exactly `T.internalVerts`.
2. There is an **open cover** `(openClosed, openPath)` consisting of pairwise vertex-disjoint
   core-to-core simple paths `openClosed` disjoint from a simple path `openPath` between a core
   leaf `openPath.startVert ∈ T.leafSet ⊆ C` and the root `openPath.endVert = T.root` (so
   `openPath.verts.reverse` runs from `T.root` to that core leaf), inside `T.vertSet`, covering
   all of `T.internalVerts`. When `T = .leaf c`, `openPath.verts = [c]` and `openClosed = []`. -/
theorem rooted_binary_tree_covers {G : SimpleGraph V} {C : Finset V}
    (T : ExtBinTree V) (hT : T.Valid G C) :
    (∃ closedPaths : List (CorePath G C),
      closedPaths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListVerts closedPaths ⊆ T.vertSet ∧
      pathListInternals closedPaths = T.internalVerts) ∧
    (∃ (openClosed : List (CorePath G C)) (openPath : OpenPath G C),
      openClosed.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts openClosed) openPath.vertSet ∧
      openPath.startVert ∈ T.leafSet ∧
      openPath.endVert = T.root ∧
      pathListVerts openClosed ∪ openPath.vertSet ⊆ T.vertSet ∧
      pathListInternals openClosed ∪ (openPath.vertSet \ C) = T.internalVerts ∧
      (∀ c, T = .leaf c → openClosed = [] ∧ openPath.verts = [c])) := by
  let d := buildTreeCover G C T hT
  refine ⟨⟨d.paths0, d.disj0, d.verts0_sub, d.internal0_eq⟩,
    ⟨d.paths1, d.open1, d.disj1, d.disj1_open, ?_, d.open1_end, d.verts1_sub, d.internal1_eq, ?_⟩⟩
  · rw [d.open1_start]
    exact T.leftmostLeaf_mem_leafSet
  · intro c hc
    subst hc
    exact ⟨rfl, rfl⟩

end Lemma6_6

/-! ## Section 2: Finite Binary Digraphs and Structural Decomposition -/

section BinaryDigraphStructure

variable {V : Type*} [DecidableEq V]

/-- A finite loopless directed graph on `E' ⊔ C'` in which every vertex of `E'` has two distinct
outneighbors in `E' ∪ C'`, every vertex of `C'` has outdegree `0`, and every vertex has indegree
at most `1` (encoded equivalently by pairwise disjointness of `out x` across `x ∈ E'`).
Oppositely directed arcs `x → y` and `y → x` on the same underlying edge are permitted. -/
structure BinaryDigraph (V : Type*) [DecidableEq V] where
  E' : Finset V
  C' : Finset V
  out : V → Finset V
  disj_EC : Disjoint E' C'
  out_card : ∀ x ∈ E', (out x).card = 2
  out_sub : ∀ x ∈ E', out x ⊆ E' ∪ C'
  out_loopless : ∀ x ∈ E', x ∉ out x
  out_disj : ∀ x ∈ E', ∀ y ∈ E', x ≠ y → Disjoint (out x) (out y)

namespace BinaryDigraph

variable (D : BinaryDigraph V)

/-- Full vertex set `E' ∪ C'` of `D`. -/
def verts : Finset V := D.E' ∪ D.C'

/-- Underlying simple graph of `D` (merging any oppositely directed pair `x → y, y → x` into a
single undirected edge). -/
def underlyingGraph : SimpleGraph V where
  Adj u v := (u ∈ D.E' ∧ v ∈ D.out u) ∨ (v ∈ D.E' ∧ u ∈ D.out v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨hx, hm⟩ | ⟨hx, hm⟩
    · exact D.out_loopless x hx hm
    · exact D.out_loopless x hx hm⟩

lemma underlyingGraph_adj_of_out {x y : V} (hx : x ∈ D.E') (hy : y ∈ D.out x) :
    D.underlyingGraph.Adj x y :=
  Or.inl ⟨hx, hy⟩

/-- Unique predecessor of `v` in `D` (if any). -/
noncomputable def pred? (v : V) : Option V := by
  classical
  exact if h : ∃ x ∈ D.E', v ∈ D.out x then some (Classical.choose h) else none

lemma pred?_eq_some_iff {v x : V} : D.pred? v = some x ↔ x ∈ D.E' ∧ v ∈ D.out x := by
  classical
  unfold pred?
  constructor
  · intro h
    split_ifs at h with hex
    · injection h with hEq
      rw [← hEq]
      exact Classical.choose_spec hex
  · rintro ⟨hx, hv⟩
    have hex : ∃ y ∈ D.E', v ∈ D.out y := ⟨x, hx, hv⟩
    rw [dif_pos hex]
    congr 1
    have hspec := Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (D.out_disj _ hspec.1 x hx hne) hspec.2 hv

lemma pred?_eq_none_iff {v : V} : D.pred? v = none ↔ ∀ x ∈ D.E', v ∉ D.out x := by
  classical
  unfold pred?
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]
    rcases hex with ⟨x, hx, hv⟩
    exact ⟨x, hx, hv⟩
  · simp only [true_iff]
    intro x hx hv
    exact hex ⟨x, hx, hv⟩

/-- Indegree-0 vertices of `D` (roots of rooted binary tree components). -/
noncomputable def roots : Finset V := by
  classical
  exact D.verts.filter (fun v => D.pred? v = none)

lemma mem_roots_iff {v : V} :
    v ∈ D.roots ↔ v ∈ D.verts ∧ ∀ x ∈ D.E', v ∉ D.out x := by
  classical
  simp [roots, pred?_eq_none_iff]

/-- Follow predecessors backwards `n` steps from `v`. -/
noncomputable def iterPred (D : BinaryDigraph V) (v : V) : ℕ → Option V
  | 0 => some v
  | n + 1 => (iterPred D v n).bind D.pred?

@[simp] lemma iterPred_zero (v : V) : D.iterPred v 0 = some v := rfl

lemma iterPred_succ (v : V) (n : ℕ) :
    D.iterPred v (n + 1) = (D.iterPred v n).bind D.pred? := rfl

lemma iterPred_one (v : V) : D.iterPred v 1 = D.pred? v := rfl

lemma iterPred_add (v : V) (m n : ℕ) :
    D.iterPred v (m + n) = (D.iterPred v m).bind (fun w => D.iterPred w n) := by
  induction n with
  | zero => simp [iterPred]
  | succ n ih =>
    rw [← Nat.add_assoc, iterPred_succ, ih, Option.bind_assoc]
    rfl

lemma iterPred_mem_E'_of_pos {v w : V} {n : ℕ} (hn : 0 < n) (h : D.iterPred v n = some w) :
    w ∈ D.E' := by
  cases n with
  | zero => omega
  | succ k =>
    rw [iterPred_succ] at h
    cases hk : D.iterPred v k with
    | none => simp [hk] at h
    | some u =>
      simp only [hk, Option.bind_some] at h
      exact (D.pred?_eq_some_iff.mp h).1

lemma iterPred_mem_verts {v w : V} (hv : v ∈ D.verts) {n : ℕ} (h : D.iterPred v n = some w) :
    w ∈ D.verts := by
  cases n with
  | zero =>
    simp only [iterPred_zero, Option.some.injEq] at h
    exact h ▸ hv
  | succ k =>
    exact Finset.mem_union_left _ (D.iterPred_mem_E'_of_pos (Nat.succ_pos k) h)

/-- A vertex lies on a directed cycle of `D` iff following `pred?` returns to it in `k ≥ 1` steps. -/
def IsCycleVert (v : V) : Prop :=
  ∃ k : ℕ, 0 < k ∧ D.iterPred v k = some v

/-- The set of directed-cycle vertices of `D`. -/
noncomputable def cycleVerts : Finset V := by
  classical
  exact D.verts.filter (fun v => D.IsCycleVert v)

/-- The set of non-cycle vertices of `D`. -/
noncomputable def nonCycleVerts : Finset V := by
  classical
  exact D.verts.filter (fun v => ¬ D.IsCycleVert v)

lemma isCycleVert_mem_E' {v : V} (hv : D.IsCycleVert v) : v ∈ D.E' := by
  rcases hv with ⟨k, hk, hiter⟩
  exact D.iterPred_mem_E'_of_pos hk hiter

lemma isCycleVert_mem_verts {v : V} (hv : D.IsCycleVert v) : v ∈ D.verts :=
  Finset.mem_union_left _ (D.isCycleVert_mem_E' hv)

lemma mem_cycleVerts_iff {v : V} : v ∈ D.cycleVerts ↔ D.IsCycleVert v := by
  classical
  simp only [cycleVerts, Finset.mem_filter, and_iff_right_iff_imp]
  exact D.isCycleVert_mem_verts

lemma mem_nonCycleVerts_iff {v : V} :
    v ∈ D.nonCycleVerts ↔ v ∈ D.verts ∧ ¬ D.IsCycleVert v := by
  classical
  simp [nonCycleVerts]

lemma isCycleVert_pred? {v : V} (hv : D.IsCycleVert v) :
    ∃ u : V, D.pred? v = some u ∧ D.IsCycleVert u := by
  rcases hv with ⟨k, hk, hiter⟩
  have h1 : D.iterPred v (1 + (k - 1)) = some v := by
    rwa [show 1 + (k - 1) = k by omega]
  rw [iterPred_add, iterPred_one] at h1
  cases hp : D.pred? v with
  | none => simp [hp] at h1
  | some u =>
    simp only [hp, Option.bind_some] at h1
    refine ⟨u, rfl, k, hk, ?_⟩
    rw [show k = (k - 1) + 1 by omega, iterPred_succ, h1, Option.bind_some, hp]

lemma isCycleVert_of_pred? {y x : V} (hpred : D.pred? y = some x) (hy : D.IsCycleVert y) :
    D.IsCycleVert x := by
  obtain ⟨u, hu, huC⟩ := D.isCycleVert_pred? hy
  rw [hpred] at hu
  injection hu with hEq
  exact hEq ▸ huC

lemma not_isCycleVert_of_out {x y : V} (hx : x ∈ D.E') (hxN : ¬ D.IsCycleVert x)
    (hy : y ∈ D.out x) : ¬ D.IsCycleVert y := by
  intro hyC
  exact hxN (D.isCycleVert_of_pred? (D.pred?_eq_some_iff.mpr ⟨hx, hy⟩) hyC)

/-- Minimal positive period of a cycle vertex under `pred?`. -/
noncomputable def minPeriod (v : V) (hv : D.IsCycleVert v) : ℕ := by
  classical
  exact Nat.find hv

lemma minPeriod_pos {v : V} (hv : D.IsCycleVert v) : 0 < D.minPeriod v hv := by
  classical
  exact (Nat.find_spec hv).1

lemma iterPred_minPeriod {v : V} (hv : D.IsCycleVert v) :
    D.iterPred v (D.minPeriod v hv) = some v := by
  classical
  exact (Nat.find_spec hv).2

lemma two_le_minPeriod {v : V} (hv : D.IsCycleVert v) : 2 ≤ D.minPeriod v hv := by
  have hpos := D.minPeriod_pos hv
  by_contra hlt
  have heq1 : D.minPeriod v hv = 1 := by omega
  have h1 := D.iterPred_minPeriod hv
  rw [heq1, iterPred_one] at h1
  exact D.out_loopless v (D.pred?_eq_some_iff.mp h1).1 (D.pred?_eq_some_iff.mp h1).2

lemma iterPred_mul_minPeriod {v : V} (hv : D.IsCycleVert v) (q : ℕ) :
    D.iterPred v (D.minPeriod v hv * q) = some v := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, iterPred_add, ih, Option.bind_some, D.iterPred_minPeriod hv]

lemma iterPred_mod_minPeriod {v : V} (hv : D.IsCycleVert v) (n : ℕ) :
    D.iterPred v n = D.iterPred v (n % D.minPeriod v hv) := by
  conv_lhs => rw [← Nat.div_add_mod n (D.minPeriod v hv)]
  rw [iterPred_add, D.iterPred_mul_minPeriod hv, Option.bind_some]

lemma iterPred_eq_self_iff_dvd {v : V} (hv : D.IsCycleVert v) (n : ℕ) :
    D.iterPred v n = some v ↔ D.minPeriod v hv ∣ n := by
  classical
  constructor
  · intro h
    rw [D.iterPred_mod_minPeriod hv] at h
    have hlt : n % D.minPeriod v hv < D.minPeriod v hv := Nat.mod_lt n (D.minPeriod_pos hv)
    have hnot : ¬ (0 < n % D.minPeriod v hv ∧ D.iterPred v (n % D.minPeriod v hv) = some v) :=
      Nat.find_min hv hlt
    have h0 : n % D.minPeriod v hv = 0 := by
      by_contra hne
      exact hnot ⟨Nat.pos_of_ne_zero hne, h⟩
    exact Nat.dvd_of_mod_eq_zero h0
  · rintro ⟨q, rfl⟩
    exact D.iterPred_mul_minPeriod hv q

lemma iterPred_isSome_of_isCycleVert {v : V} (hv : D.IsCycleVert v) (n : ℕ) :
    (D.iterPred v n).isSome := by
  have h1 : D.iterPred v (n % D.minPeriod v hv + (D.minPeriod v hv - n % D.minPeriod v hv)) =
      some v := by
    have hlt := Nat.mod_lt n (D.minPeriod_pos hv)
    rw [show n % D.minPeriod v hv + (D.minPeriod v hv - n % D.minPeriod v hv) = D.minPeriod v hv
      by omega]
    exact D.iterPred_minPeriod hv
  rw [iterPred_add] at h1
  rw [D.iterPred_mod_minPeriod hv]
  cases h : D.iterPred v (n % D.minPeriod v hv) with
  | none => simp [h] at h1
  | some _ => rfl

lemma iterPred_isCycleVert {v w : V} (hv : D.IsCycleVert v) {n : ℕ}
    (h : D.iterPred v n = some w) : D.IsCycleVert w := by
  refine ⟨D.minPeriod v hv, D.minPeriod_pos hv, ?_⟩
  have h1 : D.iterPred v (n + D.minPeriod v hv) = D.iterPred v (D.minPeriod v hv + n) := by
    rw [Nat.add_comm]
  rw [iterPred_add, h, Option.bind_some] at h1
  rw [iterPred_add, D.iterPred_minPeriod hv, Option.bind_some, h] at h1
  exact h1

lemma iterPred_inj_lt_minPeriod {v : V} (hv : D.IsCycleVert v) {i j : ℕ}
    (hi : i < D.minPeriod v hv) (hj : j < D.minPeriod v hv)
    (heq : D.iterPred v i = D.iterPred v j) : i = j := by
  classical
  have aux : ∀ a b : ℕ, a < b → b < D.minPeriod v hv →
      D.iterPred v a = D.iterPred v b → False := by
    intro a b hab hb heq'
    let p := D.minPeriod v hv
    have hsum : D.iterPred v (a + (p - b)) = some v := by
      rw [iterPred_add, heq', ← iterPred_add,
        show b + (p - b) = p by omega]
      exact D.iterPred_minPeriod hv
    have hpos : 0 < a + (p - b) := by omega
    have hlt : a + (p - b) < p := by omega
    exact Nat.find_min hv hlt ⟨hpos, hsum⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux i j hlt hj heq
  · exact aux j i hgt hi heq.symm

/-- The predecessor of a cycle vertex on its directed cycle. -/
noncomputable def prevCyc (v : V) (hv : D.IsCycleVert v) : V :=
  (D.iterPred v 1).get (D.iterPred_isSome_of_isCycleVert hv 1)

lemma pred?_eq_some_prevCyc {v : V} (hv : D.IsCycleVert v) :
    D.pred? v = some (D.prevCyc v hv) := by
  simp [prevCyc, ← iterPred_one]

lemma prevCyc_isCycleVert {v : V} (hv : D.IsCycleVert v) :
    D.IsCycleVert (D.prevCyc v hv) :=
  D.isCycleVert_of_pred? (D.pred?_eq_some_prevCyc hv) hv

/-- The unique cycle outneighbor of a cycle vertex `v`. -/
noncomputable def nextCyc (v : V) (hv : D.IsCycleVert v) : V :=
  (D.iterPred v (D.minPeriod v hv - 1)).get
    (D.iterPred_isSome_of_isCycleVert hv (D.minPeriod v hv - 1))

lemma iterPred_pred_minPeriod {v : V} (hv : D.IsCycleVert v) :
    D.iterPred v (D.minPeriod v hv - 1) = some (D.nextCyc v hv) := by
  simp [nextCyc]

lemma pred?_nextCyc {v : V} (hv : D.IsCycleVert v) :
    D.pred? (D.nextCyc v hv) = some v := by
  have hp := D.minPeriod_pos hv
  have h := D.iterPred_minPeriod hv
  rw [show D.minPeriod v hv = (D.minPeriod v hv - 1) + 1 by omega, iterPred_succ,
    D.iterPred_pred_minPeriod hv, Option.bind_some] at h
  exact h

lemma nextCyc_mem_out {v : V} (hv : D.IsCycleVert v) :
    D.nextCyc v hv ∈ D.out v :=
  (D.pred?_eq_some_iff.mp (D.pred?_nextCyc hv)).2

lemma nextCyc_isCycleVert {v : V} (hv : D.IsCycleVert v) :
    D.IsCycleVert (D.nextCyc v hv) :=
  D.iterPred_isCycleVert hv (D.iterPred_pred_minPeriod hv)

/-- Every cycle vertex in `D.out v` equals `D.nextCyc v hv`. -/
lemma eq_nextCyc_of_mem_out_isCycleVert {v y : V} (hv : D.IsCycleVert v)
    (hy_out : y ∈ D.out v) (hy : D.IsCycleVert y) :
    y = D.nextCyc v hv := by
  have hpy : D.pred? y = some v := D.pred?_eq_some_iff.mpr ⟨D.isCycleVert_mem_E' hv, hy_out⟩
  rcases hy with ⟨k, hk, hiter⟩
  have h1 : D.iterPred v (k - 1) = some y := by
    have hsplit : D.iterPred y (1 + (k - 1)) = some y := by rwa [show 1 + (k - 1) = k by omega]
    rw [iterPred_add, iterPred_one, hpy, Option.bind_some] at hsplit
    exact hsplit
  have hvk : D.iterPred v k = some v := by
    rw [show k = (k - 1) + 1 by omega, iterPred_succ, h1, Option.bind_some, hpy]
  have hdvd : D.minPeriod v hv ∣ k := (D.iterPred_eq_self_iff_dvd hv k).mp hvk
  rcases hdvd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    rcases q with _ | q'
    · simp at hq; omega
    · omega
  have hp := D.minPeriod_pos hv
  have hmod : (k - 1) % D.minPeriod v hv = D.minPeriod v hv - 1 := by
    have hk_eq : k - 1 = D.minPeriod v hv * (q - 1) + (D.minPeriod v hv - 1) := by
      have hmul : D.minPeriod v hv * q = D.minPeriod v hv * (q - 1) + D.minPeriod v hv := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2 : some y = some (D.nextCyc v hv) := by
    rw [← h1, D.iterPred_mod_minPeriod hv (k - 1), hmod, D.iterPred_pred_minPeriod hv]
  exact Option.some.inj h2

/-- The unique non-cycle outneighbor of a cycle vertex `v`, rooting its hanging binary branch. -/
noncomputable def branchRoot (v : V) (hv : D.IsCycleVert v) : V := by
  classical
  have hne : ((D.out v).erase (D.nextCyc v hv)).Nonempty := by
    have hcard : ((D.out v).erase (D.nextCyc v hv)).card = 1 := by
      rw [Finset.card_erase_of_mem (D.nextCyc_mem_out hv), D.out_card v (D.isCycleVert_mem_E' hv)]
    exact Finset.card_pos.mp (by omega)
  exact Classical.choose hne

lemma branchRoot_mem_erase {v : V} (hv : D.IsCycleVert v) :
    D.branchRoot v hv ∈ (D.out v).erase (D.nextCyc v hv) := by
  classical
  exact Classical.choose_spec (by
    have hcard : ((D.out v).erase (D.nextCyc v hv)).card = 1 := by
      rw [Finset.card_erase_of_mem (D.nextCyc_mem_out hv), D.out_card v (D.isCycleVert_mem_E' hv)]
    exact Finset.card_pos.mp (by omega))

lemma branchRoot_mem_out {v : V} (hv : D.IsCycleVert v) :
    D.branchRoot v hv ∈ D.out v :=
  Finset.mem_of_mem_erase (D.branchRoot_mem_erase hv)

lemma branchRoot_ne_nextCyc {v : V} (hv : D.IsCycleVert v) :
    D.branchRoot v hv ≠ D.nextCyc v hv :=
  Finset.ne_of_mem_erase (D.branchRoot_mem_erase hv)

lemma branchRoot_not_isCycleVert {v : V} (hv : D.IsCycleVert v) :
    ¬ D.IsCycleVert (D.branchRoot v hv) := fun hC =>
  D.branchRoot_ne_nextCyc hv (D.eq_nextCyc_of_mem_out_isCycleVert hv (D.branchRoot_mem_out hv) hC)

lemma branchRoot_mem_nonCycleVerts {v : V} (hv : D.IsCycleVert v) :
    D.branchRoot v hv ∈ D.nonCycleVerts :=
  D.mem_nonCycleVerts_iff.mpr
    ⟨D.out_sub v (D.isCycleVert_mem_E' hv) (D.branchRoot_mem_out hv), D.branchRoot_not_isCycleVert hv⟩

lemma pred?_branchRoot {v : V} (hv : D.IsCycleVert v) :
    D.pred? (D.branchRoot v hv) = some v :=
  D.pred?_eq_some_iff.mpr ⟨D.isCycleVert_mem_E' hv, D.branchRoot_mem_out hv⟩

lemma branchRoot_inj {v₁ v₂ : V} (h₁ : D.IsCycleVert v₁) (h₂ : D.IsCycleVert v₂)
    (heq : D.branchRoot v₁ h₁ = D.branchRoot v₂ h₂) : v₁ = v₂ := by
  have hp := congrArg D.pred? heq
  rw [D.pred?_branchRoot h₁, D.pred?_branchRoot h₂] at hp
  exact Option.some.inj hp

lemma eq_branchRoot_of_pred? {v w : V} (hv : D.IsCycleVert v) (hpred : D.pred? w = some v)
    (hwN : ¬ D.IsCycleVert w) : w = D.branchRoot v hv := by
  have hw_out : w ∈ D.out v := (D.pred?_eq_some_iff.mp hpred).2
  have hw_ne : w ≠ D.nextCyc v hv := fun h => hwN (h ▸ D.nextCyc_isCycleVert hv)
  have hcard : ((D.out v).erase (D.nextCyc v hv)).card = 1 := by
    rw [Finset.card_erase_of_mem (D.nextCyc_mem_out hv), D.out_card v (D.isCycleVert_mem_E' hv)]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hw_mem : w ∈ (D.out v).erase (D.nextCyc v hv) := Finset.mem_erase.mpr ⟨hw_ne, hw_out⟩
  have hb_mem := D.branchRoot_mem_erase hv
  rw [ha, Finset.mem_singleton] at hw_mem hb_mem
  exact hw_mem.trans hb_mem.symm

/-- Backwards predecessor step restricted to non-cycle vertices: stops at roots and branch roots. -/
noncomputable def stepBack (v : V) : Option V := by
  classical
  exact match D.pred? v with
  | some x => if D.IsCycleVert x then none else some x
  | none => none

/-- Iterate `stepBack` `n` times starting from `v`. -/
noncomputable def iterBack (D : BinaryDigraph V) (v : V) : ℕ → Option V
  | 0 => some v
  | n + 1 => (iterBack D v n).bind D.stepBack

@[simp] lemma iterBack_zero (v : V) : D.iterBack v 0 = some v := rfl

lemma iterBack_succ (v : V) (n : ℕ) :
    D.iterBack v (n + 1) = (D.iterBack v n).bind D.stepBack := rfl

lemma iterBack_one (v : V) : D.iterBack v 1 = D.stepBack v := rfl

lemma iterBack_add (v : V) (m n : ℕ) :
    D.iterBack v (m + n) = (D.iterBack v m).bind (fun w => D.iterBack w n) := by
  induction n with
  | zero => simp [iterBack]
  | succ n ih =>
    rw [← Nat.add_assoc, iterBack_succ, ih, Option.bind_assoc]
    rfl

lemma stepBack_eq_some_iff {v x : V} :
    D.stepBack v = some x ↔ D.pred? v = some x ∧ ¬ D.IsCycleVert x := by
  classical
  unfold stepBack
  cases hp : D.pred? v with
  | none => simp
  | some y =>
    by_cases hC : D.IsCycleVert y
    · simp only [hC, ↓reduceIte, reduceCtorEq, false_iff, not_and, not_not]
      intro hEq
      injection hEq with hxy
      exact hxy ▸ hC
    · simp only [hC, ↓reduceIte, Option.some.injEq, iff_self_and]
      rintro rfl
      exact hC

lemma iterBack_eq_iterPred {v w : V} {n : ℕ} (h : D.iterBack v n = some w) :
    D.iterPred v n = some w := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih =>
    rw [iterBack_succ] at h
    cases hk : D.iterBack v n with
    | none => simp [hk] at h
    | some u =>
      simp only [hk, Option.bind_some] at h
      rw [iterPred_succ, ih hk, Option.bind_some]
      exact (D.stepBack_eq_some_iff.mp h).1

lemma iterBack_mem_nonCycleVerts {v w : V} (hv : v ∈ D.nonCycleVerts) {n : ℕ}
    (h : D.iterBack v n = some w) : w ∈ D.nonCycleVerts := by
  cases n with
  | zero =>
    simp only [iterBack_zero, Option.some.injEq] at h
    exact h ▸ hv
  | succ k =>
    rw [iterBack_succ] at h
    cases hk : D.iterBack v k with
    | none => simp [hk] at h
    | some u =>
      simp only [hk, Option.bind_some] at h
      obtain ⟨hpred, hnotC⟩ := D.stepBack_eq_some_iff.mp h
      exact D.mem_nonCycleVerts_iff.mpr
        ⟨Finset.mem_union_left _ (D.pred?_eq_some_iff.mp hpred).1, hnotC⟩

/-- Starting from any non-cycle vertex, `iterBack` hits `none` within `D.verts.card` steps. -/
lemma exists_iterBack_none {v : V} (hv : v ∈ D.nonCycleVerts) :
    ∃ n : ℕ, D.iterBack v n = none := by
  by_contra hall
  push Not at hall
  have hsome : ∀ n : ℕ, (D.iterBack v n).isSome := fun n =>
    Option.isSome_iff_ne_none.mpr (hall n)
  let f : Fin (D.verts.card + 1) → {x : V // x ∈ D.verts} := fun i =>
    ⟨(D.iterBack v i.1).get (hsome i.1),
      (D.mem_nonCycleVerts_iff.mp (D.iterBack_mem_nonCycleVerts hv (Option.some_get _).symm)).1⟩
  have hlt : Fintype.card {x : V // x ∈ D.verts} < Fintype.card (Fin (D.verts.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have aux : ∀ a b : ℕ, a < b →
      (D.iterBack v a).get (hsome a) = (D.iterBack v b).get (hsome b) → False := by
    intro a b hab hget
    let w := (D.iterBack v a).get (hsome a)
    have ha : D.iterBack v a = some w := (Option.some_get (hsome a)).symm
    have hb : D.iterBack v b = some w := by
      have hw : w = (D.iterBack v b).get (hsome b) := hget
      rw [hw]
      exact (Option.some_get (hsome b)).symm
    have hdiff : D.iterBack w (b - a) = some w := by
      have hba : D.iterBack v (a + (b - a)) = some w := by rwa [show a + (b - a) = b by omega]
      rw [iterBack_add, ha, Option.bind_some] at hba
      exact hba
    have hcyc : D.IsCycleVert w := ⟨b - a, by omega, D.iterBack_eq_iterPred hdiff⟩
    exact (D.mem_nonCycleVerts_iff.mp (D.iterBack_mem_nonCycleVerts hv ha)).2 hcyc
  have hget : (D.iterBack v i.1).get (hsome i.1) = (D.iterBack v j.1).get (hsome j.1) :=
    congrArg Subtype.val hfeq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact aux i.1 j.1 hlt' hget
  · exact aux j.1 i.1 hgt' hget.symm

/-- Depth of a non-cycle vertex `v` below its seed (root or branch root). -/
noncomputable def depthOf (v : V) (hv : v ∈ D.nonCycleVerts) : ℕ := by
  classical
  exact Nat.find (D.exists_iterBack_none hv) - 1

lemma iterBack_depthOf_succ_eq_none {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.iterBack v (D.depthOf v hv + 1) = none := by
  classical
  have hspec := Nat.find_spec (D.exists_iterBack_none hv)
  have hpos : 0 < Nat.find (D.exists_iterBack_none hv) := by
    by_contra h0
    have heq0 : Nat.find (D.exists_iterBack_none hv) = 0 := by omega
    rw [heq0, iterBack_zero] at hspec
    cases hspec
  have heq : D.depthOf v hv + 1 = Nat.find (D.exists_iterBack_none hv) := by
    unfold depthOf; omega
  rw [heq]
  exact hspec

lemma iterBack_isSome_le_depthOf {v : V} (hv : v ∈ D.nonCycleVerts) {k : ℕ}
    (hk : k ≤ D.depthOf v hv) : (D.iterBack v k).isSome := by
  classical
  have hpos : 0 < Nat.find (D.exists_iterBack_none hv) := by
    by_contra h0
    have heq0 : Nat.find (D.exists_iterBack_none hv) = 0 := by omega
    have hspec := Nat.find_spec (D.exists_iterBack_none hv)
    rw [heq0, iterBack_zero] at hspec
    cases hspec
  have hlt : k < Nat.find (D.exists_iterBack_none hv) := by unfold depthOf at hk; omega
  exact Option.isSome_iff_ne_none.mpr (Nat.find_min (D.exists_iterBack_none hv) hlt)

lemma depthOf_lt_card {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.depthOf v hv < D.verts.card := by
  by_contra hge
  push Not at hge
  have hsome : ∀ i : Fin (D.verts.card + 1), (D.iterBack v i.1).isSome := fun i =>
    D.iterBack_isSome_le_depthOf hv (by omega)
  let f : Fin (D.verts.card + 1) → {x : V // x ∈ D.verts} := fun i =>
    ⟨(D.iterBack v i.1).get (hsome i),
      (D.mem_nonCycleVerts_iff.mp (D.iterBack_mem_nonCycleVerts hv (Option.some_get _).symm)).1⟩
  have hlt : Fintype.card {x : V // x ∈ D.verts} < Fintype.card (Fin (D.verts.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have aux : ∀ a b : Fin (D.verts.card + 1), a.1 < b.1 →
      (D.iterBack v a.1).get (hsome a) = (D.iterBack v b.1).get (hsome b) → False := by
    intro a b hab hget
    let w := (D.iterBack v a.1).get (hsome a)
    have ha : D.iterBack v a.1 = some w := (Option.some_get (hsome a)).symm
    have hb : D.iterBack v b.1 = some w := by
      have hw : w = (D.iterBack v b.1).get (hsome b) := hget
      rw [hw]
      exact (Option.some_get (hsome b)).symm
    have hdiff : D.iterBack w (b.1 - a.1) = some w := by
      have hba : D.iterBack v (a.1 + (b.1 - a.1)) = some w := by
        rwa [show a.1 + (b.1 - a.1) = b.1 by omega]
      rw [iterBack_add, ha, Option.bind_some] at hba
      exact hba
    exact (D.mem_nonCycleVerts_iff.mp (D.iterBack_mem_nonCycleVerts hv ha)).2
      ⟨b.1 - a.1, by omega, D.iterBack_eq_iterPred hdiff⟩
  have hget : (D.iterBack v i.1).get (hsome i) = (D.iterBack v j.1).get (hsome j) :=
    congrArg Subtype.val hfeq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · exact aux i j hlt' hget
  · exact aux j i hgt' hget.symm

/-- The seed (indegree-0 root or cycle branch root) at the top of `v`'s non-cycle branch. -/
noncomputable def seedOf (v : V) (hv : v ∈ D.nonCycleVerts) : V :=
  (D.iterBack v (D.depthOf v hv)).get (D.iterBack_isSome_le_depthOf hv le_rfl)

lemma iterBack_depthOf {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.iterBack v (D.depthOf v hv) = some (D.seedOf v hv) := by
  simp [seedOf]

lemma seedOf_mem_nonCycleVerts {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.seedOf v hv ∈ D.nonCycleVerts :=
  D.iterBack_mem_nonCycleVerts hv (D.iterBack_depthOf hv)

lemma stepBack_seedOf {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.stepBack (D.seedOf v hv) = none := by
  have h := D.iterBack_depthOf_succ_eq_none hv
  rw [iterBack_succ, D.iterBack_depthOf hv, Option.bind_some] at h
  exact h

/-- Every seed is either an indegree-0 root or the branch root of a cycle vertex. -/
lemma seedOf_mem_roots_or_branchRoot {v : V} (hv : v ∈ D.nonCycleVerts) :
    D.seedOf v hv ∈ D.roots ∨
      ∃ (x : V) (hx : D.IsCycleVert x), D.seedOf v hv = D.branchRoot x hx := by
  classical
  have hsb := D.stepBack_seedOf hv
  have hsN := D.seedOf_mem_nonCycleVerts hv
  cases hp : D.pred? (D.seedOf v hv) with
  | none =>
    exact Or.inl (D.mem_roots_iff.mpr
      ⟨(D.mem_nonCycleVerts_iff.mp hsN).1, D.pred?_eq_none_iff.mp hp⟩)
  | some x =>
    have hxC : D.IsCycleVert x := by
      by_contra hnotC
      have hsb' : D.stepBack (D.seedOf v hv) = some x := D.stepBack_eq_some_iff.mpr ⟨hp, hnotC⟩
      rw [hsb] at hsb'
      cases hsb'
    exact Or.inr ⟨x, hxC, D.eq_branchRoot_of_pred? hxC hp (D.mem_nonCycleVerts_iff.mp hsN).2⟩

lemma depthOf_eq_zero_of_stepBack_none {v : V} (hv : v ∈ D.nonCycleVerts)
    (h : D.stepBack v = none) : D.depthOf v hv = 0 := by
  by_contra hne
  have hge : 1 ≤ D.depthOf v hv := by omega
  have hsome := D.iterBack_isSome_le_depthOf hv hge
  rw [iterBack_one, h] at hsome
  simp at hsome

lemma seedOf_eq_self_of_stepBack_none {v : V} (hv : v ∈ D.nonCycleVerts)
    (h : D.stepBack v = none) : D.seedOf v hv = v := by
  have h1 := D.iterBack_depthOf hv
  rw [D.depthOf_eq_zero_of_stepBack_none hv h, iterBack_zero] at h1
  exact (Option.some.inj h1).symm

lemma stepBack_of_root {r : V} (hr : r ∈ D.roots) : D.stepBack r = none := by
  classical
  unfold stepBack
  rw [D.pred?_eq_none_iff.mpr (D.mem_roots_iff.mp hr).2]

lemma root_mem_nonCycleVerts {r : V} (hr : r ∈ D.roots) : r ∈ D.nonCycleVerts := by
  refine D.mem_nonCycleVerts_iff.mpr ⟨(D.mem_roots_iff.mp hr).1, ?_⟩
  intro hC
  obtain ⟨u, hu, _⟩ := D.isCycleVert_pred? hC
  rw [D.pred?_eq_none_iff.mpr (D.mem_roots_iff.mp hr).2] at hu
  cases hu

lemma stepBack_of_branchRoot {x : V} (hx : D.IsCycleVert x) :
    D.stepBack (D.branchRoot x hx) = none := by
  classical
  simp [stepBack, D.pred?_branchRoot hx, hx]

lemma depthOf_of_iterBack_some {v w : V} (hv : v ∈ D.nonCycleVerts) {k : ℕ}
    (hk : D.iterBack v k = some w) :
    let hw := D.iterBack_mem_nonCycleVerts hv hk
    D.depthOf v hv = k + D.depthOf w hw ∧ D.seedOf v hv = D.seedOf w hw := by
  intro hw
  have hnone : D.iterBack v (k + D.depthOf w hw + 1) = none := by
    rw [Nat.add_assoc, iterBack_add, hk, Option.bind_some, D.iterBack_depthOf_succ_eq_none hw]
  have hsome : D.iterBack v (k + D.depthOf w hw) = some (D.seedOf w hw) := by
    rw [iterBack_add, hk, Option.bind_some, D.iterBack_depthOf hw]
  have hle : D.depthOf v hv ≤ k + D.depthOf w hw := by
    by_contra hgt
    have h1 := D.iterBack_isSome_le_depthOf hv (show k + D.depthOf w hw + 1 ≤ D.depthOf v hv by omega)
    rw [hnone] at h1
    simp at h1
  have hge : k + D.depthOf w hw ≤ D.depthOf v hv := by
    by_contra hlt
    have hnone' : D.iterBack v (k + D.depthOf w hw) = none := by
      have hsplit : D.iterBack v ((D.depthOf v hv + 1) + (k + D.depthOf w hw - (D.depthOf v hv + 1))) = none := by
        rw [iterBack_add, D.iterBack_depthOf_succ_eq_none hv, Option.bind_none]
      rwa [show D.depthOf v hv + 1 + (k + D.depthOf w hw - (D.depthOf v hv + 1)) = k + D.depthOf w hw
        by omega] at hsplit
    rw [hsome] at hnone'
    cases hnone'
  have hdeq : D.depthOf v hv = k + D.depthOf w hw := le_antisymm hle hge
  refine ⟨hdeq, ?_⟩
  have hs1 := D.iterBack_depthOf hv
  rw [hdeq, hsome] at hs1
  exact (Option.some.inj hs1).symm

lemma child_mem_nonCycleVerts {x y : V} (hxN : x ∈ D.nonCycleVerts) (hxE : x ∈ D.E')
    (hy : y ∈ D.out x) : y ∈ D.nonCycleVerts :=
  D.mem_nonCycleVerts_iff.mpr
    ⟨D.out_sub x hxE hy, D.not_isCycleVert_of_out hxE (D.mem_nonCycleVerts_iff.mp hxN).2 hy⟩

lemma stepBack_child {x y : V} (hxN : x ∈ D.nonCycleVerts) (hxE : x ∈ D.E')
    (hy : y ∈ D.out x) : D.stepBack y = some x :=
  D.stepBack_eq_some_iff.mpr
    ⟨D.pred?_eq_some_iff.mpr ⟨hxE, hy⟩, (D.mem_nonCycleVerts_iff.mp hxN).2⟩

lemma depthOf_child {x y : V} (hxN : x ∈ D.nonCycleVerts) (hxE : x ∈ D.E')
    (hy : y ∈ D.out x) :
    D.depthOf y (D.child_mem_nonCycleVerts hxN hxE hy) = D.depthOf x hxN + 1 := by
  have h := (D.depthOf_of_iterBack_some (D.child_mem_nonCycleVerts hxN hxE hy) (k := 1)
    (D.stepBack_child hxN hxE hy)).1
  omega

lemma seedOf_child {x y : V} (hxN : x ∈ D.nonCycleVerts) (hxE : x ∈ D.E')
    (hy : y ∈ D.out x) :
    D.seedOf y (D.child_mem_nonCycleVerts hxN hxE hy) = D.seedOf x hxN :=
  (D.depthOf_of_iterBack_some (D.child_mem_nonCycleVerts hxN hxE hy) (k := 1)
    (D.stepBack_child hxN hxE hy)).2

/-- Choose the two distinct outneighbors `(childL x hx, childR x hx)` of `x ∈ D.E'`. -/
noncomputable def childrenPair (x : V) (hx : x ∈ D.E') : { p : V × V // p.1 ∈ D.out x ∧ p.2 ∈ D.out x ∧ p.1 ≠ p.2 } := by
  classical
  have hgt : 1 < (D.out x).card := by rw [D.out_card x hx]; omega
  have hex : ∃ p : V × V, p.1 ∈ D.out x ∧ p.2 ∈ D.out x ∧ p.1 ≠ p.2 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    exact ⟨(a, b), ha, hb, hab⟩
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

noncomputable def childL (x : V) (hx : x ∈ D.E') : V := (D.childrenPair x hx).1.1
noncomputable def childR (x : V) (hx : x ∈ D.E') : V := (D.childrenPair x hx).1.2

lemma childL_mem_out {x : V} (hx : x ∈ D.E') : D.childL x hx ∈ D.out x :=
  (D.childrenPair x hx).2.1

lemma childR_mem_out {x : V} (hx : x ∈ D.E') : D.childR x hx ∈ D.out x :=
  (D.childrenPair x hx).2.2.1

lemma childL_ne_childR {x : V} (hx : x ∈ D.E') : D.childL x hx ≠ D.childR x hx :=
  (D.childrenPair x hx).2.2.2

lemma out_eq_pair_children {x : V} (hx : x ∈ D.E') :
    D.out x = {D.childL x hx, D.childR x hx} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact D.childL_mem_out hx
    · exact D.childR_mem_out hx
  · rw [D.out_card x hx, Finset.card_pair (D.childL_ne_childR hx)]

/-- Fuel-indexed construction of the rooted binary tree below any non-cycle vertex `v`. -/
noncomputable def treeOfAux (D : BinaryDigraph V) :
    (k : ℕ) → (v : V) → (hv : v ∈ D.nonCycleVerts) →
    D.verts.card - D.depthOf v hv ≤ k → ExtBinTree V
  | 0, _, hv, hk =>
    False.elim (by have := D.depthOf_lt_card hv; omega)
  | k + 1, v, hv, hk =>
    if hxE : v ∈ D.E' then
      let l := D.childL v hxE
      let r := D.childR v hxE
      let hlN := D.child_mem_nonCycleVerts hv hxE (D.childL_mem_out hxE)
      let hrN := D.child_mem_nonCycleVerts hv hxE (D.childR_mem_out hxE)
      have hdl : D.verts.card - D.depthOf l hlN ≤ k := by
        rw [D.depthOf_child hv hxE (D.childL_mem_out hxE)]
        have := D.depthOf_lt_card hv; omega
      have hdr : D.verts.card - D.depthOf r hrN ≤ k := by
        rw [D.depthOf_child hv hxE (D.childR_mem_out hxE)]
        have := D.depthOf_lt_card hv; omega
      ExtBinTree.node v (treeOfAux D k l hlN hdl) (treeOfAux D k r hrN hdr)
    else
      ExtBinTree.leaf v

lemma treeOfAux_irrel (D : BinaryDigraph V) :
    ∀ (k₁ k₂ : ℕ) (v : V) (hv : v ∈ D.nonCycleVerts)
      (h₁ : D.verts.card - D.depthOf v hv ≤ k₁)
      (h₂ : D.verts.card - D.depthOf v hv ≤ k₂),
      D.treeOfAux k₁ v hv h₁ = D.treeOfAux k₂ v hv h₂
  | 0, _, _, hv, h₁, _ => False.elim (by have := D.depthOf_lt_card hv; omega)
  | _ + 1, 0, _, hv, _, h₂ => False.elim (by have := D.depthOf_lt_card hv; omega)
  | k₁ + 1, k₂ + 1, v, hv, h₁, h₂ => by
    simp only [treeOfAux]
    split_ifs with hxE
    · congr 1
      · exact treeOfAux_irrel D k₁ k₂ _ _ _ _
      · exact treeOfAux_irrel D k₁ k₂ _ _ _ _
    · rfl

/-- The finite rooted binary tree in `D` rooted at any non-cycle vertex `v`. -/
noncomputable def treeOf (v : V) (hv : v ∈ D.nonCycleVerts) : ExtBinTree V :=
  D.treeOfAux D.verts.card v hv (Nat.sub_le _ _)

lemma treeOf_eq_leaf {v : V} (hv : v ∈ D.nonCycleVerts) (hvC : v ∈ D.C') :
    D.treeOf v hv = ExtBinTree.leaf v := by
  have hpos : 0 < D.verts.card := Nat.lt_of_le_of_lt (Nat.zero_le _) (D.depthOf_lt_card hv)
  have hnotE : v ∉ D.E' := Finset.disjoint_right.mp D.disj_EC hvC
  rw [treeOf, D.treeOfAux_irrel D.verts.card ((D.verts.card - 1) + 1) v hv (Nat.sub_le _ _) (by omega)]
  simp [treeOfAux, hnotE]

lemma treeOf_eq_node {v : V} (hv : v ∈ D.nonCycleVerts) (hvE : v ∈ D.E') :
    D.treeOf v hv = ExtBinTree.node v
      (D.treeOf (D.childL v hvE) (D.child_mem_nonCycleVerts hv hvE (D.childL_mem_out hvE)))
      (D.treeOf (D.childR v hvE) (D.child_mem_nonCycleVerts hv hvE (D.childR_mem_out hvE))) := by
  have hpos : 0 < D.verts.card := Nat.lt_of_le_of_lt (Nat.zero_le _) (D.depthOf_lt_card hv)
  rw [treeOf, D.treeOfAux_irrel D.verts.card ((D.verts.card - 1) + 1) v hv (Nat.sub_le _ _) (by omega)]
  simp only [treeOfAux, dif_pos hvE, treeOf]
  congr 1 <;> exact D.treeOfAux_irrel _ _ _ _ _ _

lemma treeOfAux_root (D : BinaryDigraph V) :
    ∀ (k : ℕ) (v : V) (hv : v ∈ D.nonCycleVerts) (hk : D.verts.card - D.depthOf v hv ≤ k),
      (D.treeOfAux k v hv hk).root = v
  | 0, _, hv, hk => False.elim (by have := D.depthOf_lt_card hv; omega)
  | k + 1, v, hv, hk => by
    simp only [treeOfAux]
    split_ifs <;> rfl

@[simp] lemma treeOf_root {v : V} (hv : v ∈ D.nonCycleVerts) :
    (D.treeOf v hv).root = v :=
  D.treeOfAux_root D.verts.card v hv (Nat.sub_le _ _)

lemma mem_treeOf_self {v : V} (hv : v ∈ D.nonCycleVerts) :
    v ∈ (D.treeOf v hv).vertSet := by
  have h := (D.treeOf v hv).root_mem_vertSet
  rwa [D.treeOf_root hv] at h

lemma treeOfAux_mem_spec (D : BinaryDigraph V) :
    ∀ (k : ℕ) (v : V) (hv : v ∈ D.nonCycleVerts) (hk : D.verts.card - D.depthOf v hv ≤ k)
      {w : V}, w ∈ (D.treeOfAux k v hv hk).vertSet →
      ∃ hw : w ∈ D.nonCycleVerts,
        D.depthOf v hv ≤ D.depthOf w hw ∧
        D.iterBack w (D.depthOf w hw - D.depthOf v hv) = some v
  | 0, _, hv, hk, _, _ => False.elim (by have := D.depthOf_lt_card hv; omega)
  | k + 1, v, hv, hk, w, hw => by
    simp only [treeOfAux] at hw
    split_ifs at hw with hxE
    · simp only [ExtBinTree.vertSet, Finset.mem_insert, Finset.mem_union] at hw
      rcases hw with rfl | hL | hR
      · exact ⟨hv, le_rfl, by simp⟩
      · obtain ⟨hwN, hdep, hiter⟩ := treeOfAux_mem_spec D k _ _ _ hL
        have hdl := D.depthOf_child hv hxE (D.childL_mem_out hxE)
        have hstep := D.stepBack_child hv hxE (D.childL_mem_out hxE)
        refine ⟨hwN, by omega, ?_⟩
        rw [show D.depthOf w hwN - D.depthOf v hv =
          (D.depthOf w hwN - D.depthOf (D.childL v hxE) (D.child_mem_nonCycleVerts hv hxE (D.childL_mem_out hxE))) + 1
          by omega, iterBack_succ, hiter, Option.bind_some, hstep]
      · obtain ⟨hwN, hdep, hiter⟩ := treeOfAux_mem_spec D k _ _ _ hR
        have hdr := D.depthOf_child hv hxE (D.childR_mem_out hxE)
        have hstep := D.stepBack_child hv hxE (D.childR_mem_out hxE)
        refine ⟨hwN, by omega, ?_⟩
        rw [show D.depthOf w hwN - D.depthOf v hv =
          (D.depthOf w hwN - D.depthOf (D.childR v hxE) (D.child_mem_nonCycleVerts hv hxE (D.childR_mem_out hxE))) + 1
          by omega, iterBack_succ, hiter, Option.bind_some, hstep]
    · simp only [ExtBinTree.vertSet, Finset.mem_singleton] at hw
      subst hw
      exact ⟨hv, le_rfl, by simp⟩

lemma treeOf_mem_spec {v w : V} (hv : v ∈ D.nonCycleVerts) (hw : w ∈ (D.treeOf v hv).vertSet) :
    ∃ hwN : w ∈ D.nonCycleVerts,
      D.depthOf v hv ≤ D.depthOf w hwN ∧
      D.iterBack w (D.depthOf w hwN - D.depthOf v hv) = some v :=
  D.treeOfAux_mem_spec D.verts.card v hv (Nat.sub_le _ _) hw

lemma treeOf_vertSet_sub_nonCycleVerts {v : V} (hv : v ∈ D.nonCycleVerts) :
    (D.treeOf v hv).vertSet ⊆ D.nonCycleVerts := fun _ hw =>
  (D.treeOf_mem_spec hv hw).1

lemma treeOf_seedOf_eq {v w : V} (hv : v ∈ D.nonCycleVerts) (hw : w ∈ (D.treeOf v hv).vertSet) :
    D.seedOf w (D.treeOf_vertSet_sub_nonCycleVerts hv hw) = D.seedOf v hv := by
  obtain ⟨hwN, _, hiter⟩ := D.treeOf_mem_spec hv hw
  exact (D.depthOf_of_iterBack_some hwN hiter).2

lemma treeOf_disj_of_ne_seed {v₁ v₂ : V} (h₁ : v₁ ∈ D.nonCycleVerts) (h₂ : v₂ ∈ D.nonCycleVerts)
    (hne : D.seedOf v₁ h₁ ≠ D.seedOf v₂ h₂) :
    Disjoint (D.treeOf v₁ h₁).vertSet (D.treeOf v₂ h₂).vertSet := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  have hs₁ := D.treeOf_seedOf_eq h₁ hw₁
  have hs₂ := D.treeOf_seedOf_eq h₂ hw₂
  exact hne (hs₁.symm.trans hs₂)

lemma treeOfAux_valid (D : BinaryDigraph V) :
    ∀ (k : ℕ) (v : V) (hv : v ∈ D.nonCycleVerts) (hk : D.verts.card - D.depthOf v hv ≤ k),
      (D.treeOfAux k v hv hk).Valid D.underlyingGraph D.C'
  | 0, _, hv, hk => False.elim (by have := D.depthOf_lt_card hv; omega)
  | k + 1, v, hv, hk => by
    simp only [treeOfAux]
    split_ifs with hxE
    · have hvNotC : v ∉ D.C' := Finset.disjoint_left.mp D.disj_EC hxE
      have hlN := D.child_mem_nonCycleVerts hv hxE (D.childL_mem_out hxE)
      have hrN := D.child_mem_nonCycleVerts hv hxE (D.childR_mem_out hxE)
      have hdl := D.depthOf_child hv hxE (D.childL_mem_out hxE)
      have hdr := D.depthOf_child hv hxE (D.childR_mem_out hxE)
      refine ⟨hvNotC, ?_, ?_, ?_, ?_, ?_, treeOfAux_valid D k _ _ _, treeOfAux_valid D k _ _ _⟩
      · rw [D.treeOfAux_root]
        exact D.underlyingGraph_adj_of_out hxE (D.childL_mem_out hxE)
      · rw [D.treeOfAux_root]
        exact D.underlyingGraph_adj_of_out hxE (D.childR_mem_out hxE)
      · intro hvL
        obtain ⟨_, hdep, _⟩ := D.treeOfAux_mem_spec k _ _ _ hvL
        omega
      · intro hvR
        obtain ⟨_, hdep, _⟩ := D.treeOfAux_mem_spec k _ _ _ hvR
        omega
      · rw [Finset.disjoint_left]
        intro w hwL hwR
        obtain ⟨hwN, hdepL, hiterL⟩ := D.treeOfAux_mem_spec k _ _ _ hwL
        obtain ⟨_, hdepR, hiterR⟩ := D.treeOfAux_mem_spec k _ _ _ hwR
        have heq_idx : D.depthOf w hwN - D.depthOf (D.childL v hxE) hlN =
            D.depthOf w hwN - D.depthOf (D.childR v hxE) hrN := by omega
        rw [heq_idx, hiterR] at hiterL
        exact D.childL_ne_childR hxE (Option.some.inj hiterL.symm)
    · have hvV := (D.mem_nonCycleVerts_iff.mp hv).1
      rcases Finset.mem_union.mp hvV with hE | hC
      · exact absurd hE hxE
      · exact hC

/-- Every `D.treeOf v hv` is a valid `ExtBinTree` in `D.underlyingGraph` relative to `D.C'`. -/
lemma treeOf_valid {v : V} (hv : v ∈ D.nonCycleVerts) :
    (D.treeOf v hv).Valid D.underlyingGraph D.C' :=
  D.treeOfAux_valid D.verts.card v hv (Nat.sub_le _ _)

/-- Every vertex in `(D.treeOf v hv).vertSet` is either `v` itself or in `D.E'.biUnion D.out`. -/
lemma treeOf_vertSet_sub_insert_out {v : V} (hv : v ∈ D.nonCycleVerts) :
    (D.treeOf v hv).vertSet ⊆ insert v (D.E'.biUnion D.out) := by
  intro w hw
  obtain ⟨hwN, hdep, hiter⟩ := D.treeOf_mem_spec hv hw
  by_cases h0 : D.depthOf w hwN - D.depthOf v hv = 0
  · rw [h0, iterBack_zero] at hiter
    exact Finset.mem_insert.mpr (Or.inl (Option.some.inj hiter))
  · have h1 : D.iterBack w (1 + (D.depthOf w hwN - D.depthOf v hv - 1)) = some v := by
      rwa [show 1 + (D.depthOf w hwN - D.depthOf v hv - 1) = D.depthOf w hwN - D.depthOf v hv by omega]
    rw [iterBack_add, iterBack_one] at h1
    cases hsb : D.stepBack w with
    | none => simp [hsb] at h1
    | some p =>
      obtain ⟨hpred, _⟩ := D.stepBack_eq_some_iff.mp hsb
      obtain ⟨hpE, hw_out⟩ := D.pred?_eq_some_iff.mp hpred
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hpE, hw_out⟩)

/-- Every non-cycle vertex `w` belongs to `(D.treeOf v hv).vertSet` whenever `iterBack w k = some v`. -/
lemma mem_treeOf_of_iterBack (D : BinaryDigraph V) {w v : V} (hw : w ∈ D.nonCycleVerts) :
    ∀ {k : ℕ} (hk : D.iterBack w k = some v),
      w ∈ (D.treeOf v (D.iterBack_mem_nonCycleVerts hw hk)).vertSet
  | 0, hk => by
    simp only [iterBack_zero, Option.some.injEq] at hk
    subst hk
    exact D.mem_treeOf_self hw
  | k + 1, hk => by
    rw [iterBack_succ] at hk
    cases hu : D.iterBack w k with
    | none => simp [hu] at hk
    | some u =>
      simp only [hu, Option.bind_some] at hk
      have ih := mem_treeOf_of_iterBack D hw hu
      obtain ⟨hpred, _⟩ := D.stepBack_eq_some_iff.mp hk
      obtain ⟨hvE, hu_out⟩ := D.pred?_eq_some_iff.mp hpred
      have hvN := D.iterBack_mem_nonCycleVerts hw (by rw [iterBack_succ, hu, Option.bind_some]; exact hk)
      rw [D.treeOf_eq_node hvN hvE, ExtBinTree.vertSet]
      rw [D.out_eq_pair_children hvE, Finset.mem_insert, Finset.mem_singleton] at hu_out
      rcases hu_out with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ih)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ih)

/-- Every non-cycle vertex belongs to the rooted binary tree of its own seed. -/
lemma mem_treeOf_seedOf {w : V} (hw : w ∈ D.nonCycleVerts) :
    w ∈ (D.treeOf (D.seedOf w hw) (D.seedOf_mem_nonCycleVerts hw)).vertSet :=
  D.mem_treeOf_of_iterBack hw (D.iterBack_depthOf hw)

lemma treeOf_internalVerts_sub_E' {v : V} (hv : v ∈ D.nonCycleVerts) :
    (D.treeOf v hv).internalVerts ⊆ D.E' := by
  intro w hw
  have hwV := (D.mem_nonCycleVerts_iff.mp (D.treeOf_vertSet_sub_nonCycleVerts hv
    ((D.treeOf v hv).internalVerts_sub_vertSet hw))).1
  have hwNotC := Finset.disjoint_left.mp (ExtBinTree.internalVerts_disj_C (D.treeOf_valid hv)) hw
  rcases Finset.mem_union.mp hwV with hE | hC
  · exact hE
  · exact absurd hC hwNotC

/-- Every weak component invariant: an edge of `D.underlyingGraph` preserves whether vertices lie in
`cycleVerts` (same cycle orbit) vs the same `roots`-rooted tree. -/
private lemma reachable_preserves_root_tree {r : V} (hr : r ∈ D.roots) :
    ∀ {u v : V}, D.underlyingGraph.Adj u v →
      (u ∈ (D.treeOf r (D.root_mem_nonCycleVerts hr)).vertSet ↔
       v ∈ (D.treeOf r (D.root_mem_nonCycleVerts hr)).vertSet) := by
  have hrN := D.root_mem_nonCycleVerts hr
  have hr_seed : D.seedOf r hrN = r := D.seedOf_eq_self_of_stepBack_none hrN (D.stepBack_of_root hr)
  have hdir : ∀ {a b : V}, a ∈ D.E' → b ∈ D.out a →
      (a ∈ (D.treeOf r hrN).vertSet ↔ b ∈ (D.treeOf r hrN).vertSet) := by
    intro a b haE hb
    constructor
    · intro haT
      have haN := D.treeOf_vertSet_sub_nonCycleVerts hrN haT
      have hbN := D.child_mem_nonCycleVerts haN haE hb
      have hsb : D.seedOf b hbN = r := by
        rw [D.seedOf_child haN haE hb, D.treeOf_seedOf_eq hrN haT, hr_seed]
      have hmem := D.mem_treeOf_seedOf hbN
      simpa [hsb] using hmem
    · intro hbT
      have hbN := D.treeOf_vertSet_sub_nonCycleVerts hrN hbT
      have hs_b : D.seedOf b hbN = r := by rw [D.treeOf_seedOf_eq hrN hbT, hr_seed]
      have haN : a ∈ D.nonCycleVerts := by
        refine D.mem_nonCycleVerts_iff.mpr ⟨Finset.mem_union_left _ haE, fun haC => ?_⟩
        have hb_eq : b = D.branchRoot a haC :=
          D.eq_branchRoot_of_pred? haC (D.pred?_eq_some_iff.mpr ⟨haE, hb⟩)
            (D.mem_nonCycleVerts_iff.mp hbN).2
        have hs_b' : D.seedOf b hbN = b :=
          D.seedOf_eq_self_of_stepBack_none hbN (hb_eq ▸ D.stepBack_of_branchRoot haC)
        have hr_eq_b : r = b := hs_b.symm.trans hs_b'
        exact (D.mem_roots_iff.mp hr).2 a haE (hr_eq_b ▸ hb)
      have hs_a : D.seedOf a haN = r := by
        rw [← D.seedOf_child haN haE hb, hs_b]
      have hmem := D.mem_treeOf_seedOf haN
      simpa [hs_a] using hmem
  intro u v huv
  rcases huv with ⟨huE, hv⟩ | ⟨hvE, hu⟩
  · exact hdir huE hv
  · exact (hdir hvE hu).symm

/-- Distinct indegree-0 vertices lie in distinct weak components of `D.underlyingGraph`. -/
theorem roots_not_reachable {r₁ r₂ : V} (h₁ : r₁ ∈ D.roots) (h₂ : r₂ ∈ D.roots)
    (hne : r₁ ≠ r₂) : ¬ D.underlyingGraph.Reachable r₁ r₂ := by
  intro ⟨w⟩
  have h1N := D.root_mem_nonCycleVerts h₁
  have h2N := D.root_mem_nonCycleVerts h₂
  have hwalk : ∀ {a b : V} (p : D.underlyingGraph.Walk a b),
      a ∈ (D.treeOf r₁ h1N).vertSet → b ∈ (D.treeOf r₁ h1N).vertSet := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih ((D.reachable_preserves_root_tree h₁ hadj).mp ha)
  have hr₁_in : r₁ ∈ (D.treeOf r₁ h1N).vertSet := D.mem_treeOf_self h1N
  have hr₂_in := hwalk w hr₁_in
  have hs1 : D.seedOf r₁ h1N = r₁ := D.seedOf_eq_self_of_stepBack_none h1N (D.stepBack_of_root h₁)
  have hs2 : D.seedOf r₂ h2N = r₂ := D.seedOf_eq_self_of_stepBack_none h2N (D.stepBack_of_root h₂)
  have hdisj := D.treeOf_disj_of_ne_seed h1N h2N (by rw [hs1, hs2]; exact hne)
  have hr₂_in₂ : r₂ ∈ (D.treeOf r₂ h2N).vertSet := D.mem_treeOf_self h2N
  exact Finset.disjoint_left.mp hdisj hr₂_in hr₂_in₂

end BinaryDigraph

end BinaryDigraphStructure

/-! ## Section 3: Lemma 6.7 — Covering All Components of a Cyclic Binary Digraph -/

section Lemma6_7

variable {V : Type*} [DecidableEq V]

/-- Helper for concatenating pairwise disjoint path lists indexed by a `Nodup` key list. -/
private lemma flatMap_disj_props {G : SimpleGraph V} {C : Finset V}
    (keys : List V) (hnd : keys.Nodup)
    (f : V → List (CorePath G C)) (dom : V → Finset V)
    (hf_pw : ∀ k ∈ keys, (f k).Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hf_sub : ∀ k ∈ keys, pathListVerts (f k) ⊆ dom k)
    (hdom_disj : ∀ k₁ ∈ keys, ∀ k₂ ∈ keys, k₁ ≠ k₂ → Disjoint (dom k₁) (dom k₂)) :
    (keys.flatMap f).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
    pathListVerts (keys.flatMap f) ⊆ keys.toFinset.biUnion dom ∧
    pathListInternals (keys.flatMap f) = keys.toFinset.biUnion (fun k => pathListInternals (f k)) ∧
    pathListVerts (keys.flatMap f) ∩ C ⊆ keys.toFinset.biUnion (fun k => pathListVerts (f k) ∩ C) := by
  induction keys with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ih_pw, ih_sub, ih_int, ih_C⟩ := ih hnd.2
      (fun k hk => hf_pw k (by simp [hk]))
      (fun k hk => hf_sub k (by simp [hk]))
      (fun k₁ hk₁ k₂ hk₂ hne => hdom_disj k₁ (by simp [hk₁]) k₂ (by simp [hk₂]) hne)
    have hdisj_dom : Disjoint (dom a) (rest.toFinset.biUnion dom) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      have hk' : k ∈ rest := List.mem_toFinset.mp hk
      exact hdom_disj a (by simp) k (by simp [hk']) (fun heq => hnd.1 (heq ▸ hk'))
    have hdisj_verts : Disjoint (pathListVerts (f a)) (pathListVerts (rest.flatMap f)) :=
      hdisj_dom.mono (hf_sub a (by simp)) ih_sub
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact pairwise_disj_append (hf_pw a (by simp)) ih_pw hdisj_verts
    · rw [List.flatMap_cons, pathListVerts_append, List.toFinset_cons, Finset.biUnion_insert]
      exact Finset.union_subset_union (hf_sub a (by simp)) ih_sub
    · rw [List.flatMap_cons, pathListInternals_append, ih_int, List.toFinset_cons,
        Finset.biUnion_insert]
    · rw [List.flatMap_cons, pathListVerts_append, Finset.union_inter_distrib_right,
        List.toFinset_cons, Finset.biUnion_insert]
      exact Finset.union_subset_union Subset.rfl ih_C

namespace BinaryDigraph

variable (D : BinaryDigraph V)

/-- Non-dependent wrapper for the vertex set of the rooted binary tree at a root `r ∈ D.roots`. -/
noncomputable def rootTreeVertSet (r : V) : Finset V := by
  classical
  exact if hr : r ∈ D.roots then (D.treeOf r (D.root_mem_nonCycleVerts hr)).vertSet else ∅

/-- Non-dependent wrapper for the internal vertices of the rooted binary tree at `r ∈ D.roots`. -/
noncomputable def rootTreeInternalVerts (r : V) : Finset V := by
  classical
  exact if hr : r ∈ D.roots then (D.treeOf r (D.root_mem_nonCycleVerts hr)).internalVerts else ∅

/-- Non-dependent wrapper for the vertex set of the binary branch hanging off a cycle vertex `y`. -/
noncomputable def branchVertSet (y : V) : Finset V := by
  classical
  exact if hy : D.IsCycleVert y then
    (D.treeOf (D.branchRoot y hy) (D.branchRoot_mem_nonCycleVerts hy)).vertSet else ∅

/-- Non-dependent wrapper for the internal vertices of the binary branch hanging off `y`. -/
noncomputable def branchInternalVerts (y : V) : Finset V := by
  classical
  exact if hy : D.IsCycleVert y then
    (D.treeOf (D.branchRoot y hy) (D.branchRoot_mem_nonCycleVerts hy)).internalVerts else ∅

lemma branchVertSet_sub_nonCycleVerts (y : V) : D.branchVertSet y ⊆ D.nonCycleVerts := by
  classical
  unfold branchVertSet
  split_ifs with hy
  · exact D.treeOf_vertSet_sub_nonCycleVerts (D.branchRoot_mem_nonCycleVerts hy)
  · exact Finset.empty_subset _

lemma branchVertSet_sub_out (y : V) : D.branchVertSet y ⊆ D.E'.biUnion D.out := by
  classical
  unfold branchVertSet
  split_ifs with hy
  · intro w hw
    have hsub := D.treeOf_vertSet_sub_insert_out (D.branchRoot_mem_nonCycleVerts hy) hw
    rcases Finset.mem_insert.mp hsub with rfl | hmem
    · exact Finset.mem_biUnion.mpr ⟨y, D.isCycleVert_mem_E' hy, D.branchRoot_mem_out hy⟩
    · exact hmem
  · exact Finset.empty_subset _

lemma branchVertSet_disjoint {y₁ y₂ : V} (hne : y₁ ≠ y₂) :
    Disjoint (D.branchVertSet y₁) (D.branchVertSet y₂) := by
  classical
  unfold branchVertSet
  split_ifs with h₁ h₂
  · refine D.treeOf_disj_of_ne_seed (D.branchRoot_mem_nonCycleVerts h₁)
      (D.branchRoot_mem_nonCycleVerts h₂) ?_
    rw [D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_branchRoot h₁),
      D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_branchRoot h₂)]
    exact fun heq => hne (D.branchRoot_inj h₁ h₂ heq)
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma rootTreeVertSet_disjoint {r₁ r₂ : V} (hne : r₁ ≠ r₂) :
    Disjoint (D.rootTreeVertSet r₁) (D.rootTreeVertSet r₂) := by
  classical
  unfold rootTreeVertSet
  split_ifs with h₁ h₂
  · refine D.treeOf_disj_of_ne_seed (D.root_mem_nonCycleVerts h₁)
      (D.root_mem_nonCycleVerts h₂) ?_
    rw [D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_root h₁),
      D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_root h₂)]
    exact hne
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma rootTreeVertSet_disjoint_branchVertSet (r y : V) :
    Disjoint (D.rootTreeVertSet r) (D.branchVertSet y) := by
  classical
  unfold rootTreeVertSet branchVertSet
  split_ifs with hr hy
  · refine D.treeOf_disj_of_ne_seed (D.root_mem_nonCycleVerts hr)
      (D.branchRoot_mem_nonCycleVerts hy) ?_
    rw [D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_root hr),
      D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_branchRoot hy)]
    intro heq
    have hnone := D.pred?_eq_none_iff.mpr (D.mem_roots_iff.mp hr).2
    rw [heq, D.pred?_branchRoot hy] at hnone
    cases hnone
  · exact Finset.disjoint_empty_right _
  · exact Finset.disjoint_empty_left _
  · exact Finset.disjoint_empty_left _

lemma cycleVerts_disjoint_nonCycleVerts : Disjoint D.cycleVerts D.nonCycleVerts := by
  rw [Finset.disjoint_left]
  intro v hvC hvN
  exact (D.mem_nonCycleVerts_iff.mp hvN).2 (D.mem_cycleVerts_iff.mp hvC)

/-- Ordered list of vertices along the directed cycle containing `x` (following `pred?`). -/
noncomputable def cycleList (x : V) (hx : D.IsCycleVert x) : List V :=
  (List.range (D.minPeriod x hx)).map fun i =>
    (D.iterPred x i).get (D.iterPred_isSome_of_isCycleVert hx i)

lemma cycleList_length {x : V} (hx : D.IsCycleVert x) :
    (D.cycleList x hx).length = D.minPeriod x hx := by
  simp [cycleList]

lemma two_le_cycleList_length {x : V} (hx : D.IsCycleVert x) :
    2 ≤ (D.cycleList x hx).length := by
  rw [D.cycleList_length hx]
  exact D.two_le_minPeriod hx

lemma cycleList_ne_nil {x : V} (hx : D.IsCycleVert x) :
    D.cycleList x hx ≠ [] :=
  List.ne_nil_of_length_pos (by have := D.two_le_cycleList_length hx; omega)

lemma cycleList_getElem {x : V} (hx : D.IsCycleVert x) (i : ℕ)
    (hi : i < (D.cycleList x hx).length) :
    D.iterPred x i = some ((D.cycleList x hx)[i]) := by
  simp only [cycleList, List.getElem_map, List.getElem_range]
  exact (Option.some_get _).symm

lemma cycleList_nodup {x : V} (hx : D.IsCycleVert x) :
    (D.cycleList x hx).Nodup := by
  rw [cycleList, List.nodup_map_iff_inj_on List.nodup_range]
  intro i hi j hj heq
  rw [List.mem_range] at hi hj
  refine D.iterPred_inj_lt_minPeriod hx hi hj ?_
  rw [← Option.some_get (D.iterPred_isSome_of_isCycleVert hx i),
    ← Option.some_get (D.iterPred_isSome_of_isCycleVert hx j), heq]

lemma cycleList_mem_isCycleVert {x y : V} (hx : D.IsCycleVert x) (hy : y ∈ D.cycleList x hx) :
    D.IsCycleVert y := by
  rw [cycleList, List.mem_map] at hy
  rcases hy with ⟨i, _, rfl⟩
  exact D.iterPred_isCycleVert hx (Option.some_get _).symm

lemma cycleList_head {x : V} (hx : D.IsCycleVert x) :
    (D.cycleList x hx).head (D.cycleList_ne_nil hx) = x := by
  rw [List.head_eq_getElem]
  have h := D.cycleList_getElem hx 0 (List.length_pos_of_ne_nil (D.cycleList_ne_nil hx))
  rw [iterPred_zero] at h
  exact (Option.some.inj h).symm

lemma cycleList_getLast {x : V} (hx : D.IsCycleVert x) :
    (D.cycleList x hx).getLast (D.cycleList_ne_nil hx) = D.nextCyc x hx := by
  rw [List.getLast_eq_getElem]
  have hlen := D.cycleList_length hx
  have h := D.cycleList_getElem hx ((D.cycleList x hx).length - 1)
    (by have := D.two_le_cycleList_length hx; omega)
  conv_lhs at h => rw [hlen]
  rw [D.iterPred_pred_minPeriod hx] at h
  exact (Option.some.inj h).symm

lemma cycleList_chain {x : V} (hx : D.IsCycleVert x) :
    (D.cycleList x hx).IsChain D.underlyingGraph.Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi0 : i < (D.cycleList x hx).length := by omega
  have h1 := D.cycleList_getElem hx i hi0
  have h2 := D.cycleList_getElem hx (i + 1) hi
  rw [iterPred_succ, h1, Option.bind_some] at h2
  obtain ⟨hE, hout⟩ := D.pred?_eq_some_iff.mp h2
  exact Or.inr ⟨hE, hout⟩

lemma cycleList_closed_prevCyc {x y : V} (hx : D.IsCycleVert x) (hy : y ∈ D.cycleList x hx)
    (hyC : D.IsCycleVert y) : D.prevCyc y hyC ∈ D.cycleList x hx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hlen := D.cycleList_length hx
  have hi_p : i < D.minPeriod x hx := hlen ▸ hi
  have h1 := D.cycleList_getElem hx i hi
  have hnext : D.iterPred x ((i + 1) % D.minPeriod x hx) = some (D.prevCyc ((D.cycleList x hx)[i]) hyC) := by
    rw [← D.iterPred_mod_minPeriod hx (i + 1), iterPred_succ, h1, Option.bind_some,
      D.pred?_eq_some_prevCyc hyC]
  have hlt : (i + 1) % D.minPeriod x hx < (D.cycleList x hx).length := by
    rw [hlen]; exact Nat.mod_lt _ (D.minPeriod_pos hx)
  have h2 := D.cycleList_getElem hx ((i + 1) % D.minPeriod x hx) hlt
  rw [h2] at hnext
  rw [← Option.some.inj hnext]
  exact List.getElem_mem hlt

lemma cycleList_closed_nextCyc {x y : V} (hx : D.IsCycleVert x) (hy : y ∈ D.cycleList x hx)
    (hyC : D.IsCycleVert y) : D.nextCyc y hyC ∈ D.cycleList x hx := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hlen := D.cycleList_length hx
  have hp := D.minPeriod_pos hx
  let j := (i + (D.minPeriod x hx - 1)) % D.minPeriod x hx
  have hj_lt : j < (D.cycleList x hx).length := by rw [hlen]; exact Nat.mod_lt _ hp
  have hj_eq := D.cycleList_getElem hx j hj_lt
  have hstep : D.pred? ((D.cycleList x hx)[j]) = some ((D.cycleList x hx)[i]) := by
    have hmod : (j + 1) % D.minPeriod x hx = i := by
      calc (j + 1) % D.minPeriod x hx
          = ((i + (D.minPeriod x hx - 1)) % D.minPeriod x hx + 1) % D.minPeriod x hx := rfl
        _ = (i + (D.minPeriod x hx - 1) + 1) % D.minPeriod x hx := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (i + D.minPeriod x hx) % D.minPeriod x hx := by congr 1; omega
        _ = i % D.minPeriod x hx := Nat.add_mod_right _ _
        _ = i := Nat.mod_eq_of_lt (hlen ▸ hi)
    calc D.pred? ((D.cycleList x hx)[j])
        = D.iterPred x (j + 1) := by rw [iterPred_succ, hj_eq, Option.bind_some]
      _ = D.iterPred x ((j + 1) % D.minPeriod x hx) := D.iterPred_mod_minPeriod hx (j + 1)
      _ = D.iterPred x i := by rw [hmod]
      _ = some ((D.cycleList x hx)[i]) := D.cycleList_getElem hx i hi
  have hj_cyc : D.IsCycleVert ((D.cycleList x hx)[j]) :=
    D.cycleList_mem_isCycleVert hx (List.getElem_mem hj_lt)
  have heq : (D.cycleList x hx)[j] = D.nextCyc ((D.cycleList x hx)[i]) hyC :=
    D.eq_nextCyc_of_mem_out_isCycleVert hyC (D.pred?_eq_some_iff.mp hstep).2 hj_cyc
  rw [← heq]
  exact List.getElem_mem hj_lt

lemma cycleList_sub_of_closed {C_rem : Finset V} {x : V} (hx_mem : x ∈ C_rem)
    (hx : D.IsCycleVert x)
    (hclosed : ∀ y ∈ C_rem, ∀ hy : D.IsCycleVert y, D.prevCyc y hy ∈ C_rem) :
    (D.cycleList x hx).toFinset ⊆ C_rem := by
  have aux : ∀ n : ℕ, (D.iterPred x n).get (D.iterPred_isSome_of_isCycleVert hx n) ∈ C_rem := by
    intro n
    induction n with
    | zero => simpa using hx_mem
    | succ n ih =>
      let w := (D.iterPred x n).get (D.iterPred_isSome_of_isCycleVert hx n)
      have hw : D.iterPred x n = some w := (Option.some_get _).symm
      have hcurC : D.IsCycleVert w := D.iterPred_isCycleVert hx hw
      have hstep : D.iterPred x (n + 1) = some (D.prevCyc w hcurC) := by
        rw [iterPred_succ, hw, Option.bind_some, D.pred?_eq_some_prevCyc hcurC]
      have hget : (D.iterPred x (n + 1)).get (D.iterPred_isSome_of_isCycleVert hx (n + 1)) =
          D.prevCyc w hcurC :=
        Option.some.inj ((Option.some_get _).trans hstep)
      rw [hget]
      exact hclosed w ih hcurC
  intro y hy
  rw [List.mem_toFinset, cycleList, List.mem_map] at hy
  rcases hy with ⟨i, _, rfl⟩
  exact aux i

/-- Closed cover predicate for a subset `S` of cycle vertices and all their hanging binary branches. -/
private def IsCycleCover (D : BinaryDigraph V) (S : Finset V)
    (paths : List (CorePath D.underlyingGraph D.C')) : Prop :=
  paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
  pathListVerts paths ⊆ S ∪ S.biUnion D.branchVertSet ∧
  pathListInternals paths = S ∪ S.biUnion D.branchInternalVerts ∧
  pathListVerts paths ∩ D.C' ⊆ D.E'.biUnion D.out

/-- Cover a single directed cycle `cyc = D.cycleList x hx` (uniformly handling both `k = 2` and
`k ≥ 3`) together with all its hanging binary branches. -/
private lemma exists_coverOneCycle (x : V) (hx : D.IsCycleVert x) :
    ∃ paths : List (CorePath D.underlyingGraph D.C'),
      D.IsCycleCover (D.cycleList x hx).toFinset paths := by
  classical
  let cyc := D.cycleList x hx
  have hcyc_ne : cyc ≠ [] := D.cycleList_ne_nil hx
  have hcyc_nd : cyc.Nodup := D.cycleList_nodup hx
  have hcyc_ch : cyc.IsChain D.underlyingGraph.Adj := D.cycleList_chain hx
  have hcyc_len : 2 ≤ cyc.length := D.two_le_cycleList_length hx
  let x0 := cyc.head hcyc_ne
  let xL := cyc.getLast hcyc_ne
  let mid := cyc.tail.dropLast
  have hcyc_decomp : cyc = x0 :: mid ++ [xL] := by
    rcases h : cyc with _ | ⟨a, t⟩
    · exact absurd h hcyc_ne
    · have htne : t ≠ [] := by intro ht; simp [h, ht] at hcyc_len
      have h1 : x0 = a := by simp [x0, h]
      have h2 : xL = t.getLast htne := by simp [xL, h, List.getLast_cons htne]
      rw [h1, h2]
      simp only [mid, h, List.tail_cons, List.cons_append]
      congr 1
      exact (List.dropLast_append_getLast htne).symm
  have hx0_ne_xL : x0 ≠ xL := by
    have hnd := hcyc_nd
    rw [hcyc_decomp, List.cons_append, List.nodup_cons] at hnd
    intro heq
    exact hnd.1 (by simp [heq])
  have hx0_not_mid : x0 ∉ mid := by
    have hnd := hcyc_nd
    rw [hcyc_decomp, List.cons_append, List.nodup_cons] at hnd
    intro hm
    exact hnd.1 (List.mem_append_left _ hm)
  have hxL_not_mid : xL ∉ mid := by
    have hnd := hcyc_nd
    rw [hcyc_decomp, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
    intro hm
    exact hnd.2.2.2 xL hm xL (by simp) rfl
  have hmid_nd : mid.Nodup := by
    have hnd := hcyc_nd
    rw [hcyc_decomp, List.cons_append, List.nodup_cons, List.nodup_append] at hnd
    exact hnd.2.1
  have hcyc_C : ∀ y ∈ cyc, D.IsCycleVert y := fun _ hy => D.cycleList_mem_isCycleVert hx hy
  have hcyc_notC' : ∀ y ∈ cyc, y ∉ D.C' := fun y hy =>
    Finset.disjoint_left.mp D.disj_EC (D.isCycleVert_mem_E' (hcyc_C y hy))
  have hx0C : D.IsCycleVert x0 := hcyc_C x0 (List.head_mem hcyc_ne)
  have hxLC : D.IsCycleVert xL := hcyc_C xL (List.getLast_mem hcyc_ne)
  let b0 := D.branchRoot x0 hx0C
  let bL := D.branchRoot xL hxLC
  have hb0N := D.branchRoot_mem_nonCycleVerts hx0C
  have hbLN := D.branchRoot_mem_nonCycleVerts hxLC
  let d0 := buildTreeCover D.underlyingGraph D.C' (D.treeOf b0 hb0N) (D.treeOf_valid hb0N)
  let dL := buildTreeCover D.underlyingGraph D.C' (D.treeOf bL hbLN) (D.treeOf_valid hbLN)
  have hb0_vert : (D.treeOf b0 hb0N).vertSet = D.branchVertSet x0 := by
    simp [branchVertSet, hx0C, b0]
  have hbL_vert : (D.treeOf bL hbLN).vertSet = D.branchVertSet xL := by
    simp [branchVertSet, hxLC, bL]
  have hb0_int : (D.treeOf b0 hb0N).internalVerts = D.branchInternalVerts x0 := by
    simp [branchInternalVerts, hx0C, b0]
  have hbL_int : (D.treeOf bL hbLN).internalVerts = D.branchInternalVerts xL := by
    simp [branchInternalVerts, hxLC, bL]
  have hcyc_disj_nonCyc : Disjoint cyc.toFinset D.nonCycleVerts := by
    refine D.cycleVerts_disjoint_nonCycleVerts.mono_left ?_
    intro y hy
    exact D.mem_cycleVerts_iff.mpr (hcyc_C y (List.mem_toFinset.mp hy))
  have hdisj_open0_cyc : Disjoint d0.open1.vertSet cyc.toFinset :=
    hcyc_disj_nonCyc.symm.mono_left
      ((Finset.subset_union_right.trans d0.verts1_sub).trans
        (D.treeOf_vertSet_sub_nonCycleVerts hb0N))
  have hadj_b0_x0 : D.underlyingGraph.Adj d0.open1.endVert x0 := by
    rw [d0.open1_end, D.treeOf_root hb0N]
    exact (D.underlyingGraph_adj_of_out (D.isCycleVert_mem_E' hx0C) (D.branchRoot_mem_out hx0C)).symm
  let extOpen := d0.open1.extendList cyc hcyc_ne hcyc_nd hcyc_ch hcyc_notC'
    hdisj_open0_cyc hadj_b0_x0
  have hdisj_b0_bL : Disjoint (D.branchVertSet x0) (D.branchVertSet xL) :=
    D.branchVertSet_disjoint hx0_ne_xL
  have hdisj_ext_openL : Disjoint extOpen.vertSet dL.open1.vertSet := by
    rw [OpenPath.extendList_vertSet]
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · exact hdisj_b0_bL.mono
        (hb0_vert ▸ (Finset.subset_union_right.trans d0.verts1_sub))
        (hbL_vert ▸ (Finset.subset_union_right.trans dL.verts1_sub))
    · exact hcyc_disj_nonCyc.mono_right
        ((Finset.subset_union_right.trans dL.verts1_sub).trans
          (D.treeOf_vertSet_sub_nonCycleVerts hbLN))
  have hadj_xL_bL : D.underlyingGraph.Adj extOpen.endVert dL.open1.endVert := by
    rw [OpenPath.extendList_endVert, dL.open1_end, D.treeOf_root hbLN]
    exact D.underlyingGraph_adj_of_out (D.isCycleVert_mem_E' hxLC) (D.branchRoot_mem_out hxLC)
  let spine : CorePath D.underlyingGraph D.C' :=
    CorePath.joinOpen extOpen dL.open1 hdisj_ext_openL hadj_xL_bL
  -- Closed covers for all middle branches
  let fMid : V → List (CorePath D.underlyingGraph D.C') := fun y =>
    if hy : D.IsCycleVert y then
      (buildTreeCover D.underlyingGraph D.C'
        (D.treeOf (D.branchRoot y hy) (D.branchRoot_mem_nonCycleVerts hy))
        (D.treeOf_valid (D.branchRoot_mem_nonCycleVerts hy))).paths0
    else []
  have hfMid_pw : ∀ y ∈ mid, (fMid y).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    intro y _
    dsimp only [fMid]
    split_ifs with hy
    · exact (buildTreeCover _ _ _ _).disj0
    · exact List.Pairwise.nil
  have hfMid_sub : ∀ y ∈ mid, pathListVerts (fMid y) ⊆ D.branchVertSet y := by
    intro y _
    dsimp only [fMid, branchVertSet]
    split_ifs with hy
    · exact (buildTreeCover _ _ _ _).verts0_sub
    · exact Finset.empty_subset _
  have hfMid_int : ∀ y ∈ mid, pathListInternals (fMid y) = D.branchInternalVerts y := by
    intro y _
    dsimp only [fMid, branchInternalVerts]
    split_ifs with hy
    · exact (buildTreeCover _ _ _ _).internal0_eq
    · rfl
  obtain ⟨hmid_pw, hmid_sub, hmid_int, _⟩ := flatMap_disj_props mid hmid_nd fMid D.branchVertSet
    hfMid_pw hfMid_sub (fun y₁ _ y₂ _ hne => D.branchVertSet_disjoint hne)
  let midPaths := mid.flatMap fMid
  have hdisj_b0_mid : Disjoint (D.branchVertSet x0) (mid.toFinset.biUnion D.branchVertSet) := by
    rw [Finset.disjoint_biUnion_right]
    intro y hy
    exact D.branchVertSet_disjoint (fun heq => hx0_not_mid (heq ▸ List.mem_toFinset.mp hy))
  have hdisj_bL_mid : Disjoint (D.branchVertSet xL) (mid.toFinset.biUnion D.branchVertSet) := by
    rw [Finset.disjoint_biUnion_right]
    intro y hy
    exact D.branchVertSet_disjoint (fun heq => hxL_not_mid (heq ▸ List.mem_toFinset.mp hy))
  have hdisj_p0_pL : Disjoint (pathListVerts d0.paths1) (pathListVerts dL.paths1) :=
    hdisj_b0_bL.mono
      (hb0_vert ▸ (Finset.subset_union_left.trans d0.verts1_sub))
      (hbL_vert ▸ (Finset.subset_union_left.trans dL.verts1_sub))
  have hdisj_p0L_mid : Disjoint (pathListVerts (d0.paths1 ++ dL.paths1)) (pathListVerts midPaths) := by
    rw [pathListVerts_append]
    exact Finset.disjoint_union_left.mpr
      ⟨hdisj_b0_mid.mono (hb0_vert ▸ (Finset.subset_union_left.trans d0.verts1_sub)) hmid_sub,
       hdisj_bL_mid.mono (hbL_vert ▸ (Finset.subset_union_left.trans dL.verts1_sub)) hmid_sub⟩
  let tailPaths := d0.paths1 ++ dL.paths1 ++ midPaths
  have htail_pw : tailPaths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    pairwise_disj_append (pairwise_disj_append d0.disj1 dL.disj1 hdisj_p0_pL) hmid_pw hdisj_p0L_mid
  have hdisj_spine_tail : Disjoint spine.vertSet (pathListVerts tailPaths) := by
    rw [CorePath.joinOpen_vertSet, OpenPath.extendList_vertSet, pathListVerts_append,
      pathListVerts_append]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact d0.disj1_open.symm
      · exact hdisj_b0_bL.mono
          (hb0_vert ▸ (Finset.subset_union_right.trans d0.verts1_sub))
          (hbL_vert ▸ (Finset.subset_union_left.trans dL.verts1_sub))
      · exact hdisj_b0_mid.mono
          (hb0_vert ▸ (Finset.subset_union_right.trans d0.verts1_sub)) hmid_sub
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hcyc_disj_nonCyc.mono_right
          ((Finset.subset_union_left.trans d0.verts1_sub).trans
            (D.treeOf_vertSet_sub_nonCycleVerts hb0N))
      · exact hcyc_disj_nonCyc.mono_right
          ((Finset.subset_union_left.trans dL.verts1_sub).trans
            (D.treeOf_vertSet_sub_nonCycleVerts hbLN))
      · refine hcyc_disj_nonCyc.mono_right (hmid_sub.trans ?_)
        rw [Finset.biUnion_subset]
        intro y _
        exact D.branchVertSet_sub_nonCycleVerts y
    · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
      · exact hdisj_b0_bL.symm.mono
          (hbL_vert ▸ (Finset.subset_union_right.trans dL.verts1_sub))
          (hb0_vert ▸ (Finset.subset_union_left.trans d0.verts1_sub))
      · exact dL.disj1_open.symm
      · exact hdisj_bL_mid.mono
          (hbL_vert ▸ (Finset.subset_union_right.trans dL.verts1_sub)) hmid_sub
  have hcyc_toFinset : cyc.toFinset = insert x0 (insert xL mid.toFinset) := by
    conv_lhs => rw [hcyc_decomp]
    ext v
    simp only [List.mem_toFinset, List.cons_append, List.mem_cons, List.mem_append,
      Finset.mem_insert]
    tauto
  have hverts_sub : pathListVerts (spine :: tailPaths) ⊆
      cyc.toFinset ∪ cyc.toFinset.biUnion D.branchVertSet := by
    intro v hv
    simp only [pathListVerts_cons, tailPaths, pathListVerts_append, spine, CorePath.joinOpen_vertSet,
      extOpen, OpenPath.extendList_vertSet, Finset.mem_union] at hv
    have hx0_in : x0 ∈ cyc.toFinset := List.mem_toFinset.mpr (List.head_mem hcyc_ne)
    have hxL_in : xL ∈ cyc.toFinset := List.mem_toFinset.mpr (List.getLast_mem hcyc_ne)
    have hmid_sub_cyc : mid.toFinset ⊆ cyc.toFinset := by
      rw [hcyc_toFinset]; intro y hy; simp [hy]
    rcases hv with ((h1 | h2) | h3) | ((h4 | h5) | h6)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x0, hx0_in, hb0_vert ▸ d0.verts1_sub (Finset.mem_union_right _ h1)⟩)
    · exact Finset.mem_union_left _ h2
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨xL, hxL_in, hbL_vert ▸ dL.verts1_sub (Finset.mem_union_right _ h3)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x0, hx0_in, hb0_vert ▸ d0.verts1_sub (Finset.mem_union_left _ h4)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨xL, hxL_in, hbL_vert ▸ dL.verts1_sub (Finset.mem_union_left _ h5)⟩)
    · rcases Finset.mem_biUnion.mp (hmid_sub h6) with ⟨y, hy, hvy⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hmid_sub_cyc hy, hvy⟩)
  refine ⟨spine :: tailPaths, ?_, hverts_sub, ?_, ?_⟩
  · rw [List.pairwise_cons]
    exact ⟨fun q hq => hdisj_spine_tail.mono_right (fun v hv => mem_pathListVerts.mpr ⟨q, hq, hv⟩),
      htail_pw⟩
  · have hcyc_sdiff : cyc.toFinset \ D.C' = cyc.toFinset := by
      rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
      intro y hy
      exact hcyc_notC' y (List.mem_toFinset.mp hy)
    have hmid_int' : pathListInternals midPaths = mid.toFinset.biUnion D.branchInternalVerts := by
      rw [hmid_int]
      refine Finset.biUnion_congr rfl fun y hy => hfMid_int y (List.mem_toFinset.mp hy)
    rw [pathListInternals_cons, pathListInternals_append, pathListInternals_append,
      CorePath.joinOpen_internalSet, OpenPath.extendList_vertSet, Finset.union_sdiff_distrib,
      hcyc_sdiff, hmid_int']
    rw [show cyc.toFinset.biUnion D.branchInternalVerts =
        D.branchInternalVerts x0 ∪ (D.branchInternalVerts xL ∪
        mid.toFinset.biUnion D.branchInternalVerts) by
      rw [hcyc_toFinset, Finset.biUnion_insert, Finset.biUnion_insert]]
    rw [← hb0_int, ← hbL_int, ← d0.internal1_eq, ← dL.internal1_eq]
    ac_rfl
  · intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvP, hvC'⟩
    rcases Finset.mem_union.mp (hverts_sub hvP) with hcyc_v | hbr_v
    · exact absurd hvC' (hcyc_notC' v (List.mem_toFinset.mp hcyc_v))
    · rcases Finset.mem_biUnion.mp hbr_v with ⟨y, _, hvy⟩
      exact D.branchVertSet_sub_out y hvy

/-- Fuel-indexed closed cover of all directed cycles contained in a `prevCyc`-closed subset
`C_rem ⊆ D.cycleVerts`. -/
private lemma exists_coverCyclesAux (D : BinaryDigraph V) :
    ∀ (k : ℕ) (C_rem : Finset V),
      C_rem.card ≤ k →
      C_rem ⊆ D.cycleVerts →
      (∀ y ∈ C_rem, ∀ hy : D.IsCycleVert y, D.prevCyc y hy ∈ C_rem) →
      ∃ paths : List (CorePath D.underlyingGraph D.C'), D.IsCycleCover C_rem paths
  | 0, C_rem, hk, _, _ => by
    have h0 : C_rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    subst h0
    exact ⟨[], List.Pairwise.nil, Finset.empty_subset _, by simp, by simp⟩
  | k + 1, C_rem, hk, hsub, hclosed => by
    classical
    by_cases hemp : C_rem = ∅
    · subst hemp
      exact ⟨[], List.Pairwise.nil, Finset.empty_subset _, by simp, by simp⟩
    · have hne : C_rem.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      let x := Classical.choose hne
      have hx_mem : x ∈ C_rem := Classical.choose_spec hne
      have hxC : D.IsCycleVert x := D.mem_cycleVerts_iff.mp (hsub hx_mem)
      let S := (D.cycleList x hxC).toFinset
      have hS_sub : S ⊆ C_rem := D.cycleList_sub_of_closed hx_mem hxC hclosed
      have hx_in_S : x ∈ S := by
        rw [List.mem_toFinset]
        have h := List.head_mem (D.cycleList_ne_nil hxC)
        rwa [D.cycleList_head hxC] at h
      let C_next := C_rem \ S
      have hcard_lt : C_next.card ≤ k := by
        have hlt : C_next.card < C_rem.card :=
          Finset.card_lt_card (Finset.sdiff_ssubset hS_sub ⟨x, hx_in_S⟩)
        omega
      have hnext_sub : C_next ⊆ D.cycleVerts := Finset.sdiff_subset.trans hsub
      have hnext_closed : ∀ y ∈ C_next, ∀ hy : D.IsCycleVert y, D.prevCyc y hy ∈ C_next := by
        intro y hy hyC
        rcases Finset.mem_sdiff.mp hy with ⟨hy_rem, hy_notS⟩
        refine Finset.mem_sdiff.mpr ⟨hclosed y hy_rem hyC, fun hprevS => ?_⟩
        have hprevC : D.IsCycleVert (D.prevCyc y hyC) := D.prevCyc_isCycleVert hyC
        have hnext_inS := D.cycleList_closed_nextCyc hxC (List.mem_toFinset.mp hprevS) hprevC
        have hy_eq : y = D.nextCyc (D.prevCyc y hyC) hprevC :=
          D.eq_nextCyc_of_mem_out_isCycleVert hprevC
            (D.pred?_eq_some_iff.mp (D.pred?_eq_some_prevCyc hyC)).2 hyC
        exact hy_notS (List.mem_toFinset.mpr (hy_eq ▸ hnext_inS))
      obtain ⟨p1, hp1_pw, hp1_sub, hp1_int, hp1_prov⟩ := D.exists_coverOneCycle x hxC
      obtain ⟨p2, hp2_pw, hp2_sub, hp2_int, hp2_prov⟩ :=
        exists_coverCyclesAux D k C_next hcard_lt hnext_sub hnext_closed
      have hdisj_S_next : Disjoint S C_next := Finset.disjoint_sdiff
      have hdisj_dom : Disjoint (S ∪ S.biUnion D.branchVertSet)
          (C_next ∪ C_next.biUnion D.branchVertSet) := by
        have hS_cyc : S ⊆ D.cycleVerts := hS_sub.trans hsub
        refine Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hdisj_S_next, ?_⟩,
           Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
        · rw [Finset.disjoint_biUnion_right]
          intro y _
          exact D.cycleVerts_disjoint_nonCycleVerts.mono hS_cyc (D.branchVertSet_sub_nonCycleVerts y)
        · rw [Finset.disjoint_biUnion_left]
          intro y _
          exact D.cycleVerts_disjoint_nonCycleVerts.symm.mono
            (D.branchVertSet_sub_nonCycleVerts y) hnext_sub
        · rw [Finset.disjoint_biUnion_left]
          intro y₁ hy₁
          rw [Finset.disjoint_biUnion_right]
          intro y₂ hy₂
          exact D.branchVertSet_disjoint fun heq =>
            Finset.disjoint_left.mp hdisj_S_next hy₁ (heq ▸ hy₂)
      have hunion : S ∪ C_next = C_rem := Finset.union_sdiff_of_subset hS_sub
      refine ⟨p1 ++ p2, pairwise_disj_append hp1_pw hp2_pw (hdisj_dom.mono hp1_sub hp2_sub), ?_, ?_, ?_⟩
      · rw [pathListVerts_append, ← hunion, Finset.union_biUnion]
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_union.mp (hp1_sub h1) with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
        · rcases Finset.mem_union.mp (hp2_sub h2) with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · rw [pathListInternals_append, hp1_int, hp2_int, ← hunion, Finset.union_biUnion]
        exact Finset.union_union_union_comm _ _ _ _
      · rw [pathListVerts_append, Finset.union_inter_distrib_right]
        exact Finset.union_subset hp1_prov hp2_prov

/-- Bundled Lemma 6.7 cover data on `D` with open covers on `R ⊆ D.roots` and closed covers on
all remaining rooted binary tree components and all unicyclic directed components. -/
structure CoverData (D : BinaryDigraph V) (R : Finset V) where
  openClosed : ∀ r, r ∈ R → List (CorePath D.underlyingGraph D.C')
  openPath : ∀ r, r ∈ R → OpenPath D.underlyingGraph D.C'
  closedRem : List (CorePath D.underlyingGraph D.C')
  openClosed_pw : ∀ r (hr : r ∈ R),
    (openClosed r hr).Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  open_disj : ∀ r (hr : r ∈ R),
    Disjoint (pathListVerts (openClosed r hr)) (openPath r hr).vertSet
  openPath_end : ∀ r (hr : r ∈ R), (openPath r hr).endVert = r
  open_verts_sub : ∀ r (hr : r ∈ R),
    pathListVerts (openClosed r hr) ∪ (openPath r hr).vertSet ⊆ D.rootTreeVertSet r
  open_internals_eq : ∀ r (hr : r ∈ R),
    pathListInternals (openClosed r hr) ∪ ((openPath r hr).vertSet \ D.C') =
      D.rootTreeInternalVerts r
  open_singleton_of_C' : ∀ r (hr : r ∈ R), r ∈ D.C' →
    openClosed r hr = [] ∧ (openPath r hr).verts = [r]
  closedRem_pw : closedRem.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  closedRem_verts_sub : pathListVerts closedRem ⊆ D.verts
  closedRem_disj_R : ∀ r ∈ R, Disjoint (pathListVerts closedRem) (D.rootTreeVertSet r)
  R_disj : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
    Disjoint (D.rootTreeVertSet r₁) (D.rootTreeVertSet r₂)
  internals_cover : pathListInternals closedRem ∪ R.biUnion D.rootTreeInternalVerts = D.E'
  closedRem_core_prov : pathListVerts closedRem ∩ D.C' ⊆ D.E'.biUnion D.out

private lemma buildTreeCover_eq_leaf {G : SimpleGraph V} {C : Finset V}
    {T : ExtBinTree V} (hT : T.Valid G C) {c : V} (heq : T = ExtBinTree.leaf c) :
    (buildTreeCover G C T hT).paths0 = [] ∧
    (buildTreeCover G C T hT).paths1 = [] ∧
    (buildTreeCover G C T hT).open1.verts = [c] := by
  subst heq
  exact ⟨rfl, rfl, rfl⟩

/-- Construct the full Lemma 6.7 cover for any `R ⊆ D.roots`. -/
noncomputable def buildCover (R : Finset V) (hR : R ⊆ D.roots) : D.CoverData R := by
  classical
  have hcyc_ex := exists_coverCyclesAux D D.cycleVerts.card D.cycleVerts le_rfl Subset.rfl
    (fun _ _ hy => D.mem_cycleVerts_iff.mpr (D.prevCyc_isCycleVert hy))
  let cycPaths := Classical.choose hcyc_ex
  have hcyc_spec : D.IsCycleCover D.cycleVerts cycPaths := Classical.choose_spec hcyc_ex
  have hcyc_pw := hcyc_spec.1
  have hcyc_sub := hcyc_spec.2.1
  have hcyc_int := hcyc_spec.2.2.1
  have hcyc_prov := hcyc_spec.2.2.2
  let R_rem := D.roots \ R
  let fRoot : V → List (CorePath D.underlyingGraph D.C') := fun r =>
    if hr : r ∈ D.roots then
      (buildTreeCover D.underlyingGraph D.C'
        (D.treeOf r (D.root_mem_nonCycleVerts hr))
        (D.treeOf_valid (D.root_mem_nonCycleVerts hr))).paths0
    else []
  have hfRoot_pw : ∀ r ∈ R_rem.toList,
      (fRoot r).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    intro r _
    dsimp only [fRoot]
    split_ifs with hr
    · exact (buildTreeCover _ _ _ _).disj0
    · exact List.Pairwise.nil
  have hfRoot_sub : ∀ r ∈ R_rem.toList, pathListVerts (fRoot r) ⊆ D.rootTreeVertSet r := by
    intro r _
    dsimp only [fRoot, rootTreeVertSet]
    split_ifs with hr
    · exact (buildTreeCover _ _ _ _).verts0_sub
    · exact Finset.empty_subset _
  have hfRoot_int : ∀ r ∈ R_rem.toList, pathListInternals (fRoot r) = D.rootTreeInternalVerts r := by
    intro r _
    dsimp only [fRoot, rootTreeInternalVerts]
    split_ifs with hr
    · exact (buildTreeCover _ _ _ _).internal0_eq
    · rfl
  have hfRoot_prov : ∀ r ∈ R_rem.toList, pathListVerts (fRoot r) ∩ D.C' ⊆ D.E'.biUnion D.out := by
    intro r _
    dsimp only [fRoot]
    split_ifs with hr
    · have hrN := D.root_mem_nonCycleVerts hr
      by_cases hrC : r ∈ D.C'
      · have hemp := (buildTreeCover_eq_leaf (D.treeOf_valid hrN) (D.treeOf_eq_leaf hrN hrC)).1
        simp [hemp]
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvP, hvC'⟩
        have hsub := D.treeOf_vertSet_sub_insert_out hrN ((buildTreeCover _ _ _ _).verts0_sub hvP)
        rcases Finset.mem_insert.mp hsub with rfl | hout
        · exact absurd hvC' hrC
        · exact hout
    · simp
  obtain ⟨hroot_pw, hroot_sub, hroot_int, hroot_C⟩ :=
    flatMap_disj_props R_rem.toList (Finset.nodup_toList R_rem) fRoot D.rootTreeVertSet
      hfRoot_pw hfRoot_sub (fun r₁ _ r₂ _ hne => D.rootTreeVertSet_disjoint hne)
  let rootPaths := R_rem.toList.flatMap fRoot
  have hroot_sub' : pathListVerts rootPaths ⊆ R_rem.biUnion D.rootTreeVertSet := by
    simpa [Finset.toList_toFinset] using hroot_sub
  have hroot_int' : pathListInternals rootPaths = R_rem.biUnion D.rootTreeInternalVerts := by
    rw [hroot_int, Finset.toList_toFinset]
    exact Finset.biUnion_congr rfl fun r hr => hfRoot_int r (Finset.mem_toList.mpr hr)
  have hdisj_cyc_root : Disjoint (pathListVerts cycPaths) (pathListVerts rootPaths) := by
    refine Disjoint.mono hcyc_sub hroot_sub' ?_
    rw [Finset.disjoint_biUnion_right]
    intro r _
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · refine D.cycleVerts_disjoint_nonCycleVerts.mono_right ?_
      unfold rootTreeVertSet
      split_ifs with hr
      · exact D.treeOf_vertSet_sub_nonCycleVerts (D.root_mem_nonCycleVerts hr)
      · exact Finset.empty_subset _
    · rw [Finset.disjoint_biUnion_left]
      intro y _
      exact (D.rootTreeVertSet_disjoint_branchVertSet r y).symm
  let closedRem := cycPaths ++ rootPaths
  refine
    { openClosed := fun r hr =>
        (buildTreeCover D.underlyingGraph D.C'
          (D.treeOf r (D.root_mem_nonCycleVerts (hR hr)))
          (D.treeOf_valid (D.root_mem_nonCycleVerts (hR hr)))).paths1
      openPath := fun r hr =>
        (buildTreeCover D.underlyingGraph D.C'
          (D.treeOf r (D.root_mem_nonCycleVerts (hR hr)))
          (D.treeOf_valid (D.root_mem_nonCycleVerts (hR hr)))).open1
      closedRem := closedRem
      openClosed_pw := fun _ _ => (buildTreeCover _ _ _ _).disj1
      open_disj := fun _ _ => (buildTreeCover _ _ _ _).disj1_open
      openPath_end := fun r hr => by
        rw [(buildTreeCover _ _ _ _).open1_end, D.treeOf_root]
      open_verts_sub := fun r hr => by
        simp only [rootTreeVertSet, dif_pos (hR hr)]
        exact (buildTreeCover _ _ _ _).verts1_sub
      open_internals_eq := fun r hr => by
        simp only [rootTreeInternalVerts, dif_pos (hR hr)]
        exact (buildTreeCover _ _ _ _).internal1_eq
      open_singleton_of_C' := fun r hr hrC =>
        (buildTreeCover_eq_leaf (D.treeOf_valid (D.root_mem_nonCycleVerts (hR hr)))
          (D.treeOf_eq_leaf (D.root_mem_nonCycleVerts (hR hr)) hrC)).2
      closedRem_pw := pairwise_disj_append hcyc_pw hroot_pw hdisj_cyc_root
      closedRem_verts_sub := by
        intro v hv
        rw [pathListVerts_append] at hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_union.mp (hcyc_sub h1) with hc | hb
          · exact D.isCycleVert_mem_verts (D.mem_cycleVerts_iff.mp hc)
          · rcases Finset.mem_biUnion.mp hb with ⟨y, _, hvy⟩
            exact (D.mem_nonCycleVerts_iff.mp (D.branchVertSet_sub_nonCycleVerts y hvy)).1
        · rcases Finset.mem_biUnion.mp (hroot_sub' h2) with ⟨r, _, hvr⟩
          unfold rootTreeVertSet at hvr
          split_ifs at hvr with hr
          · exact (D.mem_nonCycleVerts_iff.mp
              (D.treeOf_vertSet_sub_nonCycleVerts (D.root_mem_nonCycleVerts hr) hvr)).1
          · simp at hvr
      closedRem_disj_R := fun r hr => by
        rw [pathListVerts_append]
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · refine Disjoint.mono_left hcyc_sub ?_
          refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
          · refine D.cycleVerts_disjoint_nonCycleVerts.mono_right ?_
            unfold rootTreeVertSet
            rw [dif_pos (hR hr)]
            exact D.treeOf_vertSet_sub_nonCycleVerts (D.root_mem_nonCycleVerts (hR hr))
          · rw [Finset.disjoint_biUnion_left]
            intro y _
            exact (D.rootTreeVertSet_disjoint_branchVertSet r y).symm
        · refine Disjoint.mono_left hroot_sub' ?_
          rw [Finset.disjoint_biUnion_left]
          intro r' hr'
          exact D.rootTreeVertSet_disjoint fun heq => (Finset.mem_sdiff.mp hr').2 (heq ▸ hr)
      R_disj := fun _ _ _ _ hne => D.rootTreeVertSet_disjoint hne
      internals_cover := by
        rw [pathListInternals_append, hcyc_int, hroot_int']
        ext x
        constructor
        · intro hx
          simp only [Finset.mem_union, Finset.mem_biUnion] at hx
          rcases hx with ((h1 | ⟨y, _, h2⟩) | ⟨r, _, h3⟩) | ⟨r, _, h4⟩
          · exact D.isCycleVert_mem_E' (D.mem_cycleVerts_iff.mp h1)
          · unfold branchInternalVerts at h2
            split_ifs at h2 with hy
            · exact D.treeOf_internalVerts_sub_E' (D.branchRoot_mem_nonCycleVerts hy) h2
            · simp at h2
          · unfold rootTreeInternalVerts at h3
            split_ifs at h3 with hr
            · exact D.treeOf_internalVerts_sub_E' (D.root_mem_nonCycleVerts hr) h3
            · simp at h3
          · unfold rootTreeInternalVerts at h4
            split_ifs at h4 with hr
            · exact D.treeOf_internalVerts_sub_E' (D.root_mem_nonCycleVerts hr) h4
            · simp at h4
        · intro hxE
          by_cases hxC : D.IsCycleVert x
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (D.mem_cycleVerts_iff.mpr hxC)))
          · have hxN : x ∈ D.nonCycleVerts :=
              D.mem_nonCycleVerts_iff.mpr ⟨Finset.mem_union_left _ hxE, hxC⟩
            have hxNotC' : x ∉ D.C' := Finset.disjoint_left.mp D.disj_EC hxE
            have hx_in_seed : x ∈ (D.treeOf (D.seedOf x hxN) (D.seedOf_mem_nonCycleVerts hxN)).internalVerts := by
              rw [← ExtBinTree.vertSet_sdiff_C (D.treeOf_valid (D.seedOf_mem_nonCycleVerts hxN))]
              exact Finset.mem_sdiff.mpr ⟨D.mem_treeOf_seedOf hxN, hxNotC'⟩
            rcases D.seedOf_mem_roots_or_branchRoot hxN with hs_root | ⟨y, hyC, hs_br⟩
            · have hx_in_rt : x ∈ D.rootTreeInternalVerts (D.seedOf x hxN) := by
                simp only [rootTreeInternalVerts, dif_pos hs_root]
                exact hx_in_seed
              by_cases hsR : D.seedOf x hxN ∈ R
              · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D.seedOf x hxN, hsR, hx_in_rt⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨D.seedOf x hxN, Finset.mem_sdiff.mpr ⟨hs_root, hsR⟩, hx_in_rt⟩))
            · have hx_in_br : x ∈ D.branchInternalVerts y := by
                simp only [branchInternalVerts, dif_pos hyC]
                simpa [hs_br] using hx_in_seed
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨y, D.mem_cycleVerts_iff.mpr hyC, hx_in_br⟩)))
      closedRem_core_prov := by
        rw [pathListVerts_append, Finset.union_inter_distrib_right]
        refine Finset.union_subset hcyc_prov ?_
        refine hroot_C.trans ?_
        rw [Finset.biUnion_subset]
        intro r hr
        exact hfRoot_prov r (List.mem_toFinset.mp hr) }

end BinaryDigraph

/-- **Lemma 6.7** (Cyclic binary digraph cover):
Given a finite loopless binary digraph `D` on `E' ⊔ C'` with outdegree `2` on `E'`, outdegree `0`
on `C'`, and indegree `≤ 1` everywhere (opposite arcs permitted), and any subset `R ⊆ D.roots`
of indegree-0 vertices:
1. Distinct vertices of `D.roots` lie in distinct weak components of `D.underlyingGraph`.
2. There exist pairwise vertex-disjoint simple paths in `D.underlyingGraph`:
   - an open cover `(openClosed r, openPath r)` for each `r ∈ R` (with `openPath r` from a core
     leaf in `D.C'` to `r`, singleton `[r]` and empty `openClosed r` whenever `r ∈ D.C'`), and
   - a closed cover `closedRem` covering every remaining component (including directed cycles of
     length `k ≥ 3` and `k = 2`),
   such that all paths across all components are mutually vertex-disjoint, their internal vertices
   (together with the non-core vertices of `openPath r`) partition `D.E'`, every vertex of
   `D.E' \ R` is strictly internal to its covering path, every used vertex of `D.C'` appears as
   an endpoint of at most one path, and every core endpoint of `closedRem` lies in `D.E'.biUnion D.out`. -/
theorem cyclic_binary_digraph_cover (D : BinaryDigraph V) (R : Finset V) (hR : R ⊆ D.roots) :
    (∀ r₁ ∈ D.roots, ∀ r₂ ∈ D.roots, r₁ ≠ r₂ → ¬ D.underlyingGraph.Reachable r₁ r₂) ∧
    ∃ (openClosed : ∀ r, r ∈ R → List (CorePath D.underlyingGraph D.C'))
      (openPath : ∀ r, r ∈ R → OpenPath D.underlyingGraph D.C')
      (closedRem : List (CorePath D.underlyingGraph D.C')),
      (∀ r (hr : r ∈ R), (openClosed r hr).Pairwise (fun p q => Disjoint p.vertSet q.vertSet)) ∧
      (∀ r (hr : r ∈ R), Disjoint (pathListVerts (openClosed r hr)) (openPath r hr).vertSet) ∧
      (∀ r (hr : r ∈ R), (openPath r hr).endVert = r) ∧
      (∀ r (hr : r ∈ R), r ∈ D.C' → openClosed r hr = [] ∧ (openPath r hr).verts = [r]) ∧
      closedRem.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      (∀ r₁ (h₁ : r₁ ∈ R), ∀ r₂ (h₂ : r₂ ∈ R), r₁ ≠ r₂ →
        Disjoint (pathListVerts (openClosed r₁ h₁) ∪ (openPath r₁ h₁).vertSet)
                 (pathListVerts (openClosed r₂ h₂) ∪ (openPath r₂ h₂).vertSet)) ∧
      (∀ r (hr : r ∈ R),
        Disjoint (pathListVerts closedRem)
                 (pathListVerts (openClosed r hr) ∪ (openPath r hr).vertSet)) ∧
      (pathListInternals closedRem ∪
        R.attach.biUnion (fun r =>
          pathListInternals (openClosed r.1 r.2) ∪ ((openPath r.1 r.2).vertSet \ D.C')) = D.E') ∧
      (pathListVerts closedRem ∩ D.C' ⊆ D.E'.biUnion D.out) := by
  let cov := D.buildCover R hR
  refine ⟨fun _ h₁ _ h₂ hne => D.roots_not_reachable h₁ h₂ hne,
    cov.openClosed, cov.openPath, cov.closedRem,
    cov.openClosed_pw, cov.open_disj, cov.openPath_end, cov.open_singleton_of_C',
    cov.closedRem_pw,
    fun r₁ h₁ r₂ h₂ hne =>
      (cov.R_disj r₁ h₁ r₂ h₂ hne).mono (cov.open_verts_sub r₁ h₁) (cov.open_verts_sub r₂ h₂),
    fun r hr => (cov.closedRem_disj_R r hr).mono_right (cov.open_verts_sub r hr),
    ?_, cov.closedRem_core_prov⟩
  rw [← cov.internals_cover]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨r, hr, hv⟩
    rw [cov.open_internals_eq r hr] at hv
    exact ⟨r, hr, hv⟩
  · rintro ⟨r, hr, hv⟩
    exact ⟨r, hr, by rw [cov.open_internals_eq r hr]; exact hv⟩

/-- Weak-component dichotomy of Lemma 6.7: every vertex `v ∈ D.verts` has its weak component in
`D.underlyingGraph` equal either to a unique rooted binary tree `(D.treeOf r _).vertSet`
(`r ∈ D.roots`) or to a unicyclic directed component consisting of a directed cycle of length
`≥ 2` inside `D.E'` together with its pairwise disjoint hanging binary branches. -/
theorem BinaryDigraph.weak_component_dichotomy (D : BinaryDigraph V) {v : V} (hv : v ∈ D.verts) :
    (∃! r : V, r ∈ D.roots ∧ ∀ w : V, D.underlyingGraph.Reachable v w ↔ w ∈ D.rootTreeVertSet r) ∨
    (∃ (x : V) (hx : D.IsCycleVert x),
      2 ≤ (D.cycleList x hx).length ∧
      (∀ y ∈ D.cycleList x hx, y ∈ D.E') ∧
      ∀ w : V, D.underlyingGraph.Reachable v w ↔
        w ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet) := by
  classical
  have hreach_iterBack : ∀ {a b : V} {k : ℕ}, D.iterBack a k = some b →
      D.underlyingGraph.Reachable a b := by
    intro a b k
    induction k generalizing b with
    | zero =>
      intro h; simp only [iterBack_zero, Option.some.injEq] at h; subst h; exact Reachable.refl a
    | succ k ih =>
      intro h
      rw [iterBack_succ] at h
      cases hu : D.iterBack a k with
      | none => simp [hu] at h
      | some u =>
        simp only [hu, Option.bind_some] at h
        obtain ⟨hpred, _⟩ := D.stepBack_eq_some_iff.mp h
        obtain ⟨hbE, hu_out⟩ := D.pred?_eq_some_iff.mp hpred
        exact (ih hu).trans (SimpleGraph.Adj.reachable (Or.inr ⟨hbE, hu_out⟩))
  have hreach_iterPred : ∀ {a b : V} {k : ℕ}, D.iterPred a k = some b →
      D.underlyingGraph.Reachable a b := by
    intro a b k
    induction k generalizing b with
    | zero =>
      intro h; simp only [iterPred_zero, Option.some.injEq] at h; subst h; exact Reachable.refl a
    | succ k ih =>
      intro h
      rw [iterPred_succ] at h
      cases hu : D.iterPred a k with
      | none => simp [hu] at h
      | some u =>
        simp only [hu, Option.bind_some] at h
        obtain ⟨hbE, hu_out⟩ := D.pred?_eq_some_iff.mp h
        exact (ih hu).trans (SimpleGraph.Adj.reachable (Or.inr ⟨hbE, hu_out⟩))
  have hwalk_root : ∀ {r : V} (hr : r ∈ D.roots) {a b : V},
      D.underlyingGraph.Reachable a b →
      (a ∈ D.rootTreeVertSet r ↔ b ∈ D.rootTreeVertSet r) := by
    intro r hr a b ⟨p⟩
    simp only [rootTreeVertSet, dif_pos hr]
    induction p with
    | nil => exact Iff.rfl
    | cons hadj _ ih => exact (D.reachable_preserves_root_tree hr hadj).trans ih
  have hcyc_adj_closed : ∀ {x : V} (hx : D.IsCycleVert x) {a b : V},
      D.underlyingGraph.Adj a b →
      (a ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet ↔
       b ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet) := by
    intro x hx
    let S := (D.cycleList x hx).toFinset
    let Comp := S ∪ S.biUnion D.branchVertSet
    have hdir : ∀ {a b : V}, a ∈ D.E' → b ∈ D.out a → (a ∈ Comp ↔ b ∈ Comp) := by
      intro a b haE hb
      constructor
      · intro haC
        rcases Finset.mem_union.mp haC with haS | haB
        · have haCyc : D.IsCycleVert a := D.cycleList_mem_isCycleVert hx (List.mem_toFinset.mp haS)
          by_cases hbCyc : D.IsCycleVert b
          · have hbeq : b = D.nextCyc a haCyc := D.eq_nextCyc_of_mem_out_isCycleVert haCyc hb hbCyc
            exact Finset.mem_union_left _ (List.mem_toFinset.mpr
              (hbeq ▸ D.cycleList_closed_nextCyc hx (List.mem_toFinset.mp haS) haCyc))
          · have hbeq : b = D.branchRoot a haCyc :=
              D.eq_branchRoot_of_pred? haCyc (D.pred?_eq_some_iff.mpr ⟨haE, hb⟩) hbCyc
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, haS, ?_⟩)
            simp only [branchVertSet, dif_pos haCyc]
            exact hbeq ▸ D.mem_treeOf_self (D.branchRoot_mem_nonCycleVerts haCyc)
        · rcases Finset.mem_biUnion.mp haB with ⟨y, hyS, hay⟩
          have hyC : D.IsCycleVert y := D.cycleList_mem_isCycleVert hx (List.mem_toFinset.mp hyS)
          simp only [branchVertSet, dif_pos hyC] at hay
          have haN := D.treeOf_vertSet_sub_nonCycleVerts (D.branchRoot_mem_nonCycleVerts hyC) hay
          have hbN := D.child_mem_nonCycleVerts haN haE hb
          have hsb : D.seedOf b hbN = D.branchRoot y hyC := by
            rw [D.seedOf_child haN haE hb, D.treeOf_seedOf_eq (D.branchRoot_mem_nonCycleVerts hyC) hay,
              D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_branchRoot hyC)]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyS, ?_⟩)
          simp only [branchVertSet, dif_pos hyC]
          have hmem := D.mem_treeOf_seedOf hbN
          simpa [hsb] using hmem
      · intro hbC
        rcases Finset.mem_union.mp hbC with hbS | hbB
        · have hbCyc : D.IsCycleVert b := D.cycleList_mem_isCycleVert hx (List.mem_toFinset.mp hbS)
          have hpred : D.pred? b = some a := D.pred?_eq_some_iff.mpr ⟨haE, hb⟩
          have haeq : a = D.prevCyc b hbCyc := by
            rw [D.pred?_eq_some_prevCyc hbCyc] at hpred
            exact (Option.some.inj hpred).symm
          exact Finset.mem_union_left _ (List.mem_toFinset.mpr
            (haeq ▸ D.cycleList_closed_prevCyc hx (List.mem_toFinset.mp hbS) hbCyc))
        · rcases Finset.mem_biUnion.mp hbB with ⟨y, hyS, hby⟩
          have hyC : D.IsCycleVert y := D.cycleList_mem_isCycleVert hx (List.mem_toFinset.mp hyS)
          simp only [branchVertSet, dif_pos hyC] at hby
          have hbN := D.treeOf_vertSet_sub_nonCycleVerts (D.branchRoot_mem_nonCycleVerts hyC) hby
          have hsb : D.seedOf b hbN = D.branchRoot y hyC := by
            rw [D.treeOf_seedOf_eq (D.branchRoot_mem_nonCycleVerts hyC) hby,
              D.seedOf_eq_self_of_stepBack_none _ (D.stepBack_of_branchRoot hyC)]
          by_cases haCyc : D.IsCycleVert a
          · have hbeq : b = D.branchRoot a haCyc :=
              D.eq_branchRoot_of_pred? haCyc (D.pred?_eq_some_iff.mpr ⟨haE, hb⟩)
                (D.mem_nonCycleVerts_iff.mp hbN).2
            have hsb' : D.seedOf b hbN = D.branchRoot a haCyc := by
              rw [← hbeq]
              exact D.seedOf_eq_self_of_stepBack_none hbN (hbeq ▸ D.stepBack_of_branchRoot haCyc)
            have hay : a = y := D.branchRoot_inj haCyc hyC (hsb'.symm.trans hsb)
            exact Finset.mem_union_left _ (hay ▸ hyS)
          · have haN : a ∈ D.nonCycleVerts :=
              D.mem_nonCycleVerts_iff.mpr ⟨Finset.mem_union_left _ haE, haCyc⟩
            have hsa : D.seedOf a haN = D.branchRoot y hyC := by
              rw [← D.seedOf_child haN haE hb, hsb]
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hyS, ?_⟩)
            simp only [branchVertSet, dif_pos hyC]
            have hmem := D.mem_treeOf_seedOf haN
            simpa [hsa] using hmem
    intro a b hab
    rcases hab with ⟨haE, hb⟩ | ⟨hbE, ha⟩
    · exact hdir haE hb
    · exact (hdir hbE ha).symm
  have hcyc_reach_iff : ∀ {x : V} (hx : D.IsCycleVert x) {u : V},
      u ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet →
      ∀ w : V, D.underlyingGraph.Reachable u w ↔
        w ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet := by
    intro x hx u hu w
    have hto_x : ∀ z, z ∈ (D.cycleList x hx).toFinset ∪ (D.cycleList x hx).toFinset.biUnion D.branchVertSet →
        D.underlyingGraph.Reachable z x := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzS | hzB
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hzS)
        exact (hreach_iterPred (D.cycleList_getElem hx i hi)).symm
      · rcases Finset.mem_biUnion.mp hzB with ⟨y, hyS, hzy⟩
        have hyC := D.cycleList_mem_isCycleVert hx (List.mem_toFinset.mp hyS)
        simp only [branchVertSet, dif_pos hyC] at hzy
        obtain ⟨_, _, hiter⟩ := D.treeOf_mem_spec (D.branchRoot_mem_nonCycleVerts hyC) hzy
        have h1 := hreach_iterBack hiter
        have h2 : D.underlyingGraph.Reachable (D.branchRoot y hyC) y :=
          SimpleGraph.Adj.reachable (Or.inr ⟨D.isCycleVert_mem_E' hyC, D.branchRoot_mem_out hyC⟩)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hyS)
        exact (h1.trans h2).trans (hreach_iterPred (D.cycleList_getElem hx i hi)).symm
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact hu
      | cons hadj _ ih => exact ih ((hcyc_adj_closed hx hadj).mp hu)
    · intro hw
      exact (hto_x u hu).trans (hto_x w hw).symm
  by_cases hvC : D.IsCycleVert v
  · refine Or.inr ⟨v, hvC, D.two_le_cycleList_length hvC,
      fun y hy => D.isCycleVert_mem_E' (D.cycleList_mem_isCycleVert hvC hy),
      hcyc_reach_iff hvC ?_⟩
    have hv_in : v ∈ (D.cycleList v hvC).toFinset := by
      rw [List.mem_toFinset]
      have h := List.head_mem (D.cycleList_ne_nil hvC)
      rwa [D.cycleList_head hvC] at h
    exact Finset.mem_union_left _ hv_in
  · have hvN : v ∈ D.nonCycleVerts := D.mem_nonCycleVerts_iff.mpr ⟨hv, hvC⟩
    rcases D.seedOf_mem_roots_or_branchRoot hvN with hr | ⟨x, hxC, hbr⟩
    · refine Or.inl ⟨D.seedOf v hvN, ⟨hr, ?_⟩, ?_⟩
      · have hv_in : v ∈ D.rootTreeVertSet (D.seedOf v hvN) := by
          simp only [rootTreeVertSet, dif_pos hr]
          exact D.mem_treeOf_seedOf hvN
        intro w
        constructor
        · intro hreach
          exact (hwalk_root hr hreach).mp hv_in
        · intro hw
          simp only [rootTreeVertSet, dif_pos hr] at hw
          obtain ⟨_, _, hiter⟩ := D.treeOf_mem_spec (D.root_mem_nonCycleVerts hr) hw
          exact (hreach_iterBack (D.iterBack_depthOf hvN)).trans (hreach_iterBack hiter).symm
      · rintro r' ⟨hr', hiff'⟩
        by_contra hne
        have hv_in' : v ∈ D.rootTreeVertSet r' := (hiff' v).mp (Reachable.refl v)
        have hv_in : v ∈ D.rootTreeVertSet (D.seedOf v hvN) := by
          simp only [rootTreeVertSet, dif_pos hr]
          exact D.mem_treeOf_seedOf hvN
        exact Finset.disjoint_left.mp (D.rootTreeVertSet_disjoint hne) hv_in' hv_in
    · refine Or.inr ⟨x, hxC, D.two_le_cycleList_length hxC,
        fun y hy => D.isCycleVert_mem_E' (D.cycleList_mem_isCycleVert hxC hy),
        hcyc_reach_iff hxC ?_⟩
      have hx_in : x ∈ (D.cycleList x hxC).toFinset := by
        rw [List.mem_toFinset]
        have h := List.head_mem (D.cycleList_ne_nil hxC)
        rwa [D.cycleList_head hxC] at h
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx_in, ?_⟩)
      simp only [branchVertSet, dif_pos hxC]
      have hmem := D.mem_treeOf_seedOf hvN
      simpa [hbr] using hmem

end Lemma6_7

/-! ## Section 4: Parity-Repair Engine and Lemma 6.8 Path-Family Assembly -/

section Lemma6_8

variable {V : Type*} [DecidableEq V]

private lemma zmod2_add_self' (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma card_inter_symmDiff_zmod2' (A B X : Finset V) :
    ((symmDiff A B ∩ X).card : ZMod 2) =
      ((A ∩ X).card : ZMod 2) + ((B ∩ X).card : ZMod 2) := by
  have h1 : (A ∩ X).card + (B ∩ X).card =
      ((A ∩ X) ∪ (B ∩ X)).card + ((A ∩ X) ∩ (B ∩ X)).card :=
    (Finset.card_union_add_card_inter (A ∩ X) (B ∩ X)).symm
  have h2 : (A ∩ X) ∪ (B ∩ X) = (symmDiff A B ∩ X) ∪ ((A ∩ X) ∩ (B ∩ X)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  have hdisj : Disjoint (symmDiff A B ∩ X) ((A ∩ X) ∩ (B ∩ X)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_inter, Finset.mem_symmDiff] at hv1 hv2
    tauto
  rw [h2, Finset.card_union_of_disjoint hdisj] at h1
  have hcast := congrArg (Nat.cast (R := ZMod 2)) h1
  push_cast at hcast
  rw [add_assoc, zmod2_add_self', add_zero] at hcast
  exact hcast.symm

private lemma sum_coreDeg_zmod2' {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (𝒲 : List (CorePath G (Finset.univ.biUnion P)))
    (hdisj : 𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)) :
    ∑ i : Fin N, (coreDeg P 𝒲 i : ZMod 2) = 0 := by
  have hcard_even : Even (pathListEndpoints 𝒲).card := by
    induction 𝒲 with
    | nil => simp
    | cons p L ih =>
      rw [List.pairwise_cons] at hdisj
      have hdisj_ep : Disjoint p.endpoints (pathListEndpoints L) := by
        refine Finset.disjoint_left.mpr fun v hvp hvL => ?_
        rcases mem_pathListVerts.mp (pathListEndpoints_sub_verts L hvL) with ⟨q, hq, hvq⟩
        exact Finset.disjoint_left.mp (hdisj.1 q hq) (p.endpoints_sub_vertSet hvp) hvq
      rw [pathListEndpoints_cons, Finset.card_union_of_disjoint hdisj_ep, p.card_endpoints]
      rcases ih hdisj.2 with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  have hcard_sum : ∑ i : Fin N, coreDeg P 𝒲 i = (pathListEndpoints 𝒲).card := by
    unfold coreDeg
    have hdisjP : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N))
        (fun i => pathListEndpoints 𝒲 ∩ P i) := fun i _ j _ hij =>
      (hP i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisjP]
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv
      rcases Finset.mem_biUnion.mp (pathListEndpoints_sub_C 𝒲 hv) with ⟨i, _, hvi⟩
      exact ⟨i, hv, hvi⟩
  rw [← Nat.cast_sum, hcard_sum]
  rcases hcard_even with ⟨k, hk⟩
  rw [hk]
  push_cast
  exact zmod2_add_self' _

/-- Lift a list of `CorePath G₁ C₁` to `List (CorePath G₂ C₂)` when `G₁ ≤ G₂`, `C₁ ⊆ C₂`, and
all internal vertices avoid `C₂`. -/
private def castPathList {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) :
    (L : List (CorePath G₁ C₁)) → Disjoint (pathListInternals L) C₂ → List (CorePath G₂ C₂)
  | [], _ => []
  | p :: rest, hdisj =>
    let h1 : Disjoint p.internalSet C₂ :=
      (Finset.disjoint_union_left.mp (show Disjoint (p.internalSet ∪ pathListInternals rest) C₂ from hdisj)).1
    let h2 : Disjoint (pathListInternals rest) C₂ :=
      (Finset.disjoint_union_left.mp (show Disjoint (p.internalSet ∪ pathListInternals rest) C₂ from hdisj)).2
    p.castGraphCore hG hC h1 :: castPathList hG hC rest h2

private lemma castPathList_verts {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) :
    ∀ (L : List (CorePath G₁ C₁)) (hdisj : Disjoint (pathListInternals L) C₂),
      pathListVerts (castPathList hG hC L hdisj) = pathListVerts L
  | [], _ => rfl
  | p :: rest, hdisj => by
    rw [castPathList, pathListVerts_cons, pathListVerts_cons, CorePath.castGraphCore_vertSet,
      castPathList_verts hG hC rest]

private lemma castPathList_internals {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) :
    ∀ (L : List (CorePath G₁ C₁)) (hdisj : Disjoint (pathListInternals L) C₂),
      pathListInternals (castPathList hG hC L hdisj) = pathListInternals L
  | [], _ => rfl
  | p :: rest, hdisj => by
    rw [castPathList, pathListInternals_cons, pathListInternals_cons,
      CorePath.castGraphCore_internalSet, castPathList_internals hG hC rest]

private lemma castPathList_pairwise {G₁ G₂ : SimpleGraph V} {C₁ C₂ : Finset V}
    (hG : G₁ ≤ G₂) (hC : C₁ ⊆ C₂) :
    ∀ (L : List (CorePath G₁ C₁)) (hdisj : Disjoint (pathListInternals L) C₂),
      L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) →
      (castPathList hG hC L hdisj).Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  | [], _, _ => List.Pairwise.nil
  | p :: rest, hdisj, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [castPathList, List.pairwise_cons]
    refine ⟨?_, castPathList_pairwise hG hC rest _ hpw.2⟩
    intro q hq
    have hdisj_p : Disjoint p.vertSet (pathListVerts rest) := by
      rw [Finset.disjoint_right]
      intro v hv
      rcases mem_pathListVerts.mp hv with ⟨r, hr, hvr⟩
      exact Finset.disjoint_right.mp (hpw.1 r hr) hvr
    rw [CorePath.castGraphCore_vertSet]
    exact (castPathList_verts hG hC rest _ ▸ hdisj_p).mono_right
      (fun v hv => mem_pathListVerts.mpr ⟨q, hq, hv⟩)

/-- Shared parity-repair engine for Lemma 6.8 (both ordinary and endpoint versions):
given a fixed disjoint family `W_fixed` in `G'` (`G ≤ G'`), routed trees `T1, T2` in `G`, and
private valid binary trees `T_priv z` hanging off every internal vertex `z` of `T2`, toggles a
spanning-tree subset of `T2`'s alternating-comb gadgets so that
`𝒲 := W_fixed ++ (T1 ++ W_t2).map (CorePath.mono hle)` is pairwise vertex-disjoint with connected,
even core multigraph. -/
private lemma parity_repair_with_fixed
    {G G' : SimpleGraph V} (hle : G ≤ G')
    (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (W_fixed : List (CorePath G' (Finset.univ.biUnion P)))
    (hW_fixed_pw : W_fixed.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hW_fixed_disj_W : Disjoint (pathListVerts W_fixed) (pathListVerts (T1 ++ T2)))
    (T_priv : V → ExtBinTree V)
    (hT_valid : ∀ z ∈ pathListInternals T2, (T_priv z).Valid G (Finset.univ.biUnion P))
    (hT_adj : ∀ z ∈ pathListInternals T2, G.Adj z (T_priv z).root)
    (hT_disj_W : ∀ z ∈ pathListInternals T2, Disjoint (T_priv z).vertSet (pathListVerts (T1 ++ T2)))
    (hT_disj_fixed : ∀ z ∈ pathListInternals T2, Disjoint (T_priv z).vertSet (pathListVerts W_fixed))
    (hT_pw : ∀ z₁ ∈ pathListInternals T2, ∀ z₂ ∈ pathListInternals T2, z₁ ≠ z₂ →
      Disjoint (T_priv z₁).vertSet (T_priv z₂).vertSet) :
    ∃ W_t2 : List (CorePath G (Finset.univ.biUnion P)),
      W_t2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListVerts W_t2 ⊆
        pathListVerts T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).vertSet) ∧
      pathListInternals W_t2 =
        pathListInternals T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) ∧
      (let 𝒲 := W_fixed ++ (T1 ++ W_t2).map (CorePath.mono hle)
       𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
       (coreGraph hN P 𝒲).Connected ∧
       (∀ i : Fin N, Even (coreDeg P 𝒲 i))) := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let W : Finset V := pathListVerts (T1 ++ T2)
  have hW_eq : W = pathListVerts T1 ∪ pathListVerts T2 := pathListVerts_append T1 T2
  have hmem_int_T2 : ∀ {p : CorePath G C}, p ∈ T2 → p.internalSet ⊆ pathListInternals T2 := by
    intro p hp v hv
    have hpv : v ∈ pathListVerts T2 := mem_pathListVerts.mpr ⟨p, hp, p.internalSet_sub_vertSet hv⟩
    have hvC : v ∉ C := Finset.disjoint_left.mp p.internalSet_disj_C hv
    rw [← pathListVerts_sdiff_C]
    exact Finset.mem_sdiff.mpr ⟨hpv, hvC⟩
  have hT2_gadget : ∀ p ∈ T2, CombGadgetData G C p T_priv := fun p hp =>
    buildCombGadget p T_priv
      (fun z hz => hT_valid z (hmem_int_T2 hp (List.mem_toFinset.mpr hz)))
      (fun z hz => hT_adj z (hmem_int_T2 hp (List.mem_toFinset.mpr hz)))
      (fun z hz => (hT_disj_W z (hmem_int_T2 hp (List.mem_toFinset.mpr hz))).symm.mono_left
        (fun v hv => by
          rw [pathListVerts_append]
          exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hv⟩)))
      (fun u hu v hv huv => hT_pw u (hmem_int_T2 hp (List.mem_toFinset.mpr hu))
        v (hmem_int_T2 hp (List.mem_toFinset.mpr hv)) huv)
  let offOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).off else []
  let onOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).on else []
  let domOf : CorePath G C → Finset V := fun p =>
    p.vertSet ∪ p.internalSet.biUnion (fun z => (T_priv z).vertSet)
  have hdom_disj : ∀ p ∈ T2, ∀ q ∈ T2, Disjoint p.vertSet q.vertSet →
      Disjoint (domOf p) (domOf q) := by
    intro p hp q hq hpq
    refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hpq, ?_⟩,
       Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_biUnion_right]
      intro z hz
      exact (hT_disj_W z (hmem_int_T2 hq hz)).symm.mono_left fun v hv => by
        rw [pathListVerts_append]; exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hv⟩)
    · rw [Finset.disjoint_biUnion_left]
      intro z hz
      exact (hT_disj_W z (hmem_int_T2 hp hz)).mono_right fun v hv => by
        rw [pathListVerts_append]; exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨q, hq, hv⟩)
    · rw [Finset.disjoint_biUnion_left]
      intro z₁ hz₁
      rw [Finset.disjoint_biUnion_right]
      intro z₂ hz₂
      refine hT_pw z₁ (hmem_int_T2 hp hz₁) z₂ (hmem_int_T2 hq hz₂) fun heq => ?_
      exact Finset.disjoint_left.mp hpq (p.internalSet_sub_vertSet hz₁)
        (heq ▸ q.internalSet_sub_vertSet hz₂)
  let assemble : (CorePath G C → Bool) → List (CorePath G C) → List (CorePath G C) :=
    fun tog L => L.flatMap (fun p => if tog p then onOf p else offOf p)
  have hassemble_sub : ∀ (tog : CorePath G C → Bool) (L : List (CorePath G C)),
      (∀ p ∈ L, p ∈ T2) →
      pathListVerts (assemble tog L) ⊆
        pathListVerts L ∪ (pathListInternals L).biUnion (fun z => (T_priv z).vertSet) := by
    intro tog L
    induction L with
    | nil => intro _; simp [assemble]
    | cons p L ih =>
      intro hsubL
      have hpT2 : p ∈ T2 := hsubL p (by simp)
      have hgp_sub : pathListVerts (if tog p then onOf p else offOf p) ⊆ domOf p := by
        dsimp only [onOf, offOf, domOf]
        split_ifs
        · exact (hT2_gadget p hpT2).verts_on_sub
        · exact (hT2_gadget p hpT2).verts_off_sub
      have ih_sub := ih (fun q hq => hsubL q (by simp [hq]))
      simp only [assemble, List.flatMap_cons, pathListVerts_append, pathListVerts_cons,
        pathListInternals_cons, Finset.union_biUnion]
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases Finset.mem_union.mp (hgp_sub h1) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
      · rcases Finset.mem_union.mp (ih_sub h2) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
  have hassemble_props : ∀ (tog : CorePath G C → Bool) (L : List (CorePath G C)),
      L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) →
      (∀ p ∈ L, p ∈ T2) →
      (assemble tog L).Pairwise (fun a b => Disjoint a.vertSet b.vertSet) ∧
      pathListVerts (assemble tog L) ⊆
        pathListVerts L ∪ (pathListInternals L).biUnion (fun z => (T_priv z).vertSet) ∧
      pathListInternals (assemble tog L) =
        pathListInternals L ∪ (pathListInternals L).biUnion (fun z => (T_priv z).internalVerts) ∧
      ∀ i : Fin N,
        ((pathListEndpoints (assemble tog L) ∩ P i).card : ZMod 2) =
          ((pathListEndpoints (assemble (fun _ => false) L) ∩ P i).card : ZMod 2) +
          ((L.filter tog).map (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
    intro tog L
    induction L with
    | nil =>
      intro _ _
      exact ⟨List.Pairwise.nil, by simp [assemble], by simp [assemble], fun _ => by simp [assemble]⟩
    | cons p L ih =>
      intro hpw hsubL
      rw [List.pairwise_cons] at hpw
      have hpT2 : p ∈ T2 := hsubL p (by simp)
      obtain ⟨ih_pw, ih_sub, ih_int, ih_par⟩ := ih hpw.2 (fun q hq => hsubL q (by simp [hq]))
      have hasm_base_sub := hassemble_sub (fun _ => false) L (fun q hq => hsubL q (by simp [hq]))
      let gp := if tog p then onOf p else offOf p
      have hgp_pw : gp.Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := by
        dsimp only [gp, onOf, offOf]
        split_ifs
        · exact (hT2_gadget p hpT2).disj_on
        · exact (hT2_gadget p hpT2).disj_off
      have hgp_sub : pathListVerts gp ⊆ domOf p := by
        dsimp only [gp, onOf, offOf, domOf]
        split_ifs
        · exact (hT2_gadget p hpT2).verts_on_sub
        · exact (hT2_gadget p hpT2).verts_off_sub
      have hgp_int : pathListInternals gp =
          p.internalSet ∪ p.internalSet.biUnion (fun z => (T_priv z).internalVerts) := by
        dsimp only [gp, onOf, offOf]
        split_ifs
        · exact (hT2_gadget p hpT2).internal_on_eq
        · exact (hT2_gadget p hpT2).internal_off_eq
      have hdisj_dom_L : Disjoint (domOf p)
          (pathListVerts L ∪ (pathListInternals L).biUnion (fun z => (T_priv z).vertSet)) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Finset.disjoint_right.mpr fun v hv => ?_
          rcases mem_pathListVerts.mp hv with ⟨q, hq, hvq⟩
          exact Finset.disjoint_right.mp (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq))
            (Finset.mem_union_left _ hvq)
        · rw [Finset.disjoint_biUnion_right]
          intro z hz
          have hzq : ∃ q ∈ L, z ∈ q.internalSet := by
            clear * - hz
            induction L with
            | nil => simp at hz
            | cons q M ihM =>
              simp only [pathListInternals_cons, Finset.mem_union] at hz
              rcases hz with hq | hM
              · exact ⟨q, by simp, hq⟩
              · rcases ihM hM with ⟨r, hr, hzr⟩
                exact ⟨r, by simp [hr], hzr⟩
          rcases hzq with ⟨q, hq, hzq⟩
          exact (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq)).mono_right
            (fun w hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzq, hw⟩))
      have hdisj_gp_rec : Disjoint (pathListVerts gp) (pathListVerts (assemble tog L)) :=
        hdisj_dom_L.mono hgp_sub ih_sub
      have hasm_cons : assemble tog (p :: L) = gp ++ assemble tog L := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hasm_cons]
        exact pairwise_disj_append hgp_pw ih_pw hdisj_gp_rec
      · rw [hasm_cons, pathListVerts_append, pathListVerts_cons, pathListInternals_cons,
          Finset.union_biUnion]
        intro w hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · rcases Finset.mem_union.mp (hgp_sub h1) with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb)
        · rcases Finset.mem_union.mp (ih_sub h2) with ha | hb
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb)
      · rw [hasm_cons, pathListInternals_append, hgp_int, ih_int, pathListInternals_cons,
          Finset.union_biUnion]
        exact Finset.union_union_union_comm _ _ _ _
      · intro i
        have hoff_sub : pathListVerts (offOf p) ⊆ domOf p := by
          simp only [offOf, dif_pos hpT2, domOf]
          exact (hT2_gadget p hpT2).verts_off_sub
        have hdisj_ep_tog : Disjoint (pathListEndpoints gp ∩ P i)
            (pathListEndpoints (assemble tog L) ∩ P i) :=
          hdisj_gp_rec.mono
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
        have hdisj_ep_base : Disjoint (pathListEndpoints (offOf p) ∩ P i)
            (pathListEndpoints (assemble (fun _ => false) L) ∩ P i) :=
          (hdisj_dom_L.mono hoff_sub hasm_base_sub).mono
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
        have hcard_tog : ((pathListEndpoints (assemble tog (p :: L)) ∩ P i).card : ZMod 2) =
            ((pathListEndpoints gp ∩ P i).card : ZMod 2) +
            ((pathListEndpoints (assemble tog L) ∩ P i).card : ZMod 2) := by
          rw [hasm_cons, pathListEndpoints_append, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint hdisj_ep_tog, Nat.cast_add]
        have hcard_base : ((pathListEndpoints (assemble (fun _ => false) (p :: L)) ∩ P i).card : ZMod 2) =
            ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) +
            ((pathListEndpoints (assemble (fun _ => false) L) ∩ P i).card : ZMod 2) := by
          show ((pathListEndpoints (offOf p ++ assemble (fun _ => false) L) ∩ P i).card : ZMod 2) = _
          rw [pathListEndpoints_append, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint hdisj_ep_base, Nat.cast_add]
        rw [hcard_tog, hcard_base, ih_par i]
        cases htogp : tog p
        · simp only [gp, htogp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          ring
        · simp only [gp, htogp, ↓reduceIte, List.filter_cons, List.map_cons, List.sum_cons]
          have hsymm : symmDiff (pathListEndpoints (offOf p)) (pathListEndpoints (onOf p)) =
              p.endpoints := by
            simp only [offOf, onOf, dif_pos hpT2]
            exact (hT2_gadget p hpT2).symmDiff_eq
          have hsd := card_inter_symmDiff_zmod2' (pathListEndpoints (offOf p))
            (pathListEndpoints (onOf p)) (P i)
          rw [hsymm] at hsd
          have hon_eq : ((pathListEndpoints (onOf p) ∩ P i).card : ZMod 2) =
              ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) +
              ((p.endpoints ∩ P i).card : ZMod 2) := by
            have hadd := congrArg (fun x => ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) + x) hsd
            rw [← add_assoc, zmod2_add_self', zero_add] at hadd
            exact hadd.symm
          rw [hon_eq]
          ring
  have buildFinal : ∀ (tog : CorePath G C → Bool),
      let W_t2 := assemble tog T2
      let 𝒲 := W_fixed ++ (T1 ++ W_t2).map (CorePath.mono hle)
      W_t2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListVerts W_t2 ⊆ pathListVerts T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).vertSet) ∧
      pathListInternals W_t2 = pathListInternals T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) ∧
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      (coreGraph hN P 𝒲).Connected ∧
      ∀ i : Fin N, (coreDeg P 𝒲 i : ZMod 2) =
        (coreDeg P (W_fixed ++ (T1 ++ assemble (fun _ => false) T2).map (CorePath.mono hle)) i : ZMod 2) +
        ((T2.filter tog).map (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
    intro tog
    obtain ⟨hT2_pw', hT2_sub, hT2_int, hT2_par⟩ := hassemble_props tog T2 hT2_pw (fun _ hp => hp)
    obtain ⟨_, hbase_sub, _, _⟩ := hassemble_props (fun _ => false) T2 hT2_pw (fun _ hp => hp)
    have hdisj_T1_dom : Disjoint (pathListVerts T1)
        (pathListVerts T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).vertSet)) := by
      refine Finset.disjoint_union_right.mpr ⟨hT12_disj, ?_⟩
      rw [Finset.disjoint_biUnion_right]
      intro z hz
      exact (hT_disj_W z hz).symm.mono_left (fun v hv => by rw [pathListVerts_append]; exact Finset.mem_union_left _ hv)
    have hdisj_fix_dom : Disjoint (pathListVerts W_fixed)
        (pathListVerts T1 ∪ (pathListVerts T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).vertSet))) := by
      refine Finset.disjoint_union_right.mpr ⟨?_, Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
      · exact hW_fixed_disj_W.mono_right (fun v hv => by rw [pathListVerts_append]; exact Finset.mem_union_left _ hv)
      · exact hW_fixed_disj_W.mono_right (fun v hv => by rw [pathListVerts_append]; exact Finset.mem_union_right _ hv)
      · rw [Finset.disjoint_biUnion_right]
        intro z hz
        exact (hT_disj_fixed z hz).symm
    have hT1_t2_pw : (T1 ++ assemble tog T2).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      pairwise_disj_append hT1_pw hT2_pw' (hdisj_T1_dom.mono_right hT2_sub)
    have hdisj_fix_map : Disjoint (pathListVerts W_fixed)
        (pathListVerts ((T1 ++ assemble tog T2).map (CorePath.mono hle))) := by
      rw [pathListVerts_map_mono, pathListVerts_append]
      exact hdisj_fix_dom.mono_right (Finset.union_subset_union Subset.rfl hT2_sub)
    have hdisj_fix_base : Disjoint (pathListVerts W_fixed)
        (pathListVerts ((T1 ++ assemble (fun _ => false) T2).map (CorePath.mono hle))) := by
      rw [pathListVerts_map_mono, pathListVerts_append]
      exact hdisj_fix_dom.mono_right (Finset.union_subset_union Subset.rfl hbase_sub)
    refine ⟨hT2_pw', hT2_sub, hT2_int,
      pairwise_disj_append hW_fixed_pw (pairwise_disj_map_mono hle hT1_t2_pw) hdisj_fix_map, ?_, ?_⟩
    · refine hT1_conn.mono ?_
      intro i j ⟨hne, p, hp, hdir⟩
      exact ⟨hne, p.mono hle,
        List.mem_append_right _ (List.mem_map_of_mem (List.mem_append_left _ hp)), hdir⟩
    · intro i
      unfold coreDeg
      have hdisj_ep1 : Disjoint (pathListEndpoints W_fixed ∩ P i)
          (pathListEndpoints ((T1 ++ assemble tog T2).map (CorePath.mono hle)) ∩ P i) :=
        hdisj_fix_map.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      have hdisj_ep0 : Disjoint (pathListEndpoints W_fixed ∩ P i)
          (pathListEndpoints ((T1 ++ assemble (fun _ => false) T2).map (CorePath.mono hle)) ∩ P i) :=
        hdisj_fix_base.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      have hdisj_T1_ep1 : Disjoint (pathListEndpoints T1 ∩ P i)
          (pathListEndpoints (assemble tog T2) ∩ P i) :=
        (hdisj_T1_dom.mono_right hT2_sub).mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      have hdisj_T1_ep0 : Disjoint (pathListEndpoints T1 ∩ P i)
          (pathListEndpoints (assemble (fun _ => false) T2) ∩ P i) :=
        (hdisj_T1_dom.mono_right hbase_sub).mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      rw [pathListEndpoints_append, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hdisj_ep1, Nat.cast_add,
        pathListEndpoints_map_mono, pathListEndpoints_append, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hdisj_T1_ep1, Nat.cast_add,
        pathListEndpoints_append, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hdisj_ep0, Nat.cast_add,
        pathListEndpoints_map_mono, pathListEndpoints_append, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint hdisj_T1_ep0, Nat.cast_add,
        hT2_par i]
      ring
  -- Cancel baseline parity using a spanning tree of `coreGraph hN P T2`
  obtain ⟨T2_tree, hT2_le, hT2_isTree⟩ := hT2_conn.exists_isTree_le
  let 𝒲₀ := W_fixed ++ (T1 ++ assemble (fun _ => false) T2).map (CorePath.mono hle)
  have h𝒲₀_pw := (buildFinal (fun _ => false)).2.2.2.1
  let p₀ : Fin N → ZMod 2 := fun i => (coreDeg P 𝒲₀ i : ZMod 2)
  have hp₀_sum : ∑ i : Fin N, p₀ i = 0 := sum_coreDeg_zmod2' hP_disj 𝒲₀ h𝒲₀_pw
  obtain ⟨F, hF_sub, hF_deg⟩ := tree_parity_toggle T2_tree hT2_isTree p₀ hp₀_sum
  have hedge_wit : ∀ e : Sym2 (Fin N), e ∈ T2_tree.edgeFinset →
      ∃ p ∈ T2, s(coreOf hN P p.startVert, coreOf hN P p.endVert) = e ∧
        coreOf hN P p.startVert ≠ coreOf hN P p.endVert := by
    intro e he
    have he_adj : e ∈ (coreGraph hN P T2).edgeSet :=
      SimpleGraph.edgeSet_mono hT2_le (SimpleGraph.mem_edgeFinset.mp he)
    induction e using Sym2.ind with
    | _ a b =>
      rcases he_adj with ⟨hab, p, hp, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · exact ⟨p, hp, by rw [ha, hb], by rw [ha, hb]; exact hab⟩
      · exact ⟨p, hp, by rw [ha, hb, Sym2.eq_swap], by rw [ha, hb]; exact hab.symm⟩
  let pathOfEdge : ∀ e : Sym2 (Fin N), e ∈ T2_tree.edgeFinset → CorePath G C :=
    fun e he => Classical.choose (hedge_wit e he)
  have hpathOfEdge_mem : ∀ e (he : e ∈ T2_tree.edgeFinset), pathOfEdge e he ∈ T2 :=
    fun e he => (Classical.choose_spec (hedge_wit e he)).1
  have hpathOfEdge_edge : ∀ e (he : e ∈ T2_tree.edgeFinset),
      s(coreOf hN P (pathOfEdge e he).startVert, coreOf hN P (pathOfEdge e he).endVert) = e :=
    fun e he => (Classical.choose_spec (hedge_wit e he)).2.1
  have hpathOfEdge_ne : ∀ e (he : e ∈ T2_tree.edgeFinset),
      coreOf hN P (pathOfEdge e he).startVert ≠ coreOf hN P (pathOfEdge e he).endVert :=
    fun e he => (Classical.choose_spec (hedge_wit e he)).2.2
  let tog : CorePath G C → Bool := fun p =>
    decide (∃ e : Sym2 (Fin N), ∃ he : e ∈ F, pathOfEdge e (hF_sub he) = p)
  have hT2_nodup : T2.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hT2_pw.imp fun {p q} hdisj heq => ?_
    subst heq
    obtain ⟨v, hv⟩ := p.vertSet_nonempty
    exact Finset.disjoint_left.mp hdisj hv hv
  have htog_sum : ∀ i : Fin N,
      ((T2.filter tog).map (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum = p₀ i := by
    intro i
    let f : CorePath G C → ZMod 2 := fun p => ((p.endpoints ∩ P i).card : ZMod 2)
    rw [← List.sum_toFinset _ (hT2_nodup.filter _)]
    have hbij : ∑ p ∈ (T2.filter tog).toFinset, f p =
        ∑ e ∈ F.attach, f (pathOfEdge e.1 (hF_sub e.2)) := by
      symm
      refine Finset.sum_bij (fun e _ => pathOfEdge e.1 (hF_sub e.2)) ?_ ?_ ?_ ?_
      · intro e _
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hpathOfEdge_mem e.1 (hF_sub e.2), by simp [tog]; exact ⟨e.1, e.2, rfl⟩⟩
      · intro e₁ _ e₂ _ heq
        ext
        rw [← hpathOfEdge_edge e₁.1 (hF_sub e₁.2), ← hpathOfEdge_edge e₂.1 (hF_sub e₂.2), heq]
      · intro p hp
        rw [List.mem_toFinset, List.mem_filter] at hp
        have hdec : ∃ e : Sym2 (Fin N), ∃ he : e ∈ F, pathOfEdge e (hF_sub he) = p := by
          simpa [tog] using hp.2
        rcases hdec with ⟨e, he, rfl⟩
        exact ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ e : {x // x ∈ F},
        f (pathOfEdge e.1 (hF_sub e.2)) = if i ∈ e.1 then (1 : ZMod 2) else 0 := by
      intro e
      let p := pathOfEdge e.1 (hF_sub e.2)
      let a := coreOf hN P p.startVert
      let b := coreOf hN P p.endVert
      have hab : a ≠ b := hpathOfEdge_ne e.1 (hF_sub e.2)
      have he_eq : s(a, b) = e.1 := hpathOfEdge_edge e.1 (hF_sub e.2)
      have hstart_in : p.startVert ∈ P a := mem_core_coreOf hN p.startVert_mem_C
      have hend_in : p.endVert ∈ P b := mem_core_coreOf hN p.endVert_mem_C
      change ((p.endpoints ∩ P i).card : ZMod 2) = if i ∈ e.1 then (1 : ZMod 2) else 0
      rw [← he_eq]
      by_cases hia : i = a
      · rw [hia]
        have hinter : p.endpoints ∩ P a = {p.startVert} := by
          ext v
          simp only [CorePath.endpoints, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd (coreOf_eq_of_mem hN hP_disj hv) hab.symm
          · rintro rfl
            exact ⟨Or.inl rfl, hstart_in⟩
        simp [hinter]
      · by_cases hib : i = b
        · rw [hib]
          have hinter : p.endpoints ∩ P b = {p.endVert} := by
            ext v
            simp only [CorePath.endpoints, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hv⟩
              · exact absurd (coreOf_eq_of_mem hN hP_disj hv) hab
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hend_in⟩
          simp [hinter]
        · have hinter : p.endpoints ∩ P i = ∅ := by
            ext v
            simp only [CorePath.endpoints, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hv
            · exact hia (coreOf_eq_of_mem hN hP_disj hv).symm
            · exact hib (coreOf_eq_of_mem hN hP_disj hv).symm
          have hnotin : i ∉ s(a, b) := by simp [Sym2.mem_iff, hia, hib]
          simp [hinter, hnotin]
    simp_rw [hterm]
    rw [Finset.sum_attach F (fun e => if i ∈ e then (1 : ZMod 2) else 0), Finset.sum_boole]
    exact hF_deg i
  obtain ⟨hW_t2_pw, hW_t2_sub, hW_t2_int, h𝒲_pw, h𝒲_conn, h𝒲_par⟩ := buildFinal tog
  refine ⟨assemble tog T2, hW_t2_pw, hW_t2_sub, hW_t2_int, h𝒲_pw, h𝒲_conn, fun i => ?_⟩
  have h0 : (coreDeg P (W_fixed ++ (T1 ++ assemble tog T2).map (CorePath.mono hle)) i : ZMod 2) = 0 := by
    rw [h𝒲_par i, htog_sum i]
    exact zmod2_add_self' _
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h0)

/-- Build a `BinaryDigraph` on `(E_H \ W) ⊔ (C \ W)` from pairwise disjoint pools `Q x`
satisfying `|Q x \ W| ≥ 2` for all `x ∈ E_H`. -/
private noncomputable def buildDigraphFromPools
    (G : SimpleGraph V) (C E_H W : Finset V) (hCE : Disjoint C E_H)
    (Q : V → Finset V)
    (hQ_sub : ∀ x ∈ E_H, ∀ y ∈ Q x, y ∈ E_H ∪ C)
    (hQ_adj : ∀ x ∈ E_H, ∀ y ∈ Q x, G.Adj x y)
    (hQ_disj : ∀ x ∈ E_H, ∀ y ∈ E_H, x ≠ y → Disjoint (Q x) (Q y))
    (hQ_card : ∀ x ∈ E_H, 2 ≤ (Q x \ W).card) :
    { D : BinaryDigraph V //
      D.E' = E_H \ W ∧
      D.C' = C \ W ∧
      D.underlyingGraph ≤ G ∧
      (∀ x ∈ E_H \ W, D.out x ⊆ Q x \ W) } := by
  classical
  have hpair : ∀ x : V, ∃ p : V × V, x ∈ E_H \ W →
      p.1 ∈ Q x \ W ∧ p.2 ∈ Q x \ W ∧ p.1 ≠ p.2 := by
    intro x
    by_cases hx : x ∈ E_H \ W
    · have hgt : 1 < (Q x \ W).card := by
        have := hQ_card x (Finset.mem_sdiff.mp hx).1; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      exact ⟨(a, b), fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨(x, x), fun h => absurd h hx⟩
  choose ch hch using hpair
  let outFun : V → Finset V := fun x => if x ∈ E_H \ W then {(ch x).1, (ch x).2} else ∅
  have hout_sub_Q : ∀ x ∈ E_H \ W, outFun x ⊆ Q x \ W := by
    intro x hx v hv
    simp only [outFun, if_pos hx, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (hch x hx).1
    · exact (hch x hx).2.1
  let D : BinaryDigraph V :=
    { E' := E_H \ W
      C' := C \ W
      out := outFun
      disj_EC := hCE.symm.mono Finset.sdiff_subset Finset.sdiff_subset
      out_card := fun x hx => by
        simp only [outFun, if_pos hx]
        exact Finset.card_pair (hch x hx).2.2
      out_sub := fun x hx y hy => by
        have hyQW := hout_sub_Q x hx hy
        rcases Finset.mem_sdiff.mp hyQW with ⟨hyQ, hyW⟩
        rcases Finset.mem_union.mp (hQ_sub x (Finset.mem_sdiff.mp hx).1 y hyQ) with hyE | hyC
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyE, hyW⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyC, hyW⟩)
      out_loopless := fun x hx hmem => by
        have hxQ := (Finset.mem_sdiff.mp (hout_sub_Q x hx hmem)).1
        exact (hQ_adj x (Finset.mem_sdiff.mp hx).1 x hxQ).ne rfl
      out_disj := fun x hx y hy hne =>
        (hQ_disj x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1 hne).mono
          ((hout_sub_Q x hx).trans Finset.sdiff_subset)
          ((hout_sub_Q y hy).trans Finset.sdiff_subset) }
  refine ⟨D, rfl, rfl, ?_, hout_sub_Q⟩
  intro a b hab
  rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact hQ_adj a (Finset.mem_sdiff.mp ha).1 b (Finset.mem_sdiff.mp (hout_sub_Q a ha hb)).1
  · exact (hQ_adj b (Finset.mem_sdiff.mp hb).1 a (Finset.mem_sdiff.mp (hout_sub_Q b hb ha)).1).symm

/-- **Lemma 6.8 (Ordinary Path-Family Assembly)**:
Given disjoint core sets `P_1, ..., P_N` (`N ≥ 1`), exterior `E = V \ C`, pairwise disjoint
neighbor pools `Q(x) ⊆ N_H(x)` (`x ∈ E`), and two physically vertex-disjoint routed core trees
`T1, T2` (empty if `N = 1`) with union `W_trees = pathListVerts (T1 ++ T2)` satisfying
`|Q(x) \ W_trees| ≥ 2` for all `x ∈ E`, if `N ≥ 2` or `E.Nonempty`, there exists a nonempty
family `𝒲` of pairwise vertex-disjoint positive-length simple paths in `H` whose endpoints are
distinct physical vertices of `C`, whose internal vertices partition `E`, whose contracted core
multigraph on `Fin N` is connected and even, and whose used core endpoints all come from
`W_trees ∪ E.biUnion Q`. -/
theorem cyclic_binary_parity_assembly [Fintype V]
    (H : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (T1 T2 : List (CorePath H (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (Q : V → Finset V)
    (hQ_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ y ∈ Q x, H.Adj x y)
    (hQ_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P), x ≠ y → Disjoint (Q x) (Q y))
    (hQ_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      2 ≤ (Q x \ pathListVerts (T1 ++ T2)).card)
    (hNonempty : 2 ≤ N ∨ (Finset.univ \ Finset.univ.biUnion P).Nonempty) :
    ∃ 𝒲 : List (CorePath H (Finset.univ.biUnion P)),
      𝒲 ≠ [] ∧
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = Finset.univ \ Finset.univ.biUnion P ∧
      (coreGraph hN P 𝒲).Connected ∧
      (∀ i : Fin N, Even (coreDeg P 𝒲 i)) ∧
      pathListVerts 𝒲 ∩ Finset.univ.biUnion P ⊆
        pathListVerts (T1 ++ T2) ∪ (Finset.univ \ Finset.univ.biUnion P).biUnion Q := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  let W : Finset V := pathListVerts (T1 ++ T2)
  have hW_eq : W = pathListVerts T1 ∪ pathListVerts T2 := pathListVerts_append T1 T2
  have hCE : Disjoint C E := Finset.disjoint_sdiff
  have hQ_sub : ∀ x ∈ E, ∀ y ∈ Q x, y ∈ E ∪ C := fun _ _ y _ => by
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_right _ hyC
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩)
  obtain ⟨D, hDE', hDC', hD_le, hD_out⟩ :=
    buildDigraphFromPools H C E W hCE Q hQ_sub hQ_adj hQ_disj hQ_card
  have hT2_int_sub_E : pathListInternals T2 ⊆ E := by
    intro z hz
    rw [← pathListVerts_sdiff_C] at hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩
  have hT2_int_sub_W : pathListInternals T2 ⊆ W := by
    intro z hz
    rw [hW_eq, ← pathListVerts_sdiff_C] at *
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
  -- Pick one representative `c z ∈ Q z \ W` for each internal vertex `z` of `T2`
  have hchoose_c : ∀ z : V, ∃ y : V, z ∈ pathListInternals T2 → y ∈ Q z \ W := by
    intro z
    by_cases hz : z ∈ pathListInternals T2
    · have hpos : 0 < (Q z \ W).card := by
        have h2 : 2 ≤ (Q z \ W).card := hQ_card z (hT2_int_sub_E hz)
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose c hc using hchoose_c
  have hc_root : ∀ z ∈ pathListInternals T2, c z ∈ D.roots := by
    intro z hz
    rw [D.mem_roots_iff]
    have hcz := hc z hz
    rcases Finset.mem_sdiff.mp hcz with ⟨hczQ, hczW⟩
    refine ⟨?_, ?_⟩
    · rcases Finset.mem_union.mp (hQ_sub z (hT2_int_sub_E hz) (c z) hczQ) with hE | hC
      · exact Finset.mem_union_left _ (by rw [hDE']; exact Finset.mem_sdiff.mpr ⟨hE, hczW⟩)
      · exact Finset.mem_union_right _ (by rw [hDC']; exact Finset.mem_sdiff.mpr ⟨hC, hczW⟩)
    · intro x hxE' hmem
      have hx_sdiff : x ∈ E \ W := hDE' ▸ hxE'
      have hx_ne_z : x ≠ z := fun heq => (Finset.mem_sdiff.mp hx_sdiff).2 (heq ▸ hT2_int_sub_W hz)
      have hcz_Qx := (Finset.mem_sdiff.mp (hD_out x hx_sdiff hmem)).1
      exact Finset.disjoint_left.mp (hQ_disj x (Finset.mem_sdiff.mp hx_sdiff).1 z (hT2_int_sub_E hz) hx_ne_z)
        hcz_Qx hczQ
  have hc_inj : ∀ z₁ ∈ pathListInternals T2, ∀ z₂ ∈ pathListInternals T2,
      c z₁ = c z₂ → z₁ = z₂ := by
    intro z₁ h₁ z₂ h₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hQ_disj z₁ (hT2_int_sub_E h₁) z₂ (hT2_int_sub_E h₂) hne)
      (Finset.mem_sdiff.mp (hc z₁ h₁)).1 (heq ▸ (Finset.mem_sdiff.mp (hc z₂ h₂)).1)
  let R : Finset V := (pathListInternals T2).image c
  have hR_sub : R ⊆ D.roots := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨z, hz, rfl⟩
    exact hc_root z hz
  let cov := D.buildCover R hR_sub
  have hC'_sub_C : D.C' ⊆ C := by rw [hDC']; exact Finset.sdiff_subset
  have hE'_disj_C : Disjoint D.E' C := by rw [hDE']; exact hCE.symm.mono_left Finset.sdiff_subset
  have hD_verts_disj_W : Disjoint D.verts W := by
    rw [BinaryDigraph.verts, hDE', hDC']
    exact Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩
  have hclosed_int_disj_C : Disjoint (pathListInternals cov.closedRem) C := by
    have hsub : pathListInternals cov.closedRem ⊆ D.E' := by
      rw [← cov.internals_cover]; exact Finset.subset_union_left
    exact hE'_disj_C.mono_left hsub
  let W_fixed : List (CorePath H C) :=
    castPathList hD_le hC'_sub_C cov.closedRem hclosed_int_disj_C
  have hW_fixed_verts : pathListVerts W_fixed = pathListVerts cov.closedRem :=
    castPathList_verts hD_le hC'_sub_C cov.closedRem hclosed_int_disj_C
  have hW_fixed_int : pathListInternals W_fixed = pathListInternals cov.closedRem :=
    castPathList_internals hD_le hC'_sub_C cov.closedRem hclosed_int_disj_C
  have hW_fixed_pw : W_fixed.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    castPathList_pairwise hD_le hC'_sub_C cov.closedRem hclosed_int_disj_C cov.closedRem_pw
  let T_priv : V → ExtBinTree V := fun z =>
    if hz : z ∈ pathListInternals T2 then
      D.treeOf (c z) (D.root_mem_nonCycleVerts (hc_root z hz))
    else ExtBinTree.leaf z
  have hT_vertSet : ∀ z ∈ pathListInternals T2, (T_priv z).vertSet = D.rootTreeVertSet (c z) := by
    intro z hz
    simp only [T_priv, dif_pos hz, BinaryDigraph.rootTreeVertSet, dif_pos (hc_root z hz)]
  have hT_intVerts : ∀ z ∈ pathListInternals T2, (T_priv z).internalVerts = D.rootTreeInternalVerts (c z) := by
    intro z hz
    simp only [T_priv, dif_pos hz, BinaryDigraph.rootTreeInternalVerts, dif_pos (hc_root z hz)]
  obtain ⟨W_t2, _, hW_t2_sub, hW_t2_int, h𝒲_pw, h𝒲_conn, h𝒲_even⟩ :=
    parity_repair_with_fixed (le_refl H) N hN P hP_disj T1 T2 hT1_pw hT2_pw hT12_disj
      hT1_conn hT2_conn W_fixed hW_fixed_pw
      (hW_fixed_verts ▸ hD_verts_disj_W.mono_left cov.closedRem_verts_sub)
      T_priv
      (fun z hz => by
        simp only [T_priv, dif_pos hz]
        refine (D.treeOf_valid _).castGraphCore hD_le hC'_sub_C ?_
        exact hE'_disj_C.mono_left (D.treeOf_internalVerts_sub_E' _))
      (fun z hz => by
        simp only [T_priv, dif_pos hz, D.treeOf_root]
        exact hQ_adj z (hT2_int_sub_E hz) (c z) (Finset.mem_sdiff.mp (hc z hz)).1)
      (fun z hz => by
        simp only [T_priv, dif_pos hz]
        refine hD_verts_disj_W.mono_left ?_
        exact (D.treeOf_vertSet_sub_nonCycleVerts _).trans (fun w hw => (D.mem_nonCycleVerts_iff.mp hw).1))
      (fun z hz => by
        rw [hW_fixed_verts, hT_vertSet z hz]
        exact (cov.closedRem_disj_R (c z) (Finset.mem_image_of_mem c hz)).symm)
      (fun z₁ h₁ z₂ h₂ hne => by
        rw [hT_vertSet z₁ h₁, hT_vertSet z₂ h₂]
        exact D.rootTreeVertSet_disjoint fun heq => hne (hc_inj z₁ h₁ z₂ h₂ heq))
  let 𝒲 := W_fixed ++ (T1 ++ W_t2).map (CorePath.mono (le_refl H))
  have h𝒲_int : pathListInternals 𝒲 = E := by
    simp only [𝒲, pathListInternals_append, pathListInternals_map_mono, hW_fixed_int, hW_t2_int]
    have hR_biU : (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) =
        R.biUnion D.rootTreeInternalVerts := by
      ext w
      simp only [R, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨z, hz, hwz⟩
        exact ⟨c z, ⟨z, hz, rfl⟩, hT_intVerts z hz ▸ hwz⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, hwz⟩
        exact ⟨z, hz, (hT_intVerts z hz).symm ▸ hwz⟩
    have hcov_E' : pathListInternals cov.closedRem ∪
        (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) = E \ W := by
      rw [hR_biU, cov.internals_cover, hDE']
    have hW_int : pathListInternals T1 ∪ pathListInternals T2 = W ∩ E := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, E, W, hW_eq, ← pathListVerts_sdiff_C,
        Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    ext v
    have : pathListInternals cov.closedRem ∪ (pathListInternals T1 ∪ (pathListInternals T2 ∪
        (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts))) =
        (E \ W) ∪ (W ∩ E) := by
      rw [← hcov_E', ← hW_int]
      ac_rfl
    rw [this]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h𝒲_ne : 𝒲 ≠ [] := by
    intro hemp
    rcases hNonempty with hN2 | ⟨x, hxE⟩
    · obtain ⟨w⟩ := h𝒲_conn ⟨0, by omega⟩ ⟨1, by omega⟩
      have hne01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rcases w.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne01) with ⟨_, p, hp, _⟩
      have hp' : p ∈ 𝒲 := hp
      rw [hemp] at hp'
      cases hp'
    · have hx' : x ∈ pathListInternals 𝒲 := by rw [h𝒲_int]; exact hxE
      rw [hemp] at hx'
      simp at hx'
  have hD_out_sub : D.E'.biUnion D.out ⊆ E.biUnion Q := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨x, hxE', hvx⟩
    have hx_sdiff : x ∈ E \ W := hDE' ▸ hxE'
    exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_sdiff.mp hx_sdiff).1,
      (Finset.mem_sdiff.mp (hD_out x hx_sdiff hvx)).1⟩
  have h𝒲_prov : pathListVerts 𝒲 ∩ C ⊆ W ∪ E.biUnion Q := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hv𝒲, hvC⟩
    simp only [𝒲, pathListVerts_append, pathListVerts_map_mono, hW_fixed_verts,
      Finset.mem_union] at hv𝒲
    rcases hv𝒲 with hfix | hT1 | hT2
    · have hvC' : v ∈ D.C' := by
        rcases Finset.mem_union.mp (cov.closedRem_verts_sub hfix) with hE' | hC'
        · exact absurd hvC (Finset.disjoint_left.mp hE'_disj_C hE')
        · exact hC'
      exact Finset.mem_union_right _ (hD_out_sub (cov.closedRem_core_prov (Finset.mem_inter.mpr ⟨hfix, hvC'⟩)))
    · exact Finset.mem_union_left _ (by rw [hW_eq]; exact Finset.mem_union_left _ hT1)
    · rcases Finset.mem_union.mp (hW_t2_sub hT2) with h2a | h2b
      · exact Finset.mem_union_left _ (by rw [hW_eq]; exact Finset.mem_union_right _ h2a)
      · rcases Finset.mem_biUnion.mp h2b with ⟨z, hz, hvz⟩
        simp only [T_priv, dif_pos hz] at hvz
        rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hvz) with rfl | hout
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, hT2_int_sub_E hz, (Finset.mem_sdiff.mp (hc z hz)).1⟩)
        · exact Finset.mem_union_right _ (hD_out_sub hout)
  exact ⟨𝒲, h𝒲_ne, h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_even, h𝒲_prov⟩

/-- **Lemma 6.8 (Endpoint Path-Family Assembly)**:
In the setting of Lemma 6.8 with two additional exterior vertices `u ≠ v` outside `C ∪ W_trees`
having distinct neighbors `c_u, c_v ∈ V \ (W_trees ∪ {u, v})` that avoid every child pool `Q(x)`
(`x ∈ E_H := (V \ C) \ {u, v}`), constructs a nonempty pairwise vertex-disjoint family
`𝒲 = p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))` in `addEdge G u v` whose internal
vertices partition `V \ C = E_H ∪ {u, v}`, whose contracted core multigraph on `Fin N` is
connected and even, whose non-compulsory paths `𝒲_rest` lie entirely in `G`, and whose compulsory
path `p_uv` has the form `pre ++ u :: v :: suf` with `pre.getLast = c_u`, `suf.head = c_v`, and
both `pre ++ [u]` and `v :: suf` being `G.Adj`-chains (so `uv` is the only possibly-artificial
edge in the entire family). -/
theorem cyclic_binary_endpoint_assembly [Fintype V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (u v : V) (huv : u ≠ v)
    (hu_not_C : u ∉ Finset.univ.biUnion P) (hv_not_C : v ∉ Finset.univ.biUnion P)
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (hu_not_W : u ∉ pathListVerts (T1 ++ T2))
    (hv_not_W : v ∉ pathListVerts (T1 ++ T2))
    (Q : V → Finset V)
    (hQ_adj : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}), ∀ y ∈ Q x, G.Adj x y)
    (hQ_avoid_uv : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}), u ∉ Q x ∧ v ∉ Q x)
    (hQ_disj : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}),
      ∀ y ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}), x ≠ y → Disjoint (Q x) (Q y))
    (hQ_card : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}),
      2 ≤ (Q x \ pathListVerts (T1 ++ T2)).card)
    (c_u c_v : V) (hcu_ne_cv : c_u ≠ c_v)
    (hcu_ne_uv : c_u ≠ u ∧ c_u ≠ v) (hcv_ne_uv : c_v ≠ u ∧ c_v ≠ v)
    (hu_adj : G.Adj u c_u) (hv_adj : G.Adj v c_v)
    (hcu_not_W : c_u ∉ pathListVerts (T1 ++ T2))
    (hcv_not_W : c_v ∉ pathListVerts (T1 ++ T2))
    (hcu_not_Q : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}), c_u ∉ Q x)
    (hcv_not_Q : ∀ x ∈ ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}), c_v ∉ Q x) :
    ∃ (p_uv : CorePath (addEdge G u v) (Finset.univ.biUnion P))
      (𝒲_rest : List (CorePath G (Finset.univ.biUnion P))),
      let 𝒲 : List (CorePath (addEdge G u v) (Finset.univ.biUnion P)) :=
        p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = Finset.univ \ Finset.univ.biUnion P ∧
      (coreGraph hN P 𝒲).Connected ∧
      (∀ i : Fin N, Even (coreDeg P 𝒲 i)) ∧
      pathListVerts 𝒲 ∩ Finset.univ.biUnion P ⊆
        pathListVerts (T1 ++ T2) ∪
          ((Finset.univ \ Finset.univ.biUnion P) \ {u, v}).biUnion Q ∪ {c_u, c_v} ∧
      (∃ (pre suf : List V) (hpre : pre ≠ []) (hsuf : suf ≠ []),
        p_uv.verts = pre ++ u :: v :: suf ∧
        (pre ++ [u]).IsChain G.Adj ∧
        (v :: suf).IsChain G.Adj ∧
        pre.getLast hpre = c_u ∧
        suf.head hsuf = c_v) := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E_G : Finset V := Finset.univ \ C
  let E_H : Finset V := E_G \ {u, v}
  let W : Finset V := pathListVerts (T1 ++ T2)
  have hW_eq : W = pathListVerts T1 ∪ pathListVerts T2 := pathListVerts_append T1 T2
  have hCE : Disjoint C E_H := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hmem_EH_C : ∀ y : V, y ≠ u → y ≠ v → y ∈ E_H ∪ C := fun y hyu hyv => by
    by_cases hyC : y ∈ C
    · exact Finset.mem_union_right _ hyC
    · exact Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩, by simp [hyu, hyv]⟩)
  have hQ_sub : ∀ x ∈ E_H, ∀ y ∈ Q x, y ∈ E_H ∪ C := fun x hx y hy =>
    hmem_EH_C y (fun h => (hQ_avoid_uv x hx).1 (h ▸ hy)) (fun h => (hQ_avoid_uv x hx).2 (h ▸ hy))
  obtain ⟨D, hDE', hDC', hD_le, hD_out⟩ :=
    buildDigraphFromPools G C E_H W hCE Q hQ_sub hQ_adj hQ_disj hQ_card
  have hT2_int_sub_W : pathListInternals T2 ⊆ W := by
    intro z hz
    rw [hW_eq, ← pathListVerts_sdiff_C] at *
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1
  have hT2_int_sub_EH : pathListInternals T2 ⊆ E_H := by
    intro z hz
    have hzW : z ∈ W := hT2_int_sub_W hz
    have hzNotC : z ∉ C := by
      rw [← pathListVerts_sdiff_C] at hz
      exact (Finset.mem_sdiff.mp hz).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzNotC⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hu_not_W (h ▸ hzW), fun h => hv_not_W (h ▸ hzW)⟩
  -- Pick representative `c z ∈ Q z \ W` for each internal vertex `z` of `T2`
  have hchoose_c : ∀ z : V, ∃ y : V, z ∈ pathListInternals T2 → y ∈ Q z \ W := by
    intro z
    by_cases hz : z ∈ pathListInternals T2
    · have hpos : 0 < (Q z \ W).card := by
        have h2 : 2 ≤ (Q z \ W).card := hQ_card z (hT2_int_sub_EH hz)
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h => absurd h hz⟩
  choose c hc using hchoose_c
  have hmem_D_verts : ∀ y : V, y ≠ u → y ≠ v → y ∉ W → y ∈ D.verts := fun y hyu hyv hyW => by
    rcases Finset.mem_union.mp (hmem_EH_C y hyu hyv) with hyE | hyC
    · exact Finset.mem_union_left _ (by rw [hDE']; exact Finset.mem_sdiff.mpr ⟨hyE, hyW⟩)
    · exact Finset.mem_union_right _ (by rw [hDC']; exact Finset.mem_sdiff.mpr ⟨hyC, hyW⟩)
  have hc_root : ∀ z ∈ pathListInternals T2, c z ∈ D.roots := by
    intro z hz
    rw [D.mem_roots_iff]
    rcases Finset.mem_sdiff.mp (hc z hz) with ⟨hczQ, hczW⟩
    refine ⟨hmem_D_verts (c z)
      (fun h => (hQ_avoid_uv z (hT2_int_sub_EH hz)).1 (h ▸ hczQ))
      (fun h => (hQ_avoid_uv z (hT2_int_sub_EH hz)).2 (h ▸ hczQ)) hczW, ?_⟩
    intro x hxE' hmem
    have hx_sdiff : x ∈ E_H \ W := hDE' ▸ hxE'
    have hx_ne_z : x ≠ z := fun heq => (Finset.mem_sdiff.mp hx_sdiff).2 (heq ▸ hT2_int_sub_W hz)
    have hcz_Qx := (Finset.mem_sdiff.mp (hD_out x hx_sdiff hmem)).1
    exact Finset.disjoint_left.mp (hQ_disj x (Finset.mem_sdiff.mp hx_sdiff).1 z (hT2_int_sub_EH hz) hx_ne_z)
      hcz_Qx hczQ
  have hcu_root : c_u ∈ D.roots := by
    rw [D.mem_roots_iff]
    refine ⟨hmem_D_verts c_u hcu_ne_uv.1 hcu_ne_uv.2 hcu_not_W, ?_⟩
    intro x hxE' hmem
    have hx_sdiff : x ∈ E_H \ W := hDE' ▸ hxE'
    exact hcu_not_Q x (Finset.mem_sdiff.mp hx_sdiff).1
      (Finset.mem_sdiff.mp (hD_out x hx_sdiff hmem)).1
  have hcv_root : c_v ∈ D.roots := by
    rw [D.mem_roots_iff]
    refine ⟨hmem_D_verts c_v hcv_ne_uv.1 hcv_ne_uv.2 hcv_not_W, ?_⟩
    intro x hxE' hmem
    have hx_sdiff : x ∈ E_H \ W := hDE' ▸ hxE'
    exact hcv_not_Q x (Finset.mem_sdiff.mp hx_sdiff).1
      (Finset.mem_sdiff.mp (hD_out x hx_sdiff hmem)).1
  have hc_inj : ∀ z₁ ∈ pathListInternals T2, ∀ z₂ ∈ pathListInternals T2,
      c z₁ = c z₂ → z₁ = z₂ := by
    intro z₁ h₁ z₂ h₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hQ_disj z₁ (hT2_int_sub_EH h₁) z₂ (hT2_int_sub_EH h₂) hne)
      (Finset.mem_sdiff.mp (hc z₁ h₁)).1 (heq ▸ (Finset.mem_sdiff.mp (hc z₂ h₂)).1)
  have hcu_ne_cz : ∀ z ∈ pathListInternals T2, c_u ≠ c z := fun z hz heq =>
    hcu_not_Q z (hT2_int_sub_EH hz) (heq ▸ (Finset.mem_sdiff.mp (hc z hz)).1)
  have hcv_ne_cz : ∀ z ∈ pathListInternals T2, c_v ≠ c z := fun z hz heq =>
    hcv_not_Q z (hT2_int_sub_EH hz) (heq ▸ (Finset.mem_sdiff.mp (hc z hz)).1)
  let R : Finset V := insert c_u (insert c_v ((pathListInternals T2).image c))
  have hR_sub : R ⊆ D.roots := by
    intro r hr
    simp only [R, Finset.mem_insert, Finset.mem_image] at hr
    rcases hr with rfl | rfl | ⟨z, hz, rfl⟩
    · exact hcu_root
    · exact hcv_root
    · exact hc_root z hz
  have hcu_R : c_u ∈ R := Finset.mem_insert_self _ _
  have hcv_R : c_v ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let cov := D.buildCover R hR_sub
  have hC'_sub_C : D.C' ⊆ C := by rw [hDC']; exact Finset.sdiff_subset
  have hE'_disj_C : Disjoint D.E' C := by rw [hDE']; exact hCE.symm.mono_left Finset.sdiff_subset
  have hD_verts_disj_W : Disjoint D.verts W := by
    rw [BinaryDigraph.verts, hDE', hDC']
    exact Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, Finset.sdiff_disjoint⟩
  have huv_not_D_verts : u ∉ D.verts ∧ v ∉ D.verts := by
    have hsub : D.verts ⊆ E_H ∪ C := by
      rw [BinaryDigraph.verts, hDE', hDC']
      exact Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset
    constructor <;> intro hm <;> rcases Finset.mem_union.mp (hsub hm) with hE | hC
    · exact (Finset.mem_sdiff.mp hE).2 (by simp)
    · exact hu_not_C hC
    · exact (Finset.mem_sdiff.mp hE).2 (by simp)
    · exact hv_not_C hC
  have hrt_sub_verts : ∀ r ∈ R, D.rootTreeVertSet r ⊆ D.verts := by
    intro r hr w hw
    simp only [BinaryDigraph.rootTreeVertSet, dif_pos (hR_sub hr)] at hw
    exact (D.mem_nonCycleVerts_iff.mp (D.treeOf_vertSet_sub_nonCycleVerts _ hw)).1
  -- Lift `Cu`, `Cv`, `closedRem`, and open paths `Au`, `Av` from `(D.underlyingGraph, D.C')` to `(G, C)`
  have hCu_int_disj : Disjoint (pathListInternals (cov.openClosed c_u hcu_R)) C := by
    have hsub : pathListInternals (cov.openClosed c_u hcu_R) ⊆ D.E' := by
      have h1 : pathListInternals (cov.openClosed c_u hcu_R) ⊆ D.rootTreeInternalVerts c_u := by
        rw [← cov.open_internals_eq c_u hcu_R]; exact Finset.subset_union_left
      refine h1.trans ?_
      simp only [BinaryDigraph.rootTreeInternalVerts, dif_pos hcu_root]
      exact D.treeOf_internalVerts_sub_E' _
    exact hE'_disj_C.mono_left hsub
  have hCv_int_disj : Disjoint (pathListInternals (cov.openClosed c_v hcv_R)) C := by
    have hsub : pathListInternals (cov.openClosed c_v hcv_R) ⊆ D.E' := by
      have h1 : pathListInternals (cov.openClosed c_v hcv_R) ⊆ D.rootTreeInternalVerts c_v := by
        rw [← cov.open_internals_eq c_v hcv_R]; exact Finset.subset_union_left
      refine h1.trans ?_
      simp only [BinaryDigraph.rootTreeInternalVerts, dif_pos hcv_root]
      exact D.treeOf_internalVerts_sub_E' _
    exact hE'_disj_C.mono_left hsub
  have hclosed_int_disj : Disjoint (pathListInternals cov.closedRem) C := by
    have hsub : pathListInternals cov.closedRem ⊆ D.E' := by
      rw [← cov.internals_cover]; exact Finset.subset_union_left
    exact hE'_disj_C.mono_left hsub
  let Cu : List (CorePath G C) := castPathList hD_le hC'_sub_C (cov.openClosed c_u hcu_R) hCu_int_disj
  let Cv : List (CorePath G C) := castPathList hD_le hC'_sub_C (cov.openClosed c_v hcv_R) hCv_int_disj
  let closedRemG : List (CorePath G C) := castPathList hD_le hC'_sub_C cov.closedRem hclosed_int_disj
  have hAu_tail : ∀ w ∈ (cov.openPath c_u hcu_R).verts.tail, w ∉ C := by
    intro w hw
    have hw_sdiff : w ∈ (cov.openPath c_u hcu_R).vertSet \ D.C' := by
      rw [OpenPath.vertSet_sdiff_C]; exact List.mem_toFinset.mpr hw
    have hw_E' : w ∈ D.E' := by
      have h1 := (cov.open_internals_eq c_u hcu_R) ▸ Finset.mem_union_right _ hw_sdiff
      simp only [BinaryDigraph.rootTreeInternalVerts, dif_pos hcu_root] at h1
      exact D.treeOf_internalVerts_sub_E' _ h1
    exact Finset.disjoint_left.mp hE'_disj_C hw_E'
  have hAv_tail : ∀ w ∈ (cov.openPath c_v hcv_R).verts.tail, w ∉ C := by
    intro w hw
    have hw_sdiff : w ∈ (cov.openPath c_v hcv_R).vertSet \ D.C' := by
      rw [OpenPath.vertSet_sdiff_C]; exact List.mem_toFinset.mpr hw
    have hw_E' : w ∈ D.E' := by
      have h1 := (cov.open_internals_eq c_v hcv_R) ▸ Finset.mem_union_right _ hw_sdiff
      simp only [BinaryDigraph.rootTreeInternalVerts, dif_pos hcv_root] at h1
      exact D.treeOf_internalVerts_sub_E' _ h1
    exact Finset.disjoint_left.mp hE'_disj_C hw_E'
  let Au : OpenPath G C := (cov.openPath c_u hcu_R).castGraphCore hD_le hC'_sub_C hAu_tail
  let Av : OpenPath G C := (cov.openPath c_v hcv_R).castGraphCore hD_le hC'_sub_C hAv_tail
  have hAu_sub_rt : Au.vertSet ⊆ D.rootTreeVertSet c_u :=
    Finset.subset_union_right.trans (cov.open_verts_sub c_u hcu_R)
  have hAv_sub_rt : Av.vertSet ⊆ D.rootTreeVertSet c_v :=
    Finset.subset_union_right.trans (cov.open_verts_sub c_v hcv_R)
  have hu_not_Au : u ∉ Au.vertSet := fun hm => huv_not_D_verts.1 (hrt_sub_verts c_u hcu_R (hAu_sub_rt hm))
  have hv_not_Av : v ∉ Av.vertSet := fun hm => huv_not_D_verts.2 (hrt_sub_verts c_v hcv_R (hAv_sub_rt hm))
  have hu_not_Av : u ∉ Av.vertSet := fun hm => huv_not_D_verts.1 (hrt_sub_verts c_v hcv_R (hAv_sub_rt hm))
  have hv_not_Au : v ∉ Au.vertSet := fun hm => huv_not_D_verts.2 (hrt_sub_verts c_u hcu_R (hAu_sub_rt hm))
  have hAu_end : Au.endVert = c_u := cov.openPath_end c_u hcu_R
  have hAv_end : Av.endVert = c_v := cov.openPath_end c_v hcv_R
  let Au_u : OpenPath G C := Au.extend u hu_not_C hu_not_Au (by rw [hAu_end]; exact hu_adj.symm)
  let Av_v : OpenPath G C := Av.extend v hv_not_C hv_not_Av (by rw [hAv_end]; exact hv_adj.symm)
  have hdisj_Au_Av : Disjoint Au.vertSet Av.vertSet :=
    (cov.R_disj c_u hcu_R c_v hcv_R hcu_ne_cv).mono hAu_sub_rt hAv_sub_rt
  have hdisj_Auu_Avv : Disjoint (Au_u.mono (le_addEdge G u v)).vertSet
      (Av_v.mono (le_addEdge G u v)).vertSet := by
    simp only [OpenPath.mono_vertSet, Au_u, Av_v, OpenPath.extend_vertSet]
    rw [Finset.disjoint_insert_left]
    exact ⟨by simp [huv, hu_not_Av], Finset.disjoint_insert_right.mpr ⟨hv_not_Au, hdisj_Au_Av⟩⟩
  let p_uv : CorePath (addEdge G u v) C :=
    CorePath.joinOpen (Au_u.mono (le_addEdge G u v)) (Av_v.mono (le_addEdge G u v))
      hdisj_Auu_Avv (by
        simp only [OpenPath.mono_endVert, Au_u, Av_v, OpenPath.extend_endVert]
        exact addEdge_adj_uv G huv)
  -- Assemble `W_fixed := p_uv :: (Cu ++ Cv ++ closedRemG).map (CorePath.mono (le_addEdge G u v))`
  let fixedG : List (CorePath G C) := Cu ++ Cv ++ closedRemG
  have hCu_verts : pathListVerts Cu = pathListVerts (cov.openClosed c_u hcu_R) :=
    castPathList_verts hD_le hC'_sub_C _ _
  have hCv_verts : pathListVerts Cv = pathListVerts (cov.openClosed c_v hcv_R) :=
    castPathList_verts hD_le hC'_sub_C _ _
  have hcl_verts : pathListVerts closedRemG = pathListVerts cov.closedRem :=
    castPathList_verts hD_le hC'_sub_C _ _
  have hCu_sub : pathListVerts Cu ⊆ D.rootTreeVertSet c_u := by
    rw [hCu_verts]; exact Finset.subset_union_left.trans (cov.open_verts_sub c_u hcu_R)
  have hCv_sub : pathListVerts Cv ⊆ D.rootTreeVertSet c_v := by
    rw [hCv_verts]; exact Finset.subset_union_left.trans (cov.open_verts_sub c_v hcv_R)
  have hdisj_Cu_Cv : Disjoint (pathListVerts Cu) (pathListVerts Cv) :=
    (cov.R_disj c_u hcu_R c_v hcv_R hcu_ne_cv).mono hCu_sub hCv_sub
  have hdisj_CuCv_cl : Disjoint (pathListVerts (Cu ++ Cv)) (pathListVerts closedRemG) := by
    rw [pathListVerts_append, hcl_verts]
    exact Finset.disjoint_union_left.mpr
      ⟨(cov.closedRem_disj_R c_u hcu_R).symm.mono_left hCu_sub,
       (cov.closedRem_disj_R c_v hcv_R).symm.mono_left hCv_sub⟩
  have hfixedG_pw : fixedG.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    pairwise_disj_append
      (pairwise_disj_append
        (castPathList_pairwise hD_le hC'_sub_C _ _ (cov.openClosed_pw c_u hcu_R))
        (castPathList_pairwise hD_le hC'_sub_C _ _ (cov.openClosed_pw c_v hcv_R))
        hdisj_Cu_Cv)
      (castPathList_pairwise hD_le hC'_sub_C _ _ cov.closedRem_pw)
      hdisj_CuCv_cl
  have hpuv_vertSet : p_uv.vertSet = insert u Au.vertSet ∪ insert v Av.vertSet := by
    simp [p_uv, CorePath.joinOpen_vertSet, Au_u, Av_v]
  have hfixedG_sub_D : pathListVerts fixedG ⊆ D.verts := by
    simp only [fixedG, pathListVerts_append]
    exact Finset.union_subset
      (Finset.union_subset (hCu_sub.trans (hrt_sub_verts c_u hcu_R))
        (hCv_sub.trans (hrt_sub_verts c_v hcv_R)))
      (hcl_verts ▸ cov.closedRem_verts_sub)
  have hdisj_puv_fixedG : Disjoint p_uv.vertSet (pathListVerts fixedG) := by
    rw [hpuv_vertSet]
    have h1 : Disjoint (insert u Au.vertSet) (pathListVerts fixedG) := by
      rw [Finset.disjoint_insert_left]
      refine ⟨fun hu => huv_not_D_verts.1 (hfixedG_sub_D hu), ?_⟩
      simp only [fixedG, pathListVerts_append]
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨(hCu_verts ▸ cov.open_disj c_u hcu_R).symm,
           (cov.R_disj c_u hcu_R c_v hcv_R hcu_ne_cv).mono hAu_sub_rt hCv_sub⟩,
         hcl_verts ▸ (cov.closedRem_disj_R c_u hcu_R).symm.mono_left hAu_sub_rt⟩
    have h2 : Disjoint (insert v Av.vertSet) (pathListVerts fixedG) := by
      rw [Finset.disjoint_insert_left]
      refine ⟨fun hv => huv_not_D_verts.2 (hfixedG_sub_D hv), ?_⟩
      simp only [fixedG, pathListVerts_append]
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨(cov.R_disj c_u hcu_R c_v hcv_R hcu_ne_cv).symm.mono hAv_sub_rt hCu_sub,
           (hCv_verts ▸ cov.open_disj c_v hcv_R).symm⟩,
         hcl_verts ▸ (cov.closedRem_disj_R c_v hcv_R).symm.mono_left hAv_sub_rt⟩
    exact Finset.disjoint_union_left.mpr ⟨h1, h2⟩
  let W_fixed : List (CorePath (addEdge G u v) C) :=
    p_uv :: fixedG.map (CorePath.mono (le_addEdge G u v))
  have hW_fixed_pw : W_fixed.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_cons]
    refine ⟨?_, pairwise_disj_map_mono (le_addEdge G u v) hfixedG_pw⟩
    intro q hq
    have hdisj' : Disjoint p_uv.vertSet (pathListVerts (fixedG.map (CorePath.mono (le_addEdge G u v)))) := by
      rw [pathListVerts_map_mono]; exact hdisj_puv_fixedG
    exact hdisj'.mono_right (fun w hw => mem_pathListVerts.mpr ⟨q, hq, hw⟩)
  have hW_fixed_verts : pathListVerts W_fixed = p_uv.vertSet ∪ pathListVerts fixedG := by
    simp [W_fixed, pathListVerts_cons, pathListVerts_map_mono]
  have hW_fixed_disj_W : Disjoint (pathListVerts W_fixed) W := by
    rw [hW_fixed_verts, hpuv_vertSet]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨hu_not_W, hD_verts_disj_W.mono_left (hAu_sub_rt.trans (hrt_sub_verts c_u hcu_R))⟩
    · rw [Finset.disjoint_insert_left]
      exact ⟨hv_not_W, hD_verts_disj_W.mono_left (hAv_sub_rt.trans (hrt_sub_verts c_v hcv_R))⟩
    · exact hD_verts_disj_W.mono_left hfixedG_sub_D
  -- Private trees for internal vertices of `T2`
  let T_priv : V → ExtBinTree V := fun z =>
    if hz : z ∈ pathListInternals T2 then
      D.treeOf (c z) (D.root_mem_nonCycleVerts (hc_root z hz))
    else ExtBinTree.leaf z
  have hT_vertSet : ∀ z ∈ pathListInternals T2, (T_priv z).vertSet = D.rootTreeVertSet (c z) := by
    intro z hz
    simp only [T_priv, dif_pos hz, BinaryDigraph.rootTreeVertSet, dif_pos (hc_root z hz)]
  have hT_intVerts : ∀ z ∈ pathListInternals T2, (T_priv z).internalVerts = D.rootTreeInternalVerts (c z) := by
    intro z hz
    simp only [T_priv, dif_pos hz, BinaryDigraph.rootTreeInternalVerts, dif_pos (hc_root z hz)]
  have hT_disj_fixed : ∀ z ∈ pathListInternals T2, Disjoint (T_priv z).vertSet (pathListVerts W_fixed) := by
    intro z hz
    have hczR : c z ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hz))
    have hsubD : (T_priv z).vertSet ⊆ D.verts := by
      rw [hT_vertSet z hz]; exact hrt_sub_verts (c z) hczR
    have hdisj_cu : Disjoint (T_priv z).vertSet (D.rootTreeVertSet c_u) := by
      rw [hT_vertSet z hz]
      exact D.rootTreeVertSet_disjoint (hcu_ne_cz z hz).symm
    have hdisj_cv : Disjoint (T_priv z).vertSet (D.rootTreeVertSet c_v) := by
      rw [hT_vertSet z hz]
      exact D.rootTreeVertSet_disjoint (hcv_ne_cz z hz).symm
    rw [hW_fixed_verts, hpuv_vertSet]
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun hu => huv_not_D_verts.1 (hsubD hu), hdisj_cu.mono_right hAu_sub_rt⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨fun hv => huv_not_D_verts.2 (hsubD hv), hdisj_cv.mono_right hAv_sub_rt⟩
    · simp only [fixedG, pathListVerts_append]
      exact Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_cu.mono_right hCu_sub, hdisj_cv.mono_right hCv_sub⟩,
         hcl_verts ▸ (hT_vertSet z hz ▸ (cov.closedRem_disj_R (c z) hczR).symm)⟩
  obtain ⟨W_t2, _, hW_t2_sub, hW_t2_int, h𝒲_pw, h𝒲_conn, h𝒲_even⟩ :=
    parity_repair_with_fixed (le_addEdge G u v) N hN P hP_disj T1 T2 hT1_pw hT2_pw hT12_disj
      hT1_conn hT2_conn W_fixed hW_fixed_pw hW_fixed_disj_W T_priv
      (fun z hz => by
        simp only [T_priv, dif_pos hz]
        exact (D.treeOf_valid _).castGraphCore hD_le hC'_sub_C
          (hE'_disj_C.mono_left (D.treeOf_internalVerts_sub_E' _)))
      (fun z hz => by
        simp only [T_priv, dif_pos hz, D.treeOf_root]
        exact hQ_adj z (hT2_int_sub_EH hz) (c z) (Finset.mem_sdiff.mp (hc z hz)).1)
      (fun z hz => by
        rw [hT_vertSet z hz]
        exact hD_verts_disj_W.mono_left
          (hrt_sub_verts (c z) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hz)))))
      hT_disj_fixed
      (fun z₁ h₁ z₂ h₂ hne => by
        rw [hT_vertSet z₁ h₁, hT_vertSet z₂ h₂]
        exact D.rootTreeVertSet_disjoint fun heq => hne (hc_inj z₁ h₁ z₂ h₂ heq))
  let 𝒲_rest : List (CorePath G C) := fixedG ++ T1 ++ W_t2
  have h𝒲_eq : W_fixed ++ (T1 ++ W_t2).map (CorePath.mono (le_addEdge G u v)) =
      p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v)) := by
    simp [W_fixed, 𝒲_rest, List.map_append, List.append_assoc]
  rw [h𝒲_eq] at h𝒲_pw h𝒲_conn h𝒲_even
  refine ⟨p_uv, 𝒲_rest, h𝒲_pw, ?_, h𝒲_conn, h𝒲_even, ?_, ?_⟩
  · -- Internal vertices equal E_G = Finset.univ \ C
    have hAu_sdiff : Au.vertSet \ C = (cov.openPath c_u hcu_R).vertSet \ D.C' := by
      ext w
      simp only [Finset.mem_sdiff, Au, OpenPath.castGraphCore_vertSet]
      constructor
      · rintro ⟨hw, hwC⟩; exact ⟨hw, fun h => hwC (hC'_sub_C h)⟩
      · rintro ⟨hw, hwC'⟩
        refine ⟨hw, fun hwC => hwC' ?_⟩
        rcases Finset.mem_union.mp (hrt_sub_verts c_u hcu_R (hAu_sub_rt hw)) with hE' | hC'
        · exact absurd hwC (Finset.disjoint_left.mp hE'_disj_C hE')
        · exact hC'
    have hAv_sdiff : Av.vertSet \ C = (cov.openPath c_v hcv_R).vertSet \ D.C' := by
      ext w
      simp only [Finset.mem_sdiff, Av, OpenPath.castGraphCore_vertSet]
      constructor
      · rintro ⟨hw, hwC⟩; exact ⟨hw, fun h => hwC (hC'_sub_C h)⟩
      · rintro ⟨hw, hwC'⟩
        refine ⟨hw, fun hwC => hwC' ?_⟩
        rcases Finset.mem_union.mp (hrt_sub_verts c_v hcv_R (hAv_sub_rt hw)) with hE' | hC'
        · exact absurd hwC (Finset.disjoint_left.mp hE'_disj_C hE')
        · exact hC'
    have hpuv_int : p_uv.internalSet =
        insert u ((cov.openPath c_u hcu_R).vertSet \ D.C') ∪
        insert v ((cov.openPath c_v hcv_R).vertSet \ D.C') := by
      dsimp only [p_uv]
      rw [CorePath.joinOpen_internalSet, OpenPath.mono_vertSet, OpenPath.mono_vertSet]
      dsimp only [Au_u, Av_v]
      rw [OpenPath.extend_vertSet, OpenPath.extend_vertSet,
        Finset.insert_sdiff_of_notMem _ hu_not_C, Finset.insert_sdiff_of_notMem _ hv_not_C,
        hAu_sdiff, hAv_sdiff]
    have hCu_int : pathListInternals Cu = pathListInternals (cov.openClosed c_u hcu_R) :=
      castPathList_internals hD_le hC'_sub_C _ _
    have hCv_int : pathListInternals Cv = pathListInternals (cov.openClosed c_v hcv_R) :=
      castPathList_internals hD_le hC'_sub_C _ _
    have hcl_int : pathListInternals closedRemG = pathListInternals cov.closedRem :=
      castPathList_internals hD_le hC'_sub_C _ _
    have hR_biU : R.biUnion D.rootTreeInternalVerts =
        D.rootTreeInternalVerts c_u ∪ D.rootTreeInternalVerts c_v ∪
        (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) := by
      simp only [R, Finset.biUnion_insert]
      rw [← Finset.union_assoc]
      congr 1
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, hwz⟩
        exact ⟨z, hz, (hT_intVerts z hz).symm ▸ hwz⟩
      · rintro ⟨z, hz, hwz⟩
        exact ⟨c z, ⟨z, hz, rfl⟩, hT_intVerts z hz ▸ hwz⟩
    have hcov_EH : pathListInternals cov.closedRem ∪
        D.rootTreeInternalVerts c_u ∪ D.rootTreeInternalVerts c_v ∪
        (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts) = E_H \ W := by
      have h := cov.internals_cover
      rw [hR_biU, hDE'] at h
      rw [← h]
      ac_rfl
    have hW_int : pathListInternals T1 ∪ pathListInternals T2 = W ∩ E_H := by
      ext x
      have hxW_not_uv : x ∈ W → x ≠ u ∧ x ≠ v := fun hxW =>
        ⟨fun h => hu_not_W (h ▸ hxW), fun h => hv_not_W (h ▸ hxW)⟩
      simp only [Finset.mem_union, Finset.mem_inter, E_H, E_G, W, hW_eq, ← pathListVerts_sdiff_C,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro (⟨h1, hC⟩ | ⟨h2, hC⟩)
        · exact ⟨Or.inl h1, hC, hxW_not_uv (by rw [hW_eq]; exact Finset.mem_union_left _ h1)⟩
        · exact ⟨Or.inr h2, hC, hxW_not_uv (by rw [hW_eq]; exact Finset.mem_union_right _ h2)⟩
      · rintro ⟨h1 | h2, hC, _⟩
        · exact Or.inl ⟨h1, hC⟩
        · exact Or.inr ⟨h2, hC⟩
    rw [pathListInternals_cons, pathListInternals_map_mono]
    simp only [𝒲_rest, fixedG, pathListInternals_append, hpuv_int, hCu_int, hCv_int, hcl_int, hW_t2_int]
    have hstep :
        (insert u ((cov.openPath c_u hcu_R).vertSet \ D.C') ∪
          insert v ((cov.openPath c_v hcv_R).vertSet \ D.C')) ∪
        (pathListInternals (cov.openClosed c_u hcu_R) ∪
          pathListInternals (cov.openClosed c_v hcv_R) ∪
          pathListInternals cov.closedRem ∪ pathListInternals T1 ∪
          (pathListInternals T2 ∪ (pathListInternals T2).biUnion (fun z => (T_priv z).internalVerts))) =
        {u, v} ∪ (E_H \ W) ∪ (W ∩ E_H) := by
      rw [← hcov_EH, ← hW_int, ← cov.open_internals_eq c_u hcu_R, ← cov.open_internals_eq c_v hcv_R]
      rw [Finset.insert_eq u ((cov.openPath c_u hcu_R).vertSet \ D.C'),
        Finset.insert_eq v ((cov.openPath c_v hcv_R).vertSet \ D.C'),
        Finset.insert_eq u {v}]
      ac_rfl
    rw [hstep]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton, E_H, E_G, Finset.mem_univ, true_and]
    constructor
    · rintro (((rfl | rfl) | ⟨⟨hC, _⟩, _⟩) | ⟨_, hC, _⟩)
      · exact hu_not_C
      · exact hv_not_C
      · exact hC
      · exact hC
    · intro hxC
      by_cases hxu : x = u
      · exact Or.inl (Or.inl (Or.inl hxu))
      · by_cases hxv : x = v
        · exact Or.inl (Or.inl (Or.inr hxv))
        · by_cases hxW : x ∈ W
          · exact Or.inr ⟨hxW, hxC, by simp [hxu, hxv]⟩
          · exact Or.inl (Or.inr ⟨⟨hxC, by simp [hxu, hxv]⟩, hxW⟩)
  · -- Core endpoint provenance
    have hD_out_sub : D.E'.biUnion D.out ⊆ E_H.biUnion Q := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨y, hyE', hxy⟩
      have hy_sdiff : y ∈ E_H \ W := hDE' ▸ hyE'
      exact Finset.mem_biUnion.mpr ⟨y, (Finset.mem_sdiff.mp hy_sdiff).1,
        (Finset.mem_sdiff.mp (hD_out y hy_sdiff hxy)).1⟩
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx𝒲, hxC⟩
    rw [pathListVerts_cons, pathListVerts_map_mono] at hx𝒲
    simp only [𝒲_rest, fixedG, pathListVerts_append, hpuv_vertSet, Finset.mem_union,
      Finset.mem_insert] at hx𝒲
    rcases hx𝒲 with ((rfl | hAu) | (rfl | hAv)) | (((hCu | hCv) | hcl) | hT1) | hT2
    · exact absurd hxC hu_not_C
    · have hrt := hAu_sub_rt hAu
      simp only [BinaryDigraph.rootTreeVertSet, dif_pos hcu_root] at hrt
      rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hrt) with rfl | hout
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD_out_sub hout))
    · exact absurd hxC hv_not_C
    · have hrt := hAv_sub_rt hAv
      simp only [BinaryDigraph.rootTreeVertSet, dif_pos hcv_root] at hrt
      rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hrt) with rfl | hout
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD_out_sub hout))
    · have hrt := hCu_sub hCu
      simp only [BinaryDigraph.rootTreeVertSet, dif_pos hcu_root] at hrt
      rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hrt) with rfl | hout
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD_out_sub hout))
    · have hrt := hCv_sub hCv
      simp only [BinaryDigraph.rootTreeVertSet, dif_pos hcv_root] at hrt
      rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hrt) with rfl | hout
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD_out_sub hout))
    · rw [hcl_verts] at hcl
      have hxC' : x ∈ D.C' := by
        rcases Finset.mem_union.mp (cov.closedRem_verts_sub hcl) with hE' | hC'
        · exact absurd hxC (Finset.disjoint_left.mp hE'_disj_C hE')
        · exact hC'
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (hD_out_sub (cov.closedRem_core_prov (Finset.mem_inter.mpr ⟨hcl, hxC'⟩))))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [pathListVerts_append]; exact Finset.mem_union_left _ hT1))
    · rcases Finset.mem_union.mp (hW_t2_sub hT2) with h2a | h2b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [pathListVerts_append]; exact Finset.mem_union_right _ h2a))
      · rcases Finset.mem_biUnion.mp h2b with ⟨z, hz, hxz⟩
        simp only [T_priv, dif_pos hz] at hxz
        rcases Finset.mem_insert.mp (D.treeOf_vertSet_sub_insert_out _ hxz) with rfl | hout
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨z, hT2_int_sub_EH hz, (Finset.mem_sdiff.mp (hc z hz)).1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hD_out_sub hout))
  · -- Compulsory path `p_uv` decomposition
    refine ⟨Au.verts, Av.verts.reverse, Au.ne_nil, List.reverse_ne_nil_iff.mpr Av.ne_nil, ?_, ?_, ?_, ?_, ?_⟩
    · simp [p_uv, CorePath.joinOpen, Au_u, Av_v, OpenPath.extend, List.reverse_append]
    · exact Au_u.chain
    · have hrev : v :: Av.verts.reverse = (Av_v.verts).reverse := by
        simp [Av_v, OpenPath.extend, List.reverse_append]
      rw [hrev]
      exact List.isChain_reverse.mpr (Av_v.chain.imp fun _ _ hadj => hadj.symm)
    · exact hAu_end
    · rw [List.head_reverse]
      exact hAv_end

end Lemma6_8

end BoundedTreeAlphaToughness

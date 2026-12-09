import BoundedTreeAlphaToughness.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-!
# Alternating-Comb Parity Toggle and Master Reduction

Formalization of:
1. Core-to-core and open simple paths (`CorePath`, `OpenPath`) with concatenation and reversal.
2. Arbitrary-depth binary-tree `COVER_0`/`COVER_1` parity-toggle lemma (`cover0_symmDiff_cover1`).
3. Alternating-comb arbitrary-length parity-toggle gadget (`combOff_symmDiff_combOn`).
4. $\mathbb{F}_2$ parity cancellation on a finite spanning tree (`tree_parity_toggle`).
5. Master reduction (`alternatingComb_master_reduction`) producing a vertex-disjoint family of
   core-to-core paths covering all exterior vertices internally with a connected, even core
   multigraph.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

section PathDefs

variable {V : Type*} [DecidableEq V]

/-- A simple path in `G` with distinct endpoints in `C` and all internal vertices outside `C`. -/
structure CorePath (G : SimpleGraph V) (C : Finset V) where
  verts : List V
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj
  two_le_length : 2 ≤ verts.length
  head_mem : verts.head (List.ne_nil_of_length_pos (by omega)) ∈ C
  last_mem : verts.getLast (List.ne_nil_of_length_pos (by omega)) ∈ C
  internal_not_mem : ∀ v ∈ verts.tail.dropLast, v ∉ C

namespace CorePath

variable {G : SimpleGraph V} {C : Finset V}

omit [DecidableEq V] in
lemma ne_nil (p : CorePath G C) : p.verts ≠ [] :=
  List.ne_nil_of_length_pos (by have := p.two_le_length; omega)

def startVert (p : CorePath G C) : V :=
  p.verts.head p.ne_nil

def endVert (p : CorePath G C) : V :=
  p.verts.getLast p.ne_nil

def vertSet (p : CorePath G C) : Finset V :=
  p.verts.toFinset

def internalSet (p : CorePath G C) : Finset V :=
  p.verts.tail.dropLast.toFinset

def endpoints (p : CorePath G C) : Finset V :=
  {p.startVert, p.endVert}

omit [DecidableEq V] in
lemma startVert_mem_C (p : CorePath G C) : p.startVert ∈ C := p.head_mem

omit [DecidableEq V] in
lemma endVert_mem_C (p : CorePath G C) : p.endVert ∈ C := p.last_mem

omit [DecidableEq V] in
lemma verts_decomp (p : CorePath G C) :
    p.verts = p.startVert :: p.verts.tail.dropLast ++ [p.endVert] := by
  have hlen := p.two_le_length
  rcases h : p.verts with _ | ⟨a, t⟩
  · simp [h] at hlen
  · have htne : t ≠ [] := by
      intro ht; simp [h, ht] at hlen
    have h1 : p.startVert = a := by simp [startVert, h]
    have h2 : p.endVert = t.getLast htne := by simp [endVert, h, List.getLast_cons htne]
    rw [h1, h2]
    simp only [List.tail_cons, List.cons_append]
    congr 1
    exact (List.dropLast_append_getLast htne).symm

omit [DecidableEq V] in
lemma start_ne_end (p : CorePath G C) : p.startVert ≠ p.endVert := by
  have hnd := p.nodup
  rw [p.verts_decomp] at hnd
  have hnotmem : p.startVert ∉ p.verts.tail.dropLast ++ [p.endVert] :=
    (List.nodup_cons.mp hnd).1
  intro heq
  exact hnotmem (by simp [heq])

lemma endpoints_sub_C (p : CorePath G C) : p.endpoints ⊆ C := by
  intro v hv
  simp only [endpoints, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact p.startVert_mem_C
  · exact p.endVert_mem_C

lemma internalSet_disj_C (p : CorePath G C) : Disjoint p.internalSet C := by
  rw [Finset.disjoint_left]
  intro v hv
  exact p.internal_not_mem v (List.mem_toFinset.mp hv)

lemma vertSet_eq_endpoints_union_internal (p : CorePath G C) :
    p.vertSet = p.endpoints ∪ p.internalSet := by
  ext v
  simp only [vertSet, endpoints, internalSet, List.mem_toFinset, mem_union, mem_insert,
    mem_singleton]
  conv_lhs => rw [p.verts_decomp]
  simp only [List.cons_append, List.mem_cons, List.mem_append]
  tauto

lemma vertSet_inter_C (p : CorePath G C) : p.vertSet ∩ C = p.endpoints := by
  rw [p.vertSet_eq_endpoints_union_internal, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr p.endpoints_sub_C,
    Finset.disjoint_iff_inter_eq_empty.mp p.internalSet_disj_C, Finset.union_empty]

lemma vertSet_sdiff_C (p : CorePath G C) : p.vertSet \ C = p.internalSet := by
  rw [p.vertSet_eq_endpoints_union_internal, Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.mpr p.endpoints_sub_C, Finset.empty_union,
    p.internalSet_disj_C.sdiff_eq_left]

lemma endpoints_sub_vertSet (p : CorePath G C) : p.endpoints ⊆ p.vertSet := by
  rw [p.vertSet_eq_endpoints_union_internal]
  exact Finset.subset_union_left

lemma internalSet_sub_vertSet (p : CorePath G C) : p.internalSet ⊆ p.vertSet := by
  rw [p.vertSet_eq_endpoints_union_internal]
  exact Finset.subset_union_right

lemma vertSet_nonempty (p : CorePath G C) : p.vertSet.Nonempty :=
  ⟨p.startVert, p.endpoints_sub_vertSet (by simp [endpoints])⟩

lemma card_endpoints (p : CorePath G C) : p.endpoints.card = 2 :=
  Finset.card_pair p.start_ne_end

/-- Reversing a `CorePath` yields a `CorePath` with swapped endpoints and identical vertex set. -/
def reverse (p : CorePath G C) : CorePath G C where
  verts := p.verts.reverse
  nodup := List.nodup_reverse.mpr p.nodup
  chain := List.isChain_reverse.mpr (p.chain.imp fun _ _ h => h.symm)
  two_le_length := by simpa using p.two_le_length
  head_mem := by
    rw [List.head_reverse]
    exact p.last_mem
  last_mem := by
    rw [List.getLast_reverse]
    exact p.head_mem
  internal_not_mem := by
    intro v hv
    have hrev : p.verts.reverse.tail.dropLast = p.verts.tail.dropLast.reverse := by
      conv_lhs => rw [p.verts_decomp]
      simp [List.reverse_append]
    rw [hrev, List.mem_reverse] at hv
    exact p.internal_not_mem v hv

end CorePath

/-- A simple path in `G` starting in `C` and having all subsequent vertices outside `C`.
A singleton `[c]` (`c ∈ C`) represents the trivial length-0 open path at a core leaf `c`. -/
structure OpenPath (G : SimpleGraph V) (C : Finset V) where
  verts : List V
  nodup : verts.Nodup
  chain : verts.IsChain G.Adj
  ne_nil : verts ≠ []
  head_mem : verts.head ne_nil ∈ C
  tail_not_mem : ∀ v ∈ verts.tail, v ∉ C

namespace OpenPath

variable {G : SimpleGraph V} {C : Finset V}

def startVert (p : OpenPath G C) : V :=
  p.verts.head p.ne_nil

def endVert (p : OpenPath G C) : V :=
  p.verts.getLast p.ne_nil

def vertSet (p : OpenPath G C) : Finset V :=
  p.verts.toFinset

omit [DecidableEq V] in
lemma startVert_mem_C (p : OpenPath G C) : p.startVert ∈ C := p.head_mem

lemma startVert_mem_vertSet (p : OpenPath G C) : p.startVert ∈ p.vertSet :=
  List.mem_toFinset.mpr (List.head_mem p.ne_nil)

lemma endVert_mem_vertSet (p : OpenPath G C) : p.endVert ∈ p.vertSet :=
  List.mem_toFinset.mpr (List.getLast_mem p.ne_nil)

omit [DecidableEq V] in
lemma verts_cons_tail (p : OpenPath G C) : p.verts = p.startVert :: p.verts.tail := by
  cases h : p.verts with
  | nil => exact absurd h p.ne_nil
  | cons a t => simp [startVert, h]

lemma vertSet_inter_C (p : OpenPath G C) : p.vertSet ∩ C = {p.startVert} := by
  ext v
  simp only [vertSet, List.mem_toFinset, mem_inter, mem_singleton]
  conv_lhs => rw [p.verts_cons_tail]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨rfl | htail, hvC⟩
    · rfl
    · exact absurd hvC (p.tail_not_mem v htail)
  · rintro rfl
    exact ⟨Or.inl rfl, p.startVert_mem_C⟩

lemma vertSet_sdiff_C (p : OpenPath G C) : p.vertSet \ C = p.verts.tail.toFinset := by
  ext v
  simp only [vertSet, List.mem_toFinset, mem_sdiff]
  conv_lhs => rw [p.verts_cons_tail]
  simp only [List.mem_cons]
  constructor
  · rintro ⟨rfl | htail, hvC⟩
    · exact absurd p.startVert_mem_C hvC
    · exact htail
  · intro htail
    exact ⟨Or.inr htail, p.tail_not_mem v htail⟩

/-- Trivial length-0 open path at a core vertex `c ∈ C`. -/
def singleton (c : V) (hc : c ∈ C) : OpenPath G C where
  verts := [c]
  nodup := List.nodup_singleton c
  chain := List.isChain_singleton c
  ne_nil := List.cons_ne_nil c []
  head_mem := hc
  tail_not_mem := by simp

omit [DecidableEq V] in
@[simp] lemma singleton_startVert (c : V) (hc : c ∈ C) :
    (singleton (G := G) c hc).startVert = c := rfl

omit [DecidableEq V] in
@[simp] lemma singleton_endVert (c : V) (hc : c ∈ C) :
    (singleton (G := G) c hc).endVert = c := rfl

@[simp] lemma singleton_vertSet (c : V) (hc : c ∈ C) :
    (singleton (G := G) c hc).vertSet = {c} := by
  simp [singleton, vertSet]

/-- Extend an open path by appending an exterior vertex `x ∉ C` adjacent to its current end. -/
def extend (p : OpenPath G C) (x : V) (hxC : x ∉ C) (hx : x ∉ p.vertSet)
    (hadj : G.Adj p.endVert x) : OpenPath G C where
  verts := p.verts ++ [x]
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_singleton x, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb hab
    exact hx (List.mem_toFinset.mpr ha)
  chain := by
    refine p.chain.append (List.isChain_singleton x) ?_
    intro u hu v hv
    rw [List.getLast?_eq_some_getLast p.ne_nil] at hu
    simp only [Option.mem_def, Option.some.injEq] at hu
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
    subst hu hv
    exact hadj
  ne_nil := by simp
  head_mem := by
    rw [List.head_append_of_ne_nil p.ne_nil]
    exact p.head_mem
  tail_not_mem := by
    intro v hv
    rw [List.tail_append_of_ne_nil p.ne_nil, List.mem_append, List.mem_singleton] at hv
    rcases hv with htail | rfl
    · exact p.tail_not_mem v htail
    · exact hxC

@[simp] lemma extend_startVert (p : OpenPath G C) (x : V) (hxC : x ∉ C) (hx : x ∉ p.vertSet)
    (hadj : G.Adj p.endVert x) :
    (p.extend x hxC hx hadj).startVert = p.startVert := by
  simp [extend, startVert, List.head_append_of_ne_nil p.ne_nil]

@[simp] lemma extend_endVert (p : OpenPath G C) (x : V) (hxC : x ∉ C) (hx : x ∉ p.vertSet)
    (hadj : G.Adj p.endVert x) :
    (p.extend x hxC hx hadj).endVert = x := by
  simp [extend, endVert]

@[simp] lemma extend_vertSet (p : OpenPath G C) (x : V) (hxC : x ∉ C) (hx : x ∉ p.vertSet)
    (hadj : G.Adj p.endVert x) :
    (p.extend x hxC hx hadj).vertSet = insert x p.vertSet := by
  ext v
  simp [extend, vertSet]

end OpenPath

/-- Join two vertex-disjoint open paths via an edge between their open ends. -/
def CorePath.joinOpen {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) : CorePath G C where
  verts := p.verts ++ q.verts.reverse
  nodup := by
    rw [List.nodup_append]
    refine ⟨p.nodup, List.nodup_reverse.mpr q.nodup, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [List.mem_reverse] at hb
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  chain := by
    refine p.chain.append (List.isChain_reverse.mpr (q.chain.imp fun _ _ h => h.symm)) ?_
    intro u hu v hv
    rw [List.getLast?_eq_some_getLast p.ne_nil] at hu
    have hqne : q.verts.reverse ≠ [] := List.reverse_ne_nil_iff.mpr q.ne_nil
    rw [List.head?_eq_some_head hqne] at hv
    simp only [Option.mem_def, Option.some.injEq] at hu hv
    subst hu hv
    rw [List.head_reverse]
    exact hadj
  two_le_length := by
    have hp : 1 ≤ p.verts.length := List.length_pos_of_ne_nil p.ne_nil
    have hq : 1 ≤ q.verts.length := List.length_pos_of_ne_nil q.ne_nil
    simp only [List.length_append, List.length_reverse]
    omega
  head_mem := by
    rw [List.head_append_of_ne_nil p.ne_nil]
    exact p.head_mem
  last_mem := by
    have hqne : q.verts.reverse ≠ [] := List.reverse_ne_nil_iff.mpr q.ne_nil
    rw [List.getLast_append_of_ne_nil _ hqne, List.getLast_reverse]
    exact q.head_mem
  internal_not_mem := by
    intro v hv
    have hdecomp : (p.verts ++ q.verts.reverse).tail.dropLast =
        p.verts.tail ++ q.verts.tail.reverse := by
      conv_lhs => rw [p.verts_cons_tail, q.verts_cons_tail]
      simp [List.reverse_cons]
    rw [hdecomp, List.mem_append, List.mem_reverse] at hv
    rcases hv with hp | hq
    · exact p.tail_not_mem v hp
    · exact q.tail_not_mem v hq

lemma CorePath.joinOpen_startVert {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) :
    (CorePath.joinOpen p q hdisj hadj).startVert = p.startVert := by
  simp [joinOpen, startVert, OpenPath.startVert, List.head_append_of_ne_nil p.ne_nil]

lemma CorePath.joinOpen_endVert {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) :
    (CorePath.joinOpen p q hdisj hadj).endVert = q.startVert := by
  have hqne : q.verts.reverse ≠ [] := List.reverse_ne_nil_iff.mpr q.ne_nil
  simp [joinOpen, endVert, OpenPath.startVert, List.getLast_append_of_ne_nil _ hqne,
    List.getLast_reverse]

lemma CorePath.joinOpen_vertSet {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) :
    (CorePath.joinOpen p q hdisj hadj).vertSet = p.vertSet ∪ q.vertSet := by
  ext v
  simp [joinOpen, vertSet, OpenPath.vertSet]

lemma CorePath.joinOpen_endpoints {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) :
    (CorePath.joinOpen p q hdisj hadj).endpoints = {p.startVert, q.startVert} := by
  simp [endpoints, joinOpen_startVert, joinOpen_endVert]

lemma CorePath.joinOpen_internalSet {G : SimpleGraph V} {C : Finset V}
    (p q : OpenPath G C) (hdisj : Disjoint p.vertSet q.vertSet)
    (hadj : G.Adj p.endVert q.endVert) :
    (CorePath.joinOpen p q hdisj hadj).internalSet = (p.vertSet \ C) ∪ (q.vertSet \ C) := by
  rw [← CorePath.vertSet_sdiff_C, joinOpen_vertSet, Finset.union_sdiff_distrib]

/-- Union of vertex sets of a list of `CorePath`s. -/
def pathListVerts {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) : Finset V :=
  L.foldr (fun p acc => p.vertSet ∪ acc) ∅

/-- Union of internal vertex sets of a list of `CorePath`s. -/
def pathListInternals {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) : Finset V :=
  L.foldr (fun p acc => p.internalSet ∪ acc) ∅

/-- Union of endpoint sets of a list of `CorePath`s. -/
def pathListEndpoints {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) : Finset V :=
  L.foldr (fun p acc => p.endpoints ∪ acc) ∅

@[simp] lemma pathListVerts_nil {G : SimpleGraph V} {C : Finset V} :
    pathListVerts (G := G) (C := C) [] = ∅ := rfl

@[simp] lemma pathListVerts_cons {G : SimpleGraph V} {C : Finset V}
    (p : CorePath G C) (L : List (CorePath G C)) :
    pathListVerts (p :: L) = p.vertSet ∪ pathListVerts L := rfl

@[simp] lemma pathListVerts_append {G : SimpleGraph V} {C : Finset V}
    (L₁ L₂ : List (CorePath G C)) :
    pathListVerts (L₁ ++ L₂) = pathListVerts L₁ ∪ pathListVerts L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih => simp [ih, Finset.union_assoc]

lemma mem_pathListVerts {G : SimpleGraph V} {C : Finset V} {L : List (CorePath G C)} {v : V} :
    v ∈ pathListVerts L ↔ ∃ p ∈ L, v ∈ p.vertSet := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]

@[simp] lemma pathListInternals_nil {G : SimpleGraph V} {C : Finset V} :
    pathListInternals (G := G) (C := C) [] = ∅ := rfl

@[simp] lemma pathListInternals_cons {G : SimpleGraph V} {C : Finset V}
    (p : CorePath G C) (L : List (CorePath G C)) :
    pathListInternals (p :: L) = p.internalSet ∪ pathListInternals L := rfl

@[simp] lemma pathListInternals_append {G : SimpleGraph V} {C : Finset V}
    (L₁ L₂ : List (CorePath G C)) :
    pathListInternals (L₁ ++ L₂) = pathListInternals L₁ ∪ pathListInternals L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih => simp [ih, Finset.union_assoc]

@[simp] lemma pathListEndpoints_nil {G : SimpleGraph V} {C : Finset V} :
    pathListEndpoints (G := G) (C := C) [] = ∅ := rfl

@[simp] lemma pathListEndpoints_cons {G : SimpleGraph V} {C : Finset V}
    (p : CorePath G C) (L : List (CorePath G C)) :
    pathListEndpoints (p :: L) = p.endpoints ∪ pathListEndpoints L := rfl

@[simp] lemma pathListEndpoints_append {G : SimpleGraph V} {C : Finset V}
    (L₁ L₂ : List (CorePath G C)) :
    pathListEndpoints (L₁ ++ L₂) = pathListEndpoints L₁ ∪ pathListEndpoints L₂ := by
  induction L₁ with
  | nil => simp
  | cons p L₁ ih => simp [ih, Finset.union_assoc]

lemma pathListVerts_inter_C {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) :
    pathListVerts L ∩ C = pathListEndpoints L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp [Finset.union_inter_distrib_right, p.vertSet_inter_C, ih]

lemma pathListVerts_sdiff_C {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) :
    pathListVerts L \ C = pathListInternals L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp [Finset.union_sdiff_distrib, p.vertSet_sdiff_C, ih]

lemma pathListEndpoints_sub_C {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) :
    pathListEndpoints L ⊆ C := by
  rw [← pathListVerts_inter_C]
  exact Finset.inter_subset_right

lemma pathListEndpoints_sub_verts {G : SimpleGraph V} {C : Finset V} (L : List (CorePath G C)) :
    pathListEndpoints L ⊆ pathListVerts L := by
  rw [← pathListVerts_inter_C]
  exact Finset.inter_subset_left

lemma pairwise_disj_append {G : SimpleGraph V} {C : Finset V}
    {L₁ L₂ : List (CorePath G C)}
    (h₁ : L₁.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (h₂ : L₂.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (h₁₂ : Disjoint (pathListVerts L₁) (pathListVerts L₂)) :
    (L₁ ++ L₂).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
  rw [List.pairwise_append]
  refine ⟨h₁, h₂, ?_⟩
  intro p hp q hq
  exact h₁₂.mono
    (fun v hv => mem_pathListVerts.mpr ⟨p, hp, hv⟩)
    (fun v hv => mem_pathListVerts.mpr ⟨q, hq, hv⟩)

end PathDefs

/-! ## Section 2: Arbitrary-Depth Binary-Tree `COVER_0`/`COVER_1` Parity-Toggle Lemma -/

section BinaryTreeCover

variable {V : Type*} [DecidableEq V]

/-- Rooted full binary tree whose leaves lie in the core `C` and whose internal nodes lie in `E`. -/
inductive ExtBinTree (V : Type*) where
  | leaf (c : V) : ExtBinTree V
  | node (x : V) (left right : ExtBinTree V) : ExtBinTree V

namespace ExtBinTree

def root : ExtBinTree V → V
  | leaf c => c
  | node x _ _ => x

def leftmostLeaf : ExtBinTree V → V
  | leaf c => c
  | node _ l _ => l.leftmostLeaf

def rightmostLeaf : ExtBinTree V → V
  | leaf c => c
  | node _ _ r => r.rightmostLeaf

def vertSet : ExtBinTree V → Finset V
  | leaf c => {c}
  | node x l r => insert x (l.vertSet ∪ r.vertSet)

def internalVerts : ExtBinTree V → Finset V
  | leaf _ => ∅
  | node x l r => insert x (l.internalVerts ∪ r.internalVerts)

def leafSet : ExtBinTree V → Finset V
  | leaf c => {c}
  | node _ l r => l.leafSet ∪ r.leafSet

/-- Validity of an embedded binary tree in `G` relative to core set `C`. -/
def Valid (G : SimpleGraph V) (C : Finset V) : ExtBinTree V → Prop
  | leaf c => c ∈ C
  | node x l r =>
      x ∉ C ∧ G.Adj x l.root ∧ G.Adj x r.root ∧
      x ∉ l.vertSet ∧ x ∉ r.vertSet ∧ Disjoint l.vertSet r.vertSet ∧
      l.Valid G C ∧ r.Valid G C

lemma root_mem_vertSet : ∀ T : ExtBinTree V, T.root ∈ T.vertSet
  | leaf c => by simp [root, vertSet]
  | node x l r => by simp [root, vertSet]

lemma leftmostLeaf_mem_leafSet : ∀ T : ExtBinTree V, T.leftmostLeaf ∈ T.leafSet
  | leaf c => by simp [leftmostLeaf, leafSet]
  | node _ l _ => Finset.mem_union_left _ l.leftmostLeaf_mem_leafSet

lemma rightmostLeaf_mem_leafSet : ∀ T : ExtBinTree V, T.rightmostLeaf ∈ T.leafSet
  | leaf c => by simp [rightmostLeaf, leafSet]
  | node _ _ r => Finset.mem_union_right _ r.rightmostLeaf_mem_leafSet

lemma leafSet_sub_vertSet : ∀ T : ExtBinTree V, T.leafSet ⊆ T.vertSet
  | leaf c => Subset.rfl
  | node x l r => by
    intro v hv
    simp only [leafSet, mem_union] at hv
    simp only [vertSet, mem_insert, mem_union]
    rcases hv with hl | hr
    · exact Or.inr (Or.inl (l.leafSet_sub_vertSet hl))
    · exact Or.inr (Or.inr (r.leafSet_sub_vertSet hr))

lemma internalVerts_sub_vertSet : ∀ T : ExtBinTree V, T.internalVerts ⊆ T.vertSet
  | leaf _ => empty_subset _
  | node x l r => by
    intro v hv
    simp only [internalVerts, mem_insert, mem_union] at hv
    simp only [vertSet, mem_insert, mem_union]
    rcases hv with rfl | hl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (l.internalVerts_sub_vertSet hl))
    · exact Or.inr (Or.inr (r.internalVerts_sub_vertSet hr))

lemma leafSet_sub_C {G : SimpleGraph V} {C : Finset V} :
    ∀ {T : ExtBinTree V}, T.Valid G C → T.leafSet ⊆ C
  | leaf _, h => Finset.singleton_subset_iff.mpr h
  | node _ _ _, h => Finset.union_subset (leafSet_sub_C h.2.2.2.2.2.2.1)
      (leafSet_sub_C h.2.2.2.2.2.2.2)

lemma internalVerts_disj_C {G : SimpleGraph V} {C : Finset V} :
    ∀ {T : ExtBinTree V}, T.Valid G C → Disjoint T.internalVerts C
  | leaf _, _ => Finset.disjoint_empty_left C
  | node x l r, h => by
    rw [internalVerts, Finset.disjoint_insert_left]
    exact ⟨h.1, Finset.disjoint_union_left.mpr
      ⟨internalVerts_disj_C h.2.2.2.2.2.2.1, internalVerts_disj_C h.2.2.2.2.2.2.2⟩⟩

lemma vertSet_eq_leaf_union_internal :
    ∀ T : ExtBinTree V, T.vertSet = T.leafSet ∪ T.internalVerts
  | leaf c => by simp [vertSet, leafSet, internalVerts]
  | node x l r => by
    simp only [vertSet, leafSet, internalVerts, l.vertSet_eq_leaf_union_internal,
      r.vertSet_eq_leaf_union_internal]
    ext v; simp; tauto

lemma vertSet_sdiff_C {G : SimpleGraph V} {C : Finset V} {T : ExtBinTree V} (hT : T.Valid G C) :
    T.vertSet \ C = T.internalVerts := by
  rw [T.vertSet_eq_leaf_union_internal, Finset.union_sdiff_distrib,
    Finset.sdiff_eq_empty_iff_subset.mpr (leafSet_sub_C hT), Finset.empty_union,
    (internalVerts_disj_C hT).sdiff_eq_left]

lemma vertSet_inter_C {G : SimpleGraph V} {C : Finset V} {T : ExtBinTree V} (hT : T.Valid G C) :
    T.vertSet ∩ C = T.leafSet := by
  rw [T.vertSet_eq_leaf_union_internal, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr (leafSet_sub_C hT),
    Finset.disjoint_iff_inter_eq_empty.mp (internalVerts_disj_C hT),
    Finset.union_empty]

end ExtBinTree

private lemma symmDiff_union_left_of_disjoint {α : Type*} [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) :
    symmDiff (A ∪ B) (A ∪ C) = symmDiff B C := by
  ext v
  simp only [Finset.mem_symmDiff, mem_union]
  have h1 : v ∈ A → v ∉ B := fun ha hb => Finset.disjoint_left.mp hAB ha hb
  have h2 : v ∈ A → v ∉ C := fun ha hc => Finset.disjoint_left.mp hAC ha hc
  tauto

/-- Bundled `COVER_0` and `COVER_1` data and invariants for a valid binary tree `T`. -/
structure TreeCoverData (G : SimpleGraph V) (C : Finset V) (T : ExtBinTree V) where
  paths0 : List (CorePath G C)
  paths1 : List (CorePath G C)
  open1 : OpenPath G C
  open1_start : open1.startVert = T.leftmostLeaf
  open1_end : open1.endVert = T.root
  disj0 : paths0.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  disj1 : paths1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  disj1_open : Disjoint (pathListVerts paths1) open1.vertSet
  verts0_sub : pathListVerts paths0 ⊆ T.vertSet
  verts1_sub : pathListVerts paths1 ∪ open1.vertSet ⊆ T.vertSet
  internal0_eq : pathListInternals paths0 = T.internalVerts
  internal1_eq : pathListInternals paths1 ∪ (open1.vertSet \ C) = T.internalVerts
  symmDiff_eq : symmDiff (pathListEndpoints paths0)
      (insert open1.startVert (pathListEndpoints paths1)) = {T.rightmostLeaf}

/-- Recursive construction of `COVER_0` and `COVER_1` with all structural invariants. -/
def buildTreeCover (G : SimpleGraph V) (C : Finset V) :
    (T : ExtBinTree V) → T.Valid G C → TreeCoverData G C T
  | .leaf c, hc =>
    { paths0 := []
      paths1 := []
      open1 := OpenPath.singleton c hc
      open1_start := rfl
      open1_end := rfl
      disj0 := List.Pairwise.nil
      disj1 := List.Pairwise.nil
      disj1_open := Finset.disjoint_empty_left _
      verts0_sub := empty_subset _
      verts1_sub := by
        simp [OpenPath.singleton, OpenPath.vertSet, ExtBinTree.vertSet]
      internal0_eq := rfl
      internal1_eq := by
        have hc' : c ∈ C := hc
        simp [OpenPath.singleton, OpenPath.vertSet, ExtBinTree.internalVerts, hc']
      symmDiff_eq := by
        simp [OpenPath.singleton, OpenPath.startVert, ExtBinTree.rightmostLeaf] }
  | .node x l r, h =>
    let ⟨hxC, hadjL, hadjR, hxL, hxR, hdisjLR, hl, hr⟩ := h
    let dl := buildTreeCover G C l hl
    let dr := buildTreeCover G C r hr
    let hx_not_openL : x ∉ dl.open1.vertSet :=
      fun hmem => hxL (dl.verts1_sub (Finset.mem_union_right _ hmem))
    let extOpenL : OpenPath G C :=
      dl.open1.extend x hxC hx_not_openL (by rw [dl.open1_end]; exact hadjL.symm)
    let hdisj_extL_openR : Disjoint extOpenL.vertSet dr.open1.vertSet := by
      rw [OpenPath.extend_vertSet, Finset.disjoint_insert_left]
      exact ⟨fun hmem => hxR (dr.verts1_sub (Finset.mem_union_right _ hmem)),
        hdisjLR.mono
          (Finset.subset_union_right.trans dl.verts1_sub)
          (Finset.subset_union_right.trans dr.verts1_sub)⟩
    let joinedPath : CorePath G C :=
      CorePath.joinOpen extOpenL dr.open1 hdisj_extL_openR
        (by rw [OpenPath.extend_endVert, dr.open1_end]; exact hadjR)
    let hdisj_p1L_p1R : Disjoint (pathListVerts dl.paths1) (pathListVerts dr.paths1) :=
      hdisjLR.mono (Finset.subset_union_left.trans dl.verts1_sub)
        (Finset.subset_union_left.trans dr.verts1_sub)
    let hdisj_p1L_p0R : Disjoint (pathListVerts dl.paths1) (pathListVerts dr.paths0) :=
      hdisjLR.mono (Finset.subset_union_left.trans dl.verts1_sub) dr.verts0_sub
    let hdisj_joined : Disjoint (pathListVerts (dl.paths1 ++ dr.paths1)) joinedPath.vertSet := by
      rw [pathListVerts_append, CorePath.joinOpen_vertSet, OpenPath.extend_vertSet]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨fun hmem => hxL (dl.verts1_sub (Finset.mem_union_left _ hmem)), dl.disj1_open⟩
        · exact hdisjLR.mono (Finset.subset_union_left.trans dl.verts1_sub)
            (Finset.subset_union_right.trans dr.verts1_sub)
      · refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨fun hmem => hxR (dr.verts1_sub (Finset.mem_union_left _ hmem)),
            hdisjLR.symm.mono (Finset.subset_union_left.trans dr.verts1_sub)
              (Finset.subset_union_right.trans dl.verts1_sub)⟩
        · exact dr.disj1_open
    { paths0 := dl.paths1 ++ dr.paths1 ++ [joinedPath]
      paths1 := dl.paths1 ++ dr.paths0
      open1 := extOpenL
      open1_start := by simp [extOpenL, dl.open1_start, ExtBinTree.leftmostLeaf]
      open1_end := by simp [extOpenL, ExtBinTree.root]
      disj0 := pairwise_disj_append (pairwise_disj_append dl.disj1 dr.disj1 hdisj_p1L_p1R)
        (List.pairwise_singleton _ _) (by simpa using hdisj_joined)
      disj1 := pairwise_disj_append dl.disj1 dr.disj0 hdisj_p1L_p0R
      disj1_open := by
        rw [pathListVerts_append, OpenPath.extend_vertSet]
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨fun hmem => hxL (dl.verts1_sub (Finset.mem_union_left _ hmem)), dl.disj1_open⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨fun hmem => hxR (dr.verts0_sub hmem),
            hdisjLR.symm.mono dr.verts0_sub (Finset.subset_union_right.trans dl.verts1_sub)⟩
      verts0_sub := by
        intro v hv
        simp only [pathListVerts_append, pathListVerts_cons, pathListVerts_nil,
          Finset.union_empty, joinedPath, CorePath.joinOpen_vertSet, extOpenL,
          OpenPath.extend_vertSet, mem_union, mem_insert] at hv
        simp only [ExtBinTree.vertSet, mem_insert, mem_union]
        rcases hv with (h1 | h2) | (rfl | h3) | h4
        · exact Or.inr (Or.inl (dl.verts1_sub (Finset.mem_union_left _ h1)))
        · exact Or.inr (Or.inr (dr.verts1_sub (Finset.mem_union_left _ h2)))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (dl.verts1_sub (Finset.mem_union_right _ h3)))
        · exact Or.inr (Or.inr (dr.verts1_sub (Finset.mem_union_right _ h4)))
      verts1_sub := by
        intro v hv
        simp only [pathListVerts_append, extOpenL, OpenPath.extend_vertSet,
          mem_union, mem_insert] at hv
        simp only [ExtBinTree.vertSet, mem_insert, mem_union]
        rcases hv with (h1 | h2) | (rfl | h3)
        · exact Or.inr (Or.inl (dl.verts1_sub (Finset.mem_union_left _ h1)))
        · exact Or.inr (Or.inr (dr.verts0_sub h2))
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (dl.verts1_sub (Finset.mem_union_right _ h3)))
      internal0_eq := by
        simp only [pathListInternals_append, pathListInternals_cons, pathListInternals_nil,
          Finset.union_empty, joinedPath, CorePath.joinOpen_internalSet, extOpenL,
          OpenPath.extend_vertSet, Finset.insert_sdiff_of_notMem _ hxC, ExtBinTree.internalVerts]
        rw [← dl.internal1_eq, ← dr.internal1_eq]
        ext v; simp; tauto
      internal1_eq := by
        simp only [pathListInternals_append, extOpenL, OpenPath.extend_vertSet,
          Finset.insert_sdiff_of_notMem _ hxC, ExtBinTree.internalVerts]
        rw [← dl.internal1_eq, ← dr.internal0_eq]
        ext v; simp; tauto
      symmDiff_eq := by
        have hE0 : pathListEndpoints (dl.paths1 ++ dr.paths1 ++ [joinedPath]) =
            insert dl.open1.startVert (pathListEndpoints dl.paths1) ∪
            insert dr.open1.startVert (pathListEndpoints dr.paths1) := by
          simp only [pathListEndpoints_append, pathListEndpoints_cons, pathListEndpoints_nil,
            Finset.union_empty, joinedPath, CorePath.joinOpen_endpoints, extOpenL,
            OpenPath.extend_startVert]
          ext v; simp; tauto
        have hE1 : insert extOpenL.startVert (pathListEndpoints (dl.paths1 ++ dr.paths0)) =
            insert dl.open1.startVert (pathListEndpoints dl.paths1) ∪
            pathListEndpoints dr.paths0 := by
          simp only [extOpenL, OpenPath.extend_startVert, pathListEndpoints_append]
          ext v; simp
        rw [hE0, hE1]
        have hsubL : insert dl.open1.startVert (pathListEndpoints dl.paths1) ⊆ l.vertSet := by
          intro v hv
          simp only [mem_insert] at hv
          rcases hv with rfl | hv
          · exact dl.verts1_sub (Finset.mem_union_right _ dl.open1.startVert_mem_vertSet)
          · exact dl.verts1_sub (Finset.mem_union_left _ (pathListEndpoints_sub_verts _ hv))
        have hsubR1 : insert dr.open1.startVert (pathListEndpoints dr.paths1) ⊆ r.vertSet := by
          intro v hv
          simp only [mem_insert] at hv
          rcases hv with rfl | hv
          · exact dr.verts1_sub (Finset.mem_union_right _ dr.open1.startVert_mem_vertSet)
          · exact dr.verts1_sub (Finset.mem_union_left _ (pathListEndpoints_sub_verts _ hv))
        have hsubR0 : pathListEndpoints dr.paths0 ⊆ r.vertSet :=
          (pathListEndpoints_sub_verts _).trans dr.verts0_sub
        rw [symmDiff_union_left_of_disjoint (hdisjLR.mono hsubL hsubR1) (hdisjLR.mono hsubL hsubR0),
          symmDiff_comm, dr.symmDiff_eq]
        rfl }

/-- `COVER_0(T)`: pairwise vertex-disjoint closed core-to-core paths covering `T.internalVerts`. -/
def cover0 {G : SimpleGraph V} {C : Finset V} (T : ExtBinTree V) (hT : T.Valid G C) :
    List (CorePath G C) :=
  (buildTreeCover G C T hT).paths0

/-- `COVER_1(T)`: closed core-to-core paths plus one open path from `T.leftmostLeaf` to `T.root`. -/
def cover1 {G : SimpleGraph V} {C : Finset V} (T : ExtBinTree V) (hT : T.Valid G C) :
    List (CorePath G C) × OpenPath G C :=
  ((buildTreeCover G C T hT).paths1, (buildTreeCover G C T hT).open1)

/-- Core endpoints used by `COVER_0(T)`. -/
def endpoints0 {G : SimpleGraph V} {C : Finset V} (T : ExtBinTree V) (hT : T.Valid G C) :
    Finset V :=
  pathListEndpoints (cover0 T hT)

/-- Core endpoints used by `COVER_1(T)` (including the leaf endpoint of its open path). -/
def endpoints1 {G : SimpleGraph V} {C : Finset V} (T : ExtBinTree V) (hT : T.Valid G C) :
    Finset V :=
  insert (cover1 T hT).2.startVert (pathListEndpoints (cover1 T hT).1)

/-- Exact arbitrary-depth binary-tree parity-toggle identity:
`symmDiff (endpoints0 T) (endpoints1 T) = {T.rightmostLeaf}`. -/
theorem cover0_symmDiff_cover1 {G : SimpleGraph V} {C : Finset V}
    (T : ExtBinTree V) (hT : T.Valid G C) :
    symmDiff (endpoints0 T hT) (endpoints1 T hT) = {T.rightmostLeaf} :=
  (buildTreeCover G C T hT).symmDiff_eq

end BinaryTreeCover

/-! ## Section 3: Alternating-Comb Arbitrary-Length Parity-Toggle Gadget -/

section AlternatingCombGadget

variable {V : Type*} [DecidableEq V]

private structure PairAdjResult (G : SimpleGraph V) (C : Finset V)
    (L : List (OpenPath G C)) where
  paths : List (CorePath G C)
  disj : paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  verts_eq : pathListVerts paths = L.foldr (fun q acc => q.vertSet ∪ acc) ∅
  endpoints_eq : pathListEndpoints paths = (L.map OpenPath.startVert).toFinset

private def pairAdjacent {G : SimpleGraph V} {C : Finset V} :
    (L : List (OpenPath G C)) →
    Even L.length →
    L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) →
    (L.map OpenPath.endVert).IsChain G.Adj →
    PairAdjResult G C L
  | [], _, _, _ =>
    { paths := []
      disj := List.Pairwise.nil
      verts_eq := rfl
      endpoints_eq := by simp }
  | [_], heven, _, _ =>
    False.elim (by simp at heven)
  | p :: q :: rest, heven, hpw, hch =>
    let ⟨hp_rest, hq_rest, hrest_pw⟩ :
        (Disjoint p.vertSet q.vertSet ∧ ∀ r ∈ rest, Disjoint p.vertSet r.vertSet) ∧
        (∀ r ∈ rest, Disjoint q.vertSet r.vertSet) ∧
        rest.Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := by
      rw [List.pairwise_cons, List.pairwise_cons] at hpw
      exact ⟨⟨hpw.1 q (by simp), fun r hr => hpw.1 r (by simp [hr])⟩, hpw.2.1, hpw.2.2⟩
    let hadj_pq : G.Adj p.endVert q.endVert := by
      simp only [List.map_cons, List.isChain_cons_cons] at hch
      exact hch.1
    let hch_rest : (rest.map OpenPath.endVert).IsChain G.Adj := by
      simp only [List.map_cons] at hch
      exact hch.tail.tail
    let heven_rest : Even rest.length := by
      simp only [List.length_cons] at heven
      rcases heven with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    let recRes := pairAdjacent rest heven_rest hrest_pw hch_rest
    let pq : CorePath G C := CorePath.joinOpen p q hp_rest.1 hadj_pq
    let hdisj_pq_rec : Disjoint pq.vertSet (pathListVerts recRes.paths) := by
      rw [CorePath.joinOpen_vertSet, recRes.verts_eq]
      have hfold : ∀ (M : List (OpenPath G C)) (x : OpenPath G C),
          (∀ r ∈ M, Disjoint x.vertSet r.vertSet) →
          Disjoint x.vertSet (M.foldr (fun r acc => r.vertSet ∪ acc) ∅) := by
        intro M x hx
        induction M with
        | nil => simp
        | cons a M ih =>
          simp only [List.foldr_cons]
          exact Finset.disjoint_union_right.mpr
            ⟨hx a (by simp), ih (fun r hr => hx r (by simp [hr]))⟩
      exact Finset.disjoint_union_left.mpr ⟨hfold rest p hp_rest.2, hfold rest q hq_rest⟩
    { paths := pq :: recRes.paths
      disj := by
        rw [List.pairwise_cons]
        exact ⟨fun r hr => hdisj_pq_rec.mono_right (fun v hv => mem_pathListVerts.mpr ⟨r, hr, hv⟩),
          recRes.disj⟩
      verts_eq := by
        simp only [pathListVerts_cons, pq, CorePath.joinOpen_vertSet, recRes.verts_eq,
          List.foldr_cons, Finset.union_assoc]
      endpoints_eq := by
        simp only [pathListEndpoints_cons, pq, CorePath.joinOpen_endpoints, recRes.endpoints_eq,
          List.map_cons, List.toFinset_cons]
        ext v; simp }

/-- Bundled OFF and ON collections for the alternating-comb gadget on a core-to-core path `P`. -/
structure CombGadgetData (G : SimpleGraph V) (C : Finset V) (P : CorePath G C)
    (T : V → ExtBinTree V) where
  off : List (CorePath G C)
  on : List (CorePath G C)
  disj_off : off.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  disj_on : on.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)
  verts_off_sub : pathListVerts off ⊆
      P.vertSet ∪ P.internalSet.biUnion (fun v => (T v).vertSet)
  verts_on_sub : pathListVerts on ⊆
      P.vertSet ∪ P.internalSet.biUnion (fun v => (T v).vertSet)
  internal_off_eq : pathListInternals off =
      P.internalSet ∪ P.internalSet.biUnion (fun v => (T v).internalVerts)
  internal_on_eq : pathListInternals on =
      P.internalSet ∪ P.internalSet.biUnion (fun v => (T v).internalVerts)
  symmDiff_eq : symmDiff (pathListEndpoints off) (pathListEndpoints on) = P.endpoints

private def buildCombLists {G : SimpleGraph V} {C : Finset V}
    (T : V → ExtBinTree V) :
    (xs : List V) →
    (∀ v ∈ xs, v ∉ C) →
    (∀ v ∈ xs, (T v).Valid G C) →
    (∀ v ∈ xs, G.Adj v (T v).root) →
    (∀ v ∈ xs, v ∉ (T v).vertSet) →
    List (CorePath G C) × List (OpenPath G C)
  | [], _, _, _, _ => ([], [])
  | v :: xs, hvC, hval, hadj, hnotmem =>
    let dv := buildTreeCover G C (T v) (hval v (by simp))
    let hv_not_open : v ∉ dv.open1.vertSet :=
      fun hm => hnotmem v (by simp) (dv.verts1_sub (Finset.mem_union_right _ hm))
    let qv : OpenPath G C :=
      dv.open1.extend v (hvC v (by simp)) hv_not_open
        (by rw [dv.open1_end]; exact (hadj v (by simp)).symm)
    let recRes := buildCombLists T xs
      (fun u hu => hvC u (by simp [hu]))
      (fun u hu => hval u (by simp [hu]))
      (fun u hu => hadj u (by simp [hu]))
      (fun u hu => hnotmem u (by simp [hu]))
    (dv.paths1 ++ recRes.1, qv :: recRes.2)

private lemma buildCombLists_open_endVert {G : SimpleGraph V} {C : Finset V}
    (T : V → ExtBinTree V) (xs : List V)
    (hvC : ∀ v ∈ xs, v ∉ C) (hval : ∀ v ∈ xs, (T v).Valid G C)
    (hadj : ∀ v ∈ xs, G.Adj v (T v).root) (hnotmem : ∀ v ∈ xs, v ∉ (T v).vertSet) :
    (buildCombLists T xs hvC hval hadj hnotmem).2.map OpenPath.endVert = xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    simp only [buildCombLists, List.map_cons, OpenPath.extend_endVert, ih]

private lemma buildCombLists_open_length {G : SimpleGraph V} {C : Finset V}
    (T : V → ExtBinTree V) (xs : List V)
    (hvC : ∀ v ∈ xs, v ∉ C) (hval : ∀ v ∈ xs, (T v).Valid G C)
    (hadj : ∀ v ∈ xs, G.Adj v (T v).root) (hnotmem : ∀ v ∈ xs, v ∉ (T v).vertSet) :
    (buildCombLists T xs hvC hval hadj hnotmem).2.length = xs.length := by
  have := congrArg List.length (buildCombLists_open_endVert T xs hvC hval hadj hnotmem)
  simpa using this

private lemma buildCombLists_props {G : SimpleGraph V} {C : Finset V}
    (T : V → ExtBinTree V) (xs : List V)
    (hnd : xs.Nodup)
    (hvC : ∀ v ∈ xs, v ∉ C) (hval : ∀ v ∈ xs, (T v).Valid G C)
    (hadj : ∀ v ∈ xs, G.Adj v (T v).root)
    (hdisj_xs : ∀ v ∈ xs, Disjoint xs.toFinset (T v).vertSet)
    (hpw : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → Disjoint (T u).vertSet (T v).vertSet) :
    let hnotmem : ∀ v ∈ xs, v ∉ (T v).vertSet :=
      fun v hv => Finset.disjoint_left.mp (hdisj_xs v hv) (List.mem_toFinset.mpr hv)
    let res := buildCombLists T xs hvC hval hadj hnotmem
    res.1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
    res.2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
    Disjoint (pathListVerts res.1) (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) ∧
    pathListVerts res.1 ⊆ xs.toFinset.biUnion (fun v => (T v).vertSet) ∧
    res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅ ⊆
      xs.toFinset ∪ xs.toFinset.biUnion (fun v => (T v).vertSet) ∧
    (pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) \ C =
      xs.toFinset ∪ xs.toFinset.biUnion (fun v => (T v).internalVerts) := by
  induction xs with
  | nil =>
    dsimp only [buildCombLists]
    refine ⟨List.Pairwise.nil, List.Pairwise.nil, Finset.disjoint_empty_left _, ?_, ?_, ?_⟩ <;> simp
  | cons v xs ih =>
    have hnd_v : v ∉ xs := (List.nodup_cons.mp hnd).1
    have hnd_xs : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hdisj_xs' : ∀ u ∈ xs, Disjoint xs.toFinset (T u).vertSet := fun u hu =>
      (hdisj_xs u (by simp [hu])).mono_left (by intro w hw; simp_all)
    have hpw' : ∀ u ∈ xs, ∀ w ∈ xs, u ≠ w → Disjoint (T u).vertSet (T w).vertSet :=
      fun u hu w hw hne => hpw u (by simp [hu]) w (by simp [hw]) hne
    have hih := ih hnd_xs (fun u hu => hvC u (by simp [hu]))
      (fun u hu => hval u (by simp [hu])) (fun u hu => hadj u (by simp [hu])) hdisj_xs' hpw'
    rcases hih with ⟨ih_d1, ih_d2, ih_d12, ih_sub1, ih_sub2, ih_sdiff⟩
    dsimp only [buildCombLists] at ih_d1 ih_d2 ih_d12 ih_sub1 ih_sub2 ih_sdiff ⊢
    set dv := buildTreeCover G C (T v) (hval v (by simp))
    set res := buildCombLists T xs
      (fun u hu => hvC u (by simp [hu]))
      (fun u hu => hval u (by simp [hu]))
      (fun u hu => hadj u (by simp [hu]))
      (fun u hu => Finset.disjoint_left.mp (hdisj_xs' u hu) (List.mem_toFinset.mpr hu))
    have hTv_disj_xs : Disjoint (T v).vertSet xs.toFinset :=
      (hdisj_xs v (by simp)).symm.mono_right (by intro w hw; simp_all)
    have hTv_disj_biU : Disjoint (T v).vertSet (xs.toFinset.biUnion (fun u => (T u).vertSet)) := by
      rw [Finset.disjoint_biUnion_right]
      intro u hu
      have hu' : u ∈ xs := List.mem_toFinset.mp hu
      exact hpw v (by simp) u (by simp [hu']) (fun heq => hnd_v (heq ▸ hu'))
    have hTv_disj_all : Disjoint (T v).vertSet
        (xs.toFinset ∪ xs.toFinset.biUnion (fun u => (T u).vertSet)) :=
      Finset.disjoint_union_right.mpr ⟨hTv_disj_xs, hTv_disj_biU⟩
    have hv_not_biU : v ∉ xs.toFinset.biUnion (fun u => (T u).vertSet) := by
      simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
      intro u hu hmem
      exact Finset.disjoint_left.mp (hdisj_xs u (by simp [hu])) (by simp) hmem
    have hdisj_p1v_res1 : Disjoint (pathListVerts dv.paths1) (pathListVerts res.1) :=
      hTv_disj_biU.mono (Finset.subset_union_left.trans dv.verts1_sub) ih_sub1
    have hdisj_p1v_res2 : Disjoint (pathListVerts dv.paths1)
        (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) :=
      hTv_disj_all.mono (Finset.subset_union_left.trans dv.verts1_sub) ih_sub2
    have hdisj_qv_res2 : Disjoint (insert v dv.open1.vertSet)
        (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) := by
      rw [Finset.disjoint_insert_left]
      refine ⟨fun hm => ?_, hTv_disj_all.mono (Finset.subset_union_right.trans dv.verts1_sub) ih_sub2⟩
      rcases Finset.mem_union.mp (ih_sub2 hm) with h1 | h2
      · exact hnd_v (List.mem_toFinset.mp h1)
      · exact hv_not_biU h2
    have hdisj_qv_res1 : Disjoint (insert v dv.open1.vertSet) (pathListVerts res.1) := by
      rw [Finset.disjoint_insert_left]
      exact ⟨fun hm => hv_not_biU (ih_sub1 hm),
        hTv_disj_biU.mono (Finset.subset_union_right.trans dv.verts1_sub) ih_sub1⟩
    have hdisj_p1v_qv : Disjoint (pathListVerts dv.paths1) (insert v dv.open1.vertSet) := by
      rw [Finset.disjoint_insert_right]
      exact ⟨fun hm => Finset.disjoint_left.mp (hdisj_xs v (by simp)) (by simp)
          (dv.verts1_sub (Finset.mem_union_left _ hm)), dv.disj1_open⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact pairwise_disj_append dv.disj1 ih_d1 hdisj_p1v_res1
    · rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, ih_d2⟩
      rw [OpenPath.extend_vertSet]
      refine hdisj_qv_res2.mono_right ?_
      generalize hM : res.2 = M at hq ⊢
      clear * - hq
      induction M with
      | nil => cases hq
      | cons a m ihm =>
        simp only [List.mem_cons] at hq
        simp only [List.foldr_cons]
        rcases hq with rfl | hq
        · exact Finset.subset_union_left
        · exact (ihm hq).trans Finset.subset_union_right
    · simp only [pathListVerts_append, List.foldr_cons, OpenPath.extend_vertSet]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hdisj_p1v_qv, hdisj_p1v_res2⟩,
        Finset.disjoint_union_right.mpr ⟨hdisj_qv_res1.symm, ih_d12⟩⟩
    · intro w hw
      simp only [pathListVerts_append, mem_union] at hw
      simp only [List.toFinset_cons, Finset.biUnion_insert, mem_union]
      rcases hw with h1 | h2
      · exact Or.inl (dv.verts1_sub (Finset.mem_union_left _ h1))
      · exact Or.inr (ih_sub1 h2)
    · intro w hw
      simp only [List.foldr_cons, OpenPath.extend_vertSet, mem_union, mem_insert] at hw
      simp only [List.toFinset_cons, Finset.biUnion_insert, mem_union, mem_insert]
      rcases hw with (rfl | h1) | h2
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl (dv.verts1_sub (Finset.mem_union_right _ h1)))
      · rcases Finset.mem_union.mp (ih_sub2 h2) with ha | hb
        · exact Or.inl (Or.inr ha)
        · exact Or.inr (Or.inr hb)
    · simp only [pathListVerts_append, List.foldr_cons, OpenPath.extend_vertSet,
        List.toFinset_cons, Finset.biUnion_insert]
      have hv_notC : v ∉ C := hvC v (by simp)
      have hdv_sdiff : (pathListVerts dv.paths1 ∪ insert v dv.open1.vertSet) \ C =
          insert v (T v).internalVerts := by
        rw [Finset.union_sdiff_distrib, Finset.insert_sdiff_of_notMem _ hv_notC,
          pathListVerts_sdiff_C, Finset.union_insert, dv.internal1_eq]
      calc
        ((pathListVerts dv.paths1 ∪ pathListVerts res.1) ∪
            (insert v dv.open1.vertSet ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅)) \ C
          = ((pathListVerts dv.paths1 ∪ insert v dv.open1.vertSet) \ C) ∪
              ((pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) \ C) := by
            ext w; simp; tauto
        _ = insert v (T v).internalVerts ∪
              (xs.toFinset ∪ xs.toFinset.biUnion (fun u => (T u).internalVerts)) := by
            rw [hdv_sdiff, ih_sdiff]
        _ = insert v xs.toFinset ∪
              ((T v).internalVerts ∪ xs.toFinset.biUnion (fun u => (T u).internalVerts)) := by
            ext w; simp; tauto

/-- Construct the OFF and ON path collections of the alternating-comb gadget for any `P : CorePath G C`
and pairwise vertex-disjoint binary trees `T v` (`v ∈ P.verts.tail.dropLast`). -/
def buildCombGadget {G : SimpleGraph V} {C : Finset V}
    (P : CorePath G C) (T : V → ExtBinTree V)
    (hT_valid : ∀ v ∈ P.verts.tail.dropLast, (T v).Valid G C)
    (hT_adj : ∀ v ∈ P.verts.tail.dropLast, G.Adj v (T v).root)
    (hT_disj_P : ∀ v ∈ P.verts.tail.dropLast, Disjoint P.vertSet (T v).vertSet)
    (hT_pw : ∀ u ∈ P.verts.tail.dropLast, ∀ v ∈ P.verts.tail.dropLast,
      u ≠ v → Disjoint (T u).vertSet (T v).vertSet) :
    CombGadgetData G C P T := by
  let mid := P.verts.tail.dropLast
  have hmid_nd : mid.Nodup := by
    have h := P.nodup
    rw [P.verts_decomp] at h
    exact (List.nodup_append.mp (List.nodup_cons.mp h).2).1
  have hmid_notC : ∀ v ∈ mid, v ∉ C := P.internal_not_mem
  have hmid_disj : ∀ v ∈ mid, Disjoint mid.toFinset (T v).vertSet := fun v hv =>
    (hT_disj_P v hv).mono_left P.internalSet_sub_vertSet
  have hnotmem : ∀ v ∈ mid, v ∉ (T v).vertSet := fun v hv =>
    Finset.disjoint_left.mp (hmid_disj v hv) (List.mem_toFinset.mpr hv)
  let res := buildCombLists T mid hmid_notC hT_valid hT_adj hnotmem
  have ⟨hres_d1, hres_d2, hres_d12, hres_sub1, hres_sub2, hres_sdiff⟩ :=
    buildCombLists_props T mid hmid_nd hmid_notC hT_valid hT_adj hmid_disj hT_pw
  let q0 : OpenPath G C := OpenPath.singleton P.startVert P.startVert_mem_C
  let ql : OpenPath G C := OpenPath.singleton P.endVert P.endVert_mem_C
  have hstart_not_mid : P.startVert ∉ mid.toFinset := by
    intro hm
    exact hmid_notC P.startVert (List.mem_toFinset.mp hm) P.startVert_mem_C
  have hend_not_mid : P.endVert ∉ mid.toFinset := by
    intro hm
    exact hmid_notC P.endVert (List.mem_toFinset.mp hm) P.endVert_mem_C
  have hstart_not_biU : P.startVert ∉ mid.toFinset.biUnion (fun v => (T v).vertSet) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
    intro v hv hm
    exact Finset.disjoint_left.mp (hT_disj_P v hv)
      (P.endpoints_sub_vertSet (by simp [CorePath.endpoints])) hm
  have hend_not_biU : P.endVert ∉ mid.toFinset.biUnion (fun v => (T v).vertSet) := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and]
    intro v hv hm
    exact Finset.disjoint_left.mp (hT_disj_P v hv)
      (P.endpoints_sub_vertSet (by simp [CorePath.endpoints])) hm
  have hdisj_q0_res2 : Disjoint q0.vertSet (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) := by
    rw [OpenPath.singleton_vertSet, Finset.disjoint_singleton_left]
    intro hm
    rcases Finset.mem_union.mp (hres_sub2 hm) with h1 | h2
    · exact hstart_not_mid h1
    · exact hstart_not_biU h2
  have hdisj_ql_res2 : Disjoint ql.vertSet (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) := by
    rw [OpenPath.singleton_vertSet, Finset.disjoint_singleton_left]
    intro hm
    rcases Finset.mem_union.mp (hres_sub2 hm) with h1 | h2
    · exact hend_not_mid h1
    · exact hend_not_biU h2
  have hdisj_q0_res1 : Disjoint q0.vertSet (pathListVerts res.1) := by
    rw [OpenPath.singleton_vertSet, Finset.disjoint_singleton_left]
    exact fun hm => hstart_not_biU (hres_sub1 hm)
  have hdisj_ql_res1 : Disjoint ql.vertSet (pathListVerts res.1) := by
    rw [OpenPath.singleton_vertSet, Finset.disjoint_singleton_left]
    exact fun hm => hend_not_biU (hres_sub1 hm)
  have hdisj_q0_ql : Disjoint q0.vertSet ql.vertSet := by
    simp [q0, ql, P.start_ne_end]
  have hmem_fold : ∀ {L : List (OpenPath G C)} {q : OpenPath G C},
      q ∈ L → q.vertSet ⊆ L.foldr (fun r acc => r.vertSet ∪ acc) ∅ := by
    intro L q hq
    induction L with
    | nil => cases hq
    | cons a L ih =>
      simp only [List.mem_cons] at hq
      simp only [List.foldr_cons]
      rcases hq with rfl | hq
      · exact Finset.subset_union_left
      · exact (ih hq).trans Finset.subset_union_right
  have hpw_full : (q0 :: (res.2 ++ [ql])).Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := by
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro q hq
      rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hdisj_q0_res2.mono_right (hmem_fold hq)
      · exact hdisj_q0_ql
    · rw [List.pairwise_append]
      refine ⟨hres_d2, List.pairwise_singleton _ _, ?_⟩
      intro q hq r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact (hdisj_ql_res2.mono_right (hmem_fold hq)).symm
  have hch_full : ((q0 :: (res.2 ++ [ql])).map OpenPath.endVert).IsChain G.Adj := by
    have hmap : (q0 :: (res.2 ++ [ql])).map OpenPath.endVert = P.verts := by
      rw [P.verts_decomp]
      simp [q0, ql, res, mid, buildCombLists_open_endVert]
    rw [hmap]
    exact P.chain
  have hfold_append : ∀ (L₁ L₂ : List (OpenPath G C)),
      (L₁ ++ L₂).foldr (fun q acc => q.vertSet ∪ acc) ∅ =
      L₁.foldr (fun q acc => q.vertSet ∪ acc) ∅ ∪ L₂.foldr (fun q acc => q.vertSet ∪ acc) ∅ := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp
    | cons a L₁ ih => simp [ih, Finset.union_assoc]
  have hstart_not_B : P.startVert ∉ pathListEndpoints res.1 ∪ (res.2.map OpenPath.startVert).toFinset := by
    intro hm
    simp only [mem_union, List.mem_toFinset, List.mem_map] at hm
    rcases hm with h1 | ⟨q, hq, hqs⟩
    · exact Finset.disjoint_left.mp hdisj_q0_res1 (by simp [q0]) (pathListEndpoints_sub_verts _ h1)
    · exact Finset.disjoint_left.mp (hdisj_q0_res2.mono_right (hmem_fold hq))
        (by simp [q0]) (hqs ▸ q.startVert_mem_vertSet)
  have hend_not_B : P.endVert ∉ pathListEndpoints res.1 ∪ (res.2.map OpenPath.startVert).toFinset := by
    intro hm
    simp only [mem_union, List.mem_toFinset, List.mem_map] at hm
    rcases hm with h1 | ⟨q, hq, hqs⟩
    · exact Finset.disjoint_left.mp hdisj_ql_res1 (by simp [ql]) (pathListEndpoints_sub_verts _ h1)
    · exact Finset.disjoint_left.mp (hdisj_ql_res2.mono_right (hmem_fold hq))
        (by simp [ql]) (hqs ▸ q.startVert_mem_vertSet)
  have hlen_res2 : res.2.length = mid.length :=
    buildCombLists_open_length T mid hmid_notC hT_valid hT_adj hnotmem
  have hP_start_in_P : P.startVert ∈ P.vertSet :=
    P.endpoints_sub_vertSet (by simp [CorePath.endpoints])
  have hP_end_in_P : P.endVert ∈ P.vertSet :=
    P.endpoints_sub_vertSet (by simp [CorePath.endpoints])
  have hsub_base : pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅ ⊆
      P.vertSet ∪ P.internalSet.biUnion (fun v => (T v).vertSet) := by
    intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact Finset.mem_union_right _ (hres_sub1 h1)
    · rcases Finset.mem_union.mp (hres_sub2 h2) with ha | hb
      · exact Finset.mem_union_left _ (P.internalSet_sub_vertSet ha)
      · exact Finset.mem_union_right _ hb
  by_cases heven : Even mid.length
  · -- Odd edge-length case (including l = 1 where mid = [])
    have hpw_res2 : res.2.Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := hres_d2
    have hch_res2 : (res.2.map OpenPath.endVert).IsChain G.Adj := by
      refine hch_full.infix ?_
      refine ⟨[q0.endVert], [ql.endVert], ?_⟩
      simp
    have heven_off : Even res.2.length := hlen_res2 ▸ heven
    have heven_on : Even (q0 :: (res.2 ++ [ql])).length := by
      rcases heven_off with ⟨k, hk⟩
      exact ⟨k + 1, by simp [hk]; omega⟩
    let pOff := pairAdjacent res.2 heven_off hpw_res2 hch_res2
    let pOn := pairAdjacent (q0 :: (res.2 ++ [ql])) heven_on hpw_full hch_full
    refine
      { off := res.1 ++ pOff.paths
        on := res.1 ++ pOn.paths
        disj_off := pairwise_disj_append hres_d1 pOff.disj (by rw [pOff.verts_eq]; exact hres_d12)
        disj_on := pairwise_disj_append hres_d1 pOn.disj (by
          rw [pOn.verts_eq, List.foldr_cons, hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
          exact Finset.disjoint_union_right.mpr
            ⟨hdisj_q0_res1.symm, Finset.disjoint_union_right.mpr ⟨hres_d12, hdisj_ql_res1.symm⟩⟩)
        verts_off_sub := by
          rw [pathListVerts_append, pOff.verts_eq]
          exact hsub_base
        verts_on_sub := by
          rw [pathListVerts_append, pOn.verts_eq, List.foldr_cons, hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
          intro w hw
          simp only [mem_union] at hw
          rcases hw with h1 | h2 | h3 | h4
          · exact hsub_base (Finset.mem_union_left _ h1)
          · rw [OpenPath.singleton_vertSet, Finset.mem_singleton] at h2
            exact Finset.mem_union_left _ (h2 ▸ hP_start_in_P)
          · exact hsub_base (Finset.mem_union_right _ h3)
          · rw [OpenPath.singleton_vertSet, Finset.mem_singleton] at h4
            exact Finset.mem_union_left _ (h4 ▸ hP_end_in_P)
        internal_off_eq := by
          rw [← pathListVerts_sdiff_C, pathListVerts_append, pOff.verts_eq]
          exact hres_sdiff
        internal_on_eq := by
          rw [← pathListVerts_sdiff_C, pathListVerts_append, pOn.verts_eq, List.foldr_cons,
            hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, q0, ql,
            OpenPath.singleton_vertSet]
          have heq : (pathListVerts res.1 ∪ ({P.startVert} ∪
              (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅ ∪ {P.endVert}))) \ C =
              (pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) \ C := by
            ext w
            simp only [mem_sdiff, mem_union, mem_singleton]
            constructor
            · rintro ⟨h1 | rfl | h2 | rfl, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact absurd P.startVert_mem_C hwC
              · exact ⟨Or.inr h2, hwC⟩
              · exact absurd P.endVert_mem_C hwC
            · rintro ⟨h1 | h2, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact ⟨Or.inr (Or.inr (Or.inl h2)), hwC⟩
          rw [heq]
          exact hres_sdiff
        symmDiff_eq := by
          let B : Finset V := pathListEndpoints res.1 ∪ (res.2.map OpenPath.startVert).toFinset
          have hoff_ep : pathListEndpoints (res.1 ++ pOff.paths) = B := by
            rw [pathListEndpoints_append, pOff.endpoints_eq]
          have hon_ep : pathListEndpoints (res.1 ++ pOn.paths) = B ∪ P.endpoints := by
            rw [pathListEndpoints_append, pOn.endpoints_eq]
            ext w
            simp only [B, CorePath.endpoints, mem_union, List.mem_toFinset, List.mem_map,
              List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem_insert, mem_singleton]
            constructor
            · rintro (h | ⟨q, rfl | hq | rfl, rfl⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
              · exact Or.inr (Or.inr rfl)
            · rintro ((h | ⟨q, hq, rfl⟩) | (rfl | rfl))
              · exact Or.inl h
              · exact Or.inr ⟨q, Or.inr (Or.inl hq), rfl⟩
              · exact Or.inr ⟨q0, Or.inl rfl, rfl⟩
              · exact Or.inr ⟨ql, Or.inr (Or.inr rfl), rfl⟩
          rw [hoff_ep, hon_ep]
          have hdisjBP : Disjoint B P.endpoints := by
            rw [Finset.disjoint_right]
            intro w hw
            simp only [CorePath.endpoints, mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hstart_not_B
            · exact hend_not_B
          have hsd := symmDiff_union_left_of_disjoint (Finset.disjoint_empty_right B) hdisjBP
          rw [Finset.union_empty] at hsd
          rw [hsd]
          simp }
  · -- Even edge-length case (mid.length is odd)
    have hodd : Odd mid.length := Nat.not_even_iff_odd.mp heven
    have heven_off : Even (q0 :: res.2).length := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by simp [hlen_res2, hk]; omega⟩
    have heven_on : Even (res.2 ++ [ql]).length := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by simp [hlen_res2, hk]; omega⟩
    have hpw_off : (q0 :: res.2).Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := by
      rw [List.pairwise_cons]
      exact ⟨fun q hq => hdisj_q0_res2.mono_right (hmem_fold hq), hres_d2⟩
    have hpw_on : (res.2 ++ [ql]).Pairwise (fun a b => Disjoint a.vertSet b.vertSet) :=
      (List.pairwise_cons.mp hpw_full).2
    have hch_off : ((q0 :: res.2).map OpenPath.endVert).IsChain G.Adj := by
      refine hch_full.prefix ?_
      refine ⟨[ql.endVert], ?_⟩
      simp
    have hch_on : ((res.2 ++ [ql]).map OpenPath.endVert).IsChain G.Adj := hch_full.tail
    let pOff := pairAdjacent (q0 :: res.2) heven_off hpw_off hch_off
    let pOn := pairAdjacent (res.2 ++ [ql]) heven_on hpw_on hch_on
    refine
      { off := res.1 ++ pOff.paths
        on := res.1 ++ pOn.paths
        disj_off := pairwise_disj_append hres_d1 pOff.disj (by
          rw [pOff.verts_eq, List.foldr_cons]
          exact Finset.disjoint_union_right.mpr ⟨hdisj_q0_res1.symm, hres_d12⟩)
        disj_on := pairwise_disj_append hres_d1 pOn.disj (by
          rw [pOn.verts_eq, hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
          exact Finset.disjoint_union_right.mpr ⟨hres_d12, hdisj_ql_res1.symm⟩)
        verts_off_sub := by
          rw [pathListVerts_append, pOff.verts_eq, List.foldr_cons]
          intro w hw
          simp only [mem_union] at hw
          rcases hw with h1 | h2 | h3
          · exact hsub_base (Finset.mem_union_left _ h1)
          · rw [OpenPath.singleton_vertSet, Finset.mem_singleton] at h2
            exact Finset.mem_union_left _ (h2 ▸ hP_start_in_P)
          · exact hsub_base (Finset.mem_union_right _ h3)
        verts_on_sub := by
          rw [pathListVerts_append, pOn.verts_eq, hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty]
          intro w hw
          simp only [mem_union] at hw
          rcases hw with h1 | h2 | h3
          · exact hsub_base (Finset.mem_union_left _ h1)
          · exact hsub_base (Finset.mem_union_right _ h2)
          · rw [OpenPath.singleton_vertSet, Finset.mem_singleton] at h3
            exact Finset.mem_union_left _ (h3 ▸ hP_end_in_P)
        internal_off_eq := by
          rw [← pathListVerts_sdiff_C, pathListVerts_append, pOff.verts_eq, List.foldr_cons]
          simp only [q0, OpenPath.singleton_vertSet]
          have heq : (pathListVerts res.1 ∪ ({P.startVert} ∪
              res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅)) \ C =
              (pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) \ C := by
            ext w
            simp only [mem_sdiff, mem_union, mem_singleton]
            constructor
            · rintro ⟨h1 | rfl | h2, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact absurd P.startVert_mem_C hwC
              · exact ⟨Or.inr h2, hwC⟩
            · rintro ⟨h1 | h2, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact ⟨Or.inr (Or.inr h2), hwC⟩
          rw [heq]
          exact hres_sdiff
        internal_on_eq := by
          rw [← pathListVerts_sdiff_C, pathListVerts_append, pOn.verts_eq, hfold_append]
          simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, ql,
            OpenPath.singleton_vertSet]
          have heq : (pathListVerts res.1 ∪
              (res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅ ∪ {P.endVert})) \ C =
              (pathListVerts res.1 ∪ res.2.foldr (fun q acc => q.vertSet ∪ acc) ∅) \ C := by
            ext w
            simp only [mem_sdiff, mem_union, mem_singleton]
            constructor
            · rintro ⟨h1 | h2 | rfl, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact ⟨Or.inr h2, hwC⟩
              · exact absurd P.endVert_mem_C hwC
            · rintro ⟨h1 | h2, hwC⟩
              · exact ⟨Or.inl h1, hwC⟩
              · exact ⟨Or.inr (Or.inl h2), hwC⟩
          rw [heq]
          exact hres_sdiff
        symmDiff_eq := by
          let B : Finset V := pathListEndpoints res.1 ∪ (res.2.map OpenPath.startVert).toFinset
          have hoff_ep : pathListEndpoints (res.1 ++ pOff.paths) = B ∪ {P.startVert} := by
            rw [pathListEndpoints_append, pOff.endpoints_eq]
            ext w
            simp only [B, mem_union, List.mem_toFinset, List.mem_map, List.mem_cons, mem_singleton]
            constructor
            · rintro (h | ⟨q, rfl | hq, rfl⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inr rfl
              · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
            · rintro ((h | ⟨q, hq, rfl⟩) | rfl)
              · exact Or.inl h
              · exact Or.inr ⟨q, Or.inr hq, rfl⟩
              · exact Or.inr ⟨q0, Or.inl rfl, rfl⟩
          have hon_ep : pathListEndpoints (res.1 ++ pOn.paths) = B ∪ {P.endVert} := by
            rw [pathListEndpoints_append, pOn.endpoints_eq]
            ext w
            simp only [B, mem_union, List.mem_toFinset, List.mem_map, List.mem_append,
              List.mem_singleton, mem_singleton]
            constructor
            · rintro (h | ⟨q, hq | rfl, rfl⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨q, hq, rfl⟩)
              · exact Or.inr rfl
            · rintro ((h | ⟨q, hq, rfl⟩) | rfl)
              · exact Or.inl h
              · exact Or.inr ⟨q, Or.inl hq, rfl⟩
              · exact Or.inr ⟨ql, Or.inr rfl, rfl⟩
          rw [hoff_ep, hon_ep,
            symmDiff_union_left_of_disjoint
              (Finset.disjoint_singleton_right.mpr hstart_not_B)
              (Finset.disjoint_singleton_right.mpr hend_not_B)]
          ext w
          simp only [Finset.mem_symmDiff, mem_singleton, CorePath.endpoints, mem_insert]
          have hne := P.start_ne_end
          constructor
          · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact Or.inl ⟨rfl, hne⟩
            · exact Or.inr ⟨rfl, hne.symm⟩ }

/-- OFF state of the alternating-comb gadget. -/
def combOff {G : SimpleGraph V} {C : Finset V}
    (P : CorePath G C) (T : V → ExtBinTree V)
    (hT_valid : ∀ v ∈ P.verts.tail.dropLast, (T v).Valid G C)
    (hT_adj : ∀ v ∈ P.verts.tail.dropLast, G.Adj v (T v).root)
    (hT_disj_P : ∀ v ∈ P.verts.tail.dropLast, Disjoint P.vertSet (T v).vertSet)
    (hT_pw : ∀ u ∈ P.verts.tail.dropLast, ∀ v ∈ P.verts.tail.dropLast,
      u ≠ v → Disjoint (T u).vertSet (T v).vertSet) : List (CorePath G C) :=
  (buildCombGadget P T hT_valid hT_adj hT_disj_P hT_pw).off

/-- ON state of the alternating-comb gadget. -/
def combOn {G : SimpleGraph V} {C : Finset V}
    (P : CorePath G C) (T : V → ExtBinTree V)
    (hT_valid : ∀ v ∈ P.verts.tail.dropLast, (T v).Valid G C)
    (hT_adj : ∀ v ∈ P.verts.tail.dropLast, G.Adj v (T v).root)
    (hT_disj_P : ∀ v ∈ P.verts.tail.dropLast, Disjoint P.vertSet (T v).vertSet)
    (hT_pw : ∀ u ∈ P.verts.tail.dropLast, ∀ v ∈ P.verts.tail.dropLast,
      u ≠ v → Disjoint (T u).vertSet (T v).vertSet) : List (CorePath G C) :=
  (buildCombGadget P T hT_valid hT_adj hT_disj_P hT_pw).on

/-- Exact arbitrary-length alternating-comb parity-toggle identity:
`symmDiff (pathListEndpoints combOff) (pathListEndpoints combOn) = {P.startVert, P.endVert}`. -/
theorem combOff_symmDiff_combOn {G : SimpleGraph V} {C : Finset V}
    (P : CorePath G C) (T : V → ExtBinTree V)
    (hT_valid : ∀ v ∈ P.verts.tail.dropLast, (T v).Valid G C)
    (hT_adj : ∀ v ∈ P.verts.tail.dropLast, G.Adj v (T v).root)
    (hT_disj_P : ∀ v ∈ P.verts.tail.dropLast, Disjoint P.vertSet (T v).vertSet)
    (hT_pw : ∀ u ∈ P.verts.tail.dropLast, ∀ v ∈ P.verts.tail.dropLast,
      u ≠ v → Disjoint (T u).vertSet (T v).vertSet) :
    symmDiff
      (pathListEndpoints (combOff P T hT_valid hT_adj hT_disj_P hT_pw))
      (pathListEndpoints (combOn P T hT_valid hT_adj hT_disj_P hT_pw)) =
    {P.startVert, P.endVert} :=
  (buildCombGadget P T hT_valid hT_adj hT_disj_P hT_pw).symmDiff_eq

end AlternatingCombGadget

/-! ## Section 4: $\mathbb{F}_2$ Spanning-Tree Parity Cancellation -/

section TreeParityToggle

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private theorem tree_parity_toggle_aux :
    ∀ n : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ (T : SimpleGraph ι) [DecidableRel T.Adj], T.IsTree →
      ∀ (p : ι → ZMod 2), ∑ i : ι, p i = 0 →
      ∃ F : Finset (Sym2 ι), F ⊆ T.edgeFinset ∧
        ∀ i : ι, ((F.filter (fun e => i ∈ e)).card : ZMod 2) = p i := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hcard T _ hT _ _
    have ⟨v⟩ := hT.connected.nonempty
    exact absurd hcard (Fintype.card_pos_iff.mpr ⟨v⟩).ne'
  | succ m ih =>
    intro ι _ _ hcard T _ hT p hsum
    classical
    by_cases hm : m = 0
    · subst hm
      have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨∅, empty_subset _, fun i => ?_⟩
      have huniv : (Finset.univ : Finset ι) = {i} := by
        ext j; simp [Subsingleton.elim j i]
      rw [huniv, Finset.sum_singleton] at hsum
      simp [hsum]
    · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨u, huv, _⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
      let ι' := {x : ι // x ∈ ({v}ᶜ : Set ι)}
      let T' : SimpleGraph ι' := T.induce ({v}ᶜ : Set ι)
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card ι' = m := by
        have h1 : Fintype.card {x : ι // x ≠ v} = Fintype.card ι - 1 := by
          simp [Fintype.card_subtype_compl]
        have h2 : Fintype.card ι' = Fintype.card {x : ι // x ≠ v} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (by simp))
        omega
      let u' : ι' := ⟨u, Set.mem_compl_singleton_iff.mpr huv.ne.symm⟩
      let p' : ι' → ZMod 2 := fun x => if x = u' then p u + p v else p x.1
      have hsum' : ∑ x : ι', p' x = 0 := by
        have hsplit : ∑ x : ι', p' x = (∑ x : ι', p x.1) + p v := by
          have h1 : ∀ x : ι', p' x = p x.1 + if x = u' then p v else 0 := by
            intro x
            by_cases hxu : x = u'
            · subst hxu; simp [p', u']
            · simp [p', hxu]
          simp_rw [h1, Finset.sum_add_distrib]
          rw [Finset.sum_ite_eq']
          simp
        rw [hsplit]
        have hcompl : (∑ x : ι', p x.1) + p v = ∑ i : ι, p i := by
          rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ v), add_comm]
          congr 1
          refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
          · intro x _
            exact Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp x.2, Finset.mem_univ _⟩
          · intro x _ y _ hxy
            exact Subtype.ext hxy
          · intro b hb
            exact ⟨⟨b, Set.mem_compl_singleton_iff.mpr (Finset.mem_erase.mp hb).1⟩,
              Finset.mem_univ _, rfl⟩
          · intro x _; rfl
        rw [hcompl, hsum]
      obtain ⟨F', hF'sub, hF'deg⟩ := ih hcard' T' hT' p' hsum'
      let lift : Sym2 ι' → Sym2 ι := Sym2.map Subtype.val
      have hlift_inj : Function.Injective lift := Sym2.map.injective Subtype.val_injective
      let F0 : Finset (Sym2 ι) := F'.image lift
      have hF0_sub : F0 ⊆ T.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have hmem' : e' ∈ T'.edgeSet := SimpleGraph.mem_edgeFinset.mp (hF'sub he')
        refine SimpleGraph.mem_edgeFinset.mpr ?_
        induction e' using Sym2.ind with
        | _ a b => exact hmem'
      have hv_not_F0 : ∀ e ∈ F0, v ∉ e := by
        intro e he hve
        rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
        rcases Sym2.mem_map.mp hve with ⟨x, _, hxv⟩
        exact Set.mem_compl_singleton_iff.mp x.2 hxv
      have hF0_deg : ∀ x : ι', ((F0.filter (fun e => x.1 ∈ e)).card : ZMod 2) = p' x := by
        intro x
        have hfilt : F0.filter (fun e => x.1 ∈ e) = (F'.filter (fun e' => x ∈ e')).image lift := by
          ext e
          simp only [F0, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨e', he', rfl⟩, hmem⟩
            refine ⟨e', ⟨he', ?_⟩, rfl⟩
            rcases Sym2.mem_map.mp hmem with ⟨y, hy, hyx⟩
            exact (Subtype.ext hyx) ▸ hy
          · rintro ⟨e', ⟨he', hx⟩, rfl⟩
            exact ⟨⟨e', he', rfl⟩, Sym2.mem_map.mpr ⟨x, hx, rfl⟩⟩
        rw [hfilt, Finset.card_image_of_injective _ hlift_inj]
        exact hF'deg x
      by_cases hpv : p v = 0
      · refine ⟨F0, hF0_sub, fun i => ?_⟩
        by_cases hiv : i = v
        · rw [hiv]
          have hemp : F0.filter (fun e => v ∈ e) = ∅ := by
            ext e
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            exact hv_not_F0 e
          simp [hemp, hpv]
        · let i' : ι' := ⟨i, Set.mem_compl_singleton_iff.mpr hiv⟩
          have hdeg := hF0_deg i'
          by_cases hiu : i = u
          · rw [hiu]
            have : i' = u' := Subtype.ext hiu
            rw [this] at hdeg
            simpa [p', hpv] using hdeg
          · have : i' ≠ u' := fun h => hiu (congrArg Subtype.val h)
            simpa [p', this, i'] using hdeg
      · have hpv1 : p v = 1 := zmod2_eq_one_of_ne_zero hpv
        have hvu_not_F0 : s(v, u) ∉ F0 := fun hmem => hv_not_F0 _ hmem (by simp)
        refine ⟨insert s(v, u) F0, ?_, fun i => ?_⟩
        · exact Finset.insert_subset (SimpleGraph.mem_edgeFinset.mpr huv) hF0_sub
        · by_cases hiv : i = v
          · rw [hiv]
            have hfilt : (insert s(v, u) F0).filter (fun e => v ∈ e) = {s(v, u)} := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | hF0, hve⟩
                · rfl
                · exact absurd hve (hv_not_F0 e hF0)
              · rintro rfl
                exact ⟨Or.inl rfl, by simp⟩
            simp [hfilt, hpv1]
          · let i' : ι' := ⟨i, Set.mem_compl_singleton_iff.mpr hiv⟩
            by_cases hiu : i = u
            · rw [hiu]
              have hfilt : (insert s(v, u) F0).filter (fun e => u ∈ e) =
                  insert s(v, u) (F0.filter (fun e => u ∈ e)) := by
                rw [Finset.filter_insert]
                simp
              rw [hfilt, Finset.card_insert_of_notMem (fun h => hvu_not_F0 (Finset.mem_filter.mp h).1)]
              have hi' : i' = u' := Subtype.ext hiu
              have hdeg := hF0_deg i'
              rw [hi'] at hdeg
              simp only [p', if_true, u'] at hdeg
              push_cast
              rw [hdeg, hpv1, add_assoc, zmod2_add_self, add_zero]
            · have hnotin : i ∉ s(v, u) := by
                simp [Sym2.mem_iff, hiv, hiu]
              have hfilt : (insert s(v, u) F0).filter (fun e => i ∈ e) =
                  F0.filter (fun e => i ∈ e) := by
                rw [Finset.filter_insert, if_neg hnotin]
              rw [hfilt]
              have hi' : i' ≠ u' := fun h => hiu (congrArg Subtype.val h)
              have hdeg := hF0_deg i'
              simpa [p', hi', i'] using hdeg

/-- $\mathbb{F}_2$ parity cancellation on a spanning tree over `Fin N`:
every zero-sum parity vector on `Fin N` is realized as the mod-2 degree vector of a subset of
tree edges `F ⊆ T.edgeFinset`. -/
theorem tree_parity_toggle {N : ℕ} (T : SimpleGraph (Fin N)) [DecidableRel T.Adj]
    (hT : T.IsTree) (p : Fin N → ZMod 2) (hsum : ∑ i : Fin N, p i = 0) :
    ∃ F : Finset (Sym2 (Fin N)), F ⊆ T.edgeFinset ∧
      ∀ i : Fin N, ((F.filter (fun e => i ∈ e)).card : ZMod 2) = p i :=
  tree_parity_toggle_aux N (Fintype.card_fin N) T hT p hsum

end TreeParityToggle

/-! ## Section 5: Master Reduction Theorem -/

section MasterReduction

variable {V : Type*} [DecidableEq V]

/-- Core index of a vertex `v` relative to disjoint cores `P : Fin N → Finset V` (`N ≥ 1`). -/
noncomputable def coreOf {N : ℕ} (hN : 1 ≤ N) (P : Fin N → Finset V) (v : V) : Fin N :=
  if h : ∃ i : Fin N, v ∈ P i then Classical.choose h else ⟨0, by omega⟩

lemma coreOf_eq_of_mem {N : ℕ} (hN : 1 ≤ N) {P : Fin N → Finset V}
    (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) {i : Fin N} {v : V} (hv : v ∈ P i) :
    coreOf hN P v = i := by
  have hex : ∃ j : Fin N, v ∈ P j := ⟨i, hv⟩
  simp only [coreOf, dif_pos hex]
  by_contra hne
  exact Finset.disjoint_left.mp (hP _ _ hne) (Classical.choose_spec hex) hv

lemma mem_core_coreOf {N : ℕ} (hN : 1 ≤ N) {P : Fin N → Finset V}
    {v : V} (hv : v ∈ Finset.univ.biUnion P) :
    v ∈ P (coreOf hN P v) := by
  have hex : ∃ j : Fin N, v ∈ P j := by
    simpa [Finset.mem_biUnion] using hv
  simp only [coreOf, dif_pos hex]
  exact Classical.choose_spec hex

/-- Simple graph on `Fin N` obtained by contracting each core `P i` to a single vertex `i`,
with an edge between distinct cores `i ≠ j` whenever some path in `𝒲` connects them. -/
def coreGraph {G : SimpleGraph V} {N : ℕ} (hN : 1 ≤ N) (P : Fin N → Finset V)
    (𝒲 : List (CorePath G (Finset.univ.biUnion P))) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ p ∈ 𝒲,
    (coreOf hN P p.startVert = i ∧ coreOf hN P p.endVert = j) ∨
    (coreOf hN P p.startVert = j ∧ coreOf hN P p.endVert = i)
  symm := ⟨by
    rintro i j ⟨hne, p, hp, h | h⟩
    · exact ⟨hne.symm, p, hp, Or.inr h⟩
    · exact ⟨hne.symm, p, hp, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Number of path endpoints in `𝒲` belonging to core `P i`. -/
def coreDeg {G : SimpleGraph V} {N : ℕ} (P : Fin N → Finset V)
    (𝒲 : List (CorePath G (Finset.univ.biUnion P))) (i : Fin N) : ℕ :=
  (pathListEndpoints 𝒲 ∩ P i).card

private lemma card_inter_symmDiff_zmod2 (A B X : Finset V) :
    ((symmDiff A B ∩ X).card : ZMod 2) = ((A ∩ X).card : ZMod 2) + ((B ∩ X).card : ZMod 2) := by
  have h1 : (A ∩ X).card + (B ∩ X).card =
      ((A ∩ X) ∪ (B ∩ X)).card + ((A ∩ X) ∩ (B ∩ X)).card :=
    (Finset.card_union_add_card_inter (A ∩ X) (B ∩ X)).symm
  have h2 : ((A ∩ X) ∪ (B ∩ X)) = (symmDiff A B ∩ X) ∪ ((A ∩ X) ∩ (B ∩ X)) := by
    ext v
    simp only [mem_union, mem_inter, Finset.mem_symmDiff]
    tauto
  have hdisj : Disjoint (symmDiff A B ∩ X) ((A ∩ X) ∩ (B ∩ X)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [mem_inter, Finset.mem_symmDiff] at hv1 hv2
    tauto
  rw [h2, Finset.card_union_of_disjoint hdisj] at h1
  have hcast := congrArg (Nat.cast (R := ZMod 2)) h1
  push_cast at hcast
  rw [add_assoc, zmod2_add_self, add_zero] at hcast
  exact hcast.symm

private lemma sum_coreDeg_zmod2 {G : SimpleGraph V} {N : ℕ}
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
        have hvp' := p.endpoints_sub_vertSet hvp
        have hvL' := pathListEndpoints_sub_verts L hvL
        rcases mem_pathListVerts.mp hvL' with ⟨q, hq, hvq⟩
        exact Finset.disjoint_left.mp (hdisj.1 q hq) hvp' hvq
      rw [pathListEndpoints_cons, Finset.card_union_of_disjoint hdisj_ep, p.card_endpoints]
      rcases ih hdisj.2 with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  have hcard_sum : ∑ i : Fin N, coreDeg P 𝒲 i = (pathListEndpoints 𝒲).card := by
    unfold coreDeg
    have hdisjP : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (fun i => pathListEndpoints 𝒲 ∩ P i) := by
      intro i _ j _ hij
      exact (hP i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisjP]
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨i, hv, _⟩; exact hv
    · intro hv
      have hvC := pathListEndpoints_sub_C 𝒲 hv
      rcases Finset.mem_biUnion.mp hvC with ⟨i, _, hvi⟩
      exact ⟨i, hv, hvi⟩
  rw [← Nat.cast_sum, hcard_sum]
  rcases hcard_even with ⟨k, hk⟩
  rw [hk]
  push_cast
  exact zmod2_add_self _

/-- Helper building the rooted binary forest from child assignments on `E_rem` respecting an
acyclic rank function `ord`. -/
private def buildForestTree {E_rem : Finset V} (ord : V → ℕ) (L R : V → V)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x)
    (y : V) : ExtBinTree V :=
  if _hy : y ∈ E_rem then
    ExtBinTree.node y
      (buildForestTree ord L R hL_ord hR_ord (L y))
      (buildForestTree ord L R hL_ord hR_ord (R y))
  else
    ExtBinTree.leaf y
termination_by (if y ∈ E_rem then ord y + 1 else 0)
decreasing_by
  all_goals simp only [_hy, ↓reduceIte]
  · by_cases hLy : L y ∈ E_rem
    · simp only [hLy, ↓reduceIte]
      have := hL_ord y _hy hLy; omega
    · simp [hLy]
  · by_cases hRy : R y ∈ E_rem
    · simp only [hRy, ↓reduceIte]
      have := hR_ord y _hy hRy; omega
    · simp [hRy]

private lemma buildForestTree_root {E_rem : Finset V} (ord : V → ℕ) (L R : V → V)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x) (y : V) :
    (buildForestTree ord L R hL_ord hR_ord y).root = y := by
  unfold buildForestTree
  split_ifs <;> rfl

private lemma buildForestTree_measure_le {E_rem : Finset V} (ord : V → ℕ) (L R : V → V)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x) :
    ∀ (y z : V), z ∈ (buildForestTree ord L R hL_ord hR_ord y).vertSet →
      (if z ∈ E_rem then ord z + 1 else 0) ≤ (if y ∈ E_rem then ord y + 1 else 0) := by
  intro y
  induction hmeas : (if y ∈ E_rem then ord y + 1 else 0) using Nat.strong_induction_on generalizing y with
  | h k ih =>
    intro z hz
    unfold buildForestTree at hz
    by_cases hy : y ∈ E_rem
    · simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_insert, mem_union] at hz
      simp only [hy, ↓reduceIte] at hmeas ⊢
      rcases hz with rfl | hL | hR
      · simp only [hy, ↓reduceIte]; omega
      · have hmL : (if L y ∈ E_rem then ord (L y) + 1 else 0) < k := by
          rw [← hmeas]
          by_cases hLy : L y ∈ E_rem
          · simp only [hLy, ↓reduceIte]; have := hL_ord y hy hLy; omega
          · simp [hLy]
        exact (ih _ hmL (L y) rfl z hL).trans (by omega)
      · have hmR : (if R y ∈ E_rem then ord (R y) + 1 else 0) < k := by
          rw [← hmeas]
          by_cases hRy : R y ∈ E_rem
          · simp only [hRy, ↓reduceIte]; have := hR_ord y hy hRy; omega
          · simp [hRy]
        exact (ih _ hmR (R y) rfl z hR).trans (by omega)
    · simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_singleton] at hz
      subst hz
      simp [hy]

private lemma buildForestTree_exists_parent {E_rem : Finset V} (ord : V → ℕ) (L R : V → V)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x) :
    ∀ (y z : V), z ∈ (buildForestTree ord L R hL_ord hR_ord y).vertSet → z ≠ y →
      ∃ p ∈ E_rem, p ∈ (buildForestTree ord L R hL_ord hR_ord y).vertSet ∧ (z = L p ∨ z = R p) := by
  intro y
  induction hmeas : (if y ∈ E_rem then ord y + 1 else 0) using Nat.strong_induction_on generalizing y with
  | h k ih =>
    intro z hz hzy
    have hz' := hz
    unfold buildForestTree at hz'
    by_cases hy : y ∈ E_rem
    · simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_insert, mem_union] at hz'
      simp only [hy, ↓reduceIte] at hmeas
      rcases hz' with rfl | hL | hR
      · exact absurd rfl hzy
      · by_cases hzL : z = L y
        · exact ⟨y, hy, by
            have hr := ExtBinTree.root_mem_vertSet (buildForestTree ord L R hL_ord hR_ord y)
            rwa [buildForestTree_root] at hr,
            Or.inl hzL⟩
        · have hmL : (if L y ∈ E_rem then ord (L y) + 1 else 0) < k := by
            rw [← hmeas]
            by_cases hLy : L y ∈ E_rem
            · simp only [hLy, ↓reduceIte]; have := hL_ord y hy hLy; omega
            · simp [hLy]
          obtain ⟨p, hpE, hpMem, hpChild⟩ := ih _ hmL (L y) rfl z hL hzL
          refine ⟨p, hpE, ?_, hpChild⟩
          unfold buildForestTree
          simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_insert, mem_union]
          exact Or.inr (Or.inl hpMem)
      · by_cases hzR : z = R y
        · exact ⟨y, hy, by
            have hr := ExtBinTree.root_mem_vertSet (buildForestTree ord L R hL_ord hR_ord y)
            rwa [buildForestTree_root] at hr,
            Or.inr hzR⟩
        · have hmR : (if R y ∈ E_rem then ord (R y) + 1 else 0) < k := by
            rw [← hmeas]
            by_cases hRy : R y ∈ E_rem
            · simp only [hRy, ↓reduceIte]; have := hR_ord y hy hRy; omega
            · simp [hRy]
          obtain ⟨p, hpE, hpMem, hpChild⟩ := ih _ hmR (R y) rfl z hR hzR
          refine ⟨p, hpE, ?_, hpChild⟩
          unfold buildForestTree
          simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_insert, mem_union]
          exact Or.inr (Or.inr hpMem)
    · simp only [hy, ↓reduceDIte, ExtBinTree.vertSet, mem_singleton] at hz'
      exact absurd hz' hzy

private lemma buildForestTree_disjoint {E E_rem : Finset V} (hsub : E_rem ⊆ E)
    (ord : V → ℕ) (S : V → Finset V) (L R : V → V)
    (hS_disj : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (S x) (S y))
    (hL_mem : ∀ x ∈ E_rem, L x ∈ S x)
    (hR_mem : ∀ x ∈ E_rem, R x ∈ S x)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x)
    {a b : V} (hab : a ≠ b)
    (ha_nopar : ∀ p ∈ E_rem, p ∈ (buildForestTree ord L R hL_ord hR_ord b).vertSet →
      a ≠ L p ∧ a ≠ R p)
    (hb_nopar : ∀ p ∈ E_rem, p ∈ (buildForestTree ord L R hL_ord hR_ord a).vertSet →
      b ≠ L p ∧ b ≠ R p) :
    Disjoint (buildForestTree ord L R hL_ord hR_ord a).vertSet
      (buildForestTree ord L R hL_ord hR_ord b).vertSet := by
  let Ta := (buildForestTree ord L R hL_ord hR_ord a).vertSet
  let Tb := (buildForestTree ord L R hL_ord hR_ord b).vertSet
  let meas : V → ℕ := fun z => if z ∈ E_rem then ord z + 1 else 0
  rw [Finset.disjoint_left]
  intro z0 hza hzb
  have hne : (Ta ∩ Tb).Nonempty := ⟨z0, Finset.mem_inter.mpr ⟨hza, hzb⟩⟩
  obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (Ta ∩ Tb) meas hne
  rcases Finset.mem_inter.mp hz_mem with ⟨hza', hzb'⟩
  have hza_ne : z ≠ a := by
    intro hza_eq
    rw [hza_eq] at hzb'
    obtain ⟨p, hpE, hpB, hpC⟩ := buildForestTree_exists_parent ord L R hL_ord hR_ord b a hzb' hab
    rcases hpC with hL | hR
    · exact (ha_nopar p hpE hpB).1 hL
    · exact (ha_nopar p hpE hpB).2 hR
  have hzb_ne : z ≠ b := by
    intro hzb_eq
    rw [hzb_eq] at hza'
    obtain ⟨p, hpE, hpA, hpC⟩ := buildForestTree_exists_parent ord L R hL_ord hR_ord a b hza' hab.symm
    rcases hpC with hL | hR
    · exact (hb_nopar p hpE hpA).1 hL
    · exact (hb_nopar p hpE hpA).2 hR
  obtain ⟨p₁, hp₁E, hp₁A, hp₁C⟩ := buildForestTree_exists_parent ord L R hL_ord hR_ord a z hza' hza_ne
  obtain ⟨p₂, hp₂E, hp₂B, hp₂C⟩ := buildForestTree_exists_parent ord L R hL_ord hR_ord b z hzb' hzb_ne
  have hz_Sp1 : z ∈ S p₁ := by
    rcases hp₁C with rfl | rfl
    · exact hL_mem p₁ hp₁E
    · exact hR_mem p₁ hp₁E
  have hz_Sp2 : z ∈ S p₂ := by
    rcases hp₂C with rfl | rfl
    · exact hL_mem p₂ hp₂E
    · exact hR_mem p₂ hp₂E
  have hp_eq : p₁ = p₂ := by
    by_contra hne'
    exact Finset.disjoint_left.mp (hS_disj p₁ (hsub hp₁E) p₂ (hsub hp₂E) hne') hz_Sp1 hz_Sp2
  subst hp_eq
  have hp_inter : p₁ ∈ Ta ∩ Tb := Finset.mem_inter.mpr ⟨hp₁A, hp₂B⟩
  have hlt : meas z < meas p₁ := by
    simp only [meas, hp₁E, ↓reduceIte]
    by_cases hzE : z ∈ E_rem
    · simp only [hzE, ↓reduceIte]
      rcases hp₁C with rfl | rfl
      · have := hL_ord p₁ hp₁E hzE; omega
      · have := hR_ord p₁ hp₁E hzE; omega
    · simp [hzE]
  exact (hz_max p₁ hp_inter).not_gt hlt

private lemma buildForestTree_valid {G : SimpleGraph V} {C E E_rem : Finset V}
    (hEC : ∀ x ∈ E, x ∉ C) (hsub : E_rem ⊆ E)
    (ord : V → ℕ) (S : V → Finset V) (L R : V → V)
    (hS_disj : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (S x) (S y))
    (hS_adj : ∀ x ∈ E, ∀ y ∈ S x, G.Adj x y)
    (hL_mem : ∀ x ∈ E_rem, L x ∈ S x)
    (hR_mem : ∀ x ∈ E_rem, R x ∈ S x)
    (hLR_ne : ∀ x ∈ E_rem, L x ≠ R x)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x)
    (hclosed : ∀ x ∈ E_rem, ∀ y ∈ S x, y ∉ E_rem → y ∈ C) :
    ∀ y : V, (y ∈ E_rem ∨ y ∈ C) →
      (buildForestTree ord L R hL_ord hR_ord y).Valid G C := by
  intro y
  induction hmeas : (if y ∈ E_rem then ord y + 1 else 0) using Nat.strong_induction_on generalizing y with
  | h k ih =>
    intro hyEC
    unfold buildForestTree
    by_cases hy : y ∈ E_rem
    · simp only [hy, ↓reduceDIte, ExtBinTree.Valid]
      simp only [hy, ↓reduceIte] at hmeas
      have hmL : (if L y ∈ E_rem then ord (L y) + 1 else 0) < k := by
        rw [← hmeas]
        by_cases hLy : L y ∈ E_rem
        · simp only [hLy, ↓reduceIte]; have := hL_ord y hy hLy; omega
        · simp [hLy]
      have hmR : (if R y ∈ E_rem then ord (R y) + 1 else 0) < k := by
        rw [← hmeas]
        by_cases hRy : R y ∈ E_rem
        · simp only [hRy, ↓reduceIte]; have := hR_ord y hy hRy; omega
        · simp [hRy]
      have hy_not_TL : y ∉ (buildForestTree ord L R hL_ord hR_ord (L y)).vertSet := by
        intro hm
        have hle := buildForestTree_measure_le ord L R hL_ord hR_ord (L y) y hm
        simp only [hy, ↓reduceIte] at hle
        omega
      have hy_not_TR : y ∉ (buildForestTree ord L R hL_ord hR_ord (R y)).vertSet := by
        intro hm
        have hle := buildForestTree_measure_le ord L R hL_ord hR_ord (R y) y hm
        simp only [hy, ↓reduceIte] at hle
        omega
      have hdisj_LR : Disjoint (buildForestTree ord L R hL_ord hR_ord (L y)).vertSet
          (buildForestTree ord L R hL_ord hR_ord (R y)).vertSet := by
        refine buildForestTree_disjoint hsub ord S L R hS_disj hL_mem hR_mem hL_ord hR_ord
          (hLR_ne y hy) ?_ ?_
        · intro p hpE hpR
          constructor
          · intro hEq
            have hpy : p = y := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj p (hsub hpE) y (hsub hy) hne)
                (hEq ▸ hL_mem p hpE) (hL_mem y hy)
            exact hy_not_TR (hpy ▸ hpR)
          · intro hEq
            have hpy : p = y := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj p (hsub hpE) y (hsub hy) hne)
                (hEq ▸ hR_mem p hpE) (hL_mem y hy)
            exact hy_not_TR (hpy ▸ hpR)
        · intro p hpE hpL
          constructor
          · intro hEq
            have hpy : p = y := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj p (hsub hpE) y (hsub hy) hne)
                (hEq ▸ hL_mem p hpE) (hR_mem y hy)
            exact hy_not_TL (hpy ▸ hpL)
          · intro hEq
            have hpy : p = y := by
              by_contra hne
              exact Finset.disjoint_left.mp (hS_disj p (hsub hpE) y (hsub hy) hne)
                (hEq ▸ hR_mem p hpE) (hR_mem y hy)
            exact hy_not_TL (hpy ▸ hpL)
      refine ⟨hEC y (hsub hy), ?_, ?_, hy_not_TL, hy_not_TR, hdisj_LR, ?_, ?_⟩
      · rw [buildForestTree_root]; exact hS_adj y (hsub hy) (L y) (hL_mem y hy)
      · rw [buildForestTree_root]; exact hS_adj y (hsub hy) (R y) (hR_mem y hy)
      · refine ih _ hmL (L y) rfl ?_
        by_cases hLy : L y ∈ E_rem
        · exact Or.inl hLy
        · exact Or.inr (hclosed y hy (L y) (hL_mem y hy) hLy)
      · refine ih _ hmR (R y) rfl ?_
        by_cases hRy : R y ∈ E_rem
        · exact Or.inl hRy
        · exact Or.inr (hclosed y hy (R y) (hR_mem y hy) hRy)
    · simp only [hy, ↓reduceDIte, ExtBinTree.Valid]
      exact hyEC.resolve_left hy

private lemma buildForestTree_vertSet_sub {E_rem : Finset V} (ord : V → ℕ) (S : V → Finset V)
    (L R : V → V)
    (hL_mem : ∀ x ∈ E_rem, L x ∈ S x)
    (hR_mem : ∀ x ∈ E_rem, R x ∈ S x)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x) :
    ∀ y : V, (buildForestTree ord L R hL_ord hR_ord y).vertSet ⊆
      insert y (E_rem.biUnion S) := by
  intro y z hz
  by_cases hzy : z = y
  · exact Finset.mem_insert.mpr (Or.inl hzy)
  · obtain ⟨p, hpE, _, hpC⟩ := buildForestTree_exists_parent ord L R hL_ord hR_ord y z hz hzy
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hpE, ?_⟩)
    rcases hpC with rfl | rfl
    · exact hL_mem p hpE
    · exact hR_mem p hpE

private lemma buildForestTree_internalVerts_sub {E_rem : Finset V} (ord : V → ℕ) (L R : V → V)
    (hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x)
    (hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x) :
    ∀ y : V, (buildForestTree ord L R hL_ord hR_ord y).internalVerts ⊆ E_rem := by
  intro y
  induction hmeas : (if y ∈ E_rem then ord y + 1 else 0) using Nat.strong_induction_on generalizing y with
  | h k ih =>
    unfold buildForestTree
    by_cases hy : y ∈ E_rem
    · simp only [hy, ↓reduceDIte, ExtBinTree.internalVerts]
      simp only [hy, ↓reduceIte] at hmeas
      have hmL : (if L y ∈ E_rem then ord (L y) + 1 else 0) < k := by
        rw [← hmeas]
        by_cases hLy : L y ∈ E_rem
        · simp only [hLy, ↓reduceIte]; have := hL_ord y hy hLy; omega
        · simp [hLy]
      have hmR : (if R y ∈ E_rem then ord (R y) + 1 else 0) < k := by
        rw [← hmeas]
        by_cases hRy : R y ∈ E_rem
        · simp only [hRy, ↓reduceIte]; have := hR_ord y hy hRy; omega
        · simp [hRy]
      exact Finset.insert_subset hy (Finset.union_subset (ih _ hmL (L y) rfl) (ih _ hmR (R y) rfl))
    · simp [hy, ExtBinTree.internalVerts]

section MasterReductionTheorems

variable [Fintype V]

/-- Generalized Master Reduction (tracking exact core-vertex provenance `V(𝒲) ∩ C ⊆ V(T1 ∪ T2) ∪ ⋃_{x ∈ E} S x`). -/
theorem alternatingComb_master_reduction_general
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (ord : V → ℕ)
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (S : V → Finset V)
    (hS_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), 2 ≤ (S x).card)
    (hS_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ y ∈ S x, G.Adj x y)
    (hS_ord : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ S x, y ∈ (Finset.univ \ Finset.univ.biUnion P) → ord y < ord x)
    (hS_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P), x ≠ y → Disjoint (S x) (S y))
    (hS_disj_W : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      Disjoint (S x) (pathListVerts (T1 ++ T2))) :
    ∃ 𝒲 : List (CorePath G (Finset.univ.biUnion P)),
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = Finset.univ \ Finset.univ.biUnion P ∧
      (coreGraph hN P 𝒲).Connected ∧
      (∀ i : Fin N, Even (coreDeg P 𝒲 i)) ∧
      pathListVerts 𝒲 ∩ Finset.univ.biUnion P ⊆
        pathListVerts (T1 ++ T2) ∪ (Finset.univ \ Finset.univ.biUnion P).biUnion S := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  let W : Finset V := pathListVerts (T1 ++ T2)
  have hW_eq : W = pathListVerts T1 ∪ pathListVerts T2 := pathListVerts_append T1 T2
  let E_rem : Finset V := E \ W
  have hE_rem_sub : E_rem ⊆ E := Finset.sdiff_subset
  have hEC : ∀ x ∈ E, x ∉ C := fun x hx => (Finset.mem_sdiff.mp hx).2
  -- Pick two distinct children L(x), R(x) ∈ S(x) for every x ∈ E.
  have hpair : ∀ x : V, ∃ a b : V, x ∈ E → a ∈ S x ∧ b ∈ S x ∧ a ≠ b := by
    intro x
    by_cases hx : x ∈ E
    · have hgt : 1 < (S x).card := by have := hS_card x hx; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
      exact ⟨a, b, fun _ => ⟨ha, hb, hab⟩⟩
    · exact ⟨x, x, fun h => absurd h hx⟩
  choose L R hLR using hpair
  have hL_mem : ∀ x ∈ E, L x ∈ S x := fun x hx => (hLR x hx).1
  have hR_mem : ∀ x ∈ E, R x ∈ S x := fun x hx => (hLR x hx).2.1
  have hLR_ne : ∀ x ∈ E, L x ≠ R x := fun x hx => (hLR x hx).2.2
  have hL_ord : ∀ x ∈ E_rem, L x ∈ E_rem → ord (L x) < ord x := fun x hx hLx =>
    hS_ord x (hE_rem_sub hx) (L x) (hL_mem x (hE_rem_sub hx)) (hE_rem_sub hLx)
  have hR_ord : ∀ x ∈ E_rem, R x ∈ E_rem → ord (R x) < ord x := fun x hx hRx =>
    hS_ord x (hE_rem_sub hx) (R x) (hR_mem x (hE_rem_sub hx)) (hE_rem_sub hRx)
  have hclosed : ∀ x ∈ E_rem, ∀ y ∈ S x, y ∉ E_rem → y ∈ C := by
    intro x hx y hy hy_not
    by_contra hyC
    have hyE : y ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩
    have hyW : y ∉ W := Finset.disjoint_left.mp (hS_disj_W x (hE_rem_sub hx)) hy
    exact hy_not (Finset.mem_sdiff.mpr ⟨hyE, hyW⟩)
  let tree : V → ExtBinTree V := buildForestTree ord L R hL_ord hR_ord
  -- Private root c(v) := L(v) for each v ∈ pathListInternals T2 (note pathListInternals T2 ⊆ E ∩ W)
  let T2_int : Finset V := pathListInternals T2
  have hT2_int_sub_E : T2_int ⊆ E := by
    intro v hv
    dsimp only [T2_int] at hv
    rw [← pathListVerts_sdiff_C] at hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
  have hT2_int_sub_W : T2_int ⊆ W := by
    intro v hv
    dsimp only [T2_int] at hv
    rw [← pathListVerts_sdiff_C] at hv
    rw [hW_eq]
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hv).1
  -- Leftover in-degree-0 roots in E_rem not equal to L(v) for any v ∈ T2_int
  let leftoverSet : Finset V := E_rem.filter fun r =>
    (∀ x ∈ E_rem, r ≠ L x ∧ r ≠ R x) ∧ (∀ v ∈ T2_int, r ≠ L v)
  let leftoverList : List V := leftoverSet.toList
  -- Any root in {L v | v ∈ T2_int} or leftoverSet has no parent in E_rem
  have hpriv_nopar : ∀ v ∈ T2_int, ∀ p ∈ E_rem, L v ≠ L p ∧ L v ≠ R p := by
    intro v hv p hp
    have hvp : v ≠ p := fun heq => (Finset.mem_sdiff.mp hp).2 (heq ▸ hT2_int_sub_W hv)
    have hdisj := hS_disj v (hT2_int_sub_E hv) p (hE_rem_sub hp) hvp
    exact ⟨fun h => Finset.disjoint_left.mp hdisj (hL_mem v (hT2_int_sub_E hv)) (h ▸ hL_mem p (hE_rem_sub hp)),
      fun h => Finset.disjoint_left.mp hdisj (hL_mem v (hT2_int_sub_E hv)) (h ▸ hR_mem p (hE_rem_sub hp))⟩
  have hleft_nopar : ∀ r ∈ leftoverSet, ∀ p ∈ E_rem, r ≠ L p ∧ r ≠ R p := fun r hr =>
    (Finset.mem_filter.mp hr).2.1
  have htree_valid : ∀ y : V, (y ∈ E_rem ∨ y ∈ C) → (tree y).Valid G C :=
    buildForestTree_valid hEC hE_rem_sub ord S L R hS_disj hS_adj
      (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
      (fun x hx => hLR_ne x (hE_rem_sub hx)) hL_ord hR_ord hclosed
  have hpriv_EC : ∀ v ∈ T2_int, L v ∈ E_rem ∨ L v ∈ C := by
    intro v hv
    by_cases hL : L v ∈ E_rem
    · exact Or.inl hL
    · right
      by_contra hC
      have hE : L v ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hC⟩
      have hW : L v ∉ W := Finset.disjoint_left.mp (hS_disj_W v (hT2_int_sub_E hv))
        (hL_mem v (hT2_int_sub_E hv))
      exact hL (Finset.mem_sdiff.mpr ⟨hE, hW⟩)
  have htree_disj_W : ∀ y : V, y ∉ W → Disjoint W (tree y).vertSet := by
    intro y hyW
    refine Finset.disjoint_right.mpr fun z hz => ?_
    have hzsub := buildForestTree_vertSet_sub ord S L R
      (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx)) hL_ord hR_ord y hz
    rcases Finset.mem_insert.mp hzsub with rfl | hbiU
    · exact hyW
    · rcases Finset.mem_biUnion.mp hbiU with ⟨p, hpE, hzp⟩
      exact fun hzW => Finset.disjoint_left.mp (hS_disj_W p (hE_rem_sub hpE)) hzp hzW
  have hL_not_W : ∀ v ∈ T2_int, L v ∉ W := fun v hv =>
    Finset.disjoint_left.mp (hS_disj_W v (hT2_int_sub_E hv)) (hL_mem v (hT2_int_sub_E hv))
  have hleft_not_W : ∀ r ∈ leftoverSet, r ∉ W := fun r hr =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).2
  have hL_inj : ∀ u ∈ T2_int, ∀ v ∈ T2_int, u ≠ v → L u ≠ L v := fun u hu v hv huv hEq =>
    Finset.disjoint_left.mp (hS_disj u (hT2_int_sub_E hu) v (hT2_int_sub_E hv) huv)
      (hL_mem u (hT2_int_sub_E hu)) (hEq ▸ hL_mem v (hT2_int_sub_E hv))
  have hpriv_disj : ∀ u ∈ T2_int, ∀ v ∈ T2_int, u ≠ v →
      Disjoint (tree (L u)).vertSet (tree (L v)).vertSet := by
    intro u hu v hv huv
    exact buildForestTree_disjoint hE_rem_sub ord S L R hS_disj
      (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
      hL_ord hR_ord (hL_inj u hu v hv huv)
      (fun p hp _ => hpriv_nopar u hu p hp) (fun p hp _ => hpriv_nopar v hv p hp)
  have hleft_disj : ∀ r₁ ∈ leftoverSet, ∀ r₂ ∈ leftoverSet, r₁ ≠ r₂ →
      Disjoint (tree r₁).vertSet (tree r₂).vertSet := by
    intro r₁ hr₁ r₂ hr₂ hne
    exact buildForestTree_disjoint hE_rem_sub ord S L R hS_disj
      (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
      hL_ord hR_ord hne
      (fun p hp _ => hleft_nopar r₁ hr₁ p hp) (fun p hp _ => hleft_nopar r₂ hr₂ p hp)
  have hleft_priv_disj : ∀ r ∈ leftoverSet, ∀ v ∈ T2_int,
      Disjoint (tree r).vertSet (tree (L v)).vertSet := by
    intro r hr v hv
    exact buildForestTree_disjoint hE_rem_sub ord S L R hS_disj
      (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
      hL_ord hR_ord ((Finset.mem_filter.mp hr).2.2 v hv)
      (fun p hp _ => hleft_nopar r hr p hp) (fun p hp _ => hpriv_nopar v hv p hp)
  -- Every vertex of E_rem lies in internalVerts of tree r for some r ∈ leftoverSet ∪ T2_int.image L
  have hE_rem_cover : ∀ z ∈ E_rem,
      (∃ r ∈ leftoverSet, z ∈ (tree r).internalVerts) ∨
      (∃ v ∈ T2_int, z ∈ (tree (L v)).internalVerts) := by
    intro z hz
    let anc : Finset V := E_rem.filter (fun a => z ∈ (tree a).vertSet)
    have hz_anc : z ∈ anc := Finset.mem_filter.mpr ⟨hz, by
      have hr := ExtBinTree.root_mem_vertSet (tree z)
      rwa [show (tree z).root = z from buildForestTree_root ord L R hL_ord hR_ord z] at hr⟩
    obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image anc ord ⟨z, hz_anc⟩
    rcases Finset.mem_filter.mp ha_mem with ⟨haE, hza⟩
    have ha_nopar : ∀ p ∈ E_rem, a ≠ L p ∧ a ≠ R p := by
      intro p hp
      have hp_mem_a : (a = L p ∨ a = R p) → z ∈ (tree p).vertSet := by
        intro hpar
        unfold tree buildForestTree
        simp only [hp, ↓reduceDIte, ExtBinTree.vertSet, mem_insert, mem_union]
        rcases hpar with rfl | rfl
        · exact Or.inr (Or.inl hza)
        · exact Or.inr (Or.inr hza)
      constructor
      · intro hEq
        have hp_anc : p ∈ anc := Finset.mem_filter.mpr ⟨hp, hp_mem_a (Or.inl hEq)⟩
        have hlt : ord a < ord p := hEq ▸ hL_ord p hp (hEq ▸ haE)
        exact (ha_max p hp_anc).not_gt hlt
      · intro hEq
        have hp_anc : p ∈ anc := Finset.mem_filter.mpr ⟨hp, hp_mem_a (Or.inr hEq)⟩
        have hlt : ord a < ord p := hEq ▸ hR_ord p hp (hEq ▸ haE)
        exact (ha_max p hp_anc).not_gt hlt
    have hz_int : z ∈ (tree a).internalVerts := by
      rw [← ExtBinTree.vertSet_sdiff_C (htree_valid a (Or.inl haE))]
      exact Finset.mem_sdiff.mpr ⟨hza, hEC z (hE_rem_sub hz)⟩
    by_cases hpriv : ∃ v ∈ T2_int, a = L v
    · rcases hpriv with ⟨v, hv, rfl⟩
      exact Or.inr ⟨v, hv, hz_int⟩
    · left
      refine ⟨a, Finset.mem_filter.mpr ⟨haE, ha_nopar, ?_⟩, hz_int⟩
      intro v hv heq
      exact hpriv ⟨v, hv, heq⟩
  -- Build leftover paths from COVER_0 on leftoverList
  have buildLeftover : ∀ (rs : List V), rs.Nodup → (∀ r ∈ rs, r ∈ leftoverSet) →
      ∃ L : List (CorePath G C),
        L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
        pathListVerts L ⊆ rs.toFinset.biUnion (fun r => (tree r).vertSet) ∧
        pathListInternals L = rs.toFinset.biUnion (fun r => (tree r).internalVerts) := by
    intro rs
    induction rs with
    | nil =>
      intro _ _
      exact ⟨[], List.Pairwise.nil, by simp, by simp⟩
    | cons r rs ih =>
      intro hnd hrs
      have hr : r ∈ leftoverSet := hrs r (by simp)
      have hnd_r : r ∉ rs := (List.nodup_cons.mp hnd).1
      obtain ⟨L', hL'_pw, hL'_sub, hL'_int⟩ := ih (List.nodup_cons.mp hnd).2 (fun x hx => hrs x (by simp [hx]))
      let dr := buildTreeCover G C (tree r) (htree_valid r (Or.inl (Finset.mem_filter.mp hr).1))
      have hdisj_r_rs : Disjoint (pathListVerts dr.paths0) (pathListVerts L') := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
        have hv1' := dr.verts0_sub hv1
        rcases Finset.mem_biUnion.mp (hL'_sub hv2) with ⟨r', hr', hv2'⟩
        have hr'_in : r' ∈ rs := List.mem_toFinset.mp hr'
        exact Finset.disjoint_left.mp
          (hleft_disj r hr r' (hrs r' (by simp [hr'_in])) (fun h => hnd_r (h ▸ hr'_in))) hv1' hv2'
      refine ⟨dr.paths0 ++ L', pairwise_disj_append dr.disj0 hL'_pw hdisj_r_rs, ?_, ?_⟩
      · rw [pathListVerts_append, List.toFinset_cons, Finset.biUnion_insert]
        exact Finset.union_subset_union dr.verts0_sub hL'_sub
      · rw [pathListInternals_append, dr.internal0_eq, hL'_int, List.toFinset_cons,
          Finset.biUnion_insert]
  obtain ⟨W_left, hW_left_pw, hW_left_sub, hW_left_int⟩ :=
    buildLeftover leftoverList (Finset.nodup_toList _) (fun r hr => Finset.mem_toList.mp hr)
  have hleftList_finset : leftoverList.toFinset = leftoverSet := Finset.toList_toFinset _
  rw [hleftList_finset] at hW_left_sub hW_left_int
  -- Build CombGadgetData for each path p ∈ T2 using T_priv v := tree (L v)
  let T_priv : V → ExtBinTree V := fun v => tree (L v)
  have hT2_gadget : ∀ p ∈ T2, CombGadgetData G C p T_priv := by
    intro p hp
    have hp_int_sub : ∀ v ∈ p.verts.tail.dropLast, v ∈ T2_int := by
      intro v hv
      have : p.internalSet ⊆ T2_int := by
        clear * - hp
        induction T2 with
        | nil => cases hp
        | cons a l ih =>
          simp only [List.mem_cons] at hp
          simp only [T2_int, pathListInternals_cons]
          rcases hp with rfl | hp
          · exact Finset.subset_union_left
          · exact (ih hp).trans Finset.subset_union_right
      exact this (List.mem_toFinset.mpr hv)
    refine buildCombGadget p T_priv ?_ ?_ ?_ ?_
    · intro v hv
      exact htree_valid (L v) (hpriv_EC v (hp_int_sub v hv))
    · intro v hv
      rw [show (T_priv v).root = L v from buildForestTree_root ord L R hL_ord hR_ord (L v)]
      exact hS_adj v (hT2_int_sub_E (hp_int_sub v hv)) (L v) (hL_mem v (hT2_int_sub_E (hp_int_sub v hv)))
    · intro v hv
      refine (htree_disj_W (L v) (hL_not_W v (hp_int_sub v hv))).mono_left ?_
      intro w hw
      rw [hW_eq]
      exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hw⟩)
    · intro u hu v hv huv
      exact hpriv_disj u (hp_int_sub u hu) v (hp_int_sub v hv) huv
  -- Non-dependent OFF/ON gadget selectors for paths in T2
  let offOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).off else []
  let onOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).on else []
  let domOf : CorePath G C → Finset V := fun p =>
    p.vertSet ∪ p.internalSet.biUnion (fun v => (T_priv v).vertSet)
  let assemble : (CorePath G C → Bool) → List (CorePath G C) → List (CorePath G C) :=
    fun tog L => L.flatMap (fun p => if tog p then onOf p else offOf p)
  have hT2_int_mem : ∀ p ∈ T2, p.internalSet ⊆ T2_int := by
    intro p hp
    clear * - hp
    induction T2 with
    | nil => cases hp
    | cons a l ih =>
      simp only [List.mem_cons] at hp
      simp only [T2_int, pathListInternals_cons]
      rcases hp with rfl | hp
      · exact Finset.subset_union_left
      · exact (ih hp).trans Finset.subset_union_right
  have hdom_disj : ∀ p ∈ T2, ∀ q ∈ T2, Disjoint p.vertSet q.vertSet →
      Disjoint (domOf p) (domOf q) := by
    intro p hp q hq hpq
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hpq, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_biUnion_right]
      intro v hv
      refine (htree_disj_W (L v) (hL_not_W v (hT2_int_mem q hq hv))).mono_left ?_
      intro w hw
      rw [hW_eq]
      exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hw⟩)
    · rw [Finset.disjoint_biUnion_left]
      intro v hv
      refine (htree_disj_W (L v) (hL_not_W v (hT2_int_mem p hp hv))).symm.mono_right ?_
      intro w hw
      rw [hW_eq]
      exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨q, hq, hw⟩)
    · rw [Finset.disjoint_biUnion_left]
      intro u hu
      rw [Finset.disjoint_biUnion_right]
      intro v hv
      have huv : u ≠ v := fun heq =>
        Finset.disjoint_left.mp hpq (p.internalSet_sub_vertSet hu)
          (heq ▸ q.internalSet_sub_vertSet hv)
      exact hpriv_disj u (hT2_int_mem p hp hu) v (hT2_int_mem q hq hv) huv
  have hassemble_sub : ∀ (tog : CorePath G C → Bool) (L : List (CorePath G C)),
      (∀ p ∈ L, p ∈ T2) →
      pathListVerts (assemble tog L) ⊆ pathListVerts L ∪
        (pathListInternals L).biUnion (fun v => (T_priv v).vertSet) := by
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
      show pathListVerts ((if tog p then onOf p else offOf p) ++ assemble tog L) ⊆ _
      rw [pathListVerts_append, pathListVerts_cons, pathListInternals_cons, Finset.union_biUnion]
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
      pathListVerts (assemble tog L) ⊆ pathListVerts L ∪
        (pathListInternals L).biUnion (fun v => (T_priv v).vertSet) ∧
      pathListInternals (assemble tog L) = pathListInternals L ∪
        (pathListInternals L).biUnion (fun v => (T_priv v).internalVerts) ∧
      ∀ i : Fin N,
        ((pathListEndpoints (assemble tog L) ∩ P i).card : ZMod 2) =
          ((pathListEndpoints (assemble (fun _ => false) L) ∩ P i).card : ZMod 2) +
          ((L.filter tog).map
            (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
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
      have hgp_int : pathListInternals gp = p.internalSet ∪
          p.internalSet.biUnion (fun v => (T_priv v).internalVerts) := by
        dsimp only [gp, onOf, offOf]
        split_ifs
        · exact (hT2_gadget p hpT2).internal_on_eq
        · exact (hT2_gadget p hpT2).internal_off_eq
      have hdisj_dom_L : Disjoint (domOf p)
          (pathListVerts L ∪ (pathListInternals L).biUnion (fun v => (T_priv v).vertSet)) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Finset.disjoint_right.mpr fun v hv => ?_
          rcases mem_pathListVerts.mp hv with ⟨q, hq, hvq⟩
          exact Finset.disjoint_right.mp (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq))
            (Finset.mem_union_left _ hvq)
        · rw [Finset.disjoint_biUnion_right]
          intro v hv
          have hvq : ∃ q ∈ L, v ∈ q.internalSet := by
            clear * - hv
            induction L with
            | nil => simp at hv
            | cons q M ihM =>
              simp only [pathListInternals_cons, mem_union] at hv
              rcases hv with hq | hM
              · exact ⟨q, by simp, hq⟩
              · rcases ihM hM with ⟨r, hr, hvr⟩
                exact ⟨r, by simp [hr], hvr⟩
          rcases hvq with ⟨q, hq, hvq⟩
          exact (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq)).mono_right
            (fun w hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvq, hw⟩))
      have hdisj_gp_rec : Disjoint (pathListVerts gp) (pathListVerts (assemble tog L)) :=
        hdisj_dom_L.mono hgp_sub ih_sub
      have hasm_cons : assemble tog (p :: L) = gp ++ assemble tog L := rfl
      refine ⟨?_, hassemble_sub tog (p :: L) hsubL, ?_, ?_⟩
      · rw [hasm_cons]
        exact pairwise_disj_append hgp_pw ih_pw hdisj_gp_rec
      · rw [hasm_cons, pathListInternals_append, hgp_int, ih_int, pathListInternals_cons,
          Finset.union_biUnion]
        exact Finset.union_union_union_comm _ _ _ _
      · intro i
        have hbase_sub := hassemble_sub (fun _ => false) L (fun q hq => hsubL q (by simp [hq]))
        have hoff_sub : pathListVerts (offOf p) ⊆ domOf p := by
          simp only [offOf, dif_pos hpT2]
          exact (hT2_gadget p hpT2).verts_off_sub
        have hdisj_ep_tog : Disjoint (pathListEndpoints gp ∩ P i)
            (pathListEndpoints (assemble tog L) ∩ P i) :=
          hdisj_gp_rec.mono
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
        have hdisj_ep_base : Disjoint (pathListEndpoints (offOf p) ∩ P i)
            (pathListEndpoints (assemble (fun _ => false) L) ∩ P i) :=
          (hdisj_dom_L.mono hoff_sub hbase_sub).mono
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
          have hsd := card_inter_symmDiff_zmod2 (pathListEndpoints (offOf p))
            (pathListEndpoints (onOf p)) (P i)
          rw [hsymm] at hsd
          have hon_eq : ((pathListEndpoints (onOf p) ∩ P i).card : ZMod 2) =
              ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) + ((p.endpoints ∩ P i).card : ZMod 2) := by
            have hadd := congrArg (fun x => ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) + x) hsd
            rw [← add_assoc, zmod2_add_self, zero_add] at hadd
            exact hadd.symm
          rw [hon_eq]
          ring
  -- Helper: assemble disjointness from T1 and W_left for any toggle
  have buildFinal : ∀ (tog : CorePath G C → Bool),
      let W_t2 := assemble tog T2
      let 𝒲 := T1 ++ W_left ++ W_t2
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = E ∧
      (coreGraph hN P 𝒲).Connected ∧
      pathListVerts 𝒲 ∩ C ⊆ W ∪ E.biUnion S ∧
      ∀ i : Fin N, (coreDeg P 𝒲 i : ZMod 2) =
        (coreDeg P (T1 ++ W_left ++ assemble (fun _ => false) T2) i : ZMod 2) +
        ((T2.filter tog).map
          (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
    intro tog
    obtain ⟨hT2_asm_pw, hT2_asm_sub, hT2_asm_int, hT2_asm_par⟩ :=
      hassemble_props tog T2 hT2_pw (fun _ hp => hp)
    obtain ⟨_, hT2_base_sub, _, _⟩ :=
      hassemble_props (fun _ => false) T2 hT2_pw (fun _ hp => hp)
    have hW_left_disj_W : Disjoint (pathListVerts W_left) W := by
      refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
      rcases Finset.mem_biUnion.mp (hW_left_sub hv1) with ⟨r, hr, hvr⟩
      exact Finset.disjoint_right.mp (htree_disj_W r (hleft_not_W r hr)) hvr hv2
    have hdisj_T1_Wleft : Disjoint (pathListVerts T1) (pathListVerts W_left) :=
      hW_left_disj_W.symm.mono_left (by intro v hv; rw [hW_eq]; exact Finset.mem_union_left _ hv)
    have hdisj_T1Wleft_T2 : Disjoint (pathListVerts (T1 ++ W_left)) (pathListVerts (assemble tog T2)) := by
      rw [pathListVerts_append]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_right.mpr fun v hv => ?_
        rcases Finset.mem_union.mp (hT2_asm_sub hv) with h1 | h2
        · exact Finset.disjoint_right.mp hT12_disj h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hvu⟩
          exact fun hvT1 => Finset.disjoint_right.mp (htree_disj_W (L u) (hL_not_W u hu)) hvu
            (by rw [hW_eq]; exact Finset.mem_union_left _ hvT1)
      · refine Finset.disjoint_right.mpr fun v hv => ?_
        rcases Finset.mem_union.mp (hT2_asm_sub hv) with h1 | h2
        · exact Finset.disjoint_right.mp hW_left_disj_W (by rw [hW_eq]; exact Finset.mem_union_right _ h1)
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hvu⟩
          intro hvL
          rcases Finset.mem_biUnion.mp (hW_left_sub hvL) with ⟨r, hr, hvr⟩
          exact Finset.disjoint_left.mp (hleft_priv_disj r hr u hu) hvr hvu
    have hdisj_T1Wleft_base : Disjoint (pathListVerts (T1 ++ W_left))
        (pathListVerts (assemble (fun _ => false) T2)) := by
      rw [pathListVerts_append]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · refine Finset.disjoint_right.mpr fun v hv => ?_
        rcases Finset.mem_union.mp (hT2_base_sub hv) with h1 | h2
        · exact Finset.disjoint_right.mp hT12_disj h1
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hvu⟩
          exact fun hvT1 => Finset.disjoint_right.mp (htree_disj_W (L u) (hL_not_W u hu)) hvu
            (by rw [hW_eq]; exact Finset.mem_union_left _ hvT1)
      · refine Finset.disjoint_right.mpr fun v hv => ?_
        rcases Finset.mem_union.mp (hT2_base_sub hv) with h1 | h2
        · exact Finset.disjoint_right.mp hW_left_disj_W (by rw [hW_eq]; exact Finset.mem_union_right _ h1)
        · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hvu⟩
          intro hvL
          rcases Finset.mem_biUnion.mp (hW_left_sub hvL) with ⟨r, hr, hvr⟩
          exact Finset.disjoint_left.mp (hleft_priv_disj r hr u hu) hvr hvu
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact pairwise_disj_append (pairwise_disj_append hT1_pw hW_left_pw hdisj_T1_Wleft)
        hT2_asm_pw hdisj_T1Wleft_T2
    · -- Internal vertices equal E
      rw [pathListInternals_append, pathListInternals_append, hW_left_int, hT2_asm_int]
      ext z
      constructor
      · intro hz
        simp only [mem_union, Finset.mem_biUnion] at hz
        rcases hz with (hzT1 | ⟨r, _, hzr⟩) | (hzT2 | ⟨u, _, hzu⟩)
        · rw [← pathListVerts_sdiff_C] at hzT1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hzT1).2⟩
        · exact hE_rem_sub (buildForestTree_internalVerts_sub ord L R hL_ord hR_ord r hzr)
        · exact hT2_int_sub_E hzT2
        · exact hE_rem_sub (buildForestTree_internalVerts_sub ord L R hL_ord hR_ord (L u) hzu)
      · intro hzE
        by_cases hzW : z ∈ W
        · have hzW_sdiff : z ∈ W \ C := Finset.mem_sdiff.mpr ⟨hzW, hEC z hzE⟩
          rw [show W \ C = pathListInternals T1 ∪ pathListInternals T2 by
            rw [hW_eq, Finset.union_sdiff_distrib, pathListVerts_sdiff_C, pathListVerts_sdiff_C]] at hzW_sdiff
          rcases Finset.mem_union.mp hzW_sdiff with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h2)
        · have hzRem : z ∈ E_rem := Finset.mem_sdiff.mpr ⟨hzE, hzW⟩
          rcases hE_rem_cover z hzRem with ⟨r, hr, hzr⟩ | ⟨u, hu, hzu⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, hzr⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hzu⟩))
    · -- Connectivity: coreGraph T1 ≤ coreGraph 𝒲
      refine hT1_conn.mono ?_
      intro i j ⟨hne, p, hp, hdir⟩
      exact ⟨hne, p, by simp [hp], hdir⟩
    · -- Core vertex provenance: V(𝒲) ∩ C ⊆ W ∪ E.biUnion S
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvW, hvC⟩
      rw [pathListVerts_append, pathListVerts_append] at hvW
      simp only [mem_union] at hvW
      rcases hvW with (h1 | h2) | h3
      · exact Finset.mem_union_left _ (by rw [hW_eq]; exact Finset.mem_union_left _ h1)
      · rcases Finset.mem_biUnion.mp (hW_left_sub h2) with ⟨r, hr, hvr⟩
        have hsub_r := buildForestTree_vertSet_sub ord S L R
          (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
          hL_ord hR_ord r hvr
        rcases Finset.mem_insert.mp hsub_r with rfl | hbiU
        · exact absurd hvC (hEC v (hE_rem_sub (Finset.mem_filter.mp hr).1))
        · rcases Finset.mem_biUnion.mp hbiU with ⟨p, hp, hvp⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hE_rem_sub hp, hvp⟩)
      · rcases Finset.mem_union.mp (hT2_asm_sub h3) with h3a | h3b
        · exact Finset.mem_union_left _ (by rw [hW_eq]; exact Finset.mem_union_right _ h3a)
        · rcases Finset.mem_biUnion.mp h3b with ⟨u, hu, hvu⟩
          have hsub_u := buildForestTree_vertSet_sub ord S L R
            (fun x hx => hL_mem x (hE_rem_sub hx)) (fun x hx => hR_mem x (hE_rem_sub hx))
            hL_ord hR_ord (L u) hvu
          rcases Finset.mem_insert.mp hsub_u with rfl | hbiU
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨u, hT2_int_sub_E hu, hL_mem u (hT2_int_sub_E hu)⟩)
          · rcases Finset.mem_biUnion.mp hbiU with ⟨p, hp, hvp⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hE_rem_sub hp, hvp⟩)
    · -- Core degree parity shift
      intro i
      unfold coreDeg
      have hdisj1 : Disjoint (pathListEndpoints (T1 ++ W_left) ∩ P i)
          (pathListEndpoints (assemble tog T2) ∩ P i) :=
        hdisj_T1Wleft_T2.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      have hdisj0 : Disjoint (pathListEndpoints (T1 ++ W_left) ∩ P i)
          (pathListEndpoints (assemble (fun _ => false) T2) ∩ P i) :=
        hdisj_T1Wleft_base.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      rw [pathListEndpoints_append (T1 ++ W_left) (assemble tog T2),
        Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj1, Nat.cast_add,
        pathListEndpoints_append (T1 ++ W_left) (assemble (fun _ => false) T2),
        Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj0, Nat.cast_add,
        hT2_asm_par i, add_assoc]
  -- Extract a spanning tree T2_tree ≤ coreGraph hN P T2 and cancel baseline parity p0
  obtain ⟨T2_tree, hT2_le, hT2_isTree⟩ := hT2_conn.exists_isTree_le
  let 𝒲₀ := T1 ++ W_left ++ assemble (fun _ => false) T2
  have h𝒲₀_pw : 𝒲₀.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    (buildFinal (fun _ => false)).1
  let p₀ : Fin N → ZMod 2 := fun i => (coreDeg P 𝒲₀ i : ZMod 2)
  have hp₀_sum : ∑ i : Fin N, p₀ i = 0 := sum_coreDeg_zmod2 hP_disj 𝒲₀ h𝒲₀_pw
  obtain ⟨F, hF_sub, hF_deg⟩ := tree_parity_toggle T2_tree hT2_isTree p₀ hp₀_sum
  -- For each edge e ∈ T2_tree.edgeFinset, choose a witness path in T2 realizing e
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
  -- Show the toggle sum at core i equals ((F.filter (i ∈ ·)).card : ZMod 2) = p₀ i
  have htog_sum : ∀ i : Fin N,
      ((T2.filter tog).map
        (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum = p₀ i := by
    intro i
    let f : CorePath G C → ZMod 2 := fun p => ((p.endpoints ∩ P i).card : ZMod 2)
    have hnd_filt : (T2.filter tog).Nodup := hT2_nodup.filter _
    have hsum_list : ((T2.filter tog).map f).sum =
        ∑ p ∈ (T2.filter tog).toFinset, f p := by
      rw [← List.sum_toFinset _ hnd_filt]
    rw [hsum_list]
    have hbij : ∑ p ∈ (T2.filter tog).toFinset, f p =
        ∑ e ∈ F.attach, f (pathOfEdge e.1 (hF_sub e.2)) := by
      symm
      refine Finset.sum_bij (fun e _ => pathOfEdge e.1 (hF_sub e.2)) ?_ ?_ ?_ ?_
      · intro e _
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hpathOfEdge_mem e.1 (hF_sub e.2), by simp [tog]; exact ⟨e.1, e.2, rfl⟩⟩
      · intro e₁ _ e₂ _ heq
        ext
        have h1 := hpathOfEdge_edge e₁.1 (hF_sub e₁.2)
        have h2 := hpathOfEdge_edge e₂.1 (hF_sub e₂.2)
        rw [← h1, ← h2, heq]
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
      have hstart_iff : p.startVert ∈ P i ↔ a = i :=
        ⟨fun h => coreOf_eq_of_mem hN hP_disj h, fun h => h ▸ hstart_in⟩
      have hend_iff : p.endVert ∈ P i ↔ b = i :=
        ⟨fun h => coreOf_eq_of_mem hN hP_disj h, fun h => h ▸ hend_in⟩
      change ((p.endpoints ∩ P i).card : ZMod 2) = if i ∈ e.1 then (1 : ZMod 2) else 0
      rw [← he_eq]
      by_cases hia : i = a
      · rw [hia]
        have hinter : p.endpoints ∩ P a = {p.startVert} := by
          ext v
          simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton]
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
            simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hv⟩
              · exact absurd (coreOf_eq_of_mem hN hP_disj hv) hab
              · rfl
            · rintro rfl
              exact ⟨Or.inr rfl, hend_in⟩
          simp [hinter]
        · have hinter : p.endpoints ∩ P i = ∅ := by
            ext v
            simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hv
            · exact hia (hstart_iff.mp hv).symm
            · exact hib (hend_iff.mp hv).symm
          have hnotin : i ∉ s(a, b) := by simp [Sym2.mem_iff, hia, hib]
          simp [hinter, hnotin]
    simp_rw [hterm]
    rw [Finset.sum_attach F (fun e => if i ∈ e then (1 : ZMod 2) else 0),
      Finset.sum_boole]
    exact hF_deg i
  obtain ⟨hW_pw, hW_int, hW_conn, hW_prov, hW_par⟩ := buildFinal tog
  refine ⟨T1 ++ W_left ++ assemble tog T2, hW_pw, hW_int, hW_conn, ?_, hW_prov⟩
  intro i
  have h0 : (coreDeg P (T1 ++ W_left ++ assemble tog T2) i : ZMod 2) = 0 := by
    rw [hW_par i, htog_sum i]
    exact zmod2_add_self _
  have h2dvd : 2 ∣ coreDeg P (T1 ++ W_left ++ assemble tog T2) i :=
    (ZMod.natCast_eq_zero_iff _ 2).mp h0
  exact even_iff_two_dvd.mpr h2dvd

/-- Master Reduction Theorem: given disjoint cores `P`, reserves `R i ⊆ P i`, acyclic order `ord`
on `E = univ \ ⋃ P`, two vertex-disjoint spanning families `T1, T2` of core-to-core paths hitting
each `R i` in at most `1` vertex, and pairwise disjoint out-neighbor child sets `S x` (`|S x| ≥ 2`)
avoiding `V(T1 ∪ T2)` and `⋃ R i`, constructs a pairwise vertex-disjoint family `𝒲` of core-to-core
paths covering all of `E` internally, hitting each `R i` in at most `1` vertex, with connected even
core multigraph. -/
theorem alternatingComb_master_reduction
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P R : Fin N → Finset V)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hR_sub : ∀ i : Fin N, R i ⊆ P i)
    (ord : V → ℕ)
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (hT12_R : ∀ i : Fin N, (pathListVerts (T1 ++ T2) ∩ R i).card ≤ 1)
    (S : V → Finset V)
    (hS_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), 2 ≤ (S x).card)
    (hS_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ y ∈ S x, G.Adj x y)
    (hS_ord : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ S x, y ∈ (Finset.univ \ Finset.univ.biUnion P) → ord y < ord x)
    (hS_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P), x ≠ y → Disjoint (S x) (S y))
    (hS_disj_W : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      Disjoint (S x) (pathListVerts (T1 ++ T2)))
    (hS_disj_R : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ i : Fin N,
      Disjoint (S x) (R i)) :
    ∃ 𝒲 : List (CorePath G (Finset.univ.biUnion P)),
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = Finset.univ \ Finset.univ.biUnion P ∧
      (coreGraph hN P 𝒲).Connected ∧
      (∀ i : Fin N, Even (coreDeg P 𝒲 i)) ∧
      (∀ i : Fin N, (pathListVerts 𝒲 ∩ R i).card ≤ 1) := by
  obtain ⟨𝒲, hpw, hint, hconn, heven, hprov⟩ :=
    alternatingComb_master_reduction_general G N hN P hP_disj ord T1 T2 hT1_pw hT2_pw hT12_disj
      hT1_conn hT2_conn S hS_card hS_adj hS_ord hS_disj hS_disj_W
  refine ⟨𝒲, hpw, hint, hconn, heven, fun i => ?_⟩
  have hsub : pathListVerts 𝒲 ∩ R i ⊆ pathListVerts (T1 ++ T2) ∩ R i := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvW, hvR⟩
    have hvC : v ∈ Finset.univ.biUnion P :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hR_sub i hvR⟩
    rcases Finset.mem_union.mp (hprov (Finset.mem_inter.mpr ⟨hvW, hvC⟩)) with h1 | h2
    · exact Finset.mem_inter.mpr ⟨h1, hvR⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨x, hx, hvx⟩
      exact absurd hvR (Finset.disjoint_left.mp (hS_disj_R x hx i) hvx)
  exact (Finset.card_le_card hsub).trans (hT12_R i)

/-- Reserve-bound variant of the Master Reduction Theorem (Theorem 2.3): when `T1 ∪ T2` hits each
`R i` in at most `k₁` vertices and `⋃_{x ∈ E} S x` hits each `R i` in at most `k₂` vertices,
`𝒲` hits each `R i` in at most `k₁ + k₂` vertices. -/
theorem alternatingComb_master_reduction_reserve_bound
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P R : Fin N → Finset V) (k₁ k₂ : ℕ)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hR_sub : ∀ i : Fin N, R i ⊆ P i)
    (ord : V → ℕ)
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (hT12_R : ∀ i : Fin N, (pathListVerts (T1 ++ T2) ∩ R i).card ≤ k₁)
    (S : V → Finset V)
    (hS_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), 2 ≤ (S x).card)
    (hS_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ y ∈ S x, G.Adj x y)
    (hS_ord : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ S x, y ∈ (Finset.univ \ Finset.univ.biUnion P) → ord y < ord x)
    (hS_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P), x ≠ y → Disjoint (S x) (S y))
    (hS_disj_W : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      Disjoint (S x) (pathListVerts (T1 ++ T2)))
    (hS_R : ∀ i : Fin N, ((Finset.univ \ Finset.univ.biUnion P).biUnion S ∩ R i).card ≤ k₂) :
    ∃ 𝒲 : List (CorePath G (Finset.univ.biUnion P)),
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = Finset.univ \ Finset.univ.biUnion P ∧
      (coreGraph hN P 𝒲).Connected ∧
      (∀ i : Fin N, Even (coreDeg P 𝒲 i)) ∧
      (∀ i : Fin N, (pathListVerts 𝒲 ∩ R i).card ≤ k₁ + k₂) := by
  obtain ⟨𝒲, hpw, hint, hconn, heven, hprov⟩ :=
    alternatingComb_master_reduction_general G N hN P hP_disj ord T1 T2 hT1_pw hT2_pw hT12_disj
      hT1_conn hT2_conn S hS_card hS_adj hS_ord hS_disj hS_disj_W
  refine ⟨𝒲, hpw, hint, hconn, heven, fun i => ?_⟩
  have hsub : pathListVerts 𝒲 ∩ R i ⊆
      (pathListVerts (T1 ++ T2) ∩ R i) ∪
      ((Finset.univ \ Finset.univ.biUnion P).biUnion S ∩ R i) := by
    intro v hv
    rcases Finset.mem_inter.mp hv with ⟨hvW, hvR⟩
    have hvC : v ∈ Finset.univ.biUnion P :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hR_sub i hvR⟩
    rcases Finset.mem_union.mp (hprov (Finset.mem_inter.mpr ⟨hvW, hvC⟩)) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, hvR⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h2, hvR⟩)
  calc
    (pathListVerts 𝒲 ∩ R i).card
      ≤ ((pathListVerts (T1 ++ T2) ∩ R i) ∪
          ((Finset.univ \ Finset.univ.biUnion P).biUnion S ∩ R i)).card := Finset.card_le_card hsub
    _ ≤ (pathListVerts (T1 ++ T2) ∩ R i).card +
          ((Finset.univ \ Finset.univ.biUnion P).biUnion S ∩ R i).card := Finset.card_union_le _ _
    _ ≤ k₁ + k₂ := Nat.add_le_add (hT12_R i) (hS_R i)

end MasterReductionTheorems

end MasterReduction

end BoundedTreeAlphaToughness


import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Bounded Tree-Independence Toughness

Standard textbook definitions on finite simple graphs `SimpleGraph V`:
- `IsTough G τ`: Chvátal's toughness condition (`τ * c(G - S) ≤ |S|` for every separating set `S`).
- `IsKConnected G k`: `k`-vertex-connectivity (`|V| > k` and `G - S` connected for `|S| < k`).
- `TreeDecomposition G`: Robertson–Seymour tree decomposition over a finite tree `(I, T)`.
- `HasTreeAlphaLe G b`: tree-independence number at most `b`.
- `HasTreewidthLt G w`: treewidth strictly less than `w - 1` (all bags of size `< w`).
- `IsHamiltonConnected G`, `IsRHamiltonian G r`, `MaxInducedTreeLe G t`.
- `IsConnectedDominatingSet G D`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

section GraphDefs

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The induced subgraph of `G` obtained by deleting a finite vertex set `S`. -/
abbrev deleteVerts (G : SimpleGraph V) (S : Finset V) : SimpleGraph {v : V // v ∉ S} :=
  G.induce {v : V | v ∉ S}

/-- Number of connected components of a finite simple graph. -/
noncomputable def numComponents {W : Type*} [Fintype W] (H : SimpleGraph W) : ℕ :=
  Nat.card H.ConnectedComponent

/-- Chvátal's toughness: `G` is `τ`-tough if every vertex cut `S` disconnecting `G` into
`c ≥ 2` components satisfies `τ * c ≤ |S|`. (Complete graphs are vacuously `τ`-tough.) -/
def IsTough (G : SimpleGraph V) (τ : ℝ) : Prop :=
  ∀ S : Finset V, 2 ≤ numComponents (deleteVerts G S) →
    τ * (numComponents (deleteVerts G S) : ℝ) ≤ (S.card : ℝ)

/-- Vertex `k`-connectivity: `|V| > k` and deleting fewer than `k` vertices leaves a connected graph. -/
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (deleteVerts G S).Connected

/-- A graph `G` is Hamilton-connected if every pair of distinct vertices is joined by a
Hamiltonian path. -/
def IsHamiltonConnected (G : SimpleGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian

/-- A graph `G` is `r`-Hamiltonian if deleting at most `r` vertices always leaves a
Hamiltonian graph. -/
def IsRHamiltonian (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ r → (deleteVerts G S).IsHamiltonian

/-- Every induced tree in `G` has at most `t` vertices. -/
def MaxInducedTreeLe (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).IsTree → S.card ≤ t

/-- A nonempty connected dominating set `D ⊆ V` of `G`. -/
def IsConnectedDominatingSet (G : SimpleGraph V) (D : Finset V) : Prop :=
  D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧
    ∀ v : V, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

/-- A finite tree decomposition `(I, T, bag)` of `G`. -/
structure TreeDecomposition (G : SimpleGraph V) where
  /-- Index set of bags (in `Type 0` without loss of generality, since `V` is finite). -/
  I : Type
  instFintype : Fintype I
  instDecidableEq : DecidableEq I
  /-- Decomposition tree on `I`. -/
  T : SimpleGraph I
  isTree : T.IsTree
  /-- Bag assigned to each tree node. -/
  bag : I → Finset V
  /-- Every vertex belongs to at least one bag. -/
  cover : ∀ v : V, ∃ i : I, v ∈ bag i
  /-- Every edge has both endpoints in a common bag. -/
  edge_mem : ∀ ⦃u v : V⦄, G.Adj u v → ∃ i : I, u ∈ bag i ∧ v ∈ bag i
  /-- Running intersection: the bags containing `v` induce a connected subtree of `T`. -/
  running_intersection : ∀ v : V, (T.induce {i : I | v ∈ bag i}).Connected

attribute [instance] TreeDecomposition.instFintype TreeDecomposition.instDecidableEq

/-- `G` has tree-independence number at most `b` (every independent subset of every bag
has size at most `b`). -/
def HasTreeAlphaLe (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ D : TreeDecomposition G, ∀ i : D.I, ∀ s : Finset V,
    s ⊆ D.bag i → G.IsIndepSet (s : Set V) → s.card ≤ b

/-- `G` admits a tree decomposition in which every bag has strictly fewer than `w` vertices. -/
def HasTreewidthLt (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ D : TreeDecomposition G, ∀ i : D.I, (D.bag i).card < w

/-- Every independent set of `G` has size at most `b`. -/
def IndepNumLe (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ b

/-- Equivalence between `IndepNumLe` and Mathlib's `G.indepNum ≤ b`. -/
omit [DecidableEq V] in
lemma indepNumLe_iff_indepNum_le (G : SimpleGraph V) (b : ℕ) :
    IndepNumLe G b ↔ G.indepNum ≤ b := by
  constructor
  · intro h
    rw [SimpleGraph.indepNum]
    apply csSup_le
    · exact ⟨0, ∅, ⟨by simp [SimpleGraph.IsIndepSet], by simp⟩⟩
    · rintro n ⟨s, hs⟩
      rw [← hs.card_eq]
      exact h s hs.isIndepSet
  · intro h s hs
    have hmem : s.card ∈ {n | ∃ t : Finset V, G.IsNIndepSet n t} := ⟨s, hs, rfl⟩
    have hbdd : BddAbove {n | ∃ t : Finset V, G.IsNIndepSet n t} := by
      refine ⟨Fintype.card V, ?_⟩
      rintro n ⟨t, ht⟩
      rw [← ht.card_eq]
      exact Finset.card_le_univ t
    exact le_trans (le_csSup hbdd hmem) h

/-- Induced subgraph monotonicity of `HasTreeAlphaLe`: deleting vertices cannot increase
tree-independence number. -/
omit [Fintype V] in
lemma HasTreeAlphaLe.induce {G : SimpleGraph V} {b : ℕ} (h : HasTreeAlphaLe G b)
    (P : Set V) [Fintype P] [DecidableEq P] :
    HasTreeAlphaLe (G.induce P) b := by
  classical
  obtain ⟨D, hD⟩ := h
  refine ⟨{
    I := D.I
    instFintype := D.instFintype
    instDecidableEq := D.instDecidableEq
    T := D.T
    isTree := D.isTree
    bag := fun i => Finset.univ.filter (fun x : P => (x : V) ∈ D.bag i)
    cover := fun x => by
      obtain ⟨i, hi⟩ := D.cover x.1
      exact ⟨i, by simp [hi]⟩
    edge_mem := fun u v huv => by
      obtain ⟨i, hu, hv⟩ := D.edge_mem huv
      exact ⟨i, by simpa using hu, by simpa using hv⟩
    running_intersection := fun x => by
      have heq : {i : D.I | x ∈ Finset.univ.filter (fun y : P => (y : V) ∈ D.bag i)} =
          {i : D.I | (x : V) ∈ D.bag i} := by
        ext i; simp
      rw [heq]
      exact D.running_intersection x.1
  }, ?_⟩
  intro i s hs hind
  let s' : Finset V := s.image Subtype.val
  have hs'sub : s' ⊆ D.bag i := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have := hs hx
    simpa using this
  have hs'ind : G.IsIndepSet (s' : Set V) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h => huv (congrArg Subtype.val h)
    exact hind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
  have hcard : s'.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
  rw [← hcard]
  exact hD i s' hs'sub hs'ind

/-- Deleting at most `r` vertices lowers toughness by at most `r / 2`. -/
lemma IsTough.of_deleteVerts {G : SimpleGraph V} {τ : ℝ} (hτ : IsTough G τ)
    (R : Finset V) :
    IsTough (deleteVerts G R) (τ - (R.card : ℝ) / 2) := by
  classical
  intro S hS
  -- Vertices deleted from G in total: R ∪ S.image Subtype.val
  let S' : Finset V := S.image Subtype.val
  let T : Finset V := R ∪ S'
  have hdisj : Disjoint R S' := by
    rw [Finset.disjoint_left]
    intro v hvR hvS'
    rcases Finset.mem_image.mp hvS' with ⟨x, _, rfl⟩
    exact x.2 hvR
  have hTcard : T.card = R.card + S.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S Subtype.val_injective]
  -- Iso between deleteVerts (deleteVerts G R) S and deleteVerts G T
  let e : {x : {v : V // v ∉ R} // x ∉ S} ≃ {v : V // v ∉ T} :=
    { toFun := fun y => ⟨y.1.1, by
        intro hmem
        rcases Finset.mem_union.mp hmem with hR | hS'
        · exact y.1.2 hR
        · rcases Finset.mem_image.mp hS' with ⟨z, hz, hzval⟩
          have : z = y.1 := Subtype.ext hzval
          exact y.2 (this ▸ hz)⟩
      invFun := fun y => ⟨⟨y.1, fun hR => y.2 (Finset.mem_union_left _ hR)⟩, fun hS =>
        y.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem Subtype.val hS))⟩
      left_inv := fun y => by ext; rfl
      right_inv := fun y => by ext; rfl }
  let iso : deleteVerts (deleteVerts G R) S ≃g deleteVerts G T :=
    { toEquiv := e
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hc : numComponents (deleteVerts (deleteVerts G R) S) = numComponents (deleteVerts G T) := by
    unfold numComponents
    exact Nat.card_congr iso.connectedComponentEquiv
  rw [hc] at hS ⊢
  have hG := hτ T hS
  rw [hTcard, Nat.cast_add] at hG
  have hc2 : (2 : ℝ) ≤ (numComponents (deleteVerts G T) : ℝ) := by exact_mod_cast hS
  have hR0 : (0 : ℝ) ≤ (R.card : ℝ) := Nat.cast_nonneg _
  nlinarith

end GraphDefs

end BoundedTreeAlphaToughness

import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.ChvatalErdos
import BoundedTreeAlphaToughness.CorePacking
import BoundedTreeAlphaToughness.ReserveAndHall
import BoundedTreeAlphaToughness.FractionalTrees
import BoundedTreeAlphaToughness.SubcubicRounding
import BoundedTreeAlphaToughness.ShortcutAndMatroid
import BoundedTreeAlphaToughness.AlternatingComb
import BoundedTreeAlphaToughness.FlexibleAbsorption
import BoundedTreeAlphaToughness.Corollaries

/-!
# Toughness, Induced Stars, Clique Joins, and $(K_{1,d} \cup P_1)$-Free Graphs

This module provides end-to-end, zero-sorry Lean 4 formalizations (parameterized by any
`TConnectorPacker c_conn d_conn` with `1 ≤ c_conn`) of:
1. Block-partitioned core reserves (`exists_block_partitioned_cds`, Lemma 3).
2. A shared core-only pool routing and depth-1 alternating-comb absorption engine
   (`coreOnly_pools_hamiltonian`, `coreOnly_pools_hamiltonConnected`).
3. Hamiltonicity and Hamilton-connectedness for graphs that become `K_{1,b+1}`-free after
   deleting at most `h` vertices (`starFree_modulator_hamiltonian`,
   `starFree_modulator_hamiltonConnected`), with polynomial threshold `O(b^5 + b^2 h)`.
4. Connectivity thresholds for `K_{1,r+1}`-free graphs and line graphs of rank-`r` hypergraphs
   (`starFree_connectivity_hamiltonian`, `kaiserVrana_rankR_lineGraph_hamiltonian`).
5. Clique-join extension (`cliqueJoin_starFree_hamiltonian`,
   `cliqueJoin_starFree_hamiltonConnected`), general complete-join transfer
   (`completeJoin_transfer_hamiltonian`, `completeJoin_transfer_hamiltonConnected`),
   the co-component dichotomy (`coConnected_starPlusIsolate_dichotomy`), and the
   `(K_{1,d} ∪ P_1)`-free toughness theorem (`starPlusIsolate_tough_hamiltonian`,
   `starPlusIsolate_tough_hamiltonConnected`, `starPlusIsolate_tough_rHamiltonian`).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u v

/-! ## Section 1: Graph Definitions, Equivalences, and Parameter Hierarchy -/

section StarDefs

variable {V : Type u}

/-- `G` is `K_{1,d}`-free: no vertex has an independent neighborhood of size `d`. -/
def IsStarFree (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ (v : V) (I : Finset V), (∀ x ∈ I, G.Adj v x) → G.IsIndepSet (I : Set V) → I.card < d

/-- `G` is `(K_{1,d} ∪ P_1)`-free: no induced `K_{1,d}` has an anticomplete vertex outside it. -/
def IsStarPlusIsolateFree (G : SimpleGraph V) (d : ℕ) : Prop :=
  ¬ ∃ (v w : V) (I : Finset V),
      I.card = d ∧ (∀ x ∈ I, G.Adj v x) ∧ G.IsIndepSet (I : Set V) ∧
      w ≠ v ∧ ¬ G.Adj w v ∧ ∀ x ∈ I, ¬ G.Adj w x

/-- `G` is co-connected if its complement graph `Gᶜ` is connected. -/
def IsCoConnected (G : SimpleGraph V) : Prop :=
  Gᶜ.Connected

/-- `G` is `r`-Hamilton-connected if deleting at most `r` vertices leaves a Hamilton-connected graph. -/
def IsRHamiltonConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ r → IsHamiltonConnected (deleteVerts G S)

/-- Complete join `A ∨ B` of two graphs on the disjoint union `V₁ ⊕ V₂`. -/
def graphJoin {V₁ : Type u} {V₂ : Type v} (A : SimpleGraph V₁) (B : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | Sum.inl x, Sum.inl y => A.Adj x y
    | Sum.inr x, Sum.inr y => B.Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    rintro (x | x) (y | y) h
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨by
    rintro (x | x) h
    · exact A.loopless.irrefl x h
    · exact B.loopless.irrefl x h⟩

/-- Line graph (intersection graph) of a hypergraph `e : ι → Finset α`: two distinct hyperedges
are adjacent iff their vertex sets intersect. -/
def hypergraphLineGraph {ι α : Type*} [DecidableEq α] (e : ι → Finset α) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ¬ Disjoint (e i) (e j)
  symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun h => hnd h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Explicit star graph `K_{1,d}` on `Option (Fin d)` (`none` is the center, `some i` are leaves). -/
def starGraph (d : ℕ) : SimpleGraph (Option (Fin d)) where
  Adj
    | none, some _ => True
    | some _, none => True
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

lemma isStarFree_iff_no_exact_star {G : SimpleGraph V} {d : ℕ} :
    IsStarFree G d ↔
      ¬ ∃ (v : V) (I : Finset V),
        I.card = d ∧ (∀ x ∈ I, G.Adj v x) ∧ G.IsIndepSet (I : Set V) := by
  constructor
  · rintro h ⟨v, I, hcard, hadj, hind⟩
    have := h v I hadj hind
    omega
  · intro h v I hadj hind
    by_contra hge
    push Not at hge
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq hge
    exact h ⟨v, J, hJcard, fun x hx => hadj x (hJI hx), hind.mono hJI⟩

lemma isStarFree_iff_no_starGraph_embedding {G : SimpleGraph V} {d : ℕ} :
    IsStarFree G d ↔ ¬ Nonempty (starGraph d ↪g G) := by
  classical
  rw [isStarFree_iff_no_exact_star]
  constructor
  · rintro h ⟨f⟩
    let v : V := f none
    let I : Finset V := Finset.univ.image (fun i : Fin d => f (some i))
    apply h
    refine ⟨v, I, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun i j hij => Option.some.inj (f.injective hij)),
        Finset.card_univ, Fintype.card_fin]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact f.map_rel_iff.mpr trivial
    · intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, _, rfl⟩
      exact f.map_rel_iff.mp hadj
  · rintro h ⟨v, I, hcard, hadj, hind⟩
    apply h
    let e : Fin d ≃ {x : V // x ∈ I} := (I.equivFinOfCardEq hcard).symm
    let toFun : Option (Fin d) → V
      | none => v
      | some i => (e i).1
    have hinj : Function.Injective toFun := by
      rintro (_ | i) (_ | j) heq
      · rfl
      · exfalso
        dsimp only [toFun] at heq
        have : G.Adj v v := heq ▸ hadj (e j).1 (e j).2
        exact G.loopless.irrefl v this
      · exfalso
        dsimp only [toFun] at heq
        have : G.Adj v v := heq.symm ▸ hadj (e i).1 (e i).2
        exact G.loopless.irrefl v this
      · exact congrArg some (e.injective (Subtype.ext heq))
    refine ⟨⟨⟨toFun, hinj⟩, ?_⟩⟩
    rintro (_ | i) (_ | j)
    · simp [toFun, starGraph]
    · simp [toFun, starGraph, hadj (e j).1 (e j).2]
    · simp [toFun, starGraph, (hadj (e i).1 (e i).2).symm]
    · simp only [toFun, starGraph, iff_false]
      intro hadj'
      have hne : (e i).1 ≠ (e j).1 := G.ne_of_adj hadj'
      exact hind (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2) hne hadj'

lemma isStarFree_iff_neighbor_indepNumLe {G : SimpleGraph V} {d : ℕ} (hd : 1 ≤ d) :
    IsStarFree G d ↔ ∀ v : V, IndepNumLe (G.induce (G.neighborSet v)) (d - 1) := by
  classical
  constructor
  · intro h v s hs
    let I : Finset V := s.image Subtype.val
    have hIadj : ∀ x ∈ I, G.Adj v x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
      exact y.2
    have hIind : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun hab => hxy (congrArg Subtype.val hab))
    have hlt := h v I hIadj hIind
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hlt
    omega
  · intro h v I hadj hind
    let f : {x : V // x ∈ I} → G.neighborSet v := fun x => ⟨x.1, hadj x.1 x.2⟩
    have hfinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
    let s : Finset (G.neighborSet v) := I.attach.image f
    have hscard : s.card = I.card := by
      dsimp only [s]
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
    have hsind : (G.induce (G.neighborSet v)).IsIndepSet (s : Set (G.neighborSet v)) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact hind (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b.2)
        (fun hab => hxy (Subtype.ext hab))
    have hle := h v s hsind
    rw [hscard] at hle
    omega

lemma isStarFree_succ_iff_closedNeighbor_indepNumLe {G : SimpleGraph V} {b : ℕ} (hb : 1 ≤ b) :
    IsStarFree G (b + 1) ↔
      ∀ v : V, IndepNumLe (G.induce {x : V | x = v ∨ G.Adj v x}) b := by
  classical
  constructor
  · intro h v s hs
    let vSub : {x : V // x = v ∨ G.Adj v x} := ⟨v, Or.inl rfl⟩
    by_cases hv : vSub ∈ s
    · have hs1 : s.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a ha b' hb' => ?_
        have hEq : ∀ x ∈ s, x = vSub := by
          intro x hx
          by_contra hne
          rcases x.2 with hxv | hadj
          · exact hne (Subtype.ext hxv)
          · exact hs (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hx) (Ne.symm hne) hadj
        exact (hEq a ha).trans (hEq b' hb').symm
      omega
    · let I : Finset V := s.image Subtype.val
      have hIadj : ∀ x ∈ I, G.Adj v x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases y.2 with hEq | hadj
        · have hyEq : y = vSub := Subtype.ext hEq
          exact absurd (hyEq ▸ hy) hv
        · exact hadj
      have hIind : G.IsIndepSet (I : Set V) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb')
          (fun hab => hxy (congrArg Subtype.val hab))
      have hlt := h v I hIadj hIind
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hlt
      omega
  · intro h v I hadj hind
    let f : {x : V // x ∈ I} → {x : V // x = v ∨ G.Adj v x} := fun x => ⟨x.1, Or.inr (hadj x.1 x.2)⟩
    have hfinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
    let s : Finset {x : V // x = v ∨ G.Adj v x} := I.attach.image f
    have hscard : s.card = I.card := by
      dsimp only [s]
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
    have hsind : (G.induce {x : V | x = v ∨ G.Adj v x}).IsIndepSet (s : Set {x : V // x = v ∨ G.Adj v x}) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', _, rfl⟩
      exact hind (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b'.2)
        (fun hab => hxy (Subtype.ext hab))
    have hle := h v s hsind
    rw [hscard] at hle
    omega

lemma IsStarFree.mono {G : SimpleGraph V} {d₁ d₂ : ℕ} (h : IsStarFree G d₁) (hle : d₁ ≤ d₂) :
    IsStarFree G d₂ :=
  fun v I hadj hind => lt_of_lt_of_le (h v I hadj hind) hle

lemma IsStarFree.induce {G : SimpleGraph V} {d : ℕ} (h : IsStarFree G d) (S : Set V) :
    IsStarFree (G.induce S) d := by
  classical
  intro v I hadj hind
  let I' : Finset V := I.image Subtype.val
  have hcard : I'.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hcard]
  refine h v.1 I' ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact hadj y hy
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      (fun hab => hxy (congrArg Subtype.val hab))

lemma IsStarFree.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (e : G ≃g H) (hH : IsStarFree H d) : IsStarFree G d := by
  classical
  intro v I hadj hind
  let I' : Finset W := I.image e
  have hcard : I'.card = I.card := Finset.card_image_of_injective _ e.injective
  rw [← hcard]
  refine hH (e v) I' ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact e.map_rel_iff.mpr (hadj y hy)
  · intro x hx y hy hxy hadj'
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      (fun hab => hxy (congrArg e hab)) (e.map_rel_iff.mp hadj')

lemma isStarFree_of_indepNumLe {G : SimpleGraph V} {b : ℕ} (h : IndepNumLe G b) :
    IsStarFree G (b + 1) :=
  fun _ I _ hind => Nat.lt_succ_of_le (h I hind)

lemma IsStarPlusIsolateFree.induce {G : SimpleGraph V} {d : ℕ}
    (h : IsStarPlusIsolateFree G d) (S : Set V) :
    IsStarPlusIsolateFree (G.induce S) d := by
  classical
  rintro ⟨v, w, I, hcard, hadj, hind, hwne, hwnadj, hwall⟩
  let I' : Finset V := I.image Subtype.val
  apply h
  refine ⟨v.1, w.1, I', ?_, ?_, ?_, fun heq => hwne (Subtype.ext heq), hwnadj, ?_⟩
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact hadj y hy
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      (fun hab => hxy (congrArg Subtype.val hab))
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact hwall y hy

lemma IsTough.mono_graph [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {τ : ℝ}
    (hle : G ≤ H) (hτ0 : 0 ≤ τ) (hG : IsTough G τ) : IsTough H τ := by
  intro S hS
  have hleS : deleteVerts G S ≤ deleteVerts H S := fun _ _ h => hle h
  have hanti : numComponents (deleteVerts H S) ≤ numComponents (deleteVerts G S) :=
    numComponents_anti hleS
  have h2G : 2 ≤ numComponents (deleteVerts G S) := le_trans hS hanti
  have hantiR : (numComponents (deleteVerts H S) : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by
    exact_mod_cast hanti
  exact le_trans (mul_le_mul_of_nonneg_left hantiR hτ0) (hG S h2G)

lemma IsTough.of_iso {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {τ : ℝ} (e : G ≃g H) (hG : IsTough G τ) :
    IsTough H τ := by
  classical
  intro S hS
  let S' : Finset V := S.image e.symm
  have hcard : S'.card = S.card := Finset.card_image_of_injective _ e.symm.injective
  let eqv : {v : V // v ∉ S'} ≃ {w : W // w ∉ S} :=
    { toFun := fun x => ⟨e x.1, fun hxS => x.2 (Finset.mem_image.mpr ⟨e x.1, hxS, e.symm_apply_apply x.1⟩)⟩
      invFun := fun y => ⟨e.symm y.1, fun hyS' => by
        rcases Finset.mem_image.mp hyS' with ⟨w, hw, hwEq⟩
        exact y.2 (e.symm.injective hwEq ▸ hw)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  let iso : deleteVerts G S' ≃g deleteVerts H S :=
    { toEquiv := eqv
      map_rel_iff' := fun {_ _} => e.map_rel_iff }
  have hcomp : numComponents (deleteVerts G S') = numComponents (deleteVerts H S) := by
    unfold numComponents
    exact Nat.card_congr iso.connectedComponentEquiv
  rw [← hcomp, ← hcard]
  exact hG S' (hcomp ▸ hS)

lemma isHamiltonian_of_iso {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : G.IsHamiltonian) :
    H.IsHamiltonian := by
  intro hcard
  have hcard' : Fintype.card V ≠ 1 := by
    rwa [Fintype.card_congr e.toEquiv]
  obtain ⟨a, p, hp⟩ := hG hcard'
  exact ⟨e a, p.map e.toHom, hp.map e.bijective⟩

lemma isHamiltonConnected_of_iso {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (hG : IsHamiltonConnected G) :
    IsHamiltonConnected H := by
  intro u v huv
  have hne : e.symm u ≠ e.symm v := fun h => huv (e.symm.injective h)
  obtain ⟨p, hp⟩ := hG (e.symm u) (e.symm v) hne
  let q := (p.map e.toHom).copy (e.apply_symm_apply u) (e.apply_symm_apply v)
  refine ⟨q, ?_⟩
  have hpath : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy, Walk.support_map]
    exact hp.isPath.support_nodup.map e.injective
  refine hpath.isHamiltonian_of_mem fun w => ?_
  rw [Walk.support_copy, Walk.support_map, List.mem_map]
  exact ⟨e.symm w, hp.mem_support (e.symm w), e.apply_symm_apply w⟩

/-- Every line graph of a rank-`r` hypergraph is `K_{1, r+1}`-free. -/
theorem hypergraphLineGraph_isStarFree {ι α : Type*} [DecidableEq α]
    (e : ι → Finset α) {r : ℕ} (hr : ∀ i : ι, (e i).card ≤ r) :
    IsStarFree (hypergraphLineGraph e) (r + 1) := by
  classical
  intro v I hadj hind
  have hex : ∀ x : {x : ι // x ∈ I}, ∃ a : α, a ∈ e v ∧ a ∈ e x.1 := fun x =>
    Finset.not_disjoint_iff.mp (hadj x.1 x.2).2
  choose f hf_v hf_x using hex
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hnadj := hind (Finset.mem_coe.mpr x.2) (Finset.mem_coe.mpr y.2) hne'
    have hnd : ¬ Disjoint (e x.1) (e y.1) :=
      Finset.not_disjoint_iff.mpr ⟨f x, hf_x x, hxy ▸ hf_x y⟩
    exact hnadj ⟨hne', hnd⟩
  have hsub : (Finset.univ : Finset {x : ι // x ∈ I}).image f ⊆ e v := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
    exact hf_v x
  have hle : I.card ≤ (e v).card := by
    calc I.card = (Finset.univ : Finset {x : ι // x ∈ I}).card := by simp
      _ = ((Finset.univ : Finset {x : ι // x ∈ I}).image f).card :=
          (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (e v).card := Finset.card_le_card hsub
  have hrv := hr v
  omega

end StarDefs

/-! ### Explicit Parameter Hierarchy -/

section StarParams

/-- Number of pairwise disjoint CDSs extracted per core (`s = 4b + 4`). -/
def sStar (b : ℕ) : ℕ :=
  4 * b + 4

/-- Core reserve block size bound `A(b) = 2(2b - 1)(4b + 5) = O(b^2)`. -/
def AStar (b : ℕ) : ℕ :=
  2 * (2 * b - 1) * (4 * b + 5)

/-- Subcubic `T`-connector cut multiplier for `q = 3` trees: `M_3 = 6(3 c_conn + d_conn)`. -/
def M3Star (c_conn d_conn : ℕ) : ℕ :=
  6 * (3 * c_conn + d_conn)

/-- Core connectivity parameter for Theorem 1: `m = 8 M_3 A(b)` (`1152 A(b)` at `c=6, d=6`). -/
def mStar (c_conn d_conn b : ℕ) : ℕ :=
  8 * M3Star c_conn d_conn * AStar b

/-- Exterior neighborhood bound `w = 2bm = O(b^3)` for Theorem 1. -/
def wStar (c_conn d_conn b : ℕ) : ℕ :=
  2 * b * mStar c_conn d_conn b

/-- Exterior-plus-anchors degree bound `W = w + 2h + 2` for Theorem 1. -/
def WStar (c_conn d_conn b h : ℕ) : ℕ :=
  wStar c_conn d_conn b + 2 * h + 2

/-- Residual toughness parameter `t = (18 A(b) + 1) W` for Theorem 1. -/
def tStar (c_conn d_conn b h : ℕ) : ℕ :=
  (18 * AStar b + 1) * WStar c_conn d_conn b h

/-- Explicit toughness threshold `f(b, h) = (18 A(b) + 1)(w + 2h + 2) + h / 2 = O(b^5 + b^2 h)`
for `K_{1,b+1}`-free graphs with an `h`-vertex modulator. -/
noncomputable def starModThreshold (c_conn d_conn b h : ℕ) : ℝ :=
  (tStar c_conn d_conn b h : ℝ) + (h : ℝ) / 2

/-- Subcubic `T`-connector cut multiplier for `q = 5` trees: `M_5 = 6(5 c_conn + d_conn)`. -/
def M5Join (c_conn d_conn : ℕ) : ℕ :=
  6 * (5 * c_conn + d_conn)

/-- Core connectivity parameter for Lemma 3.1 (`A ∨ K_k`): `m = 8 M_5 A(b)`. -/
def mJoin (c_conn d_conn b : ℕ) : ℕ :=
  8 * M5Join c_conn d_conn * AStar b

/-- Exterior degree bound `w = 2bm = O(b^3)` for Lemma 3.1. -/
def wJoin (c_conn d_conn b : ℕ) : ℕ :=
  2 * b * mJoin c_conn d_conn b

/-- Explicit toughness threshold `Θ(b) = (20 A(b) + 1) w_Join(b) = O(b^5)` for `A ∨ K_k`
with `K_{1,b+1}`-free `A`. -/
def cliqueJoinThreshold (c_conn d_conn b : ℕ) : ℝ :=
  (((20 * AStar b + 1) * wJoin c_conn d_conn b : ℕ) : ℝ)

/-- Explicit toughness threshold `Φ(d) = Θ(d^2 - 1) = O(d^{10}) ≤ O(d^{14})` for
`(K_{1,d} ∪ P_1)`-free graphs (`d ≥ 2`). -/
def starPlusIsolateThreshold (c_conn d_conn d : ℕ) : ℝ :=
  cliqueJoinThreshold c_conn d_conn (d ^ 2 - 1)

lemma AStar_ge {b : ℕ} (hb : 1 ≤ b) : 18 ≤ AStar b := by
  unfold AStar
  have h1 : 1 ≤ 2 * b - 1 := by omega
  have h2 : 9 ≤ 4 * b + 5 := by omega
  nlinarith

lemma AStar_pos {b : ℕ} (hb : 1 ≤ b) : 1 ≤ AStar b := by
  have := AStar_ge hb; omega

lemma M3Star_ge {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) : 18 ≤ M3Star c_conn d_conn := by
  unfold M3Star; omega

lemma M5Join_ge {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) : 30 ≤ M5Join c_conn d_conn := by
  unfold M5Join; omega

lemma five_AStar_le_mStar {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    5 * AStar b ≤ mStar c_conn d_conn b := by
  unfold mStar
  have hM := M3Star_ge (d_conn := d_conn) hc
  nlinarith

lemma five_AStar_le_mJoin {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    5 * AStar b ≤ mJoin c_conn d_conn b := by
  unfold mJoin
  have hM := M5Join_ge (d_conn := d_conn) hc
  nlinarith

lemma mStar_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    1 ≤ mStar c_conn d_conn b := by
  have h1 := AStar_pos hb
  have h2 := five_AStar_le_mStar (d_conn := d_conn) (b := b) hc
  omega

lemma mJoin_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    1 ≤ mJoin c_conn d_conn b := by
  have h1 := AStar_pos hb
  have h2 := five_AStar_le_mJoin (d_conn := d_conn) (b := b) hc
  omega

lemma wStar_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    1 ≤ wStar c_conn d_conn b := by
  unfold wStar
  have hm := mStar_pos (d_conn := d_conn) hc hb
  nlinarith

lemma wJoin_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    1 ≤ wJoin c_conn d_conn b := by
  unfold wJoin
  have hm := mJoin_pos (d_conn := d_conn) hc hb
  nlinarith

lemma one_lt_cliqueJoinThreshold {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    1 < cliqueJoinThreshold c_conn d_conn b := by
  unfold cliqueJoinThreshold
  have hA := AStar_pos hb
  have hw := wJoin_pos (d_conn := d_conn) hc hb
  have hnat : 1 < (20 * AStar b + 1) * wJoin c_conn d_conn b := by nlinarith
  exact_mod_cast hnat

lemma AStar_le_twenty_sq {b : ℕ} (hb : 1 ≤ b) :
    (AStar b : ℝ) ≤ 20 * (b : ℝ) ^ 2 := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h2b : ((2 * b - 1 : ℕ) : ℝ) = 2 * (b : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * b)]; push_cast; ring
  have hA_eq : (AStar b : ℝ) = 2 * (2 * (b : ℝ) - 1) * (4 * (b : ℝ) + 5) := by
    unfold AStar; rw [Nat.cast_mul, Nat.cast_mul, h2b]; push_cast; ring
  rw [hA_eq]
  nlinarith [sq_nonneg (2 * (b : ℝ) - 3)]

/-- Explicit `O(b^5 + b^2 h)` polynomial envelope for `starModThreshold`. -/
theorem starModThreshold_le_poly (c_conn d_conn : ℕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ b h : ℕ, 1 ≤ b →
      starModThreshold c_conn d_conn b h ≤ C₁ * (b : ℝ) ^ 5 + C₂ * (b : ℝ) ^ 2 * (h : ℝ) := by
  set M3 : ℝ := (M3Star c_conn d_conn : ℝ)
  set C₁ : ℝ := 361 * (320 * M3 + 2)
  set C₂ : ℝ := 723
  refine ⟨C₁, C₂, by positivity, by positivity, fun b h hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hA_le : (AStar b : ℝ) ≤ 20 * (b : ℝ) ^ 2 := AStar_le_twenty_sq hb
  have hm_le : (mStar c_conn d_conn b : ℝ) ≤ 160 * M3 * (b : ℝ) ^ 2 := by
    have hm_eq : (mStar c_conn d_conn b : ℝ) = 8 * M3 * (AStar b : ℝ) := by
      unfold mStar; dsimp [M3]; push_cast; ring
    rw [hm_eq]
    have hM0 : 0 ≤ 8 * M3 := by positivity
    calc 8 * M3 * (AStar b : ℝ) ≤ 8 * M3 * (20 * (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA_le hM0
      _ = 160 * M3 * (b : ℝ) ^ 2 := by ring
  have hw_le : (wStar c_conn d_conn b : ℝ) ≤ 320 * M3 * (b : ℝ) ^ 3 := by
    have hw_eq : (wStar c_conn d_conn b : ℝ) = 2 * (b : ℝ) * (mStar c_conn d_conn b : ℝ) := by
      unfold wStar; push_cast; ring
    rw [hw_eq]
    have hb0 : (0 : ℝ) ≤ 2 * (b : ℝ) := by positivity
    calc 2 * (b : ℝ) * (mStar c_conn d_conn b : ℝ)
        ≤ 2 * (b : ℝ) * (160 * M3 * (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hm_le hb0
      _ = 320 * M3 * (b : ℝ) ^ 3 := by ring
  have h18A_le : (18 * (AStar b : ℝ) + 1) ≤ 361 * (b : ℝ) ^ 2 := by nlinarith
  have hW_le : (WStar c_conn d_conn b h : ℝ) ≤ (320 * M3 + 2) * (b : ℝ) ^ 3 + 2 * (h : ℝ) := by
    have hW_eq : (WStar c_conn d_conn b h : ℝ) = (wStar c_conn d_conn b : ℝ) + 2 * (h : ℝ) + 2 := by
      unfold WStar; push_cast; ring
    have hb3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
    rw [hW_eq]
    linarith
  have ht_eq : (tStar c_conn d_conn b h : ℝ) =
      (18 * (AStar b : ℝ) + 1) * (WStar c_conn d_conn b h : ℝ) := by
    unfold tStar; push_cast; ring
  have ht_le : (tStar c_conn d_conn b h : ℝ) ≤
      (361 * (b : ℝ) ^ 2) * ((320 * M3 + 2) * (b : ℝ) ^ 3 + 2 * (h : ℝ)) := by
    rw [ht_eq]
    exact mul_le_mul h18A_le hW_le (Nat.cast_nonneg _) (by positivity)
  have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  unfold starModThreshold
  dsimp only [C₁, C₂]
  nlinarith

/-- Concrete `c_conn = 6, d_conn = 6` bound matching Theorem 1 (`18,000,000 b^5 + 1000 b^2 h`). -/
theorem starModThreshold_6_6_le {b h : ℕ} (hb : 1 ≤ b) :
    starModThreshold 6 6 b h ≤ 18000000 * (b : ℝ) ^ 5 + 1000 * (b : ℝ) ^ 2 * (h : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hA_le : (AStar b : ℝ) ≤ 20 * (b : ℝ) ^ 2 := AStar_le_twenty_sq hb
  have hm_eq : (mStar 6 6 b : ℝ) = 1152 * (AStar b : ℝ) := by
    unfold mStar M3Star; push_cast; ring
  have hw_le : (wStar 6 6 b : ℝ) ≤ 46080 * (b : ℝ) ^ 3 := by
    have hw_eq : (wStar 6 6 b : ℝ) = 2 * (b : ℝ) * (mStar 6 6 b : ℝ) := by
      unfold wStar; push_cast; ring
    rw [hw_eq, hm_eq]
    have h0 : (0 : ℝ) ≤ 2 * (b : ℝ) * 1152 := by positivity
    calc 2 * (b : ℝ) * (1152 * (AStar b : ℝ))
        = (2 * (b : ℝ) * 1152) * (AStar b : ℝ) := by ring
      _ ≤ (2 * (b : ℝ) * 1152) * (20 * (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA_le h0
      _ = 46080 * (b : ℝ) ^ 3 := by ring
  have h18A : 18 * (AStar b : ℝ) + 1 ≤ 361 * (b : ℝ) ^ 2 := by nlinarith
  have hW_le : (WStar 6 6 b h : ℝ) ≤ 46082 * (b : ℝ) ^ 3 + 2 * (h : ℝ) := by
    have hW_eq : (WStar 6 6 b h : ℝ) = (wStar 6 6 b : ℝ) + 2 * (h : ℝ) + 2 := by
      unfold WStar; push_cast; ring
    have hb3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
    rw [hW_eq]; linarith
  have ht_eq : (tStar 6 6 b h : ℝ) =
      (18 * (AStar b : ℝ) + 1) * (WStar 6 6 b h : ℝ) := by
    unfold tStar; push_cast; ring
  have ht_le : (tStar 6 6 b h : ℝ) ≤
      (361 * (b : ℝ) ^ 2) * (46082 * (b : ℝ) ^ 3 + 2 * (h : ℝ)) := by
    rw [ht_eq]
    exact mul_le_mul h18A hW_le (Nat.cast_nonneg _) (by positivity)
  have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have hb5 : (0 : ℝ) ≤ (b : ℝ) ^ 5 := by positivity
  unfold starModThreshold
  nlinarith

/-- Polynomial envelope `O(d^{10}) ≤ O(d^{14})` for `starPlusIsolateThreshold`. -/
theorem starPlusIsolateThreshold_le_poly (c_conn d_conn : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 2 ≤ d →
      starPlusIsolateThreshold c_conn d_conn d ≤ C * (d : ℝ) ^ 14 := by
  set M5 : ℝ := (M5Join c_conn d_conn : ℝ)
  set C : ℝ := 401 * 320 * M5
  refine ⟨C, by positivity, fun d hd => ?_⟩
  set b : ℕ := d ^ 2 - 1
  have hb : 1 ≤ b := by
    have : 4 ≤ d ^ 2 := by nlinarith
    omega
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hb_le_d2 : (b : ℝ) ≤ (d : ℝ) ^ 2 := by
    have hnat : b ≤ d ^ 2 := Nat.sub_le _ _
    exact_mod_cast hnat
  have hA_le : (AStar b : ℝ) ≤ 20 * (b : ℝ) ^ 2 := AStar_le_twenty_sq hb
  have hw_le : (wJoin c_conn d_conn b : ℝ) ≤ 320 * M5 * (b : ℝ) ^ 3 := by
    have hw_eq : (wJoin c_conn d_conn b : ℝ) = 16 * M5 * (b : ℝ) * (AStar b : ℝ) := by
      unfold wJoin mJoin; dsimp [M5]; push_cast; ring
    rw [hw_eq]
    have h0 : 0 ≤ 16 * M5 * (b : ℝ) := by positivity
    calc 16 * M5 * (b : ℝ) * (AStar b : ℝ)
        ≤ 16 * M5 * (b : ℝ) * (20 * (b : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA_le h0
      _ = 320 * M5 * (b : ℝ) ^ 3 := by ring
  have h20A : 20 * (AStar b : ℝ) + 1 ≤ 401 * (b : ℝ) ^ 2 := by nlinarith
  have hth_eq : starPlusIsolateThreshold c_conn d_conn d =
      (20 * (AStar b : ℝ) + 1) * (wJoin c_conn d_conn b : ℝ) := by
    unfold starPlusIsolateThreshold cliqueJoinThreshold
    change (((20 * AStar b + 1) * wJoin c_conn d_conn b : ℕ) : ℝ) = _
    push_cast; ring
  have hth_le_b5 : starPlusIsolateThreshold c_conn d_conn d ≤ C * (b : ℝ) ^ 5 := by
    rw [hth_eq]
    have h1 := mul_le_mul h20A hw_le (Nat.cast_nonneg _) (by positivity)
    calc (20 * (AStar b : ℝ) + 1) * (wJoin c_conn d_conn b : ℝ)
        ≤ (401 * (b : ℝ) ^ 2) * (320 * M5 * (b : ℝ) ^ 3) := h1
      _ = C * (b : ℝ) ^ 5 := by dsimp [C]; ring
  have hb5_d10 : (b : ℝ) ^ 5 ≤ (d : ℝ) ^ 10 := by
    calc (b : ℝ) ^ 5 ≤ ((d : ℝ) ^ 2) ^ 5 := pow_le_pow_left₀ (by linarith) hb_le_d2 5
      _ = (d : ℝ) ^ 10 := by ring
  have hd10_d14 : (d : ℝ) ^ 10 ≤ (d : ℝ) ^ 14 := pow_le_pow_right₀ hd1 (by omega)
  exact le_trans hth_le_b5 (mul_le_mul_of_nonneg_left (le_trans hb5_d10 hd10_d14) (by positivity))

end StarParams

/-! ## Section 2: Block-Partitioned Core Reserves (Lemma 3) and Star-Free Core Packing -/

section BlockReserveAndCorePacking

variable {W : Type*} [Fintype W] [DecidableEq W]

private lemma pow_add_mul_le_succ_pow :
    ∀ n k : ℕ, 1 ≤ n → k ^ n + n * k ^ (n - 1) ≤ (k + 1) ^ n
  | 0, _, h => by omega
  | 1, k, _ => by simp
  | n + 2, k, _ => by
    have ih := pow_add_mul_le_succ_pow (n + 1) k (by omega)
    rw [show n + 1 - 1 = n by omega] at ih
    rw [show n + 2 - 1 = n + 1 by omega]
    have h1 : (k + 1) ^ (n + 2) = (k + 1) * (k + 1) ^ (n + 1) := by rw [pow_succ, mul_comm]
    rw [h1]
    have h2 : (k + 1) * (k ^ (n + 1) + (n + 1) * k ^ n) ≤ (k + 1) * (k + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left (k + 1) ih
    have h3 : (k + 1) * (k ^ (n + 1) + (n + 1) * k ^ n) =
        k ^ (n + 2) + (n + 2) * k ^ (n + 1) + (n + 1) * k ^ n := by
      rw [pow_succ k (n + 1)]; ring
    omega

private lemma two_mul_pred_pow_le (s : ℕ) (hs : 2 ≤ s) :
    2 * (s - 1) ^ s ≤ s ^ s := by
  have hk : s - 1 + 1 = s := by omega
  have h := pow_add_mul_le_succ_pow s (s - 1) (by omega)
  rw [hk] at h
  have h1 : (s - 1) ^ s = (s - 1) * (s - 1) ^ (s - 1) := by
    rw [← pow_succ', hk]
  have h3 : 2 * (s - 1) ≤ (s - 1) + s := by omega
  have h2 : 2 * (s - 1) ^ s ≤ (s - 1) ^ s + s * (s - 1) ^ (s - 1) := by
    rw [h1]
    calc 2 * ((s - 1) * (s - 1) ^ (s - 1))
        = (2 * (s - 1)) * (s - 1) ^ (s - 1) := by ring
      _ ≤ ((s - 1) + s) * (s - 1) ^ (s - 1) := Nat.mul_le_mul_right _ h3
      _ = (s - 1) * (s - 1) ^ (s - 1) + s * (s - 1) ^ (s - 1) := by ring
  exact le_trans h2 h

private lemma cube_le_two_mul_two_pow : ∀ s : ℕ, 8 ≤ s → s ^ 3 ≤ 2 * 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 8 * k ≤ k ^ 2 := by nlinarith
    have hk3 : 8 * k ^ 2 ≤ k ^ 3 := by
      calc 8 * k ^ 2 = 8 * (k * k) := by ring
        _ ≤ k * (k * k) := Nat.mul_le_mul_right _ hk
        _ = k ^ 3 := by ring
    have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      have hexp : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
      omega
    have hpow : 2 * (2 * 2 ^ k) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega

private lemma two_mul_sum_fin_succ : ∀ s : ℕ, 2 * ∑ j : Fin s, (j.1 + 1) = s * (s + 1)
  | 0 => by simp
  | s + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [two_mul_sum_fin_succ s]
    ring

/-- **Lemma 3 (Block-Partitioned Core Reserves):**
Every `m`-connected graph `P` with `IndepNumLe P b` (`1 ≤ b`, `5 * AStar b ≤ m`) contains
`s = 4b + 4` pairwise disjoint connected dominating sets whose union can be partitioned into
`b + 1` pairwise disjoint blocks of size at most `AStar b = 2(2b - 1)(4b + 5)`. -/
theorem exists_block_partitioned_cds {P : SimpleGraph W} {b m : ℕ}
    (hb : 1 ≤ b) (hconn : IsKConnected P m) (hind : IndepNumLe P b)
    (hm : 5 * AStar b ≤ m) :
    ∃ (D : Fin (sStar b) → Finset W) (blk : Fin (b + 1) → Finset W),
      Pairwise (fun j₁ j₂ => Disjoint (D j₁) (D j₂)) ∧
      (∀ j : Fin (sStar b), IsConnectedDominatingSet P (D j)) ∧
      Pairwise (fun k₁ k₂ => Disjoint (blk k₁) (blk k₂)) ∧
      Finset.univ.biUnion D ⊆ Finset.univ.biUnion blk ∧
      ∀ k : Fin (b + 1), (blk k).card ≤ AStar b := by
  classical
  set s : ℕ := sStar b
  have hs_ge8 : 8 ≤ s := by dsimp [s, sStar]; omega
  have hs_2b_le_A : s * (2 * b - 1) ≤ AStar b := by
    dsimp [s, sStar, AStar]; nlinarith
  have hs_sq_le_4A : s ^ 2 ≤ 4 * AStar b := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    dsimp [s, sStar, AStar]
    have hsub : 2 * (1 + k) - 1 = 2 * k + 1 := by omega
    rw [hsub]
    nlinarith
  -- Step 1: Extract `s` pairwise disjoint residual CDSs `C : Fin s → Finset W`, each of size `≤ 2b - 1`,
  -- such that `C i` dominates every vertex outside `⋃_{j ≤ i} C j`.
  have hstep1 : ∀ r : ℕ, r ≤ s →
      ∃ C : Fin r → Finset W,
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (∀ i : Fin r, (C i).Nonempty) ∧
        (∀ i : Fin r, (P.induce (C i : Set W)).Connected) ∧
        (∀ i : Fin r, (C i).card ≤ 2 * b - 1) ∧
        (∀ i : Fin r, ∀ v : W, (∀ j : Fin r, j.1 ≤ i.1 → v ∉ C j) → ∃ u ∈ C i, P.Adj u v) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    | succ t ih =>
      intro ht
      obtain ⟨C, hCdisj, hCne, hCconn, hCcard, hCdom⟩ := ih (by omega)
      let Ut : Finset W := Finset.univ.biUnion C
      have hUt_card : Ut.card ≤ t * (2 * b - 1) := by
        calc Ut.card ≤ ∑ i : Fin t, (C i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin t, (2 * b - 1) := Finset.sum_le_sum (fun i _ => hCcard i)
          _ = t * (2 * b - 1) := by simp
      have hUt_lt : Ut.card < m := by
        have h1 : t * (2 * b - 1) ≤ s * (2 * b - 1) := Nat.mul_le_mul_right _ (by omega)
        have hApos := AStar_pos hb
        omega
      have hrem_conn : (deleteVerts P Ut).Connected := hconn.2 Ut hUt_lt
      have hrem_ind : IndepNumLe (deleteVerts P Ut) b := by
        intro S hS
        let S' := S.image Subtype.val
        have hS'ind : P.IsIndepSet (S' : Set W) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
          exact hS (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
            (fun h => hxy (congrArg Subtype.val h))
        rw [← Finset.card_image_of_injective S Subtype.val_injective]
        exact hind S' hS'ind
      obtain ⟨D', ⟨hD'ne, hD'conn, hD'dom⟩, hD'card⟩ := exists_small_cds hrem_conn hb hrem_ind
      let Cnew : Finset W := D'.image Subtype.val
      have hCnew_disj_Ut : Disjoint Cnew Ut := by
        rw [Finset.disjoint_left]
        intro v hvC hvUt
        rcases Finset.mem_image.mp hvC with ⟨x, _, rfl⟩
        exact x.2 hvUt
      have hCnew_conn : (P.induce (Cnew : Set W)).Connected := by
        let e : (D' : Set {v : W // v ∉ Ut}) ≃ (Cnew : Set W) :=
          { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
            invFun := fun y =>
              let h := Finset.mem_image.mp y.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := fun x => by
              apply Subtype.ext; apply Subtype.ext
              exact (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2)).choose_spec.2
            right_inv := fun y => by
              apply Subtype.ext
              exact (Finset.mem_image.mp y.2).choose_spec.2 }
        let iso : (deleteVerts P Ut).induce (D' : Set _) ≃g P.induce (Cnew : Set W) :=
          { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
        exact iso.connected_iff.mp hD'conn
      let C' : Fin (t + 1) → Finset W := Fin.snoc C Cnew
      refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        revert j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro j
          refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [C', Fin.snoc_last, Fin.snoc_castSucc]
          exact hCnew_disj_Ut.mono_right (Finset.subset_biUnion_of_mem C (mem_univ j'))
        · intro j
          refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simp only [C', Fin.snoc_last, Fin.snoc_castSucc]
            exact (hCnew_disj_Ut.mono_right (Finset.subset_biUnion_of_mem C (mem_univ i'))).symm
          · simp only [C', Fin.snoc_castSucc]
            exact hCdisj (fun heq => h (congrArg Fin.castSucc heq))
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · dsimp only [C']; rw [Fin.snoc_last]; exact hD'ne.image Subtype.val
        · dsimp only [C']; rw [Fin.snoc_castSucc]; exact hCne i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · dsimp only [C']; rw [Fin.snoc_last]; exact hCnew_conn
        · dsimp only [C']; rw [Fin.snoc_castSucc]; exact hCconn i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => by simpa [C'] using hCcard i') i
        simp only [C', Fin.snoc_last, Cnew, Finset.card_image_of_injective _ Subtype.val_injective]
        exact hD'card
      · intro i v hv
        refine Fin.lastCases ?_ (fun i' => ?_) i hv
        · intro hv'
          have hvUt : v ∉ Ut := by
            intro hmem
            rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hvj⟩
            exact hv' j.castSucc (by simp) (by simpa [C'] using hvj)
          have hvCnew : v ∉ Cnew := by
            simpa [C'] using hv' (Fin.last t) le_rfl
          rcases hD'dom ⟨v, hvUt⟩ with hvD' | ⟨u, huD', huv⟩
          · exact absurd (Finset.mem_image_of_mem Subtype.val hvD') hvCnew
          · dsimp only [C']; rw [Fin.snoc_last]
            exact ⟨u.1, Finset.mem_image_of_mem Subtype.val huD', huv⟩
        · intro hv'
          simp only [C', Fin.snoc_castSucc]
          refine hCdom i' v fun j hj => ?_
          simpa [C'] using hv' j.castSucc hj
  obtain ⟨C, hCdisj, hCne, hCconn, hCcard, hCdom⟩ := hstep1 s le_rfl
  let U : Finset W := Finset.univ.biUnion C
  have hU_card : U.card ≤ s * (2 * b - 1) := by
    calc U.card ≤ ∑ i : Fin s, (C i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin s, (2 * b - 1) := Finset.sum_le_sum (fun i _ => hCcard i)
      _ = s * (2 * b - 1) := by simp
  -- Step 2: Finite counting proof that `V' = W \ U` admits an `s`-coloring where every `u ∈ U`
  -- sees every color in `V'`.
  let V' := {v : W // v ∉ U}
  have hNu_exists : ∀ u : {v : W // v ∈ U}, ∃ Nu : Finset V',
      Nu.card = s ^ 2 ∧ ∀ x ∈ Nu, P.Adj u.1 x.1 := by
    intro u
    let allNbrs : Finset V' := Finset.univ.filter (fun x : V' => P.Adj u.1 x.1)
    have hcard_ge : s ^ 2 ≤ allNbrs.card := by
      have himg : allNbrs.image Subtype.val = P.neighborFinset u.1 \ U := by
        ext v
        simp only [allNbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
        · rintro ⟨hadj, hvU⟩; exact ⟨⟨v, hvU⟩, hadj, rfl⟩
      have hcard_eq : allNbrs.card = (P.neighborFinset u.1 \ U).card := by
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      rw [hcard_eq]
      have hdeg : m ≤ (P.neighborFinset u.1).card := by
        rw [P.card_neighborFinset_eq_degree]; exact hconn.minDegree_ge u.1
      have hsdiff := Finset.card_sdiff_add_card_inter (P.neighborFinset u.1) U
      have hinter : (P.neighborFinset u.1 ∩ U).card ≤ U.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨Nu, hNu_sub, hNu_card⟩ := Finset.exists_subset_card_eq hcard_ge
    refine ⟨Nu, hNu_card, fun x hx => (Finset.mem_filter.mp (hNu_sub hx)).2⟩
  choose Nu hNu_card hNu_adj using hNu_exists
  let Bad : {v : W // v ∈ U} → Fin s → Finset (V' → Fin s) := fun u c =>
    Finset.univ.filter (fun f : V' → Fin s => ∀ x ∈ Nu u, f x ≠ c)
  have hBad_card : ∀ (u : {v : W // v ∈ U}) (c : Fin s),
      (Bad u c).card = (s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2) := by
    intro u c
    let T1 := {x : V' // x ∈ Nu u} → {y : Fin s // y ≠ c}
    let T2 := {x : V' // x ∉ Nu u} → Fin s
    let e : {f : V' → Fin s // f ∈ Bad u c} ≃ T1 × T2 :=
      { toFun := fun f =>
          (fun x => ⟨f.1 x.1, (Finset.mem_filter.mp f.2).2 x.1 x.2⟩,
           fun x => f.1 x.1)
        invFun := fun p =>
          ⟨fun x => if hx : x ∈ Nu u then (p.1 ⟨x, hx⟩).1 else p.2 ⟨x, hx⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
             simp only [dif_pos hx]; exact (p.1 ⟨x, hx⟩).2⟩⟩
        left_inv := fun f => by
          ext x
          by_cases hx : x ∈ Nu u <;> simp [hx]
        right_inv := fun p => by
          ext x
          · simp [x.2]
          · simp [x.2] }
    have hcard_T1 : Fintype.card T1 = (s - 1) ^ (s ^ 2) := by
      simp only [T1, Fintype.card_fun, Fintype.card_coe, hNu_card u,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hcard_T2 : Fintype.card T2 = s ^ (Fintype.card V' - s ^ 2) := by
      simp only [T2, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
        Fintype.card_coe, hNu_card u]
    calc (Bad u c).card = Fintype.card {f : V' → Fin s // f ∈ Bad u c} := (Fintype.card_coe _).symm
      _ = Fintype.card (T1 × T2) := Fintype.card_congr e
      _ = Fintype.card T1 * Fintype.card T2 := Fintype.card_prod T1 T2
      _ = (s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2) := by rw [hcard_T1, hcard_T2]
  have hcol_exists : ∃ col : V' → Fin s,
      ∀ (u : {v : W // v ∈ U}) (c : Fin s), ∃ x : V', P.Adj u.1 x.1 ∧ col x = c := by
    by_cases hUemp : U = ∅
    · refine ⟨fun _ => ⟨0, by omega⟩, fun u _ => absurd u.2 (by simp [hUemp])⟩
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hUemp
      have hs2_le_V' : s ^ 2 ≤ Fintype.card V' := by
        calc s ^ 2 = (Nu ⟨u0, hu0⟩).card := (hNu_card ⟨u0, hu0⟩).symm
          _ ≤ Fintype.card V' := Finset.card_le_univ _
      let allBad : Finset (V' → Fin s) :=
        (Finset.univ : Finset ({v : W // v ∈ U} × Fin s)).biUnion (fun p => Bad p.1 p.2)
      have hallBad_le : allBad.card ≤
          U.card * s * ((s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2)) := by
        calc allBad.card
            ≤ ∑ p : {v : W // v ∈ U} × Fin s, (Bad p.1 p.2).card := Finset.card_biUnion_le
          _ = ∑ _p : {v : W // v ∈ U} × Fin s,
                ((s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2)) :=
              Finset.sum_congr rfl fun p _ => hBad_card p.1 p.2
          _ = U.card * s * ((s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2)) := by
              simp [Fintype.card_prod]
      have hUs_lt_2s : U.card * s < 2 ^ s := by
        have h1 : 2 * (U.card * s) < s ^ 3 := by
          have h2 : 2 * (2 * b - 1) < s := by dsimp [s, sStar]; omega
          have h3 : 2 * U.card < s * s := by nlinarith
          nlinarith
        have h2 := cube_le_two_mul_two_pow s hs_ge8
        omega
      have hpow_le : 2 ^ s * (s - 1) ^ (s ^ 2) ≤ s ^ (s ^ 2) := by
        have h1 := two_mul_pred_pow_le s (by omega)
        have h2 := Nat.pow_le_pow_left h1 s
        rw [mul_pow, ← pow_mul, ← pow_mul, show s * s = s ^ 2 by ring] at h2
        exact h2
      have hpos1 : 0 < (s - 1) ^ (s ^ 2) := Nat.pow_pos (by omega)
      have hpos2 : 0 < s ^ (Fintype.card V' - s ^ 2) := Nat.pow_pos (by omega)
      have hlt_pow : U.card * s * (s - 1) ^ (s ^ 2) < s ^ (s ^ 2) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hUs_lt_2s hpos1) hpow_le
      have hlt_univ : allBad.card < (Finset.univ : Finset (V' → Fin s)).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hsplit : s ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2) = s ^ Fintype.card V' := by
          rw [← pow_add, Nat.add_sub_of_le hs2_le_V']
        rw [← hsplit]
        calc allBad.card
            ≤ U.card * s * ((s - 1) ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2)) := hallBad_le
          _ = (U.card * s * (s - 1) ^ (s ^ 2)) * s ^ (Fintype.card V' - s ^ 2) := by ring
          _ < s ^ (s ^ 2) * s ^ (Fintype.card V' - s ^ 2) :=
              Nat.mul_lt_mul_of_pos_right hlt_pow hpos2
      obtain ⟨col, _, hcol_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      refine ⟨col, fun u c => ?_⟩
      have hnot : col ∉ Bad u c := fun hmem =>
        hcol_notBad (Finset.mem_biUnion.mpr ⟨(u, c), Finset.mem_univ _, hmem⟩)
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
      obtain ⟨x, hxNu, hcolx⟩ := hnot
      exact ⟨x, hNu_adj u x hxNu, hcolx⟩
  obtain ⟨col, hcol⟩ := hcol_exists
  choose rep hrep_adj hrep_col using hcol
  -- Step 3: Enlarge each `C j` with color-`j` neighbors of all earlier `u ∈ ⋃_{i < j} C i`.
  let earlier : Fin s → Finset W := fun j =>
    (Finset.univ.filter (fun i : Fin s => i.1 < j.1)).biUnion C
  have hearlier_sub_U : ∀ j : Fin s, earlier j ⊆ U := by
    intro j v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvi⟩
  let repair : Fin s → Finset W := fun j =>
    (earlier j).attach.image (fun u => (rep ⟨u.1, hearlier_sub_U j u.2⟩ j).1)
  let D : Fin s → Finset W := fun j => C j ∪ repair j
  have hD_disj : Pairwise (fun j₁ j₂ => Disjoint (D j₁) (D j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_union.mp hv₁ with hC₁ | hR₁ <;>
      rcases Finset.mem_union.mp hv₂ with hC₂ | hR₂
    · exact Finset.disjoint_left.mp (hCdisj hne) hC₁ hC₂
    · rcases Finset.mem_image.mp hR₂ with ⟨u, _, rfl⟩
      exact (rep ⟨u.1, hearlier_sub_U j₂ u.2⟩ j₂).2 (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hC₁⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨u, _, rfl⟩
      exact (rep ⟨u.1, hearlier_sub_U j₁ u.2⟩ j₁).2 (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, hC₂⟩)
    · rcases Finset.mem_image.mp hR₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hR₂ with ⟨u₂, _, heq⟩
      have hsubeq : rep ⟨u₂.1, hearlier_sub_U j₂ u₂.2⟩ j₂ = rep ⟨u₁.1, hearlier_sub_U j₁ u₁.2⟩ j₁ :=
        Subtype.ext heq
      have hceq : j₂ = j₁ := by
        rw [← hrep_col ⟨u₂.1, hearlier_sub_U j₂ u₂.2⟩ j₂, hsubeq,
          hrep_col ⟨u₁.1, hearlier_sub_U j₁ u₁.2⟩ j₁]
      exact hne hceq.symm
  have hD_cds : ∀ j : Fin s, IsConnectedDominatingSet P (D j) := by
    intro j
    refine ⟨(hCne j).mono Finset.subset_union_left, ?_, ?_⟩
    · obtain ⟨c₀, hc₀⟩ := hCne j
      have hc₀D : c₀ ∈ D j := Finset.mem_union_left _ hc₀
      have : Nonempty (D j : Set W) := ⟨⟨c₀, hc₀D⟩⟩
      have hreach_c0 : ∀ z : (D j : Set W), (P.induce (D j : Set W)).Reachable ⟨c₀, hc₀D⟩ z := by
        intro z
        let inc : P.induce (C j : Set W) →g P.induce (D j : Set W) :=
          { toFun := fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩
            map_rel' := fun h => h }
        rcases Finset.mem_union.mp z.2 with hzC | hzR
        · exact (hCconn j ⟨c₀, hc₀⟩ ⟨z.1, hzC⟩).map inc
        · rcases Finset.mem_image.mp hzR with ⟨u, _, hzu⟩
          have hzU : z.1 ∉ U := hzu ▸ (rep ⟨u.1, hearlier_sub_U j u.2⟩ j).2
          have hzNotLe : ∀ i : Fin s, i.1 ≤ j.1 → z.1 ∉ C i := fun i _ hzi =>
            hzU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hzi⟩)
          obtain ⟨c, hcC, hcz⟩ := hCdom j z.1 hzNotLe
          have hr1 : (P.induce (D j : Set W)).Reachable ⟨c₀, hc₀D⟩ ⟨c, Finset.mem_union_left _ hcC⟩ :=
            (hCconn j ⟨c₀, hc₀⟩ ⟨c, hcC⟩).map inc
          exact hr1.trans (show (P.induce (D j : Set W)).Adj ⟨c, Finset.mem_union_left _ hcC⟩ z from hcz).reachable
      exact ⟨fun a b => (hreach_c0 a).symm.trans (hreach_c0 b)⟩
    · intro v
      by_cases hvCj : v ∈ C j
      · exact Or.inl (Finset.mem_union_left _ hvCj)
      · by_cases hvEarly : v ∈ earlier j
        · refine Or.inr ⟨(rep ⟨v, hearlier_sub_U j hvEarly⟩ j).1, ?_,
            (hrep_adj ⟨v, hearlier_sub_U j hvEarly⟩ j).symm⟩
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨v, hvEarly⟩, Finset.mem_attach _ _, rfl⟩)
        · have hvNotLe : ∀ i : Fin s, i.1 ≤ j.1 → v ∉ C i := by
            intro i hi hvi
            by_cases hij : i.1 < j.1
            · exact hvEarly (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩, hvi⟩)
            · have heq : i = j := Fin.ext (by omega)
              exact hvCj (heq ▸ hvi)
          obtain ⟨c, hcC, hcv⟩ := hCdom j v hvNotLe
          exact Or.inr ⟨c, Finset.mem_union_left _ hcC, hcv⟩
  -- Step 4: Bound total size `≤ (b + 1) * AStar b` and slice into `b + 1` disjoint blocks.
  let S_all : Finset W := Finset.univ.biUnion D
  have hS_all_card : S_all.card ≤ (b + 1) * AStar b := by
    have hDj : ∀ j : Fin s, (D j).card ≤ (j.1 + 1) * (2 * b - 1) := by
      intro j
      have hEcard : (earlier j).card ≤ j.1 * (2 * b - 1) := by
        have hflt_card : (Finset.univ.filter (fun i : Fin s => i.1 < j.1)).card = j.1 := by
          have hbij : (Finset.univ.filter (fun i : Fin s => i.1 < j.1)).card =
              (Finset.univ : Finset (Fin j.1)).card := by
            refine Finset.card_bij (fun (i : Fin s) hi =>
                (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1)) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (fun z => z.1) h)
            · intro k _
              exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
          simpa using hbij
        calc (earlier j).card
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.1 < j.1), (C i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin s => i.1 < j.1), (2 * b - 1) :=
              Finset.sum_le_sum fun i _ => hCcard i
          _ = j.1 * (2 * b - 1) := by rw [Finset.sum_const, smul_eq_mul, hflt_card]
      have hRcard : (repair j).card ≤ (earlier j).card := by
        dsimp only [repair]
        exact le_trans Finset.card_image_le (by simp)
      calc (D j).card ≤ (C j).card + (repair j).card := Finset.card_union_le _ _
        _ ≤ (2 * b - 1) + j.1 * (2 * b - 1) := Nat.add_le_add (hCcard j) (le_trans hRcard hEcard)
        _ = (j.1 + 1) * (2 * b - 1) := by ring
    have hsum : ∑ j : Fin s, (j.1 + 1) * (2 * b - 1) = (b + 1) * AStar b := by
      rw [← Finset.sum_mul]
      have h2 := two_mul_sum_fin_succ s
      have hmul : 2 * ((∑ j : Fin s, (j.1 + 1)) * (2 * b - 1)) = 2 * ((b + 1) * AStar b) := by
        calc 2 * ((∑ j : Fin s, (j.1 + 1)) * (2 * b - 1))
            = (2 * ∑ j : Fin s, (j.1 + 1)) * (2 * b - 1) := by ring
          _ = s * (s + 1) * (2 * b - 1) := by rw [h2]
          _ = 2 * ((b + 1) * AStar b) := by dsimp [s, sStar, AStar]; ring
      omega
    calc S_all.card ≤ ∑ j : Fin s, (D j).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin s, (j.1 + 1) * (2 * b - 1) := Finset.sum_le_sum fun j _ => hDj j
      _ = (b + 1) * AStar b := hsum
  let L : List W := S_all.toList
  have hL_nd : L.Nodup := S_all.nodup_toList
  have hL_len : L.length = S_all.card := Finset.length_toList S_all
  let blk : Fin (b + 1) → Finset W := fun k =>
    ((L.drop (k.1 * AStar b)).take (AStar b)).toFinset
  refine ⟨D, blk, hD_disj, hD_cds, ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hmem₁ := List.mem_toFinset.mp hv₁
    have hmem₂ := List.mem_toFinset.mp hv₂
    obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem hmem₁
    obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem hmem₂
    simp only [List.length_take, List.length_drop, lt_min_iff] at hi₁ hi₂
    simp only [List.getElem_take, List.getElem_drop] at hget₁ hget₂
    have heq_idx : k₁.1 * AStar b + i₁ = k₂.1 * AStar b + i₂ :=
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hL_nd
        (a₁ := ⟨k₁.1 * AStar b + i₁, by omega⟩) (a₂ := ⟨k₂.1 * AStar b + i₂, by omega⟩)
        (hget₁.trans hget₂.symm))
    have hApos := AStar_pos hb
    have hk_eq : k₁.1 = k₂.1 := by
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have : (k₁.1 + 1) * AStar b ≤ k₂.1 * AStar b := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (k₂.1 + 1) * AStar b ≤ k₁.1 * AStar b := Nat.mul_le_mul_right _ hgt
        nlinarith
    exact hne (Fin.ext hk_eq)
  · intro v hv
    have hvL : v ∈ L := Finset.mem_toList.mpr hv
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hvL
    have hApos := AStar_pos hb
    have hk_lt : idx / AStar b < b + 1 := by
      rw [Nat.div_lt_iff_lt_mul hApos]
      omega
    refine Finset.mem_biUnion.mpr ⟨⟨idx / AStar b, hk_lt⟩, Finset.mem_univ _, ?_⟩
    rw [List.mem_toFinset]
    have hmod_lt : idx % AStar b < AStar b := Nat.mod_lt idx hApos
    have hsum_idx : idx / AStar b * AStar b + idx % AStar b = idx := by
      have := Nat.div_add_mod idx (AStar b); linarith
    have hlen_in : idx % AStar b < ((L.drop (idx / AStar b * AStar b)).take (AStar b)).length := by
      simp only [List.length_take, List.length_drop, lt_min_iff]
      omega
    have hget : ((L.drop (idx / AStar b * AStar b)).take (AStar b))[idx % AStar b]'hlen_in = L[idx] := by
      simp only [List.getElem_take, List.getElem_drop]
      congr 1
    rw [← hget]
    exact List.getElem_mem hlen_in
  · intro k
    calc (blk k).card
        ≤ ((L.drop (k.1 * AStar b)).take (AStar b)).length := List.toFinset_card_le _
      _ ≤ AStar b := List.length_take_le _ _

/-- Every graph with maximum degree strictly less than `w` (`1 ≤ w`) is `w`-colorable. -/
theorem colorable_of_maxDegree_lt {H : SimpleGraph W} [DecidableRel H.Adj] {w : ℕ}
    (hw : 1 ≤ w) (hdeg : ∀ v : W, H.degree v < w) : H.Colorable w := by
  let ord : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  refine colorable_of_acyclic_orient hw ord fun v => ?_
  have hsub : Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v) ⊆ H.neighborFinset v := by
    intro u hu
    exact (H.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2.1.symm
  have hle : (Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v)).card ≤ H.degree v := by
    rw [← H.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub
  have hv := hdeg v
  omega

omit [Fintype W] in
/-- If `X` has independence number `≤ k` (`1 ≤ k`) and contains no `m`-connected induced
subgraph, then `X.card + m ≤ 2 * k * m`. -/
lemma card_add_le_of_no_kConnected_subset_star {G : SimpleGraph W} {X : Finset W} {k m : ℕ}
    (hk : 1 ≤ k)
    (hind : IndepNumLe (G.induce (X : Set W)) k)
    (hno : ∀ U : Finset W, U ⊆ X → ¬ IsKConnected (G.induce (U : Set W)) m) :
    X.card + m ≤ 2 * k * m := by
  classical
  suffices ∀ n : ℕ, ∀ X : Finset W, X.card = n → ∀ k : ℕ, 1 ≤ k →
      IndepNumLe (G.induce (X : Set W)) k →
      (∀ U : Finset W, U ⊆ X → ¬ IsKConnected (G.induce (U : Set W)) m) →
      X.card + m ≤ 2 * k * m from
    this X.card X rfl k hk hind hno
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hXn k hk hind hno
    by_cases hXm : X.card ≤ m
    · nlinarith
    · push Not at hXm
      have hnotk := hno X Subset.rfl
      unfold IsKConnected at hnotk
      have hcardX : m < Fintype.card (X : Set W) := by simpa [Fintype.card_coe] using hXm
      push Not at hnotk
      obtain ⟨S', hS'card, hnotconn⟩ := hnotk hcardX
      let S : Finset W := S'.image Subtype.val
      let R : Finset W := X \ S
      have hSX : S ⊆ X := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        exact x.2
      have hScard : S.card < m := by rwa [Finset.card_image_of_injective _ Subtype.val_injective]
      have hRne : R.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSX]; omega
      let eR : {v : W // v ∈ R} ≃ {x : {v : W // v ∈ X} // x ∉ S'} :=
        { toFun := fun y =>
            ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, fun hyS' =>
              (Finset.mem_sdiff.mp y.2).2 (Finset.mem_image_of_mem Subtype.val hyS')⟩
          invFun := fun z =>
            ⟨z.1.1, Finset.mem_sdiff.mpr ⟨z.1.2, fun hzS => by
              rcases Finset.mem_image.mp hzS with ⟨w, hwS', hwval⟩
              exact z.2 (Subtype.ext hwval ▸ hwS')⟩⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
      let isoR : G.induce (R : Set W) ≃g deleteVerts (G.induce (X : Set W)) S' :=
        { toEquiv := eR, map_rel_iff' := fun {_ _} => Iff.rfl }
      have hRnotconn : ¬ (G.induce (R : Set W)).Connected := fun hc =>
        hnotconn (isoR.connected_iff.mp hc)
      have : Nonempty (R : Set W) := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
      have hnotpre : ¬ (G.induce (R : Set W)).Preconnected := fun hp => hRnotconn ⟨hp⟩
      unfold Preconnected at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      let A : Finset W := R.filter (fun x => ∃ hx : x ∈ R, (G.induce (R : Set W)).Reachable u ⟨x, hx⟩)
      let B : Finset W := R \ A
      have huA : u.1 ∈ A := Finset.mem_filter.mpr ⟨u.2, u.2, Reachable.refl u⟩
      have hvB : v.1 ∈ B := Finset.mem_sdiff.mpr ⟨v.2, fun h => huv (Finset.mem_filter.mp h).2.2⟩
      have hAR : A ⊆ R := Finset.filter_subset _ R
      have hBR : B ⊆ R := Finset.sdiff_subset
      have hAX : A ⊆ X := hAR.trans Finset.sdiff_subset
      have hBX : B ⊆ X := hBR.trans Finset.sdiff_subset
      have hABdisj : Disjoint A B := disjoint_sdiff_self_right
      have hXcard : X.card = A.card + B.card + S.card := by
        have hRcard : R.card = A.card + B.card := by
          rw [← Finset.union_sdiff_of_subset hAR, Finset.card_union_of_disjoint hABdisj]
        have hSR : R.card + S.card = X.card := by
          rw [Finset.card_sdiff_of_subset hSX]; have := Finset.card_le_card hSX; omega
        omega
      have hAltn : A.card < n := by have := Finset.card_pos.mpr ⟨v.1, hvB⟩; omega
      have hBltn : B.card < n := by have := Finset.card_pos.mpr ⟨u.1, huA⟩; omega
      have hanti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
        intro a ha b hb hadj
        obtain ⟨haR, hra⟩ := (Finset.mem_filter.mp ha).2
        have hrb : (G.induce (R : Set W)).Reachable u ⟨b, hBR hb⟩ :=
          hra.trans (show (G.induce (R : Set W)).Adj ⟨a, haR⟩ ⟨b, hBR hb⟩ from hadj).reachable
        exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hBR hb, hBR hb, hrb⟩)
      let FA := A.powerset.filter (fun s : Finset W => G.IsIndepSet (s : Set W))
      let FB := B.powerset.filter (fun s : Finset W => G.IsIndepSet (s : Set W))
      obtain ⟨IA, hIAmem, hIAmax⟩ := Finset.exists_max_image FA Finset.card
        ⟨∅, by simp [FA, SimpleGraph.IsIndepSet]⟩
      obtain ⟨IB, hIBmem, hIBmax⟩ := Finset.exists_max_image FB Finset.card
        ⟨∅, by simp [FB, SimpleGraph.IsIndepSet]⟩
      have hIAsub : IA ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hIAmem).1
      have hIAind : G.IsIndepSet (IA : Set W) := (Finset.mem_filter.mp hIAmem).2
      have hIBsub : IB ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hIBmem).1
      have hIBind : G.IsIndepSet (IB : Set W) := (Finset.mem_filter.mp hIBmem).2
      have hkA_pos : 1 ≤ IA.card := by
        simpa using hIAmax {u.1} (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr huA), by simp [SimpleGraph.IsIndepSet]⟩)
      have hkB_pos : 1 ≤ IB.card := by
        simpa using hIBmax {v.1} (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hvB), by simp [SimpleGraph.IsIndepSet]⟩)
      have hindA : IndepNumLe (G.induce (A : Set W)) IA.card := by
        intro s hs
        let s' := s.image Subtype.val
        have hs'mem : s' ∈ FA := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2), fun x hx y hy hxy => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
          exact hs (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
            (fun h => hxy (congrArg Subtype.val h))⟩
        have := hIAmax s' hs'mem
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have hindB : IndepNumLe (G.induce (B : Set W)) IB.card := by
        intro s hs
        let s' := s.image Subtype.val
        have hs'mem : s' ∈ FB := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2), fun x hx y hy hxy => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
          exact hs (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy')
            (fun h => hxy (congrArg Subtype.val h))⟩
        have := hIBmax s' hs'mem
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have hkAB : IA.card + IB.card ≤ k := by
        let IAB : Finset (X : Set W) := Finset.univ.filter (fun x : (X : Set W) => x.1 ∈ IA ∪ IB)
        have hIAB_card : IAB.card = IA.card + IB.card := by
          have himg : IAB.image Subtype.val = IA ∪ IB := by
            ext x
            simp only [IAB, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hxX : x ∈ X := by
                rcases Finset.mem_union.mp hx with h | h
                · exact hAX (hIAsub h)
                · exact hBX (hIBsub h)
              exact ⟨⟨x, hxX⟩, hx, rfl⟩
          rw [← Finset.card_image_of_injective IAB Subtype.val_injective, himg,
            Finset.card_union_of_disjoint (hABdisj.mono hIAsub hIBsub)]
        have hIAB_ind : (G.induce (X : Set W)).IsIndepSet (IAB : Set (X : Set W)) := by
          intro x hx y hy hxy
          have hx' : x.1 ∈ IA ∪ IB := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          have hy' : y.1 ∈ IA ∪ IB := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          rcases Finset.mem_union.mp hx' with hxA | hxB <;>
            rcases Finset.mem_union.mp hy' with hyA | hyB
          · exact hIAind (Finset.mem_coe.mpr hxA) (Finset.mem_coe.mpr hyA) hxy'
          · exact hanti x.1 (hIAsub hxA) y.1 (hIBsub hyB)
          · exact fun hadj => hanti y.1 (hIAsub hyA) x.1 (hIBsub hxB) hadj.symm
          · exact hIBind (Finset.mem_coe.mpr hxB) (Finset.mem_coe.mpr hyB) hxy'
        rw [← hIAB_card]
        exact hind IAB hIAB_ind
      have hAbound := ih A.card hAltn A rfl IA.card hkA_pos hindA (fun U hU => hno U (hU.trans hAX))
      have hBbound := ih B.card hBltn B rfl IB.card hkB_pos hindB (fun U hU => hno U (hU.trans hBX))
      nlinarith

/-- Maximal core packing inside a subset `S` of a `K_{1,b+1}`-free graph `H`: extracts pairwise
disjoint `m`-connected induced subgraphs `P_1, ..., P_N ⊆ S` with `α(P_i) ≤ b` such that for EVERY
vertex `x` of `H`, its closed neighborhood inside `E₀ = S \ ⋃ P_i` has size strictly less than `2bm`. -/
theorem starFree_maximal_core_packing {H : SimpleGraph W} [DecidableRel H.Adj]
    {b m : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hstar : IsStarFree H (b + 1)) (S : Finset W) :
    ∃ (N : ℕ) (P : Fin N → Finset W),
      (∀ i : Fin N, P i ⊆ S) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, IndepNumLe (H.induce (P i : Set W)) b) ∧
      (∀ i : Fin N, IsKConnected (H.induce (P i : Set W)) m) ∧
      ∀ x : W, ((insert x (H.neighborFinset x)) ∩ (S \ Finset.univ.biUnion P)).card < 2 * b * m := by
  classical
  let valid : Finset (Finset W) → Prop := fun ℱ =>
    Set.PairwiseDisjoint (ℱ : Set (Finset W)) id ∧
    (∀ C ∈ ℱ, C ⊆ S) ∧
    (∀ C ∈ ℱ, IndepNumLe (H.induce (C : Set W)) b) ∧
    (∀ C ∈ ℱ, IsKConnected (H.induce (C : Set W)) m)
  let packings : Finset (Finset (Finset W)) :=
    ((Finset.univ : Finset W).powerset.powerset).filter valid
  have hne : packings.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [valid]⟩⟩
  obtain ⟨ℱ, hℱmem, hℱmax⟩ := Finset.exists_max_image packings Finset.card hne
  obtain ⟨hℱdisj, hℱsub, hℱind, hℱconn⟩ := (Finset.mem_filter.mp hℱmem).2
  let e : {C : Finset W // C ∈ ℱ} ≃ Fin ℱ.card := ℱ.equivFin
  let N : ℕ := ℱ.card
  let P : Fin N → Finset W := fun i => (e.symm i).1
  have hbiUnion : Finset.univ.biUnion P = ℱ.biUnion id := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
    · rintro ⟨C, hC, hv⟩; exact ⟨e ⟨C, hC⟩, by simpa [P] using hv⟩
  refine ⟨N, P, fun i => hℱsub (P i) (e.symm i).2, ?_, fun i => hℱind (P i) (e.symm i).2,
    fun i => hℱconn (P i) (e.symm i).2, ?_⟩
  · intro i j hij
    have hne' : P i ≠ P j := fun heq => hij (e.symm.injective (Subtype.ext heq))
    exact hℱdisj (Finset.mem_coe.mpr (e.symm i).2) (Finset.mem_coe.mpr (e.symm j).2) hne'
  · intro x
    let E₀ : Finset W := S \ Finset.univ.biUnion P
    let X : Finset W := insert x (H.neighborFinset x) ∩ E₀
    have hclosed := (isStarFree_succ_iff_closedNeighbor_indepNumLe hb).mp hstar x
    have hindX : IndepNumLe (H.induce (X : Set W)) b := by
      intro s hs
      let f : {y : W // y ∈ (X : Set W)} → ↥{y : W | y = x ∨ H.Adj x y} := fun y =>
        ⟨y.1, by
          have hy := (Finset.mem_inter.mp y.2).1
          rcases Finset.mem_insert.mp hy with hyx | hnbr
          · exact Or.inl hyx
          · exact Or.inr ((H.mem_neighborFinset x y.1).mp hnbr)⟩
      have hfinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
      let s' : Finset ↥{y : W | y = x ∨ H.Adj x y} := s.image f
      have hs'ind : (H.induce {y : W | y = x ∨ H.Adj x y}).IsIndepSet (s' : Set ↥{y : W | y = x ∨ H.Adj x y}) := by
        intro a ha b' hb' hab
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
        exact hs (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg f h))
      have hle := hclosed s' hs'ind
      rwa [Finset.card_image_of_injective _ hfinj] at hle
    have hnoX : ∀ U : Finset W, U ⊆ X → ¬ IsKConnected (H.induce (U : Set W)) m := by
      intro U hUX hUconn
      have hUE₀ : U ⊆ E₀ := hUX.trans Finset.inter_subset_right
      have hUS : U ⊆ S := hUE₀.trans Finset.sdiff_subset
      have hUind : IndepNumLe (H.induce (U : Set W)) b := by
        intro s hs
        let f : {y : W // y ∈ (U : Set W)} → {y : W // y ∈ (X : Set W)} := fun y => ⟨y.1, hUX y.2⟩
        have hfinj : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun z => z.1) hab)
        have hle := hindX (s.image f) (fun a ha b' hb' hab => by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
          exact hs (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg f h)))
        rwa [Finset.card_image_of_injective _ hfinj] at hle
      have hUdisj : ∀ C ∈ ℱ, Disjoint U C := by
        intro C hC
        rw [Finset.disjoint_left]
        intro v hvU hvC
        exact (Finset.mem_sdiff.mp (hUE₀ hvU)).2
          (by rw [hbiUnion]; exact Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩)
      have hUnotmem : U ∉ ℱ := by
        intro hUmem
        have hUemp : U = ∅ := disjoint_self.mp (hUdisj U hUmem)
        have hcard := hUconn.1
        simp [hUemp] at hcard
      have hins : insert U ℱ ∈ packings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun C _ =>
          Finset.mem_powerset.mpr (Finset.subset_univ C)), ?_, ?_, ?_, ?_⟩
        · rw [Finset.coe_insert]
          exact Set.pairwiseDisjoint_insert.mpr ⟨hℱdisj, fun C hC _ => hUdisj C hC⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hUS
          · exact hℱsub C hC'
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hUind
          · exact hℱind C hC'
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hUconn
          · exact hℱconn C hC'
      have hle := hℱmax (insert U ℱ) hins
      rw [Finset.card_insert_of_notMem hUnotmem] at hle
      omega
    have hbd := card_add_le_of_no_kConnected_subset_star hb hindX hnoX
    change X.card < 2 * b * m
    omega

end BlockReserveAndCorePacking

/-! ## Section 3: Option-Bridge, Depth-1 Alternating Comb, and Core-Only Pool Routing Engine -/

section OptionBridge

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Graph on `Option V` obtained by adjoining a new degree-2 vertex `none` adjacent only to
`some u` and `some v`. Any Hamilton cycle in `optionBridgeGraph G u v` forces a Hamilton `u`–`v`
path in `G`. -/
def optionBridgeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some x => x = u ∨ x = v
    | some x, none => x = u ∨ x = v
    | none, none => False
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact G.loopless.irrefl x h⟩

private def liftOptionWalk {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (p : (optionBridgeGraph G u v).Walk (some a) (some b)),
      none ∉ p.support → G.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, @Walk.cons _ _ _ y _ h q, hnone =>
    match y, h, q, hnone with
    | none, _, q, hnone =>
      False.elim (hnone (List.mem_cons_of_mem _ q.start_mem_support))
    | some c, h, q, hnone =>
      Walk.cons h (liftOptionWalk q (fun hm => hnone (List.mem_cons_of_mem _ hm)))

omit [Fintype V] [DecidableEq V] in
private lemma liftOptionWalk_support {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (p : (optionBridgeGraph G u v).Walk (some a) (some b)) (hnone : none ∉ p.support),
      (liftOptionWalk p hnone).support.map Option.some = p.support
  | _, _, .nil, _ => by simp [liftOptionWalk]
  | _, _, @Walk.cons _ _ _ y _ h q, hnone =>
    match y, h, q, hnone with
    | none, _, q, hnone =>
      False.elim (hnone (List.mem_cons_of_mem _ q.start_mem_support))
    | some _, h, q, hnone => by
      simp only [liftOptionWalk, Walk.support_cons]
      exact congrArg _ (liftOptionWalk_support q _)

/-- If `optionBridgeGraph G u v` is Hamiltonian for distinct `u ≠ v`, then `G` has a Hamiltonian
path from `u` to `v`. -/
theorem hamiltonian_optionBridge_to_path {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hHam : (optionBridgeGraph G u v).IsHamiltonian) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  have hcard2 : 2 ≤ Fintype.card V := by
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have hle := Finset.card_le_univ ({u, v} : Finset V)
    rw [hpair] at hle
    exact hle
  have hcard_ne1 : Fintype.card (Option V) ≠ 1 := by
    rw [Fintype.card_option]; omega
  obtain ⟨a, c, hc⟩ := hHam hcard_ne1
  have hnone_mem : none ∈ c.support := hc.mem_support none
  let c₀ : (optionBridgeGraph G u v).Walk none none := c.rotate none hnone_mem
  have hc₀ : c₀.IsHamiltonianCycle := hc.rotate hnone_mem
  cases hc₀_eq : c₀ with
  | nil => exact absurd hc₀_eq hc₀.isCycle.ne_nil
  | @cons _ x _ hadj₁ q =>
    have hx_some : ∃ x' : V, x = some x' ∧ (x' = u ∨ x' = v) := by
      cases x with
      | none => exact False.elim hadj₁
      | some x' => exact ⟨x', rfl, hadj₁⟩
    obtain ⟨x', rfl, hx'_uv⟩ := hx_some
    have hq_nd : q.support.Nodup := by
      have h := hc₀.isCycle.support_nodup
      rw [hc₀_eq, Walk.support_cons, List.tail_cons] at h
      exact h
    cases hqr : q.reverse with
    | @cons _ y _ hadj₂ p₀ =>
      have hy_some : ∃ y' : V, y = some y' ∧ (y' = u ∨ y' = v) := by
        cases y with
        | none => exact False.elim hadj₂
        | some y' => exact ⟨y', rfl, hadj₂⟩
      obtain ⟨y', rfl, hy'_uv⟩ := hy_some
      have hqr_nd : (none :: p₀.support).Nodup := by
        have h1 : q.reverse.support = q.support.reverse := Walk.support_reverse q
        rw [hqr, Walk.support_cons] at h1
        rw [h1]
        exact List.nodup_reverse.mpr hq_nd
      have hnone_not_p₀ : none ∉ p₀.support := (List.nodup_cons.mp hqr_nd).1
      have hp₀_nd : p₀.support.Nodup := (List.nodup_cons.mp hqr_nd).2
      have hlen3 : 3 ≤ c₀.length := hc₀.isCycle.three_le_length
      have hp₀_pos : 1 ≤ p₀.length := by
        have h1 : c₀.length = q.length + 1 := by rw [hc₀_eq, Walk.length_cons]
        have h2 : q.reverse.length = q.length := Walk.length_reverse q
        have h3 : q.reverse.length = p₀.length + 1 := by rw [hqr, Walk.length_cons]
        omega
      have hyx : y' ≠ x' := by
        intro heq
        subst heq
        cases p₀ with
        | nil => simp at hp₀_pos
        | cons _ r =>
          simp only [Walk.support_cons, List.nodup_cons] at hp₀_nd
          exact hp₀_nd.1 (Walk.end_mem_support r)
      let p₁ : G.Walk y' x' := liftOptionWalk p₀ hnone_not_p₀
      have hp₁_supp : p₁.support.map Option.some = p₀.support :=
        liftOptionWalk_support p₀ hnone_not_p₀
      have hp₁_path : p₁.IsPath := by
        rw [Walk.isPath_def]
        exact List.Nodup.of_map Option.some (hp₁_supp.symm ▸ hp₀_nd)
      have hp₁_ham : p₁.IsHamiltonian := by
        refine hp₁_path.isHamiltonian_of_mem fun w => ?_
        have hmem_c₀ : some w ∈ c₀.support := hc₀.mem_support (some w)
        rw [hc₀_eq, Walk.support_cons, List.mem_cons] at hmem_c₀
        have hmem_q : some w ∈ q.support := hmem_c₀.resolve_left (by simp)
        have hmem_qr : some w ∈ q.reverse.support := by
          rw [Walk.support_reverse, List.mem_reverse]; exact hmem_q
        rw [hqr, Walk.support_cons, List.mem_cons] at hmem_qr
        have hmem_p₀ : some w ∈ p₀.support := hmem_qr.resolve_left (by simp)
        rw [← hp₁_supp, List.mem_map] at hmem_p₀
        rcases hmem_p₀ with ⟨w', hw', hw'eq⟩
        exact Option.some.inj hw'eq ▸ hw'
      rcases hy'_uv with rfl | rfl <;> rcases hx'_uv with rfl | rfl
      · exact absurd rfl hyx
      · exact ⟨p₁, hp₁_ham⟩
      · exact ⟨p₁.reverse, fun w => by rw [Walk.support_reverse, List.count_reverse]; exact hp₁_ham w⟩
      · exact absurd rfl hyx

end OptionBridge

section CoreOnlyEngine

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma walk_support_isChain_sf {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support.IsChain G.Adj := by
  induction w with
  | nil => simp
  | cons h q ih =>
    cases q with
    | nil => simp [h]
    | cons _ _ =>
      simp only [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] at ih ⊢
      exact ⟨h, ih⟩

omit [Fintype V] [DecidableEq V] in
private lemma two_le_walk_support_length_sf {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : 2 ≤ w.support.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ q =>
    have hq : 1 ≤ q.support.length := List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)
    simp only [SimpleGraph.Walk.support_cons, List.length_cons]
    omega

omit [Fintype V] in
private lemma fracCorePath_isSimpleCorePath_sf {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (p : FracCorePath G P) :
    IsSimpleCorePath G P p.path.1.support := by
  have hne_sv : p.startVert ≠ p.endVert := fun heq =>
    Finset.disjoint_left.mp (hP_disj p.startCore p.endCore p.cores_ne)
      p.startVert_mem (heq ▸ p.endVert_mem)
  have hlen : 2 ≤ p.path.1.support.length := two_le_walk_support_length_sf p.path.1 hne_sv
  have hne : p.path.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.path.1
  have hhd_val : p.path.1.support.head hne = p.startVert := SimpleGraph.Walk.head_support p.path.1
  have hgl_val : p.path.1.support.getLast hne = p.endVert := SimpleGraph.Walk.getLast_support p.path.1
  have hhd : p.path.1.support.head? = some p.startVert := by
    rw [List.head?_eq_some_head hne, hhd_val]
  have hgl : p.path.1.support.getLast? = some p.endVert := by
    rw [List.getLast?_eq_some_getLast hne, hgl_val]
  refine ⟨p.path.2.support_nodup, walk_support_isChain_sf p.path.1, hlen,
    ⟨p.startCore, p.endCore, p.cores_ne, ⟨p.startVert, p.startVert_mem, hhd⟩,
      ⟨p.endVert, p.endVert_mem, hgl⟩⟩, ?_⟩
  intro v hv hvC
  have hdec := list_decomp_of_two_le hlen
  have hnd := p.path.2.support_nodup
  rw [hdec, List.nodup_cons] at hnd
  have hv_mem : v ∈ p.path.1.support := by
    rw [hdec]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  have hv_ne_start : v ≠ p.startVert := by
    rw [← hhd_val]; intro heq; exact hnd.1 (heq ▸ List.mem_append_left _ hv)
  have hv_ne_end : v ≠ p.endVert := by
    rw [← hgl_val]
    have hnd_app := List.nodup_append.mp hnd.2
    intro heq
    exact hnd_app.2.2 v hv (p.path.1.support.getLast hne) (by simp) heq
  rcases p.interior_disjoint v hv_mem hvC with h | h
  · exact hv_ne_start h
  · exact hv_ne_end h

omit [Fintype V] in
private lemma pathCrossesPartition_fracCorePath_iff_sf {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (π : Finpartition (Finset.univ : Finset (Fin N))) (p : FracCorePath G P) :
    pathCrossesPartition P π p.path.1.support ↔ π.part p.startCore ≠ π.part p.endCore := by
  have hne : p.path.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.path.1
  have hhd : p.path.1.support.head? = some p.startVert := by
    rw [List.head?_eq_some_head hne, SimpleGraph.Walk.head_support]
  have hgl : p.path.1.support.getLast? = some p.endVert := by
    rw [List.getLast?_eq_some_getLast hne, SimpleGraph.Walk.getLast_support]
  constructor
  · rintro ⟨a, b, hab, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hus : u = p.startVert := Option.some.inj (hhu.symm.trans hhd)
    have hve : v = p.endVert := Option.some.inj (hhv.symm.trans hgl)
    have ha : a = p.startCore := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hP_disj a p.startCore hne') hu (hus ▸ p.startVert_mem)
    have hb : b = p.endCore := by
      by_contra hne'
      exact Finset.disjoint_left.mp (hP_disj b p.endCore hne') hv (hve ▸ p.endVert_mem)
    rwa [← ha, ← hb]
  · intro hne'
    exact ⟨p.startCore, p.endCore, hne', ⟨p.startVert, p.startVert_mem, hhd⟩,
      ⟨p.endVert, p.endVert_mem, hgl⟩⟩

private lemma isExteriorPath_of_isSimpleCorePath_sf {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} {p : List V} (hp : IsSimpleCorePath G P p) :
    IsExteriorPath G (extVerts P) p := by
  rcases hp with ⟨hnd, hch, hlen, ⟨a, b, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩, hint⟩
  refine ⟨hnd, hch, hlen, ?_, ?_, ?_⟩
  · intro hne
    have hhd : p.head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    rw [hhd]; intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩)
  · intro hne
    have hgl : p.getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    rw [hgl]; intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩)
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hint x hx⟩

private def toCombCorePath_sf {G : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
    (p : List V) (hp : IsSimpleCorePath G P p) :
    CorePath G (Finset.univ.biUnion P) where
  verts := p
  nodup := hp.1
  chain := hp.2.1
  two_le_length := hp.2.2.1
  head_mem := by
    rcases hp.2.2.2.1 with ⟨a, _, _, ⟨u, hu, hhu⟩, _⟩
    have hne : p ≠ [] := isSimpleCorePath_ne_nil hp
    have hhd : p.head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    rw [hhd]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩
  last_mem := by
    rcases hp.2.2.2.1 with ⟨_, b, _, _, ⟨v, hv, hhv⟩⟩
    have hne : p ≠ [] := isSimpleCorePath_ne_nil hp
    have hgl : p.getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    rw [hgl]; exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩
  internal_not_mem := hp.2.2.2.2

omit [Fintype V] in
private lemma disjoint_image_of_inj_sf {W : Type*} [DecidableEq W] {f : W → V}
    (hf : Function.Injective f) {A B : Finset W} (h : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rcases Finset.mem_image.mp hvA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hvB with ⟨b, hb, hba⟩
  exact Finset.disjoint_left.mp h ha (hf hba ▸ hb)

omit [Fintype V] in
private lemma coreDeg_eq_sum_endpoints_sf
    {G : SimpleGraph V} {N : ℕ} (P : Fin N → Finset V)
    (𝒲 : List (CorePath G (Finset.univ.biUnion P)))
    (hpw : 𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet)) (i : Fin N) :
    coreDeg P 𝒲 i =
      ((𝒲.map (fun p => p.verts)).map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
        else 0)).sum := by
  induction 𝒲 with
  | nil => simp [coreDeg, pathListEndpoints]
  | cons p L ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj_pL, hpwL⟩
    have hdisj_ep : Disjoint (p.endpoints ∩ P i) (pathListEndpoints L ∩ P i) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvp : v ∈ p.vertSet := p.endpoints_sub_vertSet (Finset.mem_inter.mp hv1).1
      have hvL_ep : v ∈ pathListEndpoints L := (Finset.mem_inter.mp hv2).1
      have hvL_v : v ∈ pathListVerts L := pathListEndpoints_sub_verts L hvL_ep
      rcases mem_pathListVerts.mp hvL_v with ⟨q, hqL, hvq⟩
      exact Finset.disjoint_left.mp (hdisj_pL q hqL) hvp hvq
    have hcard_p : (p.endpoints ∩ P i).card =
        (if p.verts.head p.ne_nil ∈ P i then 1 else 0) +
          (if p.verts.getLast p.ne_nil ∈ P i then 1 else 0) := by
      have hne_se : p.startVert ≠ p.endVert := p.start_ne_end
      change (({p.startVert, p.endVert} : Finset V) ∩ P i).card =
        (if p.startVert ∈ P i then 1 else 0) + (if p.endVert ∈ P i then 1 else 0)
      by_cases hs : p.startVert ∈ P i <;> by_cases he : p.endVert ∈ P i
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.startVert, p.endVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨And.left, fun h => ⟨h, h.elim (fun e => e ▸ hs) (fun e => e ▸ he)⟩⟩
        rw [hsub, Finset.card_pair hne_se, if_pos hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.startVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hv⟩ => h.resolve_right (fun e => he (e ▸ hv)), fun e => ⟨Or.inl e, e ▸ hs⟩⟩
        rw [hsub, Finset.card_singleton, if_pos hs, if_neg he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.endVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hv⟩ => h.resolve_left (fun e => hs (e ▸ hv)), fun e => ⟨Or.inr e, e ▸ he⟩⟩
        rw [hsub, Finset.card_singleton, if_neg hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hv
          · exact hs hv
          · exact he hv
        rw [hsub, Finset.card_empty, if_neg hs, if_neg he]
    have hstep : coreDeg P (p :: L) i = (p.endpoints ∩ P i).card + coreDeg P L i := by
      unfold coreDeg
      have hpe : pathListEndpoints (p :: L) = p.endpoints ∪ pathListEndpoints L := rfl
      rw [hpe, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj_ep]
    rw [hstep, hcard_p, ih hpwL]
    simp only [List.map_cons, List.sum_cons, dif_pos p.ne_nil]

omit [Fintype V] in
private lemma pathListVerts_eq_listPathVerts_sf {G : SimpleGraph V} {C : Finset V}
    (L : List (CorePath G C)) :
    pathListVerts L = listPathVerts (L.map (fun p => p.verts)) := by
  induction L with
  | nil => simp [pathListVerts, listPathVerts]
  | cons p L ih =>
    simp only [pathListVerts_cons, List.map_cons, listPathVerts, List.foldr_cons]
    change p.vertSet ∪ pathListVerts L = p.verts.toFinset ∪ listPathVerts (L.map (fun q => q.verts))
    rw [ih]; rfl

private lemma sigma_trees_isSpanningTree_sf
    {G : SimpleGraph V} {N M : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (T : Fin M → List (List V))
    (hT : ∀ j : Fin M,
      (∀ p ∈ T j, IsSimpleCorePath G P p) ∧
      (T j).length = N - 1 ∧
      (coreEndpointGraph P (T j)).IsTree)
    (j : Fin M) :
    let α := (t : Fin M) × Fin (T t).length
    let paths : α → List V := fun e => (T e.1)[e.2]
    let hpaths_ext : ∀ e : α, IsExteriorPath G (extVerts P) (paths e) := fun e =>
      isExteriorPath_of_isSimpleCorePath_sf ((hT e.1).1 (paths e) (List.getElem_mem e.2.2))
    let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
    let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
    IsSpanningTree src dst (Finset.univ.filter (fun e : α => e.1 = j)) := by
  dsimp only
  set α := (t : Fin M) × Fin (T t).length
  set paths : α → List V := fun e => (T e.1)[e.2]
  have hpaths_simple : ∀ e : α, IsSimpleCorePath G P (paths e) := fun e =>
    (hT e.1).1 (paths e) (List.getElem_mem e.2.2)
  have hpaths_ext : ∀ e : α, IsExteriorPath G (extVerts P) (paths e) := fun e =>
    isExteriorPath_of_isSimpleCorePath_sf (hpaths_simple e)
  set src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
  set dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
  have hmem : ∀ e : α,
      (paths e).head (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (src e) ∧
      (paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (dst e) := by
    intro e
    rcases (hpaths_simple e).2.2.2.1 with ⟨a₀, b₀, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hne := isExteriorPath_ne_nil (hpaths_ext e)
    have hhd : (paths e).head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    have hgl : (paths e).getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    have hs : src e = a₀ := by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu
    have hd : dst e = b₀ := by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv
    exact ⟨by rw [hhd, hs]; exact hu, by rw [hgl, hd]; exact hv⟩
  refine ⟨?_, ?_⟩
  · have hcard_eq : (Finset.univ.filter (fun e : α => e.1 = j)).card =
        (Finset.univ : Finset (Fin (T j).length)).card := by
      refine Finset.card_bij (fun (e : α) (he : e ∈ Finset.univ.filter (fun e : α => e.1 = j)) =>
          (⟨e.2.1, (Finset.mem_filter.mp he).2 ▸ e.2.2⟩ : Fin (T j).length)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have h1 : e₁.1 = j := (Finset.mem_filter.mp he₁).2
        have h2 : e₂.1 = j := (Finset.mem_filter.mp he₂).2
        cases e₁ with | mk j₁ i₁ =>
        cases e₂ with | mk j₂ i₂ =>
        dsimp at h1 h2 heq
        subst h1; subst h2; congr 1
      · intro idx _; exact ⟨⟨j, idx⟩, by simp, rfl⟩
    rw [hcard_eq, Finset.card_fin, (hT j).2.1, Fintype.card_fin]
    omega
  · have hgraph_eq :
        edgeGraph src dst (Finset.univ.filter (fun e : α => e.1 = j)) = coreEndpointGraph P (T j) := by
      ext x y
      simp only [edgeGraph, coreEndpointGraph]
      constructor
      · rintro ⟨hne, e, heT, hdir⟩
        have hej : e.1 = j := (Finset.mem_filter.mp heT).2
        have hpe_mem : paths e ∈ T j := by
          dsimp only [paths]
          cases e with | mk j' i' =>
          dsimp only at hej ⊢; subst hej; exact List.getElem_mem i'.2
        refine ⟨hne, paths e, hpe_mem, ?_⟩
        have hne_p := isExteriorPath_ne_nil (hpaths_ext e)
        rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact Or.inl ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head hne_p⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast hne_p⟩⟩
        · exact Or.inr ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head hne_p⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast hne_p⟩⟩
      · rintro ⟨hne, p, hp, hdir⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hp
        let e : α := ⟨j, ⟨idx, hidx_lt⟩⟩
        refine ⟨hne, e, by simp [e], ?_⟩
        have hne_p := isExteriorPath_ne_nil (hpaths_ext e)
        rcases hdir with ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ | ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
        · left
          have hhd : (paths e).head hne_p = u :=
            Option.some.inj ((List.head?_eq_some_head hne_p).symm.trans hhu)
          have hgl : (paths e).getLast hne_p = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne_p).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
        · right
          have hhd : (paths e).head hne_p = u :=
            Option.some.inj ((List.head?_eq_some_head hne_p).symm.trans hhu)
          have hgl : (paths e).getLast hne_p = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne_p).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
    rw [hgraph_eq]
    exact (hT j).2.2.connected

private lemma zmod2_add_self_sf (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

omit [Fintype V] in
private lemma card_inter_symmDiff_zmod2_sf (A B X : Finset V) :
    ((symmDiff A B ∩ X).card : ZMod 2) = ((A ∩ X).card : ZMod 2) + ((B ∩ X).card : ZMod 2) := by
  have h1 : (A ∩ X).card + (B ∩ X).card =
      ((A ∩ X) ∪ (B ∩ X)).card + ((A ∩ X) ∩ (B ∩ X)).card :=
    (Finset.card_union_add_card_inter (A ∩ X) (B ∩ X)).symm
  have h2 : ((A ∩ X) ∪ (B ∩ X)) = (symmDiff A B ∩ X) ∪ ((A ∩ X) ∩ (B ∩ X)) := by
    ext v; simp only [mem_union, mem_inter, Finset.mem_symmDiff]; tauto
  have hdisj : Disjoint (symmDiff A B ∩ X) ((A ∩ X) ∩ (B ∩ X)) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [mem_inter, Finset.mem_symmDiff] at hv1 hv2; tauto
  rw [h2, Finset.card_union_of_disjoint hdisj] at h1
  have hcast := congrArg (Nat.cast (R := ZMod 2)) h1
  push_cast at hcast
  rw [add_assoc, zmod2_add_self_sf, add_zero] at hcast
  exact hcast.symm

omit [Fintype V] in
private lemma sum_coreDeg_zmod2_sf {G : SimpleGraph V} {N : ℕ}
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
    have hdisjP : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) (fun i => pathListEndpoints 𝒲 ∩ P i) :=
      fun i _ j _ hij => (hP i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_biUnion hdisjP]
    congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_inter]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => by
      rcases Finset.mem_biUnion.mp (pathListEndpoints_sub_C 𝒲 hv) with ⟨i, _, hvi⟩
      exact ⟨i, hv, hvi⟩⟩
  rw [← Nat.cast_sum, hcard_sum]
  rcases hcard_even with ⟨k, hk⟩
  rw [hk]; push_cast; exact zmod2_add_self_sf _

omit [Fintype V] in
private lemma pathListInternals_sub_verts_sf {G : SimpleGraph V} {C : Finset V}
    (L : List (CorePath G C)) : pathListInternals L ⊆ pathListVerts L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [pathListInternals_cons, pathListVerts_cons]
    exact Finset.union_subset_union p.internalSet_sub_vertSet ih

/-- **Depth-1 Alternating Comb + Flexible Absorption Engine:**
Given `N ≥ 1` disjoint cores `P` with `α(P i) ≤ b` and `4b + 4` pairwise disjoint CDSs `D_cds i`,
two vertex-disjoint core-spanning path families `T1, T2` (where `T1` may include arbitrary
compulsory paths!), and pairwise disjoint core-only child sets `S x ⊆ C` (`|S x| ≥ 2`) on the
remaining exterior `E_active = E \ pathListInternals T1` avoiding `V(T1 ++ T2)`, if
`V(T1 ++ T2) ∪ ⋃_{x ∈ E_active} S x` hits at most `2b + 2` vertices of `⋃ D_cds i` in every core,
then `G` is Hamiltonian. -/
theorem depth1_comb_and_absorb_hamiltonian
    {G : SimpleGraph V} {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (D_cds : Fin N → Fin (sStar b) → Finset V)
    (hD_pw : ∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_cds i j₁) (D_cds i j₂)))
    (hD_cds : ∀ i : Fin N, ∀ j : Fin (sStar b), IsCoreCDS G (P i) (D_cds i j))
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (S : V → Finset V)
    (hS_sub_C : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
      S x ⊆ Finset.univ.biUnion P)
    (hS_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
      2 ≤ (S x).card)
    (hS_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
      ∀ y ∈ S x, G.Adj x y)
    (hS_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
        x ≠ y → Disjoint (S x) (S y))
    (hS_disj_W : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1,
      Disjoint (S x) (pathListVerts (T1 ++ T2)))
    (hRes_hit : ∀ i : Fin N,
      ((pathListVerts (T1 ++ T2) ∪
        ((Finset.univ \ Finset.univ.biUnion P) \ pathListInternals T1).biUnion S) ∩
        Finset.univ.biUnion (D_cds i)).card ≤ 2 * b + 2) :
    G.IsHamiltonian := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  let W : Finset V := pathListVerts (T1 ++ T2)
  let E_act : Finset V := E \ pathListInternals T1
  let E_rem : Finset V := E \ W
  have hE_rem_sub_act : E_rem ⊆ E_act := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxE, hxW⟩
    refine Finset.mem_sdiff.mpr ⟨hxE, fun hxT1 => hxW ?_⟩
    dsimp only [W]; rw [pathListVerts_append]
    exact Finset.mem_union_left _ (pathListInternals_sub_verts_sf T1 hxT1)
  have hT2_int_sub_act : pathListInternals T2 ⊆ E_act := by
    intro x hx
    have hxV2 : x ∈ pathListVerts T2 := pathListInternals_sub_verts_sf T2 hx
    have hxNotC : x ∉ C := by
      rw [← pathListVerts_sdiff_C] at hx
      exact (Finset.mem_sdiff.mp hx).2
    have hxNotT1 : x ∉ pathListInternals T1 := fun h1 =>
      Finset.disjoint_left.mp hT12_disj (pathListInternals_sub_verts_sf T1 h1) hxV2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxNotC⟩, hxNotT1⟩
  -- Pick two distinct core children `cL x, cR x ∈ S x` for every `x ∈ E_act`.
  have hpair : ∀ x : V, ∃ a b' : V, x ∈ E_act → a ∈ S x ∧ b' ∈ S x ∧ a ≠ b' := by
    intro x
    by_cases hx : x ∈ E_act
    · have hgt : 1 < (S x).card := by have := hS_card x hx; omega
      obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp hgt
      exact ⟨a, b', fun _ => ⟨ha, hb', hab⟩⟩
    · exact ⟨x, x, fun h => absurd h hx⟩
  choose cL cR hcLR using hpair
  have hcL_mem : ∀ x ∈ E_act, cL x ∈ S x := fun x hx => (hcLR x hx).1
  have hcR_mem : ∀ x ∈ E_act, cR x ∈ S x := fun x hx => (hcLR x hx).2.1
  have hcLR_ne : ∀ x ∈ E_act, cL x ≠ cR x := fun x hx => (hcLR x hx).2.2
  -- Cover every `x ∈ E_rem` with the 2-edge core-to-core path `[cL x, x, cR x]`.
  let mkTwoEdge : {x : V // x ∈ E_rem} → CorePath G C := fun x =>
    have hx_act : x.1 ∈ E_act := hE_rem_sub_act x.2
    have hxNotC : x.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
    have hL_C : cL x.1 ∈ C := hS_sub_C x.1 hx_act (hcL_mem x.1 hx_act)
    have hR_C : cR x.1 ∈ C := hS_sub_C x.1 hx_act (hcR_mem x.1 hx_act)
    { verts := [cL x.1, x.1, cR x.1]
      nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hxNotC (h ▸ hL_C), hcLR_ne x.1 hx_act⟩, fun h => hxNotC (h.symm ▸ hR_C)⟩
      chain := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨(hS_adj x.1 hx_act (cL x.1) (hcL_mem x.1 hx_act)).symm,
          hS_adj x.1 hx_act (cR x.1) (hcR_mem x.1 hx_act)⟩
      two_le_length := by simp
      head_mem := hL_C
      last_mem := hR_C
      internal_not_mem := by
        intro v hv
        simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.mem_singleton] at hv
        exact hv ▸ hxNotC }
  have hmk_verts : ∀ x : {x : V // x ∈ E_rem}, (mkTwoEdge x).vertSet = {cL x.1, x.1, cR x.1} := by
    intro x; ext v; simp [mkTwoEdge, CorePath.vertSet]
  have hmk_int : ∀ x : {x : V // x ∈ E_rem}, (mkTwoEdge x).internalSet = {x.1} := by
    intro x; ext v; simp [mkTwoEdge, CorePath.internalSet]
  let W_left : List (CorePath G C) := E_rem.attach.toList.map mkTwoEdge
  have hW_left_pw : W_left.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    refine List.pairwise_map.mpr (E_rem.attach.nodup_toList.imp fun {x y} hxy => ?_)
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [hmk_verts x, hmk_verts y, Finset.disjoint_left]
    intro v hvx hvy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvx hvy
    have hx_act := hE_rem_sub_act x.2
    have hy_act := hE_rem_sub_act y.2
    have hxNotC : x.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp x.2).1).2
    have hyNotC : y.1 ∉ C := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp y.2).1).2
    have hdisjS := hS_disj x.1 hx_act y.1 hy_act hne
    rcases hvx with rfl | rfl | rfl <;> rcases hvy with h | h | h
    · exact Finset.disjoint_left.mp hdisjS (hcL_mem x.1 hx_act) (h ▸ hcL_mem y.1 hy_act)
    · exact hyNotC (h ▸ hS_sub_C x.1 hx_act (hcL_mem x.1 hx_act))
    · exact Finset.disjoint_left.mp hdisjS (hcL_mem x.1 hx_act) (h ▸ hcR_mem y.1 hy_act)
    · exact hxNotC (h.symm ▸ hS_sub_C y.1 hy_act (hcL_mem y.1 hy_act))
    · exact hne h
    · exact hxNotC (h.symm ▸ hS_sub_C y.1 hy_act (hcR_mem y.1 hy_act))
    · exact Finset.disjoint_left.mp hdisjS (hcR_mem x.1 hx_act) (h ▸ hcL_mem y.1 hy_act)
    · exact hyNotC (h ▸ hS_sub_C x.1 hx_act (hcR_mem x.1 hx_act))
    · exact Finset.disjoint_left.mp hdisjS (hcR_mem x.1 hx_act) (h ▸ hcR_mem y.1 hy_act)
  have hW_left_verts : pathListVerts W_left ⊆ E_rem ∪ E_rem.biUnion S := by
    intro v hv
    rcases mem_pathListVerts.mp hv with ⟨p, hp, hvp⟩
    rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
    rw [hmk_verts x] at hvp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
    rcases hvp with rfl | rfl | rfl
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x.1, x.2, hcL_mem x.1 (hE_rem_sub_act x.2)⟩)
    · exact Finset.mem_union_left _ x.2
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x.1, x.2, hcR_mem x.1 (hE_rem_sub_act x.2)⟩)
  have hW_left_int : pathListInternals W_left = E_rem := by
    ext v
    have hmem_int : ∀ (L : List (CorePath G C)), v ∈ pathListInternals L ↔ ∃ p ∈ L, v ∈ p.internalSet := by
      intro L; induction L with
      | nil => simp
      | cons p L ih => simp [ih]
    rw [hmem_int]
    constructor
    · rintro ⟨p, hp, hvp⟩
      rcases List.mem_map.mp hp with ⟨x, _, rfl⟩
      rw [hmk_int x, Finset.mem_singleton] at hvp
      exact hvp ▸ x.2
    · intro hv
      refine ⟨mkTwoEdge ⟨v, hv⟩, List.mem_map.mpr ⟨⟨v, hv⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩, ?_⟩
      rw [hmk_int]; simp
  -- Depth-1 alternating-comb gadget for every path `p ∈ T2` using `ExtBinTree.leaf (cL v)`.
  let T_leaf : V → ExtBinTree V := fun v => ExtBinTree.leaf (cL v)
  have hT2_gadget : ∀ p ∈ T2, CombGadgetData G C p T_leaf := by
    intro p hp
    have hp_int_act : ∀ v ∈ p.verts.tail.dropLast, v ∈ E_act := fun v hv => by
      refine hT2_int_sub_act ?_
      have hmem : ∀ (L : List (CorePath G C)), p ∈ L → v ∈ p.internalSet → v ∈ pathListInternals L := by
        intro L; induction L with
        | nil => intro h; cases h
        | cons q L ih =>
          intro h hpv; rcases List.mem_cons.mp h with rfl | h
          · exact Finset.mem_union_left _ hpv
          · exact Finset.mem_union_right _ (ih h hpv)
      exact hmem T2 hp (List.mem_toFinset.mpr hv)
    refine buildCombGadget p T_leaf ?_ ?_ ?_ ?_
    · intro v hv; exact hS_sub_C v (hp_int_act v hv) (hcL_mem v (hp_int_act v hv))
    · intro v hv; exact hS_adj v (hp_int_act v hv) (cL v) (hcL_mem v (hp_int_act v hv))
    · intro v hv
      rw [show (T_leaf v).vertSet = {cL v} from rfl, Finset.disjoint_singleton_right]
      intro hmem
      have hW_mem : cL v ∈ W := by
        rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
        exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hmem⟩)
      exact Finset.disjoint_left.mp (hS_disj_W v (hp_int_act v hv)) (hcL_mem v (hp_int_act v hv)) hW_mem
    · intro u hu v hv huv
      rw [show (T_leaf u).vertSet = {cL u} from rfl, show (T_leaf v).vertSet = {cL v} from rfl,
        Finset.disjoint_singleton]
      intro heq
      exact Finset.disjoint_left.mp (hS_disj u (hp_int_act u hu) v (hp_int_act v hv) huv)
        (hcL_mem u (hp_int_act u hu)) (heq ▸ hcL_mem v (hp_int_act v hv))
  let offOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).off else []
  let onOf : CorePath G C → List (CorePath G C) := fun p =>
    if hp : p ∈ T2 then (hT2_gadget p hp).on else []
  let domOf : CorePath G C → Finset V := fun p =>
    p.vertSet ∪ p.internalSet.biUnion (fun v => S v)
  let assemble : (CorePath G C → Bool) → List (CorePath G C) → List (CorePath G C) := fun tog L =>
    L.flatMap (fun p => if tog p then onOf p else offOf p)
  have hdom_disj : ∀ p ∈ T2, ∀ q ∈ T2, Disjoint p.vertSet q.vertSet → Disjoint (domOf p) (domOf q) := by
    intro p hp q hq hpq
    have hint_sub : ∀ r ∈ T2, r.internalSet ⊆ E_act := fun r hr v hv => by
      refine hT2_int_sub_act ?_
      have hmem : ∀ (L : List (CorePath G C)), r ∈ L → v ∈ r.internalSet → v ∈ pathListInternals L := by
        intro L; induction L with
        | nil => intro h; cases h
        | cons a L ih =>
          intro h hrv; rcases List.mem_cons.mp h with rfl | h
          · exact Finset.mem_union_left _ hrv
          · exact Finset.mem_union_right _ (ih h hrv)
      exact hmem T2 hr hv
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hpq, ?_⟩,
      Finset.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · rw [Finset.disjoint_biUnion_right]
      intro v hv
      exact (hS_disj_W v (hint_sub q hq hv)).symm.mono_left (fun w hw => by
        rw [pathListVerts_append]
        exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨p, hp, hw⟩))
    · rw [Finset.disjoint_biUnion_left]
      intro v hv
      exact (hS_disj_W v (hint_sub p hp hv)).mono_right (fun w hw => by
        rw [pathListVerts_append]
        exact Finset.mem_union_right _ (mem_pathListVerts.mpr ⟨q, hq, hw⟩))
    · rw [Finset.disjoint_biUnion_left]
      intro u hu
      rw [Finset.disjoint_biUnion_right]
      intro v hv
      have hne : u ≠ v := fun heq =>
        Finset.disjoint_left.mp hpq (p.internalSet_sub_vertSet hu) (heq ▸ q.internalSet_sub_vertSet hv)
      exact hS_disj u (hint_sub p hp hu) v (hint_sub q hq hv) hne
  have hgp_sub_dom : ∀ (tog : CorePath G C → Bool) (p : CorePath G C) (hp : p ∈ T2),
      pathListVerts (if tog p then onOf p else offOf p) ⊆ domOf p := by
    intro tog p hp v hv
    have hv_g : v ∈ p.vertSet ∪ p.internalSet.biUnion (fun u => (T_leaf u).vertSet) := by
      cases htp : tog p
      · simp only [htp, Bool.false_eq_true, ↓reduceIte, offOf, dif_pos hp] at hv
        exact (hT2_gadget p hp).verts_off_sub hv
      · simp only [htp, ↓reduceIte, onOf, dif_pos hp] at hv
        exact (hT2_gadget p hp).verts_on_sub hv
    rcases Finset.mem_union.mp hv_g with h1 | h2
    · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_biUnion.mp h2 with ⟨u, hu, hvu⟩
      have hvu_eq : v = cL u := Finset.mem_singleton.mp hvu
      have hu_act : u ∈ E_act := by
        refine hT2_int_sub_act ?_
        have hmem : ∀ (L : List (CorePath G C)), p ∈ L → u ∈ p.internalSet → u ∈ pathListInternals L := by
          intro L; induction L with
          | nil => intro h; cases h
          | cons a L ih =>
            intro h huv; rcases List.mem_cons.mp h with rfl | h
            · exact Finset.mem_union_left _ huv
            · exact Finset.mem_union_right _ (ih h huv)
        exact hmem T2 hp hu
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hvu_eq ▸ hcL_mem u hu_act⟩)
  have hgp_int : ∀ (tog : CorePath G C → Bool) (p : CorePath G C) (hp : p ∈ T2),
      pathListInternals (if tog p then onOf p else offOf p) = p.internalSet := by
    intro tog p hp
    cases tog p
    · simp only [Bool.false_eq_true, ↓reduceIte, offOf, dif_pos hp]
      rw [(hT2_gadget p hp).internal_off_eq]
      simp [T_leaf, ExtBinTree.internalVerts]
    · simp only [↓reduceIte, onOf, dif_pos hp]
      rw [(hT2_gadget p hp).internal_on_eq]
      simp [T_leaf, ExtBinTree.internalVerts]
  have hassemble_props : ∀ (L : List (CorePath G C)) (tog : CorePath G C → Bool),
      L.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) →
      (∀ p ∈ L, p ∈ T2) →
      (assemble tog L).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListVerts (assemble tog L) ⊆ pathListVerts L ∪ (pathListInternals L).biUnion S ∧
      pathListInternals (assemble tog L) = pathListInternals L ∧
      ∀ i : Fin N, ((pathListEndpoints (assemble tog L) ∩ P i).card : ZMod 2) =
        ((pathListEndpoints (assemble (fun _ => false) L) ∩ P i).card : ZMod 2) +
        ((L.filter tog).map (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
    intro L
    induction L with
    | nil =>
      intro tog _ _; exact ⟨List.Pairwise.nil, by simp [assemble], by simp [assemble], fun _ => by simp [assemble]⟩
    | cons p L ih =>
      intro tog hpw hsubL
      rw [List.pairwise_cons] at hpw
      have hpT2 : p ∈ T2 := hsubL p (by simp)
      obtain ⟨ih_pw, ih_sub, ih_int, ih_par⟩ := ih tog hpw.2 (fun q hq => hsubL q (by simp [hq]))
      let gp := if tog p then onOf p else offOf p
      have hgp_pw : gp.Pairwise (fun a b => Disjoint a.vertSet b.vertSet) := by
        dsimp only [gp]; cases tog p
        · simp only [Bool.false_eq_true, ↓reduceIte, offOf, dif_pos hpT2]; exact (hT2_gadget p hpT2).disj_off
        · simp only [↓reduceIte, onOf, dif_pos hpT2]; exact (hT2_gadget p hpT2).disj_on
      have hdisj_dom_L : Disjoint (domOf p) (pathListVerts L ∪ (pathListInternals L).biUnion S) := by
        refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
        · refine Finset.disjoint_right.mpr fun v hv => ?_
          rcases mem_pathListVerts.mp hv with ⟨q, hq, hvq⟩
          exact Finset.disjoint_right.mp (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq))
            (Finset.mem_union_left _ hvq)
        · rw [Finset.disjoint_biUnion_right]
          intro v hv
          have hvq : ∃ q ∈ L, v ∈ q.internalSet := by
            clear * - hv; induction L with
            | nil => simp at hv
            | cons q M ihM =>
              rcases Finset.mem_union.mp hv with hq | hM
              · exact ⟨q, by simp, hq⟩
              · rcases ihM hM with ⟨r, hr, hvr⟩; exact ⟨r, by simp [hr], hvr⟩
          rcases hvq with ⟨q, hq, hvq⟩
          exact (hdom_disj p hpT2 q (hsubL q (by simp [hq])) (hpw.1 q hq)).mono_right
            (fun w hw => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hvq, hw⟩))
      have hdisj_gp_rec : Disjoint (pathListVerts gp) (pathListVerts (assemble tog L)) :=
        hdisj_dom_L.mono (hgp_sub_dom tog p hpT2) ih_sub
      have hasm_cons : assemble tog (p :: L) = gp ++ assemble tog L := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hasm_cons]; exact pairwise_disj_append hgp_pw ih_pw hdisj_gp_rec
      · rw [hasm_cons, pathListVerts_append, pathListVerts_cons, pathListInternals_cons, Finset.union_biUnion]
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · rcases Finset.mem_union.mp (hgp_sub_dom tog p hpT2 h1) with ha | hb'
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ hb')
        · rcases Finset.mem_union.mp (ih_sub h2) with ha | hb'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hb')
      · rw [hasm_cons, pathListInternals_append, hgp_int tog p hpT2, ih_int]; rfl
      · intro i
        have hbase_sub := hgp_sub_dom (fun _ => false) p hpT2
        have hdisj_ep_tog : Disjoint (pathListEndpoints gp ∩ P i)
            (pathListEndpoints (assemble tog L) ∩ P i) :=
          hdisj_gp_rec.mono
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
            (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
        have hdisj_ep_base : Disjoint (pathListEndpoints (offOf p) ∩ P i)
            (pathListEndpoints (assemble (fun _ => false) L) ∩ P i) := by
          have ih_base := (ih (fun _ => false) hpw.2 (fun q hq => hsubL q (by simp [hq]))).2.1
          exact (hdisj_dom_L.mono hbase_sub ih_base).mono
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
        · simp only [gp, htogp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; ring
        · simp only [gp, htogp, ↓reduceIte, List.filter_cons, List.map_cons, List.sum_cons]
          have hsymm : symmDiff (pathListEndpoints (offOf p)) (pathListEndpoints (onOf p)) = p.endpoints := by
            simp only [offOf, onOf, dif_pos hpT2]; exact (hT2_gadget p hpT2).symmDiff_eq
          have hsd := card_inter_symmDiff_zmod2_sf (pathListEndpoints (offOf p)) (pathListEndpoints (onOf p)) (P i)
          rw [hsymm] at hsd
          have hon_eq : ((pathListEndpoints (onOf p) ∩ P i).card : ZMod 2) =
              ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) + ((p.endpoints ∩ P i).card : ZMod 2) := by
            have hadd := congrArg (fun x => ((pathListEndpoints (offOf p) ∩ P i).card : ZMod 2) + x) hsd
            rw [← add_assoc, zmod2_add_self_sf, zero_add] at hadd
            exact hadd.symm
          rw [hon_eq]; ring
  -- Combine `T1`, `W_left`, and `assemble tog T2` for any toggle `tog`.
  have hW_left_disj_W : Disjoint (pathListVerts W_left) W := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases Finset.mem_union.mp (hW_left_verts hv1) with hE | hS
    · exact (Finset.mem_sdiff.mp hE).2 hv2
    · rcases Finset.mem_biUnion.mp hS with ⟨x, hx, hvx⟩
      exact Finset.disjoint_left.mp (hS_disj_W x (hE_rem_sub_act hx)) hvx hv2
  have hdisj_T1_Wleft : Disjoint (pathListVerts T1) (pathListVerts W_left) :=
    hW_left_disj_W.symm.mono_left (fun v hv => by
      rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
      exact Finset.mem_union_left _ hv)
  have hdisj_Wleft_T2S : Disjoint (pathListVerts W_left) (pathListVerts T2 ∪ (pathListInternals T2).biUnion S) := by
    refine Finset.disjoint_union_right.mpr ⟨hW_left_disj_W.mono_right (fun v hv => by
      rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
      exact Finset.mem_union_right _ hv), ?_⟩
    rw [Finset.disjoint_biUnion_right]
    intro u hu
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases Finset.mem_union.mp (hW_left_verts hv1) with hE | hS
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hE).1).2 (hS_sub_C u (hT2_int_sub_act hu) hv2)
    · rcases Finset.mem_biUnion.mp hS with ⟨x, hx, hvx⟩
      have hne : x ≠ u := fun heq => (Finset.mem_sdiff.mp hx).2 (by
        rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
        exact Finset.mem_union_right _ (heq ▸ pathListInternals_sub_verts_sf T2 hu))
      exact Finset.disjoint_left.mp (hS_disj x (hE_rem_sub_act hx) u (hT2_int_sub_act hu) hne) hvx hv2
  have hdisj_T1_T2S : Disjoint (pathListVerts T1) (pathListVerts T2 ∪ (pathListInternals T2).biUnion S) := by
    refine Finset.disjoint_union_right.mpr ⟨hT12_disj, ?_⟩
    rw [Finset.disjoint_biUnion_right]
    intro u hu
    exact (hS_disj_W u (hT2_int_sub_act hu)).symm.mono_left (fun v hv => by
      rw [pathListVerts_append]
      exact Finset.mem_union_left _ hv)
  have buildFinal : ∀ (tog : CorePath G C → Bool),
      let 𝒲 := T1 ++ W_left ++ assemble tog T2
      𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      pathListInternals 𝒲 = E ∧
      (coreGraph hN P 𝒲).Connected ∧
      pathListVerts 𝒲 ∩ C ⊆ W ∪ E_act.biUnion S ∧
      ∀ i : Fin N, (coreDeg P 𝒲 i : ZMod 2) =
        (coreDeg P (T1 ++ W_left ++ assemble (fun _ => false) T2) i : ZMod 2) +
        ((T2.filter tog).map (fun p => ((p.endpoints ∩ P i).card : ZMod 2))).sum := by
    intro tog
    obtain ⟨hT2_asm_pw, hT2_asm_sub, hT2_asm_int, hT2_asm_par⟩ :=
      hassemble_props T2 tog hT2_pw (fun _ hp => hp)
    obtain ⟨_, hT2_base_sub, _, _⟩ :=
      hassemble_props T2 (fun _ => false) hT2_pw (fun _ hp => hp)
    have hdisj_T1W_T2 : Disjoint (pathListVerts (T1 ++ W_left)) (pathListVerts (assemble tog T2)) := by
      rw [pathListVerts_append]
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj_T1_T2S.mono_right hT2_asm_sub, hdisj_Wleft_T2S.mono_right hT2_asm_sub⟩
    have hdisj_T1W_base : Disjoint (pathListVerts (T1 ++ W_left))
        (pathListVerts (assemble (fun _ => false) T2)) := by
      rw [pathListVerts_append]
      exact Finset.disjoint_union_left.mpr
        ⟨hdisj_T1_T2S.mono_right hT2_base_sub, hdisj_Wleft_T2S.mono_right hT2_base_sub⟩
    refine ⟨pairwise_disj_append (pairwise_disj_append hT1_pw hW_left_pw hdisj_T1_Wleft)
        hT2_asm_pw hdisj_T1W_T2, ?_, ?_, ?_, ?_⟩
    · rw [pathListInternals_append, pathListInternals_append, hW_left_int, hT2_asm_int]
      ext z
      simp only [Finset.mem_union]
      constructor
      · rintro ((h1 | h2) | h3)
        · rw [← pathListVerts_sdiff_C] at h1
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp h1).2⟩
        · exact (Finset.mem_sdiff.mp h2).1
        · exact (Finset.mem_sdiff.mp (hT2_int_sub_act h3)).1
      · intro hzE
        by_cases hzW : z ∈ W
        · have hzW_sd : z ∈ W \ C := Finset.mem_sdiff.mpr ⟨hzW, (Finset.mem_sdiff.mp hzE).2⟩
          rw [show W \ C = pathListInternals T1 ∪ pathListInternals T2 by
            rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2,
              Finset.union_sdiff_distrib, pathListVerts_sdiff_C, pathListVerts_sdiff_C]] at hzW_sd
          rcases Finset.mem_union.mp hzW_sd with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr h2
        · exact Or.inl (Or.inr (Finset.mem_sdiff.mpr ⟨hzE, hzW⟩))
    · refine hT1_conn.mono (show coreGraph hN P T1 ≤ coreGraph hN P (T1 ++ W_left ++ assemble tog T2) from
        fun i j ⟨hne, p, hp, hdir⟩ => ⟨hne, p, by simp [hp], hdir⟩)
    · intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvW, hvC⟩
      rw [pathListVerts_append, pathListVerts_append] at hvW
      rcases Finset.mem_union.mp hvW with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Finset.mem_union_left _ (by
            rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
            exact Finset.mem_union_left _ h1)
        · rcases Finset.mem_union.mp (hW_left_verts h2) with hE | hS
          · exact absurd hvC (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hE).1).2
          · rcases Finset.mem_biUnion.mp hS with ⟨x, hx, hvx⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hE_rem_sub_act hx, hvx⟩)
      · rcases Finset.mem_union.mp (hT2_asm_sub h3) with h3a | h3b
        · exact Finset.mem_union_left _ (by
            rw [show W = pathListVerts T1 ∪ pathListVerts T2 from pathListVerts_append T1 T2]
            exact Finset.mem_union_right _ h3a)
        · rcases Finset.mem_biUnion.mp h3b with ⟨u, hu, hvu⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hT2_int_sub_act hu, hvu⟩)
    · intro i
      unfold coreDeg
      have hdisj1 : Disjoint (pathListEndpoints (T1 ++ W_left) ∩ P i)
          (pathListEndpoints (assemble tog T2) ∩ P i) :=
        hdisj_T1W_T2.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      have hdisj0 : Disjoint (pathListEndpoints (T1 ++ W_left) ∩ P i)
          (pathListEndpoints (assemble (fun _ => false) T2) ∩ P i) :=
        hdisj_T1W_base.mono
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
          (Finset.inter_subset_left.trans (pathListEndpoints_sub_verts _))
      rw [pathListEndpoints_append (T1 ++ W_left) (assemble tog T2),
        Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj1, Nat.cast_add,
        pathListEndpoints_append (T1 ++ W_left) (assemble (fun _ => false) T2),
        Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj0, Nat.cast_add,
        hT2_asm_par i, add_assoc]
  -- Cancel baseline core parities using `tree_parity_toggle` on a spanning tree of `coreGraph T2`.
  obtain ⟨T2_tree, hT2_le, hT2_isTree⟩ := hT2_conn.exists_isTree_le
  let 𝒲₀ := T1 ++ W_left ++ assemble (fun _ => false) T2
  have h𝒲₀_pw := (buildFinal (fun _ => false)).1
  let p₀ : Fin N → ZMod 2 := fun i => (coreDeg P 𝒲₀ i : ZMod 2)
  have hp₀_sum : ∑ i : Fin N, p₀ i = 0 := sum_coreDeg_zmod2_sf hP_disj 𝒲₀ h𝒲₀_pw
  obtain ⟨F, hF_sub, hF_deg⟩ := tree_parity_toggle T2_tree hT2_isTree p₀ hp₀_sum
  have hedge_wit : ∀ e : Sym2 (Fin N), e ∈ T2_tree.edgeFinset →
      ∃ p ∈ T2, s(coreOf hN P p.startVert, coreOf hN P p.endVert) = e ∧
        coreOf hN P p.startVert ≠ coreOf hN P p.endVert := by
    intro e he
    have he_adj : e ∈ (coreGraph hN P T2).edgeSet :=
      SimpleGraph.edgeSet_mono hT2_le (SimpleGraph.mem_edgeFinset.mp he)
    induction e using Sym2.ind with
    | _ a b' =>
      rcases he_adj with ⟨hab, p, hp, ⟨ha, hb'⟩ | ⟨ha, hb'⟩⟩
      · exact ⟨p, hp, by rw [ha, hb'], by rw [ha, hb']; exact hab⟩
      · exact ⟨p, hp, by rw [ha, hb', Sym2.eq_swap], by rw [ha, hb']; exact hab.symm⟩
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
      refine Finset.sum_bij (fun e _ => pathOfEdge e.1 (hF_sub e.2)) ?_ ?_ ?_ (fun _ _ => rfl)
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
    rw [hbij]
    have hterm : ∀ e : {x // x ∈ F},
        f (pathOfEdge e.1 (hF_sub e.2)) = if i ∈ e.1 then (1 : ZMod 2) else 0 := by
      intro e
      let p := pathOfEdge e.1 (hF_sub e.2)
      let a := coreOf hN P p.startVert
      let b' := coreOf hN P p.endVert
      have hab : a ≠ b' := hpathOfEdge_ne e.1 (hF_sub e.2)
      have he_eq : s(a, b') = e.1 := hpathOfEdge_edge e.1 (hF_sub e.2)
      have hstart_in : p.startVert ∈ P a := mem_core_coreOf hN p.startVert_mem_C
      have hend_in : p.endVert ∈ P b' := mem_core_coreOf hN p.endVert_mem_C
      change ((p.endpoints ∩ P i).card : ZMod 2) = if i ∈ e.1 then (1 : ZMod 2) else 0
      rw [← he_eq]
      by_cases hia : i = a
      · rw [hia]
        have hinter : p.endpoints ∩ P a = {p.startVert} := by
          ext v; simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hv⟩ => h.resolve_right (fun e => hab.symm (coreOf_eq_of_mem hN hP_disj (e ▸ hv))),
            fun e => ⟨Or.inl e, e ▸ hstart_in⟩⟩
        simp [hinter]
      · by_cases hib : i = b'
        · rw [hib]
          have hinter : p.endpoints ∩ P b' = {p.endVert} := by
            ext v; simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨h, hv⟩ => h.resolve_left (fun e => hab (coreOf_eq_of_mem hN hP_disj (e ▸ hv))),
              fun e => ⟨Or.inr e, e ▸ hend_in⟩⟩
          simp [hinter]
        · have hinter : p.endpoints ∩ P i = ∅ := by
            ext v; simp only [CorePath.endpoints, mem_inter, mem_insert, mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro (rfl | rfl) hv
            · exact hia (coreOf_eq_of_mem hN hP_disj hv).symm
            · exact hib (coreOf_eq_of_mem hN hP_disj hv).symm
          have hnotin : i ∉ s(a, b') := by simp [Sym2.mem_iff, hia, hib]
          simp [hinter, hnotin]
    simp_rw [hterm]
    rw [Finset.sum_attach F (fun e => if i ∈ e then (1 : ZMod 2) else 0), Finset.sum_boole]
    exact hF_deg i
  obtain ⟨h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_prov, h𝒲_par⟩ := buildFinal tog
  let 𝒲 := T1 ++ W_left ++ assemble tog T2
  have h𝒲_even : ∀ i : Fin N, Even (coreDeg P 𝒲 i) := fun i => by
    have h0 : (coreDeg P 𝒲 i : ZMod 2) = 0 := by
      rw [h𝒲_par i, htog_sum i]; exact zmod2_add_self_sf _
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ 2).mp h0)
  -- Finish via `flexible_absorption_hamiltonian`!
  let 𝒲_lists : List (List V) := 𝒲.map (fun p => p.verts)
  have hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)) := by
    intro U hUconn hUind
    have hcardU : 3 ≤ Fintype.card (U : Set V) := by have := hUconn.1; omega
    exact chvatal_erdos_hamiltonConnected hcardU hUconn hUind
  have h𝒲_lists_conn : (pathCoreGraph P 𝒲_lists).Connected := by
    have hle : coreGraph hN P 𝒲 ≤ pathCoreGraph P 𝒲_lists := by
      intro i j ⟨hne, p, hp, hdir⟩
      refine ⟨hne, p.verts, List.mem_map_of_mem hp, p.ne_nil, ?_⟩
      rcases hdir with ⟨hs, he⟩ | ⟨hs, he⟩
      · exact Or.inl ⟨hs ▸ mem_core_coreOf hN p.startVert_mem_C, he ▸ mem_core_coreOf hN p.endVert_mem_C⟩
      · exact Or.inr ⟨hs ▸ mem_core_coreOf hN p.startVert_mem_C, he ▸ mem_core_coreOf hN p.endVert_mem_C⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun a b' => (h𝒲_conn a b').mono hle
  refine flexible_absorption_hamiltonian G N hN b P hP_disj hP_ind hCE 𝒲_lists
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.two_le_length)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.nodup)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.chain)
    (fun p hp _ => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.head_mem, q.last_mem⟩)
    (fun p hp v hv => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.internal_not_mem v hv)
    (h𝒲_pw.map _ (fun _ _ h => h)) ?_ h𝒲_lists_conn ?_ ?_
  · intro v hv
    have hvE : v ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    rw [← h𝒲_int] at hvE
    rw [← pathListVerts_eq_listPathVerts_sf]
    exact pathListInternals_sub_verts_sf 𝒲 hvE
  · intro i
    rw [← coreDeg_eq_sum_endpoints_sf P 𝒲 h𝒲_pw i]
    exact h𝒲_even i
  · intro i
    let good : Finset (Fin (sStar b)) :=
      Finset.univ.filter (fun j => Disjoint (D_cds i j) (pathListVerts 𝒲))
    let bad : Finset (Fin (sStar b)) :=
      Finset.univ.filter (fun j => ¬ Disjoint (D_cds i j) (pathListVerts 𝒲))
    have hbad_le : bad.card ≤ 2 * b + 2 := by
      have hex : ∀ j : {j : Fin (sStar b) // j ∈ bad},
          ∃ v : V, v ∈ D_cds i j.1 ∧ v ∈ pathListVerts 𝒲 := fun j =>
        Finset.not_disjoint_iff.mp (Finset.mem_filter.mp j.2).2
      choose f hfD hfW using hex
      have hfinj : Function.Injective f := by
        intro j₁ j₂ heq
        by_contra hne
        have hne' : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
        exact Finset.disjoint_left.mp (hD_pw i hne') (hfD j₁) (heq ▸ hfD j₂)
      have hsub : (Finset.univ : Finset {j : Fin (sStar b) // j ∈ bad}).image f ⊆
          (W ∪ E_act.biUnion S) ∩ Finset.univ.biUnion (D_cds i) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        have hvC : f j ∈ C := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hD_cds i j.1).1 (hfD j)⟩
        exact Finset.mem_inter.mpr
          ⟨h𝒲_prov (Finset.mem_inter.mpr ⟨hfW j, hvC⟩),
           Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_univ j.1, hfD j⟩⟩
      calc bad.card = (Finset.univ : Finset {j : Fin (sStar b) // j ∈ bad}).card := by simp
        _ = ((Finset.univ : Finset {j : Fin (sStar b) // j ∈ bad}).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ ((W ∪ E_act.biUnion S) ∩ Finset.univ.biUnion (D_cds i)).card := Finset.card_le_card hsub
        _ ≤ 2 * b + 2 := hRes_hit i
    have hsum_card : good.card + bad.card = 4 * b + 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (sStar b))))
        (p := fun j => Disjoint (D_cds i j) (pathListVerts 𝒲))
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h
    refine ⟨good.toList.map (D_cds i), ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList]; omega
    · exact List.pairwise_map.mpr (good.nodup_toList.imp fun hne => hD_pw i hne)
    · intro D hD; rcases List.mem_map.mp hD with ⟨j, _, rfl⟩; exact hD_cds i j
    · intro D hD
      rcases List.mem_map.mp hD with ⟨j, hj, rfl⟩
      rw [← pathListVerts_eq_listPathVerts_sf]
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2

/-- Extract `k` globally vertex-disjoint core spanning trees hitting every reserve block `blk i r`
in at most one vertex, via `exists_fractional_core_tree_packing` + `singleton_block_tree_rounding`. -/
theorem extract_routed_trees_coreOnly
    {H : SimpleGraph V} {b c_conn d_conn k m N : ℕ} {τ : ℝ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hk : 1 ≤ k) (hm : 1 ≤ m) (hN2 : 2 ≤ N)
    (hPack : TConnectorPacker c_conn d_conn)
    (htough : IsTough H τ)
    (hmτ : (m : ℝ) ≤ τ)
    (h4Mkτ : ((4 * (6 * (c_conn * k + d_conn)) : ℕ) : ℝ) ≤ τ)
    (h8MkA : 8 * (6 * (c_conn * k + d_conn)) * AStar b ≤ m)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, m ≤ (P i).card)
    (blk : Fin N → Fin (b + 1) → Finset V)
    (hblk_sub : ∀ i r, blk i r ⊆ P i)
    (hblk_pw : ∀ i, Pairwise (fun r₁ r₂ => Disjoint (blk i r₁) (blk i r₂)))
    (hblk_card : ∀ i r, (blk i r).card ≤ AStar b) :
    ∃ T : Fin k → List (List V),
      (∀ j : Fin k,
        (∀ p ∈ T j, IsSimpleCorePath H P p) ∧
        (T j).length = N - 1 ∧
        (coreEndpointGraph P (T j)).IsTree) ∧
      (∀ j1 j2 : Fin k, ∀ i1 : Fin (T j1).length, ∀ i2 : Fin (T j2).length,
        (j1, i1.1) ≠ (j2, i2.1) → ∀ v : V, v ∈ (T j1)[i1] → v ∉ (T j2)[i2]) ∧
      (∀ (i : Fin N) (r : Fin (b + 1)), ∀ j1 j2 : Fin k,
        ∀ i1 : Fin (T j1).length, ∀ i2 : Fin (T j2).length,
        ∀ u1 u2 : V, u1 ∈ blk i r → u2 ∈ blk i r →
          u1 ∈ (T j1)[i1] → u2 ∈ (T j2)[i2] → u1 = u2) := by
  classical
  have hN : 1 ≤ N := by omega
  set Mk : ℕ := 6 * (c_conn * k + d_conn)
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hτ_pos : (0 : ℝ) < τ := lt_of_lt_of_le hm_Rpos hmτ
  obtain ⟨y, hy0, hy_part, hy_core, hy_ext⟩ :=
    exists_fractional_core_tree_packing htough hm hmτ hN P hP_disj hP_card Mk
  let C : Finset V := coreUnion P
  let blkAll : Finset V := (Finset.univ : Finset (Fin N × Fin (b + 1))).biUnion (fun p => blk p.1 p.2)
  have hblk_all_disj : Pairwise (fun p₁ p₂ : Fin N × Fin (b + 1) => Disjoint (blk p₁.1 p₁.2) (blk p₂.1 p₂.2)) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · have h2 : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext h1 h)
      rw [h1]; exact hblk_pw p₂.1 h2
    · exact (hP_disj p₁.1 p₂.1 h1).mono (hblk_sub p₁.1 p₁.2) (hblk_sub p₂.1 p₂.2)
  let BlockIdx := (Fin N × Fin (b + 1)) ⊕ ↥(C : Set V)
  let blockOf : ↥(C : Set V) → BlockIdx := fun u =>
    if hu : u.1 ∈ blkAll then Sum.inl (Finset.mem_biUnion.mp hu).choose else Sum.inr u
  have hblock_iff_inl : ∀ (p : Fin N × Fin (b + 1)) (u : ↥(C : Set V)),
      blockOf u = Sum.inl p ↔ u.1 ∈ blk p.1 p.2 := by
    intro p u
    constructor
    · intro h
      by_cases hu : u.1 ∈ blkAll
      · simp only [blockOf, dif_pos hu] at h
        exact Sum.inl.inj h ▸ (Finset.mem_biUnion.mp hu).choose_spec.2
      · simp [blockOf, dif_neg hu] at h
    · intro hup
      have hu : u.1 ∈ blkAll := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hup⟩
      simp only [blockOf, dif_pos hu]
      congr 1
      have hspec := (Finset.mem_biUnion.mp hu).choose_spec.2
      by_contra hne
      exact Finset.disjoint_left.mp (hblk_all_disj hne) hspec hup
  have hblock_core : ∀ u v : ↥(C : Set V), blockOf u = blockOf v →
      ∀ i : Fin N, u.1 ∈ P i → v.1 ∈ P i := by
    intro u v huv i hui
    by_cases hu : u.1 ∈ blkAll <;> by_cases hv : v.1 ∈ blkAll
    · simp only [blockOf, dif_pos hu, dif_pos hv] at huv
      have huv' := Sum.inl.inj huv
      set p := (Finset.mem_biUnion.mp hu).choose
      have hu_p : u.1 ∈ blk p.1 p.2 := (Finset.mem_biUnion.mp hu).choose_spec.2
      have hv_p : v.1 ∈ blk p.1 p.2 := huv' ▸ (Finset.mem_biUnion.mp hv).choose_spec.2
      have hpi : p.1 = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hP_disj p.1 i hne) (hblk_sub p.1 p.2 hu_p) hui
      exact hpi ▸ hblk_sub p.1 p.2 hv_p
    · simp [blockOf, dif_pos hu, dif_neg hv] at huv
    · simp [blockOf, dif_neg hu, dif_pos hv] at huv
    · simp only [blockOf, dif_neg hu, dif_neg hv] at huv
      exact Sum.inr.inj huv ▸ hui
  have hpath_simple : ∀ r : FracCorePath H P, IsSimpleCorePath H P r.path.1.support :=
    fun r => fracCorePath_isSimpleCorePath_sf hP_disj r
  have hy_cut : ∀ A : Finset (Fin N), A.Nonempty → Aᶜ.Nonempty →
      ((6 * (c_conn * k + d_conn) : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => pathCrossesCut P A r.path.1.support), y r := by
    intro A hAne hAcne
    refine bipartition_of_finpartition P (fun r : FracCorePath H P => r.path.1.support) y (Mk : ℝ) ?_ A hAne hAcne
    intro π
    have hflt : Finset.univ.filter (fun r : FracCorePath H P => pathCrossesPartition P π r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath H P => π.part r.startCore ≠ π.part r.endCore) := by
      ext r; simp [pathCrossesPartition_fracCorePath_iff_sf hP_disj π r]
    rw [hflt]; exact hy_part π
  have hy_ext' : ∀ v ∈ extVerts P,
      ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.path.1.support), y r ≤ 1 := by
    intro v hv
    have hflt : Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.verts) := by
      ext r; simp [FracCorePath.mem_verts_iff]
    rw [hflt]
    have h1 := hy_ext v hv
    have h2 : (4 * (Mk : ℝ)) / τ ≤ 1 := by
      rw [div_le_one hτ_pos]
      have hcast : ((4 * Mk : ℕ) : ℝ) = 4 * (Mk : ℝ) := by push_cast; ring
      linarith
    exact le_trans h1 h2
  have hy_block : ∀ c : BlockIdx,
      ∑ v ∈ (Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = c),
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.path.1.support), y r ≤ 1 := by
    intro c
    have hcard_c : ((Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = c)).card ≤ AStar b := by
      cases c with
      | inl p =>
        have hsub : ((Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = Sum.inl p)).image Subtype.val ⊆
            blk p.1 p.2 := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact (hblock_iff_inl p v).mp (Finset.mem_filter.mp hv).2
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact le_trans (Finset.card_le_card hsub) (hblk_card p.1 p.2)
      | inr u =>
        have hle1 : ((Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = Sum.inr u)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          by_cases h1b : v₁.1 ∈ blkAll <;> by_cases h2b : v₂.1 ∈ blkAll
          · simp [blockOf, dif_pos h1b] at h1
          · simp [blockOf, dif_pos h1b] at h1
          · simp [blockOf, dif_pos h2b] at h2
          · simp only [blockOf, dif_neg h1b, dif_neg h2b] at h1 h2
            exact (Sum.inr.inj h1).trans (Sum.inr.inj h2).symm
        have := AStar_pos hb; omega
    have hper_v : ∀ v : ↥(C : Set V),
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.path.1.support), y r ≤
          (8 * (Mk : ℝ)) / (m : ℝ) := by
      intro v
      have hflt : Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.path.1.support) =
          Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.verts) := by
        ext r; simp [FracCorePath.mem_verts_iff]
      rw [hflt]; exact hy_core v.1 v.2
    calc ∑ v ∈ (Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = c),
            ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.path.1.support), y r
        ≤ ∑ _v ∈ (Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = c),
            ((8 * (Mk : ℝ)) / (m : ℝ)) := Finset.sum_le_sum fun v _ => hper_v v
      _ = (((Finset.univ : Finset ↥(C : Set V)).filter (fun v => blockOf v = c)).card : ℝ) *
            ((8 * (Mk : ℝ)) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (AStar b : ℝ) * ((8 * (Mk : ℝ)) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_c) (by positivity)
      _ ≤ 1 := by
            rw [mul_div_assoc', div_le_one hm_Rpos]
            have hcast : ((8 * Mk * AStar b : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8MkA
            push_cast at hcast; linarith
  obtain ⟨T, hT_tree, hT_disj, hT_block⟩ :=
    singleton_block_tree_rounding hc hPack hk hN2 P hP_disj blockOf hblock_core
      (fun r : FracCorePath H P => r.path.1.support) hpath_simple y hy0 hy_cut hy_ext' hy_block
  refine ⟨T, hT_tree, hT_disj, fun i r j1 j2 i1 i2 u1 u2 hu1 hu2 hu1p hu2p => ?_⟩
  have hu1C : u1 ∈ C := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hblk_sub i r hu1⟩
  have hu2C : u2 ∈ C := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hblk_sub i r hu2⟩
  have hb1 : blockOf ⟨u1, hu1C⟩ = Sum.inl (i, r) := (hblock_iff_inl (i, r) ⟨u1, hu1C⟩).mpr hu1
  have hb2 : blockOf ⟨u2, hu2C⟩ = Sum.inl (i, r) := (hblock_iff_inl (i, r) ⟨u2, hu2C⟩).mpr hu2
  exact congrArg Subtype.val (hT_block (Sum.inl (i, r)) j1 j2 i1 i2 ⟨u1, hu1C⟩ ⟨u2, hu2C⟩ hb1 hb2 hu1p hu2p).2.2

/-- Hall matching assigning pairwise disjoint `D_pool`-element core pools `Q x ⊆ N_H(x) ∩ C`
for all clients `x ∈ L`, using at most one vertex from each core block `blk i r`. -/
theorem exists_block_hall_pools
    {H : SimpleGraph V} [DecidableRel H.Adj] {N b D_pool : ℕ}
    (hb : 1 ≤ b)
    (P : Fin N → Finset V) (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (blk : Fin N → Fin (b + 1) → Finset V)
    (hblk_sub : ∀ i r, blk i r ⊆ P i)
    (hblk_pw : ∀ i, Pairwise (fun r₁ r₂ => Disjoint (blk i r₁) (blk i r₂)))
    (hblk_card : ∀ i r, (blk i r).card ≤ AStar b)
    (L : Finset V)
    (hexp : ∀ X : Finset V, X ⊆ L → X.Nonempty →
      D_pool * AStar b * X.card ≤ (X.biUnion (fun x => H.neighborFinset x) ∩ coreUnion P).card) :
    ∃ Q : {x : V // x ∈ L} → Finset V,
      (∀ x, (Q x).card = D_pool) ∧
      (∀ x, ∀ y ∈ Q x, H.Adj x.1 y ∧ y ∈ coreUnion P) ∧
      Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)) ∧
      ∀ i r, ((Finset.univ.biUnion Q) ∩ blk i r).card ≤ 1 := by
  classical
  let C : Finset V := coreUnion P
  let blkAll : Finset V := (Finset.univ : Finset (Fin N × Fin (b + 1))).biUnion (fun p => blk p.1 p.2)
  have hblk_all_disj : Pairwise (fun p₁ p₂ : Fin N × Fin (b + 1) => Disjoint (blk p₁.1 p₁.2) (blk p₂.1 p₂.2)) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · rw [h1]; exact hblk_pw p₂.1 (fun h => hne (Prod.ext h1 h))
    · exact (hP_disj p₁.1 p₂.1 h1).mono (hblk_sub p₁.1 p₁.2) (hblk_sub p₂.1 p₂.2)
  let Obj := (Fin N × Fin (b + 1)) ⊕ {v : V // v ∉ blkAll}
  let objOf : V → Obj := fun v =>
    if hv : v ∈ blkAll then Sum.inl (Finset.mem_biUnion.mp hv).choose else Sum.inr ⟨v, hv⟩
  let objVerts : Obj → Finset V
    | Sum.inl p => blk p.1 p.2
    | Sum.inr u => {u.1}
  have hobj_iff : ∀ (v : V) (o : Obj), objOf v = o ↔ v ∈ objVerts o := by
    intro v o
    cases o with
    | inl p =>
      constructor
      · intro h
        by_cases hv : v ∈ blkAll
        · simp only [objOf, dif_pos hv] at h
          exact Sum.inl.inj h ▸ (Finset.mem_biUnion.mp hv).choose_spec.2
        · simp [objOf, dif_neg hv] at h
      · intro hvp
        have hv : v ∈ blkAll := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hvp⟩
        simp only [objOf, dif_pos hv]
        congr 1
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_all_disj hne) (Finset.mem_biUnion.mp hv).choose_spec.2 hvp
    | inr u =>
      constructor
      · intro h
        by_cases hv : v ∈ blkAll
        · simp [objOf, dif_pos hv] at h
        · simp only [objOf, dif_neg hv] at h
          have heq : v = u.1 := congrArg Subtype.val (Sum.inr.inj h)
          rw [heq]; simp [objVerts]
      · intro hvu
        have heq : v = u.1 := Finset.mem_singleton.mp hvu
        subst heq; simp [objOf, u.2]
  have hfiber : ∀ Y : Finset V, Y.card ≤ AStar b * (Y.image objOf).card := by
    intro Y
    have hsub : Y ⊆ (Y.image objOf).biUnion objVerts := fun v hv =>
      Finset.mem_biUnion.mpr ⟨objOf v, Finset.mem_image_of_mem objOf hv, (hobj_iff v (objOf v)).mp rfl⟩
    calc Y.card ≤ ((Y.image objOf).biUnion objVerts).card := Finset.card_le_card hsub
      _ ≤ ∑ o ∈ Y.image objOf, (objVerts o).card := Finset.card_biUnion_le
      _ ≤ ∑ _o ∈ Y.image objOf, AStar b := Finset.sum_le_sum fun o _ => by
            cases o with
            | inl p => exact hblk_card p.1 p.2
            | inr _ => simpa [objVerts] using AStar_pos hb
      _ = (Y.image objOf).card * AStar b := by simp
      _ = AStar b * (Y.image objOf).card := by ring
  let t : ({x : V // x ∈ L} × Fin D_pool) → Finset Obj := fun p =>
    (H.neighborFinset p.1.1 ∩ C).image objOf
  have hhall : ∀ S : Finset ({x : V // x ∈ L} × Fin D_pool), S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · let Xsub : Finset {x : V // x ∈ L} := S.image Prod.fst
      let X : Finset V := Xsub.image Subtype.val
      have hXne : X.Nonempty := (hS.image Prod.fst).image Subtype.val
      have hXL : X ⊆ L := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
      have hSX : S.card ≤ X.card * D_pool := by
        have hsub : S ⊆ Xsub ×ˢ (Finset.univ : Finset (Fin D_pool)) := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
        calc S.card ≤ (Xsub ×ˢ (Finset.univ : Finset (Fin D_pool))).card := Finset.card_le_card hsub
          _ = Xsub.card * D_pool := by simp
          _ = X.card * D_pool := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have himg_sub : (X.biUnion (fun x => H.neighborFinset x) ∩ C).image objOf ⊆ S.biUnion t := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨y, hy, rfl⟩
        rcases Finset.mem_inter.mp hy with ⟨hyN, hyC⟩
        rcases Finset.mem_biUnion.mp hyN with ⟨v, hvX, hvy⟩
        rcases Finset.mem_image.mp hvX with ⟨x, hxXsub, rfl⟩
        rcases Finset.mem_image.mp hxXsub with ⟨p, hpS, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image_of_mem objOf (Finset.mem_inter.mpr ⟨hvy, hyC⟩)⟩
      have h1 := hexp X hXL hXne
      have h2 := hfiber (X.biUnion (fun x => H.neighborFinset x) ∩ C)
      have h3 := Finset.card_le_card himg_sub
      have hApos := AStar_pos hb
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hrep : ∀ p : {x : V // x ∈ L} × Fin D_pool,
      ∃ y : V, H.Adj p.1.1 y ∧ y ∈ C ∧ objOf y = f p := by
    intro p
    rcases Finset.mem_image.mp (hfmem p) with ⟨y, hy, hyf⟩
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyC⟩
    exact ⟨y, (H.mem_neighborFinset p.1.1 y).mp hyN, hyC, hyf⟩
  choose g hg_adj hg_C hg_obj using hrep
  have hginj : Function.Injective g := fun p₁ p₂ h =>
    hfinj (by rw [← hg_obj p₁, ← hg_obj p₂, h])
  let Q : {x : V // x ∈ L} → Finset V := fun x => (Finset.univ : Finset (Fin D_pool)).image (fun d => g (x, d))
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Q]
    rw [Finset.card_image_of_injective _ (fun d₁ d₂ h => (Prod.mk.inj (hginj h)).2),
      Finset.card_univ, Fintype.card_fin]
  · intro x y hy
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
    exact ⟨hg_adj (x, d), hg_C (x, d)⟩
  · intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨d₂, _, heq⟩
    exact hne (Prod.mk.inj (hginj heq)).1.symm
  · intro i r
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_inter.mp hv₁ with ⟨hv₁Q, hv₁B⟩
    rcases Finset.mem_inter.mp hv₂ with ⟨hv₂Q, hv₂B⟩
    rcases Finset.mem_biUnion.mp hv₁Q with ⟨x₁, _, hv₁x⟩
    rcases Finset.mem_biUnion.mp hv₂Q with ⟨x₂, _, hv₂x⟩
    rcases Finset.mem_image.mp hv₁x with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂x with ⟨d₂, _, rfl⟩
    have ho₁ : f (x₁, d₁) = Sum.inl (i, r) := (hg_obj (x₁, d₁)).symm.trans ((hobj_iff _ (Sum.inl (i, r))).mpr hv₁B)
    have ho₂ : f (x₂, d₂) = Sum.inl (i, r) := (hg_obj (x₂, d₂)).symm.trans ((hobj_iff _ (Sum.inl (i, r))).mpr hv₂B)
    have hp_eq := hfinj (ho₁.trans ho₂.symm)
    rw [hp_eq]

/-- Endpoint Hall variant: simultaneously extracts `D_pool`-element core pools `Q x ⊆ N_H(x) ∩ C`
(`x ∈ L`) AND two distinct endpoint representatives `c_u ∈ Nu`, `c_v ∈ Nv` avoiding all pools,
using at most one vertex per core block `blk i r` in total. -/
theorem exists_block_hall_pools_with_endpoints
    {H : SimpleGraph V} [DecidableRel H.Adj] {N b D_pool : ℕ}
    (hb : 1 ≤ b)
    (P : Fin N → Finset V) (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (blk : Fin N → Fin (b + 1) → Finset V)
    (hblk_sub : ∀ i r, blk i r ⊆ P i)
    (hblk_pw : ∀ i, Pairwise (fun r₁ r₂ => Disjoint (blk i r₁) (blk i r₂)))
    (hblk_card : ∀ i r, (blk i r).card ≤ AStar b)
    (L Nu Nv : Finset V)
    (hNu : 2 * AStar b ≤ Nu.card) (hNv : 2 * AStar b ≤ Nv.card)
    (hexp : ∀ X : Finset V, X ⊆ L → X.Nonempty →
      (D_pool + 2) * AStar b * X.card ≤ (X.biUnion (fun x => H.neighborFinset x) ∩ coreUnion P).card) :
    ∃ (Q : {x : V // x ∈ L} → Finset V) (c_u c_v : V),
      (∀ x, (Q x).card = D_pool) ∧
      (∀ x, ∀ y ∈ Q x, H.Adj x.1 y ∧ y ∈ coreUnion P) ∧
      Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)) ∧
      c_u ∈ Nu ∧ c_v ∈ Nv ∧ c_u ≠ c_v ∧
      (∀ x, c_u ∉ Q x ∧ c_v ∉ Q x) ∧
      ∀ i r, ((insert c_u (insert c_v (Finset.univ.biUnion Q))) ∩ blk i r).card ≤ 1 := by
  classical
  let C : Finset V := coreUnion P
  let blkAll : Finset V := (Finset.univ : Finset (Fin N × Fin (b + 1))).biUnion (fun p => blk p.1 p.2)
  have hblk_all_disj : Pairwise (fun p₁ p₂ : Fin N × Fin (b + 1) => Disjoint (blk p₁.1 p₁.2) (blk p₂.1 p₂.2)) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1 = p₂.1
    · rw [h1]; exact hblk_pw p₂.1 (fun h => hne (Prod.ext h1 h))
    · exact (hP_disj p₁.1 p₂.1 h1).mono (hblk_sub p₁.1 p₁.2) (hblk_sub p₂.1 p₂.2)
  let Obj := (Fin N × Fin (b + 1)) ⊕ {v : V // v ∉ blkAll}
  let objOf : V → Obj := fun v =>
    if hv : v ∈ blkAll then Sum.inl (Finset.mem_biUnion.mp hv).choose else Sum.inr ⟨v, hv⟩
  let objVerts : Obj → Finset V
    | Sum.inl p => blk p.1 p.2
    | Sum.inr u => {u.1}
  have hobj_iff : ∀ (v : V) (o : Obj), objOf v = o ↔ v ∈ objVerts o := by
    intro v o
    cases o with
    | inl p =>
      constructor
      · intro h
        by_cases hv : v ∈ blkAll
        · simp only [objOf, dif_pos hv] at h
          exact Sum.inl.inj h ▸ (Finset.mem_biUnion.mp hv).choose_spec.2
        · simp [objOf, dif_neg hv] at h
      · intro hvp
        have hv : v ∈ blkAll := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hvp⟩
        simp only [objOf, dif_pos hv]
        congr 1
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_all_disj hne) (Finset.mem_biUnion.mp hv).choose_spec.2 hvp
    | inr u =>
      constructor
      · intro h
        by_cases hv : v ∈ blkAll
        · simp [objOf, dif_pos hv] at h
        · simp only [objOf, dif_neg hv] at h
          have heq : v = u.1 := congrArg Subtype.val (Sum.inr.inj h)
          rw [heq]; simp [objVerts]
      · intro hvu
        have heq : v = u.1 := Finset.mem_singleton.mp hvu
        subst heq; simp [objOf, u.2]
  have hfiber : ∀ Y : Finset V, Y.card ≤ AStar b * (Y.image objOf).card := by
    intro Y
    have hsub : Y ⊆ (Y.image objOf).biUnion objVerts := fun v hv =>
      Finset.mem_biUnion.mpr ⟨objOf v, Finset.mem_image_of_mem objOf hv, (hobj_iff v (objOf v)).mp rfl⟩
    calc Y.card ≤ ((Y.image objOf).biUnion objVerts).card := Finset.card_le_card hsub
      _ ≤ ∑ o ∈ Y.image objOf, (objVerts o).card := Finset.card_biUnion_le
      _ ≤ ∑ _o ∈ Y.image objOf, AStar b := Finset.sum_le_sum fun o _ => by
            cases o with
            | inl p => exact hblk_card p.1 p.2
            | inr _ => simpa [objVerts] using AStar_pos hb
      _ = (Y.image objOf).card * AStar b := by simp
      _ = AStar b * (Y.image objOf).card := by ring
  let Demand := ({x : V // x ∈ L} × Fin D_pool) ⊕ Fin 2
  let t : Demand → Finset Obj
    | Sum.inl p => (H.neighborFinset p.1.1 ∩ C).image objOf
    | Sum.inr 0 => Nu.image objOf
    | Sum.inr 1 => Nv.image objOf
  have hhall : ∀ S : Finset Demand, S.card ≤ (S.biUnion t).card := by
    intro S
    let S_L : Finset ({x : V // x ∈ L} × Fin D_pool) :=
      Finset.univ.filter (fun p => Sum.inl p ∈ S)
    let S_R : Finset (Fin 2) := Finset.univ.filter (fun i => Sum.inr i ∈ S)
    have hScard : S.card = S_L.card + S_R.card := by
      have h1 : S = S_L.image Sum.inl ∪ S_R.image Sum.inr := by
        ext q
        cases q with
        | inl p =>
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, S_L, S_R, reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨a, ha, heq⟩ => Sum.inl.inj heq ▸ ha⟩
        | inr i =>
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, S_L, S_R, reduceCtorEq, and_false, exists_false, false_or]
          exact ⟨fun h => ⟨i, h, rfl⟩, fun ⟨a, ha, heq⟩ => Sum.inr.inj heq ▸ ha⟩
      have hdisj : Disjoint (S_L.image Sum.inl) (S_R.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro q h1' h2'
        rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2' with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hSR_le2 : S_R.card ≤ 2 := by
      calc S_R.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
        _ = 2 := by simp
    by_cases hSL : S_L.Nonempty
    · let Xsub : Finset {x : V // x ∈ L} := S_L.image Prod.fst
      let X : Finset V := Xsub.image Subtype.val
      have hXne : X.Nonempty := (hSL.image Prod.fst).image Subtype.val
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
      have hXL : X ⊆ L := fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
      have hSL_le : S_L.card ≤ X.card * D_pool := by
        have hsub : S_L ⊆ Xsub ×ˢ (Finset.univ : Finset (Fin D_pool)) := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
        calc S_L.card ≤ (Xsub ×ˢ (Finset.univ : Finset (Fin D_pool))).card := Finset.card_le_card hsub
          _ = Xsub.card * D_pool := by simp
          _ = X.card * D_pool := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have himg_sub : (X.biUnion (fun x => H.neighborFinset x) ∩ C).image objOf ⊆ S.biUnion t := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨y, hy, rfl⟩
        rcases Finset.mem_inter.mp hy with ⟨hyN, hyC⟩
        rcases Finset.mem_biUnion.mp hyN with ⟨v, hvX, hvy⟩
        rcases Finset.mem_image.mp hvX with ⟨x, hxXsub, rfl⟩
        rcases Finset.mem_image.mp hxXsub with ⟨p, hpSL, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, (Finset.mem_filter.mp hpSL).2,
          Finset.mem_image_of_mem objOf (Finset.mem_inter.mpr ⟨hvy, hyC⟩)⟩
      have h1 := hexp X hXL hXne
      have h2 := hfiber (X.biUnion (fun x => H.neighborFinset x) ∩ C)
      have h3 := Finset.card_le_card himg_sub
      have hApos := AStar_pos hb
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSL, Finset.card_empty, zero_add] at hScard
      by_cases hSR : S_R.Nonempty
      · obtain ⟨i, hi⟩ := hSR
        have hiS : Sum.inr i ∈ S := (Finset.mem_filter.mp hi).2
        have hsub : t (Sum.inr i) ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hiS
        have h2 : 2 ≤ (t (Sum.inr i)).card := by
          have hApos := AStar_pos hb
          fin_cases i
          · have hf := hfiber Nu; dsimp only [t]; nlinarith
          · have hf := hfiber Nv; dsimp only [t]; nlinarith
        have h3 := Finset.card_le_card hsub
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSR, Finset.card_empty] at hScard
        omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hrepL : ∀ p : {x : V // x ∈ L} × Fin D_pool,
      ∃ y : V, H.Adj p.1.1 y ∧ y ∈ C ∧ objOf y = f (Sum.inl p) := by
    intro p
    rcases Finset.mem_image.mp (hfmem (Sum.inl p)) with ⟨y, hy, hyf⟩
    rcases Finset.mem_inter.mp hy with ⟨hyN, hyC⟩
    exact ⟨y, (H.mem_neighborFinset p.1.1 y).mp hyN, hyC, hyf⟩
  choose g hg_adj hg_C hg_obj using hrepL
  obtain ⟨c_u, hc_u_Nu, hc_u_obj⟩ := Finset.mem_image.mp (hfmem (Sum.inr 0))
  obtain ⟨c_v, hc_v_Nv, hc_v_obj⟩ := Finset.mem_image.mp (hfmem (Sum.inr 1))
  have hginj : Function.Injective g := fun p₁ p₂ h =>
    Sum.inl.inj (hfinj (by rw [← hg_obj p₁, ← hg_obj p₂, h]))
  let Q : {x : V // x ∈ L} → Finset V := fun x => (Finset.univ : Finset (Fin D_pool)).image (fun d => g (x, d))
  refine ⟨Q, c_u, c_v, ?_, ?_, ?_, hc_u_Nu, hc_v_Nv, ?_, ?_, ?_⟩
  · intro x
    dsimp only [Q]
    rw [Finset.card_image_of_injective _ (fun d₁ d₂ h => (Prod.mk.inj (hginj h)).2),
      Finset.card_univ, Fintype.card_fin]
  · intro x y hy
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
    exact ⟨hg_adj (x, d), hg_C (x, d)⟩
  · intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨d₂, _, heq⟩
    exact hne (Prod.mk.inj (hginj heq)).1.symm
  · intro heq
    have h01 : (Sum.inr 0 : Demand) = Sum.inr 1 := hfinj (by rw [← hc_u_obj, ← hc_v_obj, heq])
    exact absurd (Sum.inr.inj h01) (by decide)
  · intro x
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · rcases Finset.mem_image.mp hmem with ⟨d, _, heq⟩
      exact Sum.inl_ne_inr (hfinj (by rw [← hg_obj (x, d), ← hc_u_obj, heq]))
    · rcases Finset.mem_image.mp hmem with ⟨d, _, heq⟩
      exact Sum.inl_ne_inr (hfinj (by rw [← hg_obj (x, d), ← hc_v_obj, heq]))
  · intro i r
    have hdemand_of : ∀ v ∈ insert c_u (insert c_v (Finset.univ.biUnion Q)),
        ∃ q : Demand, objOf v = f q ∧
          (∀ v' ∈ insert c_u (insert c_v (Finset.univ.biUnion Q)), objOf v' = f q → v' = v) := by
      intro v hv
      have huniq : ∀ q : Demand, ∀ v₁ ∈ insert c_u (insert c_v (Finset.univ.biUnion Q)),
          ∀ v₂ ∈ insert c_u (insert c_v (Finset.univ.biUnion Q)),
          objOf v₁ = f q → objOf v₂ = f q → v₁ = v₂ := by
        intro q v₁ hv₁ v₂ hv₂ h₁ h₂
        -- Each vertex in the set maps via `objOf` to a unique `f q_k`, so `hfinj` forces equality!
        have hfind : ∀ w ∈ insert c_u (insert c_v (Finset.univ.biUnion Q)),
            ∃ q' : Demand, objOf w = f q' ∧
              ((q' = Sum.inr 0 ∧ w = c_u) ∨ (q' = Sum.inr 1 ∧ w = c_v) ∨
                ∃ p, q' = Sum.inl p ∧ w = g p) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact ⟨Sum.inr 0, hc_u_obj, Or.inl ⟨rfl, rfl⟩⟩
          · rcases Finset.mem_insert.mp hw' with rfl | hw''
            · exact ⟨Sum.inr 1, hc_v_obj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            · rcases Finset.mem_biUnion.mp hw'' with ⟨x, _, hwx⟩
              rcases Finset.mem_image.mp hwx with ⟨d, _, rfl⟩
              exact ⟨Sum.inl (x, d), hg_obj (x, d), Or.inr (Or.inr ⟨(x, d), rfl, rfl⟩)⟩
        obtain ⟨q₁, hq₁, hc₁⟩ := hfind v₁ hv₁
        obtain ⟨q₂, hq₂, hc₂⟩ := hfind v₂ hv₂
        have hqeq : q₁ = q₂ := hfinj ((hq₁.symm.trans h₁).trans (h₂.symm.trans hq₂))
        subst hqeq
        rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨p₁, rfl, rfl⟩ <;>
          rcases hc₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨p₂, h, rfl⟩
        · rfl
        · exact absurd (Sum.inr.inj h) (by decide)
        · exact absurd h (Sum.inl_ne_inr).symm
        · exact absurd (Sum.inr.inj h) (by decide)
        · rfl
        · exact absurd h (Sum.inl_ne_inr).symm
        · exact absurd h Sum.inl_ne_inr
        · exact absurd h Sum.inl_ne_inr
        · rw [Sum.inl.inj h]
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact ⟨Sum.inr 0, hc_u_obj, fun v' hv' h => huniq _ v' hv' v hv h hc_u_obj⟩
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact ⟨Sum.inr 1, hc_v_obj, fun v' hv' h => huniq _ v' hv' v hv h hc_v_obj⟩
        · rcases Finset.mem_biUnion.mp hv'' with ⟨x, _, hvx⟩
          rcases Finset.mem_image.mp hvx with ⟨d, _, rfl⟩
          exact ⟨Sum.inl (x, d), hg_obj (x, d), fun v' hv' h => huniq _ v' hv' (g (x, d)) hv h (hg_obj (x, d))⟩
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_inter.mp hv₁ with ⟨hv₁U, hv₁B⟩
    rcases Finset.mem_inter.mp hv₂ with ⟨hv₂U, hv₂B⟩
    obtain ⟨q₁, hq₁, huniq₁⟩ := hdemand_of v₁ hv₁U
    obtain ⟨q₂, hq₂, _⟩ := hdemand_of v₂ hv₂U
    have ho₁ : f q₁ = Sum.inl (i, r) := hq₁.symm.trans ((hobj_iff v₁ (Sum.inl (i, r))).mpr hv₁B)
    have ho₂ : f q₂ = Sum.inl (i, r) := hq₂.symm.trans ((hobj_iff v₂ (Sum.inl (i, r))).mpr hv₂B)
    have hqeq : q₁ = q₂ := hfinj (ho₁.trans ho₂.symm)
    exact (huniq₁ v₂ hv₂U (hq₂.trans (congrArg f hqeq.symm))).symm

/-- **Shared Core-Only Pool Routing Engine (Hamiltonicity):**
Given a noncomplete `τ`-tough graph `G` with `N ≥ 1` disjoint `m`-connected `α ≤ b` cores `P`
whose exterior `E = V \ C` has `Δ(G[E]) ≤ w - 1` (`1 ≤ w`), if `8 M_3 A(b) ≤ m ≤ τ` and
`(18 A(b) + 1) w ≤ τ`, then `G` is Hamiltonian. -/
theorem coreOnly_pools_hamiltonian
    {G : SimpleGraph V} [DecidableRel G.Adj] {b c_conn d_conn m w N : ℕ} {τ : ℝ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hPack : TConnectorPacker c_conn d_conn)
    (htough : IsTough G τ)
    (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hm_ge : 8 * M3Star c_conn d_conn * AStar b ≤ m)
    (hmτ : (m : ℝ) ≤ τ)
    (hτw : (((18 * AStar b + 1) * w : ℕ) : ℝ) ≤ τ)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (hP_conn : ∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) m)
    (hE_deg : ∀ x : ↥((Finset.univ \ coreUnion P : Finset V) : Set V),
      (G.induce ((Finset.univ \ coreUnion P : Finset V) : Set V)).degree x < w) :
    G.IsHamiltonian := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  have hm5A : 5 * AStar b ≤ m := by
    have hM := M3Star_ge (d_conn := d_conn) hc; nlinarith
  have hm_pos : 1 ≤ m := by have := AStar_pos hb; omega
  have hτ0 : (0 : ℝ) ≤ τ := le_trans (Nat.cast_nonneg m) hmτ
  -- Step 1: Block-partitioned reserves inside each core `P i`.
  have hres : ∀ i : Fin N,
      ∃ (D : Fin (sStar b) → Finset V) (blk : Fin (b + 1) → Finset V),
        Pairwise (fun j₁ j₂ => Disjoint (D j₁) (D j₂)) ∧
        (∀ j : Fin (sStar b), IsCoreCDS G (P i) (D j)) ∧
        (∀ r : Fin (b + 1), blk r ⊆ P i) ∧
        Pairwise (fun r₁ r₂ => Disjoint (blk r₁) (blk r₂)) ∧
        Finset.univ.biUnion D ⊆ Finset.univ.biUnion blk ∧
        ∀ r : Fin (b + 1), (blk r).card ≤ AStar b := by
    intro i
    obtain ⟨D', blk', hD'pw, hD'cds, hblk'pw, hsub', hcard'⟩ :=
      exists_block_partitioned_cds hb (hP_conn i) (hP_ind i) hm5A
    let D : Fin (sStar b) → Finset V := fun j => (D' j).image Subtype.val
    let blk : Fin (b + 1) → Finset V := fun r => (blk' r).image Subtype.val
    refine ⟨D, blk, fun j₁ j₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hD'pw h),
      fun j => isCoreCDS_of_isConnectedDominatingSet (hD'cds j),
      fun r v hv => by rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2,
      fun r₁ r₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hblk'pw h), ?_, fun r => by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard' r⟩
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    rcases Finset.mem_image.mp hvj with ⟨x, hx, rfl⟩
    have hx' := hsub' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)
    rcases Finset.mem_biUnion.mp hx' with ⟨r, _, hxr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem Subtype.val hxr⟩
  choose D_cds blk hD_pw hD_cds hblk_sub hblk_pw hD_sub_blk hblk_card using hres
  -- Step 2: `w`-colorability of `G[E]` and Hall `18`-element core pools `Q`.
  have hE_col : (G.induce (E : Set V)).Colorable w := colorable_of_maxDegree_lt hw hE_deg
  have hexp : ∀ X : Finset V, X ⊆ E → X.Nonempty →
      18 * AStar b * X.card ≤ (X.biUnion (fun x => G.neighborFinset x) ∩ C).card := by
    intro X hXE hXne
    let Xsub : Finset (E : Set V) := X.attach.image (fun x => ⟨x.1, hXE x.2⟩)
    have hXsub_card : Xsub.card = X.card := by
      dsimp only [Xsub]
      rw [Finset.card_image_of_injective _ (fun a b' h => Subtype.ext (congrArg (fun z => z.1) h)),
        Finset.card_attach]
    have hXsub_ne : Xsub.Nonempty := by rw [← Finset.card_pos, hXsub_card]; exact Finset.card_pos.mpr hXne
    obtain ⟨Isub, hIsub_X, hIsub_ne, hIsub_ind, hXI⟩ := exists_indep_subset_of_colorable hE_col hXsub_ne
    let I : Finset V := Isub.image Subtype.val
    have hI_card : I.card = Isub.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hI_sub_X : I ⊆ X := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hIsub_X hy) with ⟨x, _, hxy⟩
      have h1 : x.1 = y.1 := congrArg Subtype.val hxy
      exact h1 ▸ x.2
    have hI_ind : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      exact hIsub_ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb')
        (fun h => hxy (congrArg Subtype.val h))
    have hNI_ge : τ * (I.card : ℝ) ≤ ((I.biUnion (fun x => G.neighborFinset x)).card : ℝ) :=
      htough.card_neighbor_indep_ge hτ0 hnc (hIsub_ne.image Subtype.val) hI_ind
    have hNI_E : (I.biUnion (fun x => G.neighborFinset x) ∩ E).card ≤ (w - 1) * I.card := by
      have hsub : I.biUnion (fun x => G.neighborFinset x) ∩ E ⊆
          Isub.biUnion (fun x => ((G.induce (E : Set V)).neighborFinset x).image Subtype.val) := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvN, hvE⟩
        rcases Finset.mem_biUnion.mp hvN with ⟨u, huI, huv⟩
        rcases Finset.mem_image.mp huI with ⟨x, hxIsub, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨x, hxIsub, Finset.mem_image.mpr ⟨⟨v, hvE⟩, ?_, rfl⟩⟩
        exact ((G.induce (E : Set V)).mem_neighborFinset x ⟨v, hvE⟩).mpr ((G.mem_neighborFinset x.1 v).mp huv)
      calc (I.biUnion (fun x => G.neighborFinset x) ∩ E).card
          ≤ (Isub.biUnion (fun x => ((G.induce (E : Set V)).neighborFinset x).image Subtype.val)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ Isub, (((G.induce (E : Set V)).neighborFinset x).image Subtype.val).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Isub, (w - 1) := Finset.sum_le_sum fun x _ => by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              (G.induce (E : Set V)).card_neighborFinset_eq_degree]
            have hdeg : (G.induce (E : Set V)).degree x < w := hE_deg x
            omega
        _ = (w - 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_comm]
    have hsplit : (I.biUnion (fun x => G.neighborFinset x)).card =
        (I.biUnion (fun x => G.neighborFinset x) ∩ C).card +
        (I.biUnion (fun x => G.neighborFinset x) ∩ E).card := by
      have hdisj : Disjoint (I.biUnion (fun x => G.neighborFinset x) ∩ C)
          (I.biUnion (fun x => G.neighborFinset x) ∩ E) :=
        Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, E, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hvC : v ∈ C <;> simp [hvC]
    have hIC_sub : I.biUnion (fun x => G.neighborFinset x) ∩ C ⊆
        X.biUnion (fun x => G.neighborFinset x) ∩ C := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨h1, h2⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, hxv⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hI_sub_X hx, hxv⟩, h2⟩
    have hIC_le := Finset.card_le_card hIC_sub
    have hNI_R : ((I.biUnion (fun x => G.neighborFinset x)).card : ℝ) =
        ((I.biUnion (fun x => G.neighborFinset x) ∩ C).card : ℝ) +
        ((I.biUnion (fun x => G.neighborFinset x) ∩ E).card : ℝ) := by exact_mod_cast hsplit
    have hNI_E_R : ((I.biUnion (fun x => G.neighborFinset x) ∩ E).card : ℝ) ≤
        ((w : ℝ) - 1) * (I.card : ℝ) := by
      have hcast : (((w - 1) * I.card : ℕ) : ℝ) = ((w : ℝ) - 1) * (I.card : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one]
      rw [← hcast]; exact_mod_cast hNI_E
    have hXI_R : (X.card : ℝ) ≤ (w : ℝ) * (I.card : ℝ) := by
      rw [← hXsub_card, hI_card]; exact_mod_cast hXI
    have hτw_R : (18 * (AStar b : ℝ) + 1) * (w : ℝ) ≤ τ := by
      have hcast : (((18 * AStar b + 1) * w : ℕ) : ℝ) = (18 * (AStar b : ℝ) + 1) * (w : ℝ) := by
        push_cast; ring
      linarith
    have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hIC_R : (18 * (AStar b : ℝ)) * (X.card : ℝ) ≤
        ((X.biUnion (fun x => G.neighborFinset x) ∩ C).card : ℝ) := by
      have h1 : (18 * (AStar b : ℝ) * (w : ℝ)) * (I.card : ℝ) ≤
          ((I.biUnion (fun x => G.neighborFinset x) ∩ C).card : ℝ) := by nlinarith
      have h2 : (18 * (AStar b : ℝ)) * (X.card : ℝ) ≤
          (18 * (AStar b : ℝ) * (w : ℝ)) * (I.card : ℝ) := by
        have h18A0 : (0 : ℝ) ≤ 18 * (AStar b : ℝ) := by positivity
        nlinarith
      have h3 : ((I.biUnion (fun x => G.neighborFinset x) ∩ C).card : ℝ) ≤
          ((X.biUnion (fun x => G.neighborFinset x) ∩ C).card : ℝ) := by exact_mod_cast hIC_le
      linarith
    exact_mod_cast hIC_R
  obtain ⟨Q, hQ_card, hQ_adj_C, hQ_disj, hQ_blk⟩ :=
    exists_block_hall_pools (D_pool := 18) hb P hP_disj blk hblk_sub hblk_pw hblk_card E hexp
  -- Step 3: Build `T1, T2` (empty if `N = 1`, or via `extract_routed_trees_coreOnly` + `stage2_select_two_trees` if `N ≥ 2`).
  have htwo_trees : ∃ T1 T2 : List (CorePath G C),
      T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1) (pathListVerts T2) ∧
      (coreGraph hN P T1).Connected ∧
      (coreGraph hN P T2).Connected ∧
      (∀ x : {x : V // x ∈ E}, 2 ≤ (Q x \ pathListVerts (T1 ++ T2)).card) ∧
      ∀ i r, (pathListVerts (T1 ++ T2) ∩ blk i r).card ≤ 1 := by
    by_cases hN1 : N = 1
    · have hconn_empty : (coreGraph (G := G) hN P []).Connected := by
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        refine SimpleGraph.Connected.mk fun i j => ?_
        have hij : i = j := by ext; omega
        rw [hij]
      refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp, hconn_empty, hconn_empty, ?_, ?_⟩
      · intro x; simp [hQ_card x]
      · intro i r; simp
    · have hN2 : 2 ≤ N := by omega
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hP_card : ∀ i : Fin N, m ≤ (P i).card := fun i => by
        have hlt := (hP_conn i).1
        simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt; omega
      have h4M3τ : ((4 * (6 * (c_conn * 3 + d_conn)) : ℕ) : ℝ) ≤ τ := by
        have hM3_eq : 6 * (c_conn * 3 + d_conn) = M3Star c_conn d_conn := by unfold M3Star; ring
        rw [hM3_eq]
        have hnat : 4 * M3Star c_conn d_conn ≤ m := by
          have := AStar_pos hb; nlinarith
        exact le_trans (by exact_mod_cast hnat) hmτ
      have h8M3A : 8 * (6 * (c_conn * 3 + d_conn)) * AStar b ≤ m := by
        have hM3_eq : 6 * (c_conn * 3 + d_conn) = M3Star c_conn d_conn := by unfold M3Star; ring
        rw [hM3_eq]; exact hm_ge
      obtain ⟨T3, hT3_tree, hT3_vdisj, hT3_blk⟩ :=
        extract_routed_trees_coreOnly hc hb (k := 3) (by omega) hm_pos hN2 hPack htough hmτ h4M3τ h8M3A
          P hP_disj hP_card blk hblk_sub hblk_pw hblk_card
      let α := (j : Fin 3) × Fin (T3 j).length
      let paths : α → List V := fun e => (T3 e.1)[e.2]
      have hpaths_simple : ∀ e : α, IsSimpleCorePath G P (paths e) := fun e =>
        (hT3_tree e.1).1 (paths e) (List.getElem_mem e.2.2)
      have hpaths_ext : ∀ e : α, IsExteriorPath G E (paths e) := fun e =>
        isExteriorPath_of_isSimpleCorePath_sf (hpaths_simple e)
      let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
      let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
      let T_sets : Fin 3 → Finset α := fun j => Finset.univ.filter (fun e : α => e.1 = j)
      have hT_sets_disj : Pairwise (fun j₁ j₂ => Disjoint (T_sets j₁) (T_sets j₂)) := by
        intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
      have hT_sets_cover : Finset.univ.biUnion T_sets = Finset.univ := by ext e; simp [T_sets]
      have hT_sets_tree : ∀ j : Fin 3, IsSpanningTree src dst (T_sets j) := fun j =>
        sigma_trees_isSpanningTree_sf hN hP_disj T3 hT3_tree j
      have hpath_vdisj : Pairwise (fun e₁ e₂ : α => Disjoint (paths e₁).toFinset (paths e₂).toFinset) := by
        intro e₁ e₂ hne; rw [Finset.disjoint_left]; intro v hv1 hv2
        have hpne : (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) := by
          intro h; apply hne
          cases e₁; cases e₂; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, hi⟩; congr 1; exact Fin.ext hi
        exact hT3_vdisj e₁.1 e₂.1 e₁.2 e₂.2 hpne v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
      obtain ⟨T₁, T₂, hT₁₂_disj, hT₁_tree, hT₂_tree, hStage2⟩ :=
        stage2_select_two_trees (by omega : 2 ≤ 3) (E := E) (D := 18)
          Q (fun x => le_of_eq (hQ_card x)) hQ_disj src dst T_sets hT_sets_disj hT_sets_cover hT_sets_tree
          paths hpaths_ext hpath_vdisj
      let mkCP : α → CorePath G (Finset.univ.biUnion P) := fun e => toCombCorePath_sf (paths e) (hpaths_simple e)
      let T1_list : List (CorePath G (Finset.univ.biUnion P)) := T₁.toList.map mkCP
      let T2_list : List (CorePath G (Finset.univ.biUnion P)) := T₂.toList.map mkCP
      have hverts_eq : ∀ F : Finset α, pathListVerts (F.toList.map mkCP) = F.biUnion (fun e => (paths e).toFinset) := by
        intro F; ext v
        simp only [mem_pathListVerts, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hv⟩ => ⟨e, he, hv⟩, fun ⟨e, he, hv⟩ => ⟨mkCP e, ⟨e, he, rfl⟩, hv⟩⟩
      have hT12_verts : pathListVerts (T1_list ++ T2_list) = (T₁ ∪ T₂).biUnion (fun e => (paths e).toFinset) := by
        rw [pathListVerts_append, hverts_eq T₁, hverts_eq T₂, ← Finset.union_biUnion]
      have hcoreGraph_eq : ∀ F : Finset α, edgeGraph src dst F = coreGraph hN P (F.toList.map mkCP) := by
        intro F; ext x y; simp only [edgeGraph, coreGraph]
        constructor
        · rintro ⟨hne, e, he, hd⟩
          exact ⟨hne, mkCP e, List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩, hd⟩
        · rintro ⟨hne, p, hp, hd⟩
          rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
          exact ⟨hne, e, Finset.mem_toList.mp he, hd⟩
      refine ⟨T1_list, T2_list,
        List.pairwise_map.mpr (T₁.nodup_toList.imp fun hne => hpath_vdisj hne),
        List.pairwise_map.mpr (T₂.nodup_toList.imp fun hne => hpath_vdisj hne), ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T1_list, T2_list]
        rw [hverts_eq T₁, hverts_eq T₂, Finset.disjoint_biUnion_left]
        intro e₁ he₁; rw [Finset.disjoint_biUnion_right]; intro e₂ he₂
        exact hpath_vdisj (fun heq => Finset.disjoint_left.mp hT₁₂_disj he₁ (heq ▸ he₂))
      · dsimp only [T1_list]; rw [← hcoreGraph_eq T₁]; exact hT₁_tree.2
      · dsimp only [T2_list]; rw [← hcoreGraph_eq T₂]; exact hT₂_tree.2
      · intro x
        have hQx_sdiff : Q x \ E = Q x := by
          refine Finset.sdiff_eq_self_of_disjoint ?_
          rw [Finset.disjoint_left]; intro y hyQ hyE
          exact (Finset.mem_sdiff.mp hyE).2 (hQ_adj_C x y hyQ).2
        have hbd := hStage2 x
        rw [hQx_sdiff, ← hT12_verts] at hbd
        norm_num at hbd
        have hhit_le : (Q x ∩ pathListVerts (T1_list ++ T2_list)).card ≤ 16 := by
          rw [Finset.inter_comm, pathListVerts_append]; exact_mod_cast hbd
        have hsdiff := Finset.card_sdiff_add_card_inter (Q x) (pathListVerts (T1_list ++ T2_list))
        have hQc := hQ_card x
        omega
      · intro i r
        rw [hT12_verts]
        refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
        rcases Finset.mem_inter.mp hv₁ with ⟨hv₁U, hv₁B⟩
        rcases Finset.mem_inter.mp hv₂ with ⟨hv₂U, hv₂B⟩
        rcases Finset.mem_biUnion.mp hv₁U with ⟨e₁, _, hv₁p⟩
        rcases Finset.mem_biUnion.mp hv₂U with ⟨e₂, _, hv₂p⟩
        exact hT3_blk i r e₁.1 e₂.1 e₁.2 e₂.2 v₁ v₂ hv₁B hv₂B
          (List.mem_toFinset.mp hv₁p) (List.mem_toFinset.mp hv₂p)
  obtain ⟨T1, T2, hT1_pw, hT2_pw, hT12_disj, hT1_conn, hT2_conn, hQ_free, hT12_blk⟩ := htwo_trees
  let S : V → Finset V := fun x =>
    if hx : x ∈ E then Q ⟨x, hx⟩ \ pathListVerts (T1 ++ T2) else ∅
  refine depth1_comb_and_absorb_hamiltonian hN hb P hP_disj hP_ind D_cds hD_pw hD_cds
    T1 T2 hT1_pw hT2_pw hT12_disj hT1_conn hT2_conn S ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
    simp only [S, dif_pos hxE] at hy
    exact (hQ_adj_C ⟨x, hxE⟩ y (Finset.mem_sdiff.mp hy).1).2
  · intro x hx
    have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
    simp only [S, dif_pos hxE]; exact hQ_free ⟨x, hxE⟩
  · intro x hx y hy
    have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
    simp only [S, dif_pos hxE] at hy
    exact (hQ_adj_C ⟨x, hxE⟩ y (Finset.mem_sdiff.mp hy).1).1
  · intro x hx y hy hxy
    have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
    have hyE : y ∈ E := (Finset.mem_sdiff.mp hy).1
    simp only [S, dif_pos hxE, dif_pos hyE]
    exact (hQ_disj (fun h => hxy (congrArg Subtype.val h))).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro x hx
    have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
    simp only [S, dif_pos hxE]; exact Finset.sdiff_disjoint
  · intro i
    have hsub : (pathListVerts (T1 ++ T2) ∪ (E \ pathListInternals T1).biUnion S) ∩
        Finset.univ.biUnion (D_cds i) ⊆
        (Finset.univ : Finset (Fin (b + 1))).biUnion
          (fun r => (pathListVerts (T1 ++ T2) ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r)) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvU, hvD⟩
      rcases Finset.mem_biUnion.mp (hD_sub_blk i hvD) with ⟨r, _, hvr⟩
      refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩
      rcases Finset.mem_union.mp hvU with hW | hS
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hW, hvr⟩)
      · rcases Finset.mem_biUnion.mp hS with ⟨x, hx, hvx⟩
        have hxE : x ∈ E := (Finset.mem_sdiff.mp hx).1
        simp only [S, dif_pos hxE] at hvx
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨⟨x, hxE⟩, Finset.mem_univ _, (Finset.mem_sdiff.mp hvx).1⟩, hvr⟩)
    calc ((pathListVerts (T1 ++ T2) ∪ (E \ pathListInternals T1).biUnion S) ∩
            Finset.univ.biUnion (D_cds i)).card
        ≤ ((Finset.univ : Finset (Fin (b + 1))).biUnion
            (fun r => (pathListVerts (T1 ++ T2) ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r : Fin (b + 1),
            ((pathListVerts (T1 ++ T2) ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin (b + 1), 2 := Finset.sum_le_sum fun r _ => by
          calc ((pathListVerts (T1 ++ T2) ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r)).card
              ≤ (pathListVerts (T1 ++ T2) ∩ blk i r).card + ((Finset.univ.biUnion Q) ∩ blk i r).card :=
                Finset.card_union_le _ _
            _ ≤ 1 + 1 := Nat.add_le_add (hT12_blk i r) (hQ_blk i r)
            _ = 2 := rfl
      _ = 2 * b + 2 := by simp; ring

/-- **Shared Core-Only Pool Routing Engine (Prescribed-Endpoint Hamilton Path):**
Given distinct `u ≠ v` in `G` such that `H = G - {u, v}` is `τ`-tough with `δ(H) ≥ 2τ`,
`N ≥ 1` disjoint `m`-connected `α ≤ b` cores `P` in `H` whose exterior `E` has `Δ(H[E]) ≤ w - 1`,
and both `u, v` have at least `2 A(b)` neighbors in `H`, if `8 M_5 A(b) ≤ m ≤ τ` and
`(20 A(b) + 1) w ≤ τ`, then `G` has a Hamiltonian path from `u` to `v`. -/
theorem coreOnly_pools_hamiltonConnected_pair
    {G : SimpleGraph V} [DecidableRel G.Adj] {b c_conn d_conn m w N : ℕ} {τ : ℝ}
    {u v : V} (huv : u ≠ v)
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hPack : TConnectorPacker c_conn d_conn)
    (htoughH : IsTough (deleteVerts G ({u, v} : Finset V)) τ)
    (hdegH : ∀ x : {z : V // z ∉ ({u, v} : Finset V)},
      2 * τ ≤ ((deleteVerts G ({u, v} : Finset V)).degree x : ℝ))
    (hNu : 2 * AStar b ≤ (Finset.univ.filter (fun x : {z : V // z ∉ ({u, v} : Finset V)} => G.Adj u x.1)).card)
    (hNv : 2 * AStar b ≤ (Finset.univ.filter (fun x : {z : V // z ∉ ({u, v} : Finset V)} => G.Adj v x.1)).card)
    (hm_ge : 8 * M5Join c_conn d_conn * AStar b ≤ m)
    (hmτ : (m : ℝ) ≤ τ)
    (hτw : (((20 * AStar b + 1) * w : ℕ) : ℝ) ≤ τ)
    (P : Fin N → Finset {z : V // z ∉ ({u, v} : Finset V)})
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe ((deleteVerts G ({u, v} : Finset V)).induce (P i : Set _)) b)
    (hP_conn : ∀ i : Fin N, IsKConnected ((deleteVerts G ({u, v} : Finset V)).induce (P i : Set _)) m)
    (hE_deg : ∀ x : ↥((Finset.univ \ coreUnion P : Finset {z : V // z ∉ ({u, v} : Finset V)}) : Set {z : V // z ∉ ({u, v} : Finset V)}),
      ((deleteVerts G ({u, v} : Finset V)).induce
        ((Finset.univ \ coreUnion P : Finset {z : V // z ∉ ({u, v} : Finset V)}) : Set {z : V // z ∉ ({u, v} : Finset V)})).degree x < w) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let VH := {z : V // z ∉ ({u, v} : Finset V)}
  let H : SimpleGraph VH := deleteVerts G ({u, v} : Finset V)
  let CH : Finset VH := Finset.univ.biUnion P
  let EH : Finset VH := Finset.univ \ CH
  have hm5A : 5 * AStar b ≤ m := by
    have hM := M5Join_ge (d_conn := d_conn) hc; nlinarith
  have hm_pos : 1 ≤ m := by have := AStar_pos hb; omega
  have hτ0 : (0 : ℝ) ≤ τ := le_trans (Nat.cast_nonneg m) hmτ
  -- Step 1: Block-partitioned reserves in each core `P i` of `H`.
  have hres : ∀ i : Fin N,
      ∃ (D : Fin (sStar b) → Finset VH) (blk : Fin (b + 1) → Finset VH),
        Pairwise (fun j₁ j₂ => Disjoint (D j₁) (D j₂)) ∧
        (∀ j : Fin (sStar b), IsCoreCDS H (P i) (D j)) ∧
        (∀ r : Fin (b + 1), blk r ⊆ P i) ∧
        Pairwise (fun r₁ r₂ => Disjoint (blk r₁) (blk r₂)) ∧
        Finset.univ.biUnion D ⊆ Finset.univ.biUnion blk ∧
        ∀ r : Fin (b + 1), (blk r).card ≤ AStar b := by
    intro i
    obtain ⟨D', blk', hD'pw, hD'cds, hblk'pw, hsub', hcard'⟩ :=
      exists_block_partitioned_cds hb (hP_conn i) (hP_ind i) hm5A
    let D : Fin (sStar b) → Finset VH := fun j => (D' j).image Subtype.val
    let blk : Fin (b + 1) → Finset VH := fun r => (blk' r).image Subtype.val
    refine ⟨D, blk, fun j₁ j₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hD'pw h),
      fun j => isCoreCDS_of_isConnectedDominatingSet (hD'cds j),
      fun r z hz => by rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; exact x.2,
      fun r₁ r₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hblk'pw h), ?_, fun r => by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard' r⟩
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
    rcases Finset.mem_image.mp hzj with ⟨x, hx, rfl⟩
    rcases Finset.mem_biUnion.mp (hsub' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)) with ⟨r, _, hxr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem Subtype.val hxr⟩
  choose D_cds blk hD_pw hD_cds hblk_sub hblk_pw hD_sub_blk hblk_card using hres
  -- Step 2: Endpoint Hall matching in `H` (`D_pool = 18`).
  have hE_col : (H.induce (EH : Set VH)).Colorable w := colorable_of_maxDegree_lt hw hE_deg
  have hexp : ∀ X : Finset VH, X ⊆ EH → X.Nonempty →
      (18 + 2) * AStar b * X.card ≤ (X.biUnion (fun x => H.neighborFinset x) ∩ CH).card := by
    intro X hXE hXne
    let Xsub : Finset (EH : Set VH) := X.attach.image (fun x => ⟨x.1, hXE x.2⟩)
    have hXsub_card : Xsub.card = X.card := by
      dsimp only [Xsub]
      rw [Finset.card_image_of_injective _ (fun a b' h => Subtype.ext (congrArg (fun z => z.1) h)),
        Finset.card_attach]
    have hXsub_ne : Xsub.Nonempty := by rw [← Finset.card_pos, hXsub_card]; exact Finset.card_pos.mpr hXne
    obtain ⟨Isub, hIsub_X, hIsub_ne, hIsub_ind, hXI⟩ := exists_indep_subset_of_colorable hE_col hXsub_ne
    let I : Finset VH := Isub.image Subtype.val
    have hI_card : I.card = Isub.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hI_sub_X : I ⊆ X := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hIsub_X hy) with ⟨x, _, hxy⟩
      exact (congrArg Subtype.val hxy) ▸ x.2
    have hI_ind : H.IsIndepSet (I : Set VH) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      exact hIsub_ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb')
        (fun h => hxy (congrArg Subtype.val h))
    have hNI_ge : τ * (I.card : ℝ) ≤ ((I.biUnion (fun x => H.neighborFinset x)).card : ℝ) := by
      by_cases hI1 : I.card = 1
      · obtain ⟨x, hxI⟩ := Finset.card_eq_one.mp hI1
        rw [hxI, Finset.singleton_biUnion, H.card_neighborFinset_eq_degree]
        simp only [Finset.card_singleton, Nat.cast_one]
        linarith [hdegH x]
      · have hIpos : 0 < I.card := Finset.card_pos.mpr (hIsub_ne.image Subtype.val)
        have hI2 : 1 < I.card := by omega
        obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp hI2
        have hncH : ∃ a b' : VH, a ≠ b' ∧ ¬ H.Adj a b' :=
          ⟨a, b', hab, hI_ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hab⟩
        exact htoughH.card_neighbor_indep_ge hτ0 hncH (hIsub_ne.image Subtype.val) hI_ind
    have hNI_E : (I.biUnion (fun x => H.neighborFinset x) ∩ EH).card ≤ (w - 1) * I.card := by
      have hsub : I.biUnion (fun x => H.neighborFinset x) ∩ EH ⊆
          Isub.biUnion (fun x => ((H.induce (EH : Set VH)).neighborFinset x).image Subtype.val) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzN, hzE⟩
        rcases Finset.mem_biUnion.mp hzN with ⟨x₀, hx₀I, hx₀z⟩
        rcases Finset.mem_image.mp hx₀I with ⟨x, hxIsub, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨x, hxIsub, Finset.mem_image.mpr ⟨⟨z, hzE⟩, ?_, rfl⟩⟩
        exact ((H.induce (EH : Set VH)).mem_neighborFinset x ⟨z, hzE⟩).mpr ((H.mem_neighborFinset x.1 z).mp hx₀z)
      calc (I.biUnion (fun x => H.neighborFinset x) ∩ EH).card
          ≤ (Isub.biUnion (fun x => ((H.induce (EH : Set VH)).neighborFinset x).image Subtype.val)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ Isub, (((H.induce (EH : Set VH)).neighborFinset x).image Subtype.val).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Isub, (w - 1) := Finset.sum_le_sum fun x _ => by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              (H.induce (EH : Set VH)).card_neighborFinset_eq_degree]
            have hdeg : (H.induce (EH : Set VH)).degree x < w := hE_deg x
            omega
        _ = (w - 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_comm]
    have hsplit : (I.biUnion (fun x => H.neighborFinset x)).card =
        (I.biUnion (fun x => H.neighborFinset x) ∩ CH).card +
        (I.biUnion (fun x => H.neighborFinset x) ∩ EH).card := by
      have hdisj : Disjoint (I.biUnion (fun x => H.neighborFinset x) ∩ CH)
          (I.biUnion (fun x => H.neighborFinset x) ∩ EH) :=
        Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter, EH, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hzC : z ∈ CH <;> simp [hzC]
    have hIC_le := Finset.card_le_card (show I.biUnion (fun x => H.neighborFinset x) ∩ CH ⊆
        X.biUnion (fun x => H.neighborFinset x) ∩ CH from fun z hz => by
      rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, hxz⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hI_sub_X hx, hxz⟩, h2⟩)
    have hNI_R : ((I.biUnion (fun x => H.neighborFinset x)).card : ℝ) =
        ((I.biUnion (fun x => H.neighborFinset x) ∩ CH).card : ℝ) +
        ((I.biUnion (fun x => H.neighborFinset x) ∩ EH).card : ℝ) := by exact_mod_cast hsplit
    have hNI_E_R : ((I.biUnion (fun x => H.neighborFinset x) ∩ EH).card : ℝ) ≤
        ((w : ℝ) - 1) * (I.card : ℝ) := by
      have hcast : (((w - 1) * I.card : ℕ) : ℝ) = ((w : ℝ) - 1) * (I.card : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hw, Nat.cast_one]
      rw [← hcast]; exact_mod_cast hNI_E
    have hXI_R : (X.card : ℝ) ≤ (w : ℝ) * (I.card : ℝ) := by
      rw [← hXsub_card, hI_card]; exact_mod_cast hXI
    have hτw_R : (20 * (AStar b : ℝ) + 1) * (w : ℝ) ≤ τ := by
      have hcast : (((20 * AStar b + 1) * w : ℕ) : ℝ) = (20 * (AStar b : ℝ) + 1) * (w : ℝ) := by
        push_cast; ring
      linarith
    have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hIC_R : (((18 + 2) * AStar b * X.card : ℕ) : ℝ) ≤
        ((X.biUnion (fun x => H.neighborFinset x) ∩ CH).card : ℝ) := by
      have hcast : (((18 + 2) * AStar b * X.card : ℕ) : ℝ) = 20 * (AStar b : ℝ) * (X.card : ℝ) := by
        push_cast; ring
      rw [hcast]
      have h1 : (20 * (AStar b : ℝ) * (w : ℝ)) * (I.card : ℝ) ≤
          ((I.biUnion (fun x => H.neighborFinset x) ∩ CH).card : ℝ) := by nlinarith
      have h2 : (20 * (AStar b : ℝ)) * (X.card : ℝ) ≤
          (20 * (AStar b : ℝ) * (w : ℝ)) * (I.card : ℝ) := by
        have h20A0 : (0 : ℝ) ≤ 20 * (AStar b : ℝ) := by positivity
        nlinarith
      have h3 : ((I.biUnion (fun x => H.neighborFinset x) ∩ CH).card : ℝ) ≤
          ((X.biUnion (fun x => H.neighborFinset x) ∩ CH).card : ℝ) := by exact_mod_cast hIC_le
      linarith
    exact_mod_cast hIC_R
  let NuH : Finset VH := Finset.univ.filter (fun x : VH => G.Adj u x.1)
  let NvH : Finset VH := Finset.univ.filter (fun x : VH => G.Adj v x.1)
  obtain ⟨Q, c_u, c_v, hQ_card, hQ_adj_C, hQ_disj, hc_u_Nu, hc_v_Nv, hc_uv_ne, hc_not_Q, hQ_blk⟩ :=
    exists_block_hall_pools_with_endpoints (D_pool := 18) hb P hP_disj blk hblk_sub hblk_pw hblk_card
      EH NuH NvH hNu hNv hexp
  have hadj_u_cu : G.Adj u c_u.1 := (Finset.mem_filter.mp hc_u_Nu).2
  have hadj_v_cv : G.Adj v c_v.1 := (Finset.mem_filter.mp hc_v_Nv).2
  -- Step 3: Build `T1_H, T2_H` in `H` avoiding `{c_u, c_v}` (if `N ≥ 2`: pack `5` trees, drop `≤ 2` hitting `c_u, c_v`, round `3 → 2`).
  have htwo_trees : ∃ T1_H T2_H : List (CorePath H CH),
      T1_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1_H) (pathListVerts T2_H) ∧
      (coreGraph hN P T1_H).Connected ∧
      (coreGraph hN P T2_H).Connected ∧
      c_u ∉ pathListVerts (T1_H ++ T2_H) ∧
      c_v ∉ pathListVerts (T1_H ++ T2_H) ∧
      (∀ x : {x : VH // x ∈ EH}, 2 ≤ (Q x \ pathListVerts (T1_H ++ T2_H)).card) ∧
      ∀ i r, (pathListVerts (T1_H ++ T2_H) ∩ blk i r).card ≤ 1 := by
    by_cases hN1 : N = 1
    · have hconn_empty : (coreGraph (G := H) hN P []).Connected := by
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        refine SimpleGraph.Connected.mk fun i j => ?_
        have hij : i = j := by ext; omega
        rw [hij]
      refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp, hconn_empty, hconn_empty,
        by simp, by simp, fun x => by simp [hQ_card x], fun _ _ => by simp⟩
    · have hN2 : 2 ≤ N := by omega
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      have hP_card : ∀ i : Fin N, m ≤ (P i).card := fun i => by
        have hlt := (hP_conn i).1
        simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt; omega
      have h4M5τ : ((4 * (6 * (c_conn * 5 + d_conn)) : ℕ) : ℝ) ≤ τ := by
        have hM5_eq : 6 * (c_conn * 5 + d_conn) = M5Join c_conn d_conn := by unfold M5Join; ring
        rw [hM5_eq]
        have hnat : 4 * M5Join c_conn d_conn ≤ m := by have := AStar_pos hb; nlinarith
        exact le_trans (by exact_mod_cast hnat) hmτ
      have h8M5A : 8 * (6 * (c_conn * 5 + d_conn)) * AStar b ≤ m := by
        have hM5_eq : 6 * (c_conn * 5 + d_conn) = M5Join c_conn d_conn := by unfold M5Join; ring
        rw [hM5_eq]; exact hm_ge
      obtain ⟨T5, hT5_tree, hT5_vdisj, hT5_blk⟩ :=
        extract_routed_trees_coreOnly hc hb (k := 5) (by omega) hm_pos hN2 hPack htoughH hmτ h4M5τ h8M5A
          P hP_disj hP_card blk hblk_sub hblk_pw hblk_card
      -- At most 2 of the 5 vertex-disjoint trees meet `{c_u, c_v}`, so pick 3 trees avoiding `{c_u, c_v}`.
      let bad_u : Finset (Fin 5) := Finset.univ.filter (fun j => ∃ p ∈ T5 j, c_u ∈ p)
      let bad_v : Finset (Fin 5) := Finset.univ.filter (fun j => ∃ p ∈ T5 j, c_v ∈ p)
      have hbad_u_le : bad_u.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        obtain ⟨p₁, hp₁, hcu₁⟩ := (Finset.mem_filter.mp hj₁).2
        obtain ⟨p₂, hp₂, hcu₂⟩ := (Finset.mem_filter.mp hj₂).2
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
        by_contra hne
        exact hT5_vdisj j₁ j₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun h => hne (Prod.mk.inj h).1) c_u hcu₁ hcu₂
      have hbad_v_le : bad_v.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
        obtain ⟨p₁, hp₁, hcv₁⟩ := (Finset.mem_filter.mp hj₁).2
        obtain ⟨p₂, hp₂, hcv₂⟩ := (Finset.mem_filter.mp hj₂).2
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
        by_contra hne
        exact hT5_vdisj j₁ j₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun h => hne (Prod.mk.inj h).1) c_v hcv₁ hcv₂
      let good5 : Finset (Fin 5) := Finset.univ \ (bad_u ∪ bad_v)
      have hgood5_ge3 : 3 ≤ good5.card := by
        have h1 : (bad_u ∪ bad_v).card ≤ 2 := le_trans (Finset.card_union_le _ _) (by omega)
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨G3, hG3_sub, hG3_card⟩ := Finset.exists_subset_card_eq hgood5_ge3
      let pick : Fin 3 ≃ {j : Fin 5 // j ∈ G3} := (G3.equivFinOfCardEq hG3_card).symm
      let T3 : Fin 3 → List (List VH) := fun j => T5 (pick j).1
      have hT3_tree : ∀ j : Fin 3,
          (∀ p ∈ T3 j, IsSimpleCorePath H P p) ∧ (T3 j).length = N - 1 ∧ (coreEndpointGraph P (T3 j)).IsTree :=
        fun j => hT5_tree (pick j).1
      have hT3_vdisj : ∀ j1 j2 : Fin 3, ∀ i1 : Fin (T3 j1).length, ∀ i2 : Fin (T3 j2).length,
          (j1, i1.1) ≠ (j2, i2.1) → ∀ z : VH, z ∈ (T3 j1)[i1] → z ∉ (T3 j2)[i2] := by
        intro j1 j2 i1 i2 hne
        have hpne : ((pick j1).1, i1.1) ≠ ((pick j2).1, i2.1) := by
          intro h; apply hne
          rcases Prod.mk.inj h with ⟨hp, hi⟩
          exact Prod.ext (pick.injective (Subtype.ext hp)) hi
        exact hT5_vdisj (pick j1).1 (pick j2).1 i1 i2 hpne
      have hT3_avoid : ∀ j : Fin 3, ∀ p ∈ T3 j, c_u ∉ p ∧ c_v ∉ p := by
        intro j p hp
        have hmem := hG3_sub (pick j).2
        have hnot : (pick j).1 ∉ bad_u ∪ bad_v := (Finset.mem_sdiff.mp hmem).2
        refine ⟨fun hcu => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hcu⟩)),
          fun hcv => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, hcv⟩))⟩
      let α := (j : Fin 3) × Fin (T3 j).length
      let paths : α → List VH := fun e => (T3 e.1)[e.2]
      have hpaths_simple : ∀ e : α, IsSimpleCorePath H P (paths e) := fun e =>
        (hT3_tree e.1).1 (paths e) (List.getElem_mem e.2.2)
      have hpaths_ext : ∀ e : α, IsExteriorPath H EH (paths e) := fun e =>
        isExteriorPath_of_isSimpleCorePath_sf (hpaths_simple e)
      let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
      let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
      let T_sets : Fin 3 → Finset α := fun j => Finset.univ.filter (fun e : α => e.1 = j)
      have hT_sets_disj : Pairwise (fun j₁ j₂ => Disjoint (T_sets j₁) (T_sets j₂)) := by
        intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
      have hT_sets_cover : Finset.univ.biUnion T_sets = Finset.univ := by ext e; simp [T_sets]
      have hT_sets_tree : ∀ j : Fin 3, IsSpanningTree src dst (T_sets j) := fun j =>
        sigma_trees_isSpanningTree_sf hN hP_disj T3 hT3_tree j
      have hpath_vdisj : Pairwise (fun e₁ e₂ : α => Disjoint (paths e₁).toFinset (paths e₂).toFinset) := by
        intro e₁ e₂ hne; rw [Finset.disjoint_left]; intro z hz1 hz2
        have hpne : (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) := by
          intro h; apply hne
          cases e₁; cases e₂; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, hi⟩; congr 1; exact Fin.ext hi
        exact hT3_vdisj e₁.1 e₂.1 e₁.2 e₂.2 hpne z (List.mem_toFinset.mp hz1) (List.mem_toFinset.mp hz2)
      obtain ⟨T₁, T₂, hT₁₂_disj, hT₁_tree, hT₂_tree, hStage2⟩ :=
        stage2_select_two_trees (by omega : 2 ≤ 3) (E := EH) (D := 18)
          Q (fun x => le_of_eq (hQ_card x)) hQ_disj src dst T_sets hT_sets_disj hT_sets_cover hT_sets_tree
          paths hpaths_ext hpath_vdisj
      let mkCP : α → CorePath H (Finset.univ.biUnion P) := fun e => toCombCorePath_sf (paths e) (hpaths_simple e)
      let T1_list : List (CorePath H (Finset.univ.biUnion P)) := T₁.toList.map mkCP
      let T2_list : List (CorePath H (Finset.univ.biUnion P)) := T₂.toList.map mkCP
      have hverts_eq : ∀ F : Finset α, pathListVerts (F.toList.map mkCP) = F.biUnion (fun e => (paths e).toFinset) := by
        intro F; ext z
        simp only [mem_pathListVerts, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hz⟩ => ⟨e, he, hz⟩, fun ⟨e, he, hz⟩ => ⟨mkCP e, ⟨e, he, rfl⟩, hz⟩⟩
      have hT12_verts : pathListVerts (T1_list ++ T2_list) = (T₁ ∪ T₂).biUnion (fun e => (paths e).toFinset) := by
        rw [pathListVerts_append, hverts_eq T₁, hverts_eq T₂, ← Finset.union_biUnion]
      have hcoreGraph_eq : ∀ F : Finset α, edgeGraph src dst F = coreGraph hN P (F.toList.map mkCP) := by
        intro F; ext x y; simp only [edgeGraph, coreGraph]
        constructor
        · rintro ⟨hne, e, he, hd⟩
          exact ⟨hne, mkCP e, List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩, hd⟩
        · rintro ⟨hne, p, hp, hd⟩
          rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
          exact ⟨hne, e, Finset.mem_toList.mp he, hd⟩
      refine ⟨T1_list, T2_list,
        List.pairwise_map.mpr (T₁.nodup_toList.imp fun hne => hpath_vdisj hne),
        List.pairwise_map.mpr (T₂.nodup_toList.imp fun hne => hpath_vdisj hne), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T1_list, T2_list]
        rw [hverts_eq T₁, hverts_eq T₂, Finset.disjoint_biUnion_left]
        intro e₁ he₁; rw [Finset.disjoint_biUnion_right]; intro e₂ he₂
        exact hpath_vdisj (fun heq => Finset.disjoint_left.mp hT₁₂_disj he₁ (heq ▸ he₂))
      · dsimp only [T1_list]; rw [← hcoreGraph_eq T₁]; exact hT₁_tree.2
      · dsimp only [T2_list]; rw [← hcoreGraph_eq T₂]; exact hT₂_tree.2
      · rw [hT12_verts, Finset.mem_biUnion]
        rintro ⟨e, _, hmem⟩
        exact (hT3_avoid e.1 (paths e) (List.getElem_mem e.2.2)).1 (List.mem_toFinset.mp hmem)
      · rw [hT12_verts, Finset.mem_biUnion]
        rintro ⟨e, _, hmem⟩
        exact (hT3_avoid e.1 (paths e) (List.getElem_mem e.2.2)).2 (List.mem_toFinset.mp hmem)
      · intro x
        have hQx_sdiff : Q x \ EH = Q x := by
          refine Finset.sdiff_eq_self_of_disjoint ?_
          rw [Finset.disjoint_left]; intro y hyQ hyE
          exact (Finset.mem_sdiff.mp hyE).2 (hQ_adj_C x y hyQ).2
        have hbd := hStage2 x
        rw [hQx_sdiff, ← hT12_verts] at hbd
        norm_num at hbd
        have hhit_le : (Q x ∩ pathListVerts (T1_list ++ T2_list)).card ≤ 16 := by
          rw [Finset.inter_comm, pathListVerts_append]; exact_mod_cast hbd
        have hsdiff := Finset.card_sdiff_add_card_inter (Q x) (pathListVerts (T1_list ++ T2_list))
        have hQc := hQ_card x
        omega
      · intro i r
        rw [hT12_verts]
        refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
        rcases Finset.mem_inter.mp hz₁ with ⟨hz₁U, hz₁B⟩
        rcases Finset.mem_inter.mp hz₂ with ⟨hz₂U, hz₂B⟩
        rcases Finset.mem_biUnion.mp hz₁U with ⟨e₁, _, hz₁p⟩
        rcases Finset.mem_biUnion.mp hz₂U with ⟨e₂, _, hz₂p⟩
        exact hT5_blk i r (pick e₁.1).1 (pick e₂.1).1 e₁.2 e₂.2 z₁ z₂ hz₁B hz₂B
          (List.mem_toFinset.mp hz₁p) (List.mem_toFinset.mp hz₂p)
  obtain ⟨T1_H, T2_H, hT1_pw, hT2_pw, hT12_disj, hT1_conn, hT2_conn,
    hcu_notW, hcv_notW, hQ_free, hT12_blk⟩ := htwo_trees
  -- Step 4: Lift into `Ghat = optionBridgeGraph G u v`, build compulsory path `p_comp`, and absorb!
  refine hamiltonian_optionBridge_to_path huv ?_
  let Ghat : SimpleGraph (Option V) := optionBridgeGraph G u v
  let emb : VH → Option V := fun z => some z.1
  have hemb_inj : Function.Injective emb := fun a b' h => Subtype.ext (Option.some.inj h)
  have hemb_adj : ∀ {x y : VH}, H.Adj x y → Ghat.Adj (emb x) (emb y) := fun h => h
  have hemb_ne_u : ∀ z : VH, emb z ≠ some u := fun z h => z.2 (by simp [Option.some.inj h])
  have hemb_ne_v : ∀ z : VH, emb z ≠ some v := fun z h => z.2 (by simp [Option.some.inj h])
  have hemb_ne_none : ∀ z : VH, emb z ≠ none := fun _ => Option.some_ne_none _
  let P_hat : Fin N → Finset (Option V) := fun i => (P i).image emb
  have hP_hat_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P_hat i) (P_hat j) :=
    fun i j hij => disjoint_image_of_inj_sf hemb_inj (hP_disj i j hij)
  have hC_hat : Finset.univ.biUnion P_hat = CH.image emb := by
    ext x; simp only [P_hat, CH, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, z, hz, hx⟩ => ⟨z, ⟨i, hz⟩, hx⟩, fun ⟨z, ⟨i, hz⟩, hx⟩ => ⟨i, z, hz, hx⟩⟩
  let C_hat : Finset (Option V) := Finset.univ.biUnion P_hat
  have hP_hat_ind : ∀ i : Fin N, IndepNumLe (Ghat.induce (P_hat i : Set (Option V))) b := by
    intro i s hs
    let f : {x : Option V // x ∈ (P_hat i : Set (Option V))} → {z : VH // z ∈ (P i : Set VH)} :=
      fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
    have hf_val : ∀ x, emb (f x).1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
    have hfinj : Function.Injective f := fun a b' h => Subtype.ext (by rw [← hf_val a, ← hf_val b', h])
    have hs'ind : (H.induce (P i : Set VH)).IsIndepSet ((s.image f : Finset _) : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      have hab : a ≠ b' := fun h => hxy (congrArg f h)
      have hadj' : Ghat.Adj a.1 b'.1 := by rw [← hf_val a, ← hf_val b']; exact hemb_adj hadj
      exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hab hadj'
    have hle := hP_ind i (s.image f) hs'ind
    rwa [Finset.card_image_of_injective _ hfinj] at hle
  let D_hat : Fin N → Fin (sStar b) → Finset (Option V) := fun i j => (D_cds i j).image emb
  have hD_hat_pw : ∀ i, Pairwise (fun j₁ j₂ => Disjoint (D_hat i j₁) (D_hat i j₂)) :=
    fun i j₁ j₂ hne => disjoint_image_of_inj_sf hemb_inj (hD_pw i hne)
  have hD_hat_cds : ∀ i j, IsCoreCDS Ghat (P_hat i) (D_hat i j) := by
    intro i j
    rcases hD_cds i j with ⟨hsub, hne, hconn, hdom⟩
    refine ⟨Finset.image_subset_image hsub, hne.image emb, ?_, ?_⟩
    · let e : (D_cds i j : Set VH) ≃ (D_hat i j : Set (Option V)) :=
        { toFun := fun z => ⟨emb z.1, Finset.mem_image_of_mem emb z.2⟩
          invFun := fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
          left_inv := fun z => Subtype.ext (hemb_inj (Finset.mem_image.mp (Finset.mem_image_of_mem emb z.2)).choose_spec.2)
          right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
      let iso : H.induce (D_cds i j : Set VH) ≃g Ghat.induce (D_hat i j : Set (Option V)) :=
        { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
      exact iso.connected_iff.mp hconn
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases hdom z hz with hmem | ⟨d, hd, hdz⟩
      · exact Or.inl (Finset.mem_image_of_mem emb hmem)
      · exact Or.inr ⟨emb d, Finset.mem_image_of_mem emb hd, hemb_adj hdz⟩
  -- Lift `CorePath H CH` to `CorePath Ghat C_hat`.
  let liftCP : CorePath H CH → CorePath Ghat C_hat := fun p =>
    { verts := p.verts.map emb
      nodup := p.nodup.map hemb_inj
      chain := (List.isChain_map emb).mpr (p.chain.imp fun _ _ h => hemb_adj h)
      two_le_length := by simpa using p.two_le_length
      head_mem := by
        rw [List.head_map, show C_hat = CH.image emb from hC_hat]
        exact Finset.mem_image_of_mem emb p.head_mem
      last_mem := by
        rw [List.getLast_map, show C_hat = CH.image emb from hC_hat]
        exact Finset.mem_image_of_mem emb p.last_mem
      internal_not_mem := by
        intro x hx hxC
        rw [← List.map_tail, ← List.map_dropLast] at hx
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        rw [show C_hat = CH.image emb from hC_hat] at hxC
        rcases Finset.mem_image.mp hxC with ⟨z', hz', hzz'⟩
        exact p.internal_not_mem z hz (hemb_inj hzz' ▸ hz') }
  have hlift_vertSet : ∀ p : CorePath H CH, (liftCP p).vertSet = p.vertSet.image emb := by
    intro p; ext x; simp [liftCP, CorePath.vertSet]
  have hlift_listVerts : ∀ L : List (CorePath H CH),
      pathListVerts (L.map liftCP) = (pathListVerts L).image emb := by
    intro L; induction L with
    | nil => simp
    | cons p L ih => simp [ih, hlift_vertSet, Finset.image_union]
  let T1_lift := T1_H.map liftCP
  let T2_lift := T2_H.map liftCP
  -- Build the compulsory path `p_comp` in `Ghat` through `some u - none - some v`.
  let WH : Finset VH := pathListVerts (T1_H ++ T2_H)
  have hleft_exists : ∃ (left : List (Option V)) (du_opt : Option VH),
      left.Nodup ∧ left.IsChain Ghat.Adj ∧
      (∃ hne : left ≠ [], left.head hne ∈ C_hat ∧ left.getLast hne = some u) ∧
      (∀ x ∈ left.tail, x ∉ C_hat) ∧
      (∀ x ∈ left, x ≠ none ∧ x ≠ some v ∧ x ∉ WH.image emb) ∧
      emb c_u ∈ left ∧
      (match du_opt with
       | none => c_u ∈ CH ∧ ∀ x ∈ left, x ∈ ({emb c_u, some u} : Finset (Option V))
       | some du => ∃ hx : c_u ∈ EH, du ∈ Q ⟨c_u, hx⟩ \ WH ∧
           ∀ x ∈ left, x ∈ ({emb du, emb c_u, some u} : Finset (Option V))) := by
    by_cases hcuC : c_u ∈ CH
    · refine ⟨[emb c_u, some u], none, ?_, ?_, ?_, ?_, ?_, by simp, hcuC, fun x hx => by simpa using hx⟩
      · simp [hemb_ne_u c_u]
      · simp [Ghat, optionBridgeGraph, emb, hadj_u_cu.symm]
      · exact ⟨by simp, by rw [show C_hat = CH.image emb from hC_hat]; exact Finset.mem_image_of_mem emb hcuC, by simp⟩
      · intro x hx hxC
        simp only [List.tail_cons, List.mem_singleton] at hx; subst hx
        rw [show C_hat = CH.image emb from hC_hat] at hxC
        rcases Finset.mem_image.mp hxC with ⟨z, _, hz⟩
        exact hemb_ne_u z hz
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨hemb_ne_none c_u, hemb_ne_v c_u, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hcu_notW (hemb_inj hzeq ▸ hzW)
        · refine ⟨Option.some_ne_none u, fun h => huv (Option.some.inj h), fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, _, hzeq⟩
          exact hemb_ne_u z hzeq
    · have hcuE : c_u ∈ EH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c_u, hcuC⟩
      have hne_free : (Q ⟨c_u, hcuE⟩ \ WH).Nonempty :=
        Finset.card_pos.mp (by dsimp only [WH]; have := hQ_free ⟨c_u, hcuE⟩; omega)
      obtain ⟨du, hdu⟩ := hne_free
      have hduQ : du ∈ Q ⟨c_u, hcuE⟩ := (Finset.mem_sdiff.mp hdu).1
      have hduNotW : du ∉ WH := (Finset.mem_sdiff.mp hdu).2
      have hduC : du ∈ CH := (hQ_adj_C ⟨c_u, hcuE⟩ du hduQ).2
      have hdu_adj : H.Adj c_u du := (hQ_adj_C ⟨c_u, hcuE⟩ du hduQ).1
      have hdu_ne_cu : du ≠ c_u := fun h => hcuC (h ▸ hduC)
      refine ⟨[emb du, emb c_u, some u], some du, ?_, ?_, ?_, ?_, ?_, by simp, hcuE, hdu,
        fun x hx => by simpa using hx⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hdu_ne_cu (hemb_inj h), hemb_ne_u du⟩, hemb_ne_u c_u⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hemb_adj hdu_adj.symm, hadj_u_cu.symm⟩
      · exact ⟨by simp, by rw [show C_hat = CH.image emb from hC_hat]; exact Finset.mem_image_of_mem emb hduC, by simp⟩
      · intro x hx hxC
        simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [show C_hat = CH.image emb from hC_hat] at hxC
        rcases Finset.mem_image.mp hxC with ⟨z, hzC, hzeq⟩
        rcases hx with rfl | rfl
        · exact hcuC (hemb_inj hzeq ▸ hzC)
        · exact hemb_ne_u z hzeq
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨hemb_ne_none du, hemb_ne_v du, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hduNotW (hemb_inj hzeq ▸ hzW)
        · refine ⟨hemb_ne_none c_u, hemb_ne_v c_u, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hcu_notW (hemb_inj hzeq ▸ hzW)
        · refine ⟨Option.some_ne_none u, fun h => huv (Option.some.inj h), fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, _, hzeq⟩
          exact hemb_ne_u z hzeq
  have hright_exists : ∃ (right : List (Option V)) (dv_opt : Option VH),
      right.Nodup ∧ right.IsChain Ghat.Adj ∧
      (∃ hne : right ≠ [], right.head hne = some v ∧ right.getLast hne ∈ C_hat) ∧
      (∀ x ∈ right.dropLast, x ∉ C_hat) ∧
      (∀ x ∈ right, x ≠ none ∧ x ≠ some u ∧ x ∉ WH.image emb) ∧
      emb c_v ∈ right ∧
      (match dv_opt with
       | none => c_v ∈ CH ∧ ∀ x ∈ right, x ∈ ({some v, emb c_v} : Finset (Option V))
       | some dv => ∃ hx : c_v ∈ EH, dv ∈ Q ⟨c_v, hx⟩ \ WH ∧
           ∀ x ∈ right, x ∈ ({some v, emb c_v, emb dv} : Finset (Option V))) := by
    by_cases hcvC : c_v ∈ CH
    · refine ⟨[some v, emb c_v], none, ?_, ?_, ?_, ?_, ?_, by simp, hcvC, fun x hx => by simpa using hx⟩
      · simp [(hemb_ne_v c_v).symm]
      · simp [Ghat, optionBridgeGraph, emb, hadj_v_cv]
      · exact ⟨by simp, by simp, by rw [show C_hat = CH.image emb from hC_hat]; exact Finset.mem_image_of_mem emb hcvC⟩
      · intro x hx hxC
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.mem_singleton] at hx; subst hx
        rw [show C_hat = CH.image emb from hC_hat] at hxC
        rcases Finset.mem_image.mp hxC with ⟨z, _, hz⟩
        exact hemb_ne_v z hz
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · refine ⟨Option.some_ne_none v, fun h => huv.symm (Option.some.inj h), fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, _, hzeq⟩
          exact hemb_ne_v z hzeq
        · refine ⟨hemb_ne_none c_v, hemb_ne_u c_v, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hcv_notW (hemb_inj hzeq ▸ hzW)
    · have hcvE : c_v ∈ EH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c_v, hcvC⟩
      have hne_free : (Q ⟨c_v, hcvE⟩ \ WH).Nonempty :=
        Finset.card_pos.mp (by dsimp only [WH]; have := hQ_free ⟨c_v, hcvE⟩; omega)
      obtain ⟨dv, hdv⟩ := hne_free
      have hdvQ : dv ∈ Q ⟨c_v, hcvE⟩ := (Finset.mem_sdiff.mp hdv).1
      have hdvNotW : dv ∉ WH := (Finset.mem_sdiff.mp hdv).2
      have hdvC : dv ∈ CH := (hQ_adj_C ⟨c_v, hcvE⟩ dv hdvQ).2
      have hdv_adj : H.Adj c_v dv := (hQ_adj_C ⟨c_v, hcvE⟩ dv hdvQ).1
      have hdv_ne_cv : dv ≠ c_v := fun h => hcvC (h ▸ hdvC)
      refine ⟨[some v, emb c_v, emb dv], some dv, ?_, ?_, ?_, ?_, ?_, by simp, hcvE, hdv,
        fun x hx => by simpa using hx⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨(hemb_ne_v c_v).symm, (hemb_ne_v dv).symm⟩, fun h => hdv_ne_cv (hemb_inj h).symm⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hadj_v_cv, hemb_adj hdv_adj⟩
      · exact ⟨by simp, by simp, by rw [show C_hat = CH.image emb from hC_hat]; exact Finset.mem_image_of_mem emb hdvC⟩
      · intro x hx hxC
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [show C_hat = CH.image emb from hC_hat] at hxC
        rcases Finset.mem_image.mp hxC with ⟨z, hzC, hzeq⟩
        rcases hx with rfl | rfl
        · exact hemb_ne_v z hzeq
        · exact hcvC (hemb_inj hzeq ▸ hzC)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · refine ⟨Option.some_ne_none v, fun h => huv.symm (Option.some.inj h), fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, _, hzeq⟩
          exact hemb_ne_v z hzeq
        · refine ⟨hemb_ne_none c_v, hemb_ne_u c_v, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hcv_notW (hemb_inj hzeq ▸ hzW)
        · refine ⟨hemb_ne_none dv, hemb_ne_u dv, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨z, hzW, hzeq⟩
          exact hdvNotW (hemb_inj hzeq ▸ hzW)
  obtain ⟨left, du_opt, hleft_nd, hleft_ch, ⟨hleft_ne, hleft_hd, hleft_gl⟩, hleft_int, hleft_av, hcu_in_left, hleft_spec⟩ :=
    hleft_exists
  obtain ⟨right, dv_opt, hright_nd, hright_ch, ⟨hright_ne, hright_hd, hright_gl⟩, hright_int, hright_av, hcv_in_right, hright_spec⟩ :=
    hright_exists
  -- Show `left` and `right` are disjoint!
  have hlr_disj : ∀ x ∈ left, x ∉ right := by
    intro x hxl hxr
    have hxl_ne_v := (hleft_av x hxl).2.1
    have hxr_ne_u := (hright_av x hxr).2.1
    cases hdu : du_opt <;> cases hdv : dv_opt
    · rw [hdu] at hleft_spec; rw [hdv] at hright_spec
      have hx1 := hleft_spec.2 x hxl; have hx2 := hright_spec.2 x hxr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hxl_ne_v h
      · exact hc_uv_ne (hemb_inj h)
      · exact hxl_ne_v h
      · exact hemb_ne_u c_v h.symm
    · rename_i dv
      rw [hdu] at hleft_spec; rw [hdv] at hright_spec
      obtain ⟨hcvE, hdv_mem, hxr_in⟩ := hright_spec
      have hx1 := hleft_spec.2 x hxl; have hx2 := hxr_in x hxr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h | h
      · exact hxl_ne_v h
      · exact hc_uv_ne (hemb_inj h)
      · exact (hc_not_Q ⟨c_v, hcvE⟩).1 (hemb_inj h ▸ (Finset.mem_sdiff.mp hdv_mem).1)
      · exact hxl_ne_v h
      · exact hemb_ne_u c_v h.symm
      · exact hemb_ne_u dv h.symm
    · rename_i du
      rw [hdu] at hleft_spec; rw [hdv] at hright_spec
      obtain ⟨hcuE, hdu_mem, hxl_in⟩ := hleft_spec
      have hx1 := hxl_in x hxl; have hx2 := hright_spec.2 x hxr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h
      · exact hxl_ne_v h
      · exact (hc_not_Q ⟨c_u, hcuE⟩).2 (hemb_inj h.symm ▸ (Finset.mem_sdiff.mp hdu_mem).1)
      · exact hxl_ne_v h
      · exact hc_uv_ne (hemb_inj h)
      · exact hxl_ne_v h
      · exact hemb_ne_u c_v h.symm
    · rename_i du dv
      rw [hdu] at hleft_spec; rw [hdv] at hright_spec
      obtain ⟨hcuE, hdu_mem, hxl_in⟩ := hleft_spec
      obtain ⟨hcvE, hdv_mem, hxr_in⟩ := hright_spec
      have hx1 := hxl_in x hxl; have hx2 := hxr_in x hxr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
      · exact hxl_ne_v h
      · exact (hc_not_Q ⟨c_u, hcuE⟩).2 (hemb_inj h.symm ▸ (Finset.mem_sdiff.mp hdu_mem).1)
      · exact Finset.disjoint_left.mp
          (hQ_disj (fun heq => hc_uv_ne (congrArg Subtype.val heq)))
          (Finset.mem_sdiff.mp hdu_mem).1 (hemb_inj h ▸ (Finset.mem_sdiff.mp hdv_mem).1)
      · exact hxl_ne_v h
      · exact hc_uv_ne (hemb_inj h)
      · exact (hc_not_Q ⟨c_v, hcvE⟩).1 (hemb_inj h ▸ (Finset.mem_sdiff.mp hdv_mem).1)
      · exact hxl_ne_v h
      · exact hemb_ne_u c_v h.symm
      · exact hemb_ne_u dv h.symm
  let p_comp : CorePath Ghat C_hat :=
    { verts := left ++ none :: right
      nodup := by
        rw [List.nodup_append]
        refine ⟨hleft_nd, List.nodup_cons.mpr ⟨fun hm => (hright_av none hm).1 rfl, hright_nd⟩, ?_⟩
        intro a ha b' hb' hab
        subst hab
        rcases List.mem_cons.mp hb' with rfl | hbr
        · exact (hleft_av none ha).1 rfl
        · exact hlr_disj a ha hbr
      chain := by
        refine hleft_ch.append (hright_ch.cons_of_ne_nil hright_ne (by rw [hright_hd]; exact Or.inr rfl)) ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hleft_ne] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        rw [hleft_gl]; exact Or.inl rfl
      two_le_length := by
        have h1 : 1 ≤ left.length := List.length_pos_of_ne_nil hleft_ne
        have h2 : 1 ≤ right.length := List.length_pos_of_ne_nil hright_ne
        simp only [List.length_append, List.length_cons]; omega
      head_mem := by rw [List.head_append_of_ne_nil hleft_ne]; exact hleft_hd
      last_mem := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_cons hright_ne]
        exact hright_gl
      internal_not_mem := by
        intro x hx hxC
        have hdecomp : (left ++ none :: right).tail.dropLast =
            left.tail ++ none :: right.dropLast := by
          rw [List.tail_append_of_ne_nil hleft_ne,
            List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_cons_of_ne_nil hright_ne]
        rw [hdecomp, List.mem_append, List.mem_cons] at hx
        rcases hx with hl | rfl | hr
        · exact hleft_int x hl hxC
        · rw [show C_hat = CH.image emb from hC_hat] at hxC
          rcases Finset.mem_image.mp hxC with ⟨z, _, h⟩
          exact hemb_ne_none z h
        · exact hright_int x hr hxC }
  -- `p_comp` avoids `T1_lift ++ T2_lift` and covers `some u, some v, none`, plus `c_u, c_v` if in `EH`.
  have hp_comp_disj_W : Disjoint p_comp.vertSet (pathListVerts (T1_lift ++ T2_lift)) := by
    rw [pathListVerts_append, hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union,
      ← pathListVerts_append T1_H T2_H, Finset.disjoint_left]
    intro x hxp hxW
    have hx_mem : x = none ∨ x ∈ left ∨ x ∈ right := by
      simpa [p_comp, CorePath.vertSet] using hxp
    rcases hx_mem with rfl | h1 | h2
    · rcases Finset.mem_image.mp hxW with ⟨z, _, h⟩; exact hemb_ne_none z h
    · exact (hleft_av x h1).2.2 hxW
    · exact (hright_av x h2).2.2 hxW
  have hT1_lift_pw : T1_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (hT1_pw.imp fun h => by
      rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
  have hT2_lift_pw : T2_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (hT2_pw.imp fun h => by
      rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
  have hT12_lift_disj : Disjoint (pathListVerts T1_lift) (pathListVerts T2_lift) := by
    rw [hlift_listVerts, hlift_listVerts]; exact disjoint_image_of_inj_sf hemb_inj hT12_disj
  let T1_all : List (CorePath Ghat C_hat) := p_comp :: T1_lift
  have hT1_all_pw : T1_all.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_cons]
    refine ⟨fun q hq => hp_comp_disj_W.mono_right (fun x hx => by
      rw [pathListVerts_append]; exact Finset.mem_union_left _ (mem_pathListVerts.mpr ⟨q, hq, hx⟩)),
      hT1_lift_pw⟩
  have hT12_all_disj : Disjoint (pathListVerts T1_all) (pathListVerts T2_lift) := by
    rw [pathListVerts_cons]
    exact Finset.disjoint_union_left.mpr
      ⟨hp_comp_disj_W.mono_right (fun x hx => by rw [pathListVerts_append]; exact Finset.mem_union_right _ hx),
       hT12_lift_disj⟩
  have hcore_lift : ∀ (L : List (CorePath H CH)), coreGraph hN P L ≤ coreGraph hN P_hat (L.map liftCP) := by
    intro L i j ⟨hne, p, hp, hdir⟩
    refine ⟨hne, liftCP p, List.mem_map_of_mem hp, ?_⟩
    have hcore_eq : ∀ z ∈ CH, coreOf hN P_hat (emb z) = coreOf hN P z := fun z hz =>
      coreOf_eq_of_mem hN hP_hat_disj (Finset.mem_image_of_mem emb (mem_core_coreOf hN hz))
    have hs_eq : (liftCP p).startVert = emb p.startVert := by
      simp [CorePath.startVert, liftCP, List.head_map]
    have he_eq : (liftCP p).endVert = emb p.endVert := by
      simp [CorePath.endVert, liftCP, List.getLast_map]
    rw [hs_eq, he_eq, hcore_eq p.startVert p.startVert_mem_C, hcore_eq p.endVert p.endVert_mem_C]
    exact hdir
  have hT1_all_conn : (coreGraph hN P_hat T1_all).Connected :=
    (hT1_conn.mono (hcore_lift T1_H)).mono
      (show coreGraph hN P_hat T1_lift ≤ coreGraph hN P_hat T1_all from
        fun i j ⟨hne, p, hp, hd⟩ => ⟨hne, p, List.mem_cons_of_mem _ hp, hd⟩)
  have hT2_lift_conn : (coreGraph hN P_hat T2_lift).Connected :=
    hT2_conn.mono (hcore_lift T2_H)
  -- Characterize `E_act_hat = (univ \ C_hat) \ pathListInternals T1_all`: every vertex is `emb z`
  -- with `z ∈ EH \ {c_u, c_v}`!
  have hE_act_char : ∀ x ∈ (Finset.univ \ C_hat) \ pathListInternals T1_all,
      ∃ z : VH, x = emb z ∧ z ∈ EH ∧ z ≠ c_u ∧ z ≠ c_v := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxE, hxNotT1⟩
    have hxNotC : x ∉ C_hat := (Finset.mem_sdiff.mp hxE).2
    have hxNotComp : x ∉ p_comp.vertSet := fun hmem => by
      have hint : x ∈ p_comp.internalSet := by
        rw [← p_comp.vertSet_sdiff_C]; exact Finset.mem_sdiff.mpr ⟨hmem, hxNotC⟩
      exact hxNotT1 (Finset.mem_union_left _ hint)
    cases x with
    | none =>
      exact absurd (List.mem_toFinset.mpr (by simp [p_comp])) hxNotComp
    | some w =>
      have hwu : w ≠ u := by
        intro hwu
        have hmem : some w ∈ left := by rw [hwu, ← hleft_gl]; exact List.getLast_mem hleft_ne
        exact hxNotComp (List.mem_toFinset.mpr (by simp [p_comp, hmem]))
      have hwv : w ≠ v := by
        intro hwv
        have hmem : some w ∈ right := by rw [hwv, ← hright_hd]; exact List.head_mem hright_ne
        exact hxNotComp (List.mem_toFinset.mpr (by simp [p_comp, hmem]))
      have hw_not_uv : w ∉ ({u, v} : Finset V) := by simp [hwu, hwv]
      let z : VH := ⟨w, hw_not_uv⟩
      have hzE : z ∈ EH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzC =>
        hxNotC (by rw [show C_hat = CH.image emb from hC_hat]; exact Finset.mem_image_of_mem emb hzC)⟩
      have hz_ne_cu : z ≠ c_u := fun h => by
        have hmem : some w ∈ left := by rw [show some w = emb z from rfl, h]; exact hcu_in_left
        exact hxNotComp (List.mem_toFinset.mpr (List.mem_append_left _ hmem))
      have hz_ne_cv : z ≠ c_v := fun h => by
        have hmem : some w ∈ right := by rw [show some w = emb z from rfl, h]; exact hcv_in_right
        exact hxNotComp (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_cons_of_mem _ hmem)))
      exact ⟨z, rfl, hzE, hz_ne_cu, hz_ne_cv⟩
  let S_hat : Option V → Finset (Option V) := fun x =>
    match x with
    | none => ∅
    | some w =>
      if hw : w ∉ ({u, v} : Finset V) then
        if hzE : (⟨w, hw⟩ : VH) ∈ EH then (Q ⟨⟨w, hw⟩, hzE⟩ \ WH).image emb else ∅
      else ∅
  have hS_hat_eq : ∀ (z : VH) (hzE : z ∈ EH), S_hat (emb z) = (Q ⟨z, hzE⟩ \ WH).image emb := by
    rintro ⟨w, hw⟩ hzE
    dsimp only [S_hat, emb]
    rw [dif_pos hw, dif_pos hzE]
  have hp_comp_emb : ∀ z : VH, emb z ∈ p_comp.vertSet →
      z = c_u ∨ z = c_v ∨ (∃ h : c_u ∈ EH, z ∈ Q ⟨c_u, h⟩) ∨ (∃ h : c_v ∈ EH, z ∈ Q ⟨c_v, h⟩) := by
    intro z hz
    have hmem : emb z ∈ left ∨ emb z = none ∨ emb z ∈ right := by
      simpa [p_comp, CorePath.vertSet] using hz
    rcases hmem with hl | hnone | hr
    · cases hdu : du_opt with
      | none =>
        rw [hdu] at hleft_spec
        have h1 := hleft_spec.2 (emb z) hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact Or.inl (hemb_inj h)
        · exact absurd h (hemb_ne_u z)
      | some du =>
        rw [hdu] at hleft_spec
        obtain ⟨hcuE, hdu_mem, h1⟩ := hleft_spec
        have h2 := h1 (emb z) hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h | h | h
        · exact Or.inr (Or.inr (Or.inl ⟨hcuE, hemb_inj h ▸ (Finset.mem_sdiff.mp hdu_mem).1⟩))
        · exact Or.inl (hemb_inj h)
        · exact absurd h (hemb_ne_u z)
    · exact absurd hnone (hemb_ne_none z)
    · cases hdv : dv_opt with
      | none =>
        rw [hdv] at hright_spec
        have h1 := hright_spec.2 (emb z) hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h
        · exact absurd h (hemb_ne_v z)
        · exact Or.inr (Or.inl (hemb_inj h))
      | some dv =>
        rw [hdv] at hright_spec
        obtain ⟨hcvE, hdv_mem, h1⟩ := hright_spec
        have h2 := h1 (emb z) hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with h | h | h
        · exact absurd h (hemb_ne_v z)
        · exact Or.inr (Or.inl (hemb_inj h))
        · exact Or.inr (Or.inr (Or.inr ⟨hcvE, hemb_inj h ▸ (Finset.mem_sdiff.mp hdv_mem).1⟩))
  refine depth1_comb_and_absorb_hamiltonian hN hb P_hat hP_hat_disj hP_hat_ind D_hat hD_hat_pw hD_hat_cds
    T1_all T2_lift hT1_all_pw hT2_lift_pw hT12_all_disj hT1_all_conn hT2_lift_conn S_hat ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy
    obtain ⟨z, rfl, hzE, _, _⟩ := hE_act_char x hx
    rw [hS_hat_eq z hzE] at hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    rw [hC_hat]
    exact Finset.mem_image_of_mem emb (hQ_adj_C ⟨z, hzE⟩ q (Finset.mem_sdiff.mp hq).1).2
  · intro x hx
    obtain ⟨z, rfl, hzE, _, _⟩ := hE_act_char x hx
    rw [hS_hat_eq z hzE, Finset.card_image_of_injective _ hemb_inj]
    exact hQ_free ⟨z, hzE⟩
  · intro x hx y hy
    obtain ⟨z, rfl, hzE, _, _⟩ := hE_act_char x hx
    rw [hS_hat_eq z hzE] at hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    exact hemb_adj (hQ_adj_C ⟨z, hzE⟩ q (Finset.mem_sdiff.mp hq).1).1
  · intro x hx y hy hxy
    obtain ⟨z₁, rfl, hz₁E, _, _⟩ := hE_act_char x hx
    obtain ⟨z₂, rfl, hz₂E, _, _⟩ := hE_act_char y hy
    rw [hS_hat_eq z₁ hz₁E, hS_hat_eq z₂ hz₂E]
    have hne : (⟨z₁, hz₁E⟩ : {z : VH // z ∈ EH}) ≠ ⟨z₂, hz₂E⟩ :=
      fun h => hxy (congrArg emb (congrArg Subtype.val h))
    exact disjoint_image_of_inj_sf hemb_inj ((hQ_disj hne).mono Finset.sdiff_subset Finset.sdiff_subset)
  · intro x hx
    obtain ⟨z, rfl, hzE, hz_cu, hz_cv⟩ := hE_act_char x hx
    rw [hS_hat_eq z hzE, Finset.disjoint_left]
    intro y hyS hyW
    rcases Finset.mem_image.mp hyS with ⟨q, hq, rfl⟩
    rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqNotW⟩
    have hW_eq : pathListVerts (T1_all ++ T2_lift) = p_comp.vertSet ∪ WH.image emb := by
      rw [pathListVerts_append, pathListVerts_cons, Finset.union_assoc,
        hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union,
        ← pathListVerts_append T1_H T2_H]
    rw [hW_eq] at hyW
    rcases Finset.mem_union.mp hyW with hpc | hwh
    · rcases hp_comp_emb q hpc with rfl | rfl | ⟨hcuE, hqcu⟩ | ⟨hcvE, hqcv⟩
      · exact (hc_not_Q ⟨z, hzE⟩).1 hqQ
      · exact (hc_not_Q ⟨z, hzE⟩).2 hqQ
      · exact Finset.disjoint_left.mp
          (hQ_disj (fun h => hz_cu (congrArg Subtype.val h))) hqQ hqcu
      · exact Finset.disjoint_left.mp
          (hQ_disj (fun h => hz_cv (congrArg Subtype.val h))) hqQ hqcv
    · rcases Finset.mem_image.mp hwh with ⟨q', hq'W, hqq'⟩
      exact hqNotW (hemb_inj hqq' ▸ hq'W)
  · intro i
    let UQ : Finset VH := insert c_u (insert c_v (Finset.univ.biUnion Q))
    have hsub : (pathListVerts (T1_all ++ T2_lift) ∪
          ((Finset.univ \ C_hat) \ pathListInternals T1_all).biUnion S_hat) ∩
          Finset.univ.biUnion (D_hat i) ⊆
        ((Finset.univ : Finset (Fin (b + 1))).biUnion
          (fun r => (WH ∩ blk i r) ∪ (UQ ∩ blk i r))).image emb := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxU, hxD⟩
      rcases Finset.mem_biUnion.mp hxD with ⟨j, _, hxj⟩
      rcases Finset.mem_image.mp hxj with ⟨w, hwD, rfl⟩
      have hwBlk : w ∈ Finset.univ.biUnion (blk i) :=
        hD_sub_blk i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hwD⟩)
      rcases Finset.mem_biUnion.mp hwBlk with ⟨r, _, hwr⟩
      refine Finset.mem_image_of_mem emb (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
      rcases Finset.mem_union.mp hxU with hW | hS
      · have hW_eq : pathListVerts (T1_all ++ T2_lift) = p_comp.vertSet ∪ WH.image emb := by
          rw [pathListVerts_append, pathListVerts_cons, Finset.union_assoc,
            hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union,
            ← pathListVerts_append T1_H T2_H]
        rw [hW_eq] at hW
        rcases Finset.mem_union.mp hW with hpc | hwh
        · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hwr⟩)
          rcases hp_comp_emb w hpc with rfl | rfl | ⟨hcuE, hwq⟩ | ⟨hcvE, hwq⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨⟨c_u, hcuE⟩, Finset.mem_univ _, hwq⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨⟨c_v, hcvE⟩, Finset.mem_univ _, hwq⟩))
        · rcases Finset.mem_image.mp hwh with ⟨w', hw'W, hww'⟩
          exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hemb_inj hww' ▸ hw'W, hwr⟩)
      · rcases Finset.mem_biUnion.mp hS with ⟨y, hyAct, hxyS⟩
        obtain ⟨z, rfl, hzE, _, _⟩ := hE_act_char y hyAct
        rw [hS_hat_eq z hzE] at hxyS
        rcases Finset.mem_image.mp hxyS with ⟨q, hq, hqw⟩
        have hwQ : w ∈ Q ⟨z, hzE⟩ := hemb_inj hqw ▸ (Finset.mem_sdiff.mp hq).1
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨⟨z, hzE⟩, Finset.mem_univ _, hwQ⟩)), hwr⟩)
    calc ((pathListVerts (T1_all ++ T2_lift) ∪
            ((Finset.univ \ C_hat) \ pathListInternals T1_all).biUnion S_hat) ∩
            Finset.univ.biUnion (D_hat i)).card
        ≤ (((Finset.univ : Finset (Fin (b + 1))).biUnion
            (fun r => (WH ∩ blk i r) ∪ (UQ ∩ blk i r))).image emb).card := Finset.card_le_card hsub
      _ = ((Finset.univ : Finset (Fin (b + 1))).biUnion
            (fun r => (WH ∩ blk i r) ∪ (UQ ∩ blk i r))).card :=
          Finset.card_image_of_injective _ hemb_inj
      _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r) ∪ (UQ ∩ blk i r)).card := Finset.card_biUnion_le
      _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r).card + (UQ ∩ blk i r).card) :=
          Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
      _ ≤ ∑ _r : Fin (b + 1), (1 + 1) :=
          Finset.sum_le_sum fun r _ => Nat.add_le_add (hT12_blk i r) (hQ_blk i r)
      _ = 2 * b + 2 := by simp; ring

/-- Deleting a set `R` of at most `r` vertices from an `m`-connected induced subgraph preserves
`(m - r)`-connectivity. -/
private lemma isKConnected_induce_delete_le {G : SimpleGraph V} {U R : Finset V} {m r : ℕ}
    (hconn : IsKConnected (G.induce (U : Set V)) m) (hR : R.card ≤ r) (hrm : r ≤ m) :
    IsKConnected ((deleteVerts G R).induce
      ((Finset.univ.filter (fun z : {v : V // v ∉ R} => z.1 ∈ U) : Finset _) : Set _)) (m - r) := by
  classical
  let VR := {v : V // v ∉ R}
  let H : SimpleGraph VR := deleteVerts G R
  let U' : Finset VR := Finset.univ.filter (fun z : VR => z.1 ∈ U)
  have hU'_card : U'.card = (U \ R).card := by
    refine Finset.card_bij (fun z _ => z.1) (fun z hz => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp hz).2, z.2⟩) (fun _ _ _ _ h => Subtype.ext h) ?_
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvU, hvR⟩
    exact ⟨⟨v, hvR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩, rfl⟩
  have hUcard : m < U.card := by simpa using hconn.1
  have hUR_le : (U ∩ R).card ≤ r := le_trans (Finset.card_le_card Finset.inter_subset_right) hR
  have hU'_gt : m - r < Fintype.card (U' : Set VR) := by
    have hsplit := Finset.card_sdiff_add_card_inter U R
    have hcard_eq : Fintype.card (U' : Set VR) = U'.card := by
      simp only [Finset.coe_sort_coe, Fintype.card_coe]
    omega
  refine ⟨hU'_gt, fun S hS => ?_⟩
  change (deleteVerts (H.induce (U' : Set VR)) S).Connected
  have hmemU : ∀ x : ↥(U' : Set VR), x.1.1 ∈ U := fun x =>
    (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
  let S_U : Finset (U : Set V) :=
    S.image (fun x => ⟨x.1.1, hmemU x⟩) ∪
      Finset.univ.filter (fun x : (U : Set V) => x.1 ∈ R)
  have hSU_lt : S_U.card < m := by
    have h1 : (S.image (fun x : ↥(U' : Set VR) => (⟨x.1.1, hmemU x⟩ : (U : Set V)))).card ≤ S.card :=
      Finset.card_image_le
    have h2 : (Finset.univ.filter (fun x : (U : Set V) => x.1 ∈ R)).card ≤ r := by
      have hsub : (Finset.univ.filter (fun x : (U : Set V) => x.1 ∈ R)).image Subtype.val ⊆ U ∩ R := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        exact Finset.mem_inter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact le_trans (Finset.card_le_card hsub) hUR_le
    have h3 := Finset.card_union_le
      (S.image (fun x : ↥(U' : Set VR) => (⟨x.1.1, hmemU x⟩ : (U : Set V))))
      (Finset.univ.filter (fun x : (U : Set V) => x.1 ∈ R))
    dsimp only [S_U]; omega
  have hconnU : (deleteVerts (G.induce (U : Set V)) S_U).Connected := hconn.2 S_U hSU_lt
  let e : {x : ↥(U' : Set VR) // x ∉ S} ≃ {y : (U : Set V) // y ∉ S_U} :=
    { toFun := fun x => ⟨⟨x.1.1.1, hmemU x.1⟩, fun hm => by
        rcases Finset.mem_union.mp hm with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x', hx', heq⟩
          have hval : x'.1.1 = x.1.1.1 := congrArg (fun z => z.1) heq
          exact x.2 (Subtype.ext (Subtype.ext hval) ▸ hx')
        · exact x.1.1.2 (Finset.mem_filter.mp h2).2⟩
      invFun := fun y =>
        have hyR : y.1.1 ∉ R := fun h => y.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hyU' : (⟨y.1.1, hyR⟩ : VR) ∈ U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.2⟩
        ⟨⟨⟨y.1.1, hyR⟩, hyU'⟩, fun hS' => y.2 (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨⟨y.1.1, hyR⟩, hyU'⟩, hS', rfl⟩))⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  let iso : deleteVerts (H.induce (U' : Set VR)) S ≃g deleteVerts (G.induce (U : Set V)) S_U :=
    { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
  exact iso.connected_iff.mpr hconnU

/-- **Shared Core-Only Pool Routing Engine (Hamilton-Connectedness):**
Given a `(τ + 1)`-tough graph `G` of order at least `3` with `N ≥ 1` disjoint `m`-connected
`α ≤ b` cores `P` whose exterior `E = V \ C` has `Δ(G[E]) ≤ w - 1`, if
`8 M_5 A(b) + 2 ≤ m`, `m ≤ τ`, and `(20 A(b) + 1) w ≤ τ`, then `G` is Hamilton-connected. -/
theorem coreOnly_pools_hamiltonConnected
    {G : SimpleGraph V} [DecidableRel G.Adj] {b c_conn d_conn m w N : ℕ} {τ : ℝ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hcard : 3 ≤ Fintype.card V)
    (hPack : TConnectorPacker c_conn d_conn)
    (htough : IsTough G (τ + 1))
    (hm_ge : 8 * M5Join c_conn d_conn * AStar b + 2 ≤ m)
    (hmτ : (m : ℝ) ≤ τ)
    (hτw : (((20 * AStar b + 1) * w : ℕ) : ℝ) ≤ τ)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (hP_conn : ∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) m)
    (hE_deg : ∀ x : ↥((Finset.univ \ coreUnion P : Finset V) : Set V),
      (G.induce ((Finset.univ \ coreUnion P : Finset V) : Set V)).degree x < w) :
    IsHamiltonConnected G := by
  classical
  intro u v huv
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonConnected_of_complete hcomp hcard u v huv
  · push Not at hcomp
    have hdegG : ∀ x : V, 2 * (τ + 1) ≤ (G.degree x : ℝ) := fun x =>
      htough.minDegree_ge hcomp x
    let R : Finset V := {u, v}
    have hR_card : R.card = 2 := Finset.card_pair huv
    have htoughH : IsTough (deleteVerts G R) τ := by
      have hdel := htough.of_deleteVerts R
      rw [hR_card] at hdel
      exact hdel.mono (by norm_num)
    let VH := {z : V // z ∉ R}
    let H : SimpleGraph VH := deleteVerts G R
    have hdegH : ∀ x : VH, 2 * τ ≤ (H.degree x : ℝ) := by
      intro x
      have h1 : G.neighborFinset x.1 ⊆ (H.neighborFinset x).image Subtype.val ∪ R := by
        intro y hy
        by_cases hyR : y ∈ R
        · exact Finset.mem_union_right _ hyR
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨y, hyR⟩, ?_, rfl⟩)
          exact (H.mem_neighborFinset x ⟨y, hyR⟩).mpr ((G.mem_neighborFinset x.1 y).mp hy)
      have hcard_le : G.degree x.1 ≤ H.degree x + 2 := by
        rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x.1).card
            ≤ ((H.neighborFinset x).image Subtype.val ∪ R).card := Finset.card_le_card h1
          _ ≤ ((H.neighborFinset x).image Subtype.val).card + R.card := Finset.card_union_le _ _
          _ = (H.neighborFinset x).card + 2 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, hR_card]
      have hG := hdegG x.1
      have hcard_R : (G.degree x.1 : ℝ) ≤ (H.degree x : ℝ) + 2 := by exact_mod_cast hcard_le
      linarith
    have hnbr_R : ∀ w₀ ∈ R, 2 * AStar b ≤ (Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).card := by
      intro w₀ hw₀
      have hsub : G.neighborFinset w₀ ⊆
          (Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).image Subtype.val ∪ (R.erase w₀) := by
        intro y hy
        by_cases hyR : y ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun heq => G.loopless.irrefl w₀ (heq ▸ (G.mem_neighborFinset w₀ y).mp hy), hyR⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset w₀ y).mp hy⟩, rfl⟩)
      have hle : G.degree w₀ ≤ (Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).card + 1 := by
        rw [← G.card_neighborFinset_eq_degree]
        calc (G.neighborFinset w₀).card
            ≤ ((Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).image Subtype.val ∪ R.erase w₀).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).image Subtype.val).card + (R.erase w₀).card :=
              Finset.card_union_le _ _
          _ = (Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).card + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hw₀, hR_card]
      have h2A : (2 * AStar b : ℝ) ≤ 2 * (τ + 1) - 1 := by
        have hM := M5Join_ge (d_conn := d_conn) hc
        have hA := AStar_pos hb
        have hnat : 2 * AStar b ≤ 2 * m := by nlinarith
        have hR' : (2 * AStar b : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
        linarith
      have hdegR := hdegG w₀
      have hleR : (G.degree w₀ : ℝ) ≤ ((Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).card : ℝ) + 1 := by
        exact_mod_cast hle
      have : (2 * AStar b : ℝ) ≤ ((Finset.univ.filter (fun x : VH => G.Adj w₀ x.1)).card : ℝ) := by linarith
      exact_mod_cast this
    let P' : Fin N → Finset VH := fun i => Finset.univ.filter (fun z : VH => z.1 ∈ P i)
    have hP'_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P' i) (P' j) := fun i j hij => by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact Finset.disjoint_left.mp (hP_disj i j hij) (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2
    have hP'_ind : ∀ i : Fin N, IndepNumLe (H.induce (P' i : Set VH)) b := fun i s hs => by
      let f : ↥(P' i : Set VH) → ↥(P i : Set V) := fun z => ⟨z.1.1, (Finset.mem_filter.mp (Finset.mem_coe.mp z.2)).2⟩
      have hfinj : Function.Injective f := fun a b' h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
      have hs'ind : (G.induce (P i : Set V)).IsIndepSet ((s.image f : Finset _) : Set _) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') (fun h => hxy (congrArg f h)) hadj
      have hle := hP_ind i (s.image f) hs'ind
      rwa [Finset.card_image_of_injective _ hfinj] at hle
    have hP'_conn : ∀ i : Fin N, IsKConnected (H.induce (P' i : Set VH)) (m - 2) := fun i =>
      isKConnected_induce_delete_le (hP_conn i) (le_of_eq hR_card) (by omega)
    have hE'_deg : ∀ x : ↥((Finset.univ \ coreUnion P' : Finset VH) : Set VH),
        (H.induce ((Finset.univ \ coreUnion P' : Finset VH) : Set VH)).degree x < w := by
      intro x
      have hxE : x.1.1 ∈ Finset.univ \ coreUnion P := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxC => (Finset.mem_sdiff.mp x.2).2 ?_⟩
        rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩⟩
      let xG : ↥((Finset.univ \ coreUnion P : Finset V) : Set V) := ⟨x.1.1, hxE⟩
      let f : ↥((Finset.univ \ coreUnion P' : Finset VH) : Set VH) →
          ↥((Finset.univ \ coreUnion P : Finset V) : Set V) := fun y =>
        ⟨y.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyC => (Finset.mem_sdiff.mp y.2).2 (by
          rcases Finset.mem_biUnion.mp hyC with ⟨i, _, hyi⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩⟩)⟩⟩
      have hfinj : Function.Injective f := fun a b' h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
      have hsub : ((H.induce ((Finset.univ \ coreUnion P' : Finset VH) : Set VH)).neighborFinset x).image f ⊆
          (G.induce ((Finset.univ \ coreUnion P : Finset V) : Set V)).neighborFinset xG := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        exact ((G.induce _).mem_neighborFinset xG (f z)).mpr
          (((H.induce _).mem_neighborFinset x z).mp hz)
      have hle : (H.induce ((Finset.univ \ coreUnion P' : Finset VH) : Set VH)).degree x ≤
          (G.induce ((Finset.univ \ coreUnion P : Finset V) : Set V)).degree xG := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ hfinj]
        exact Finset.card_le_card hsub
      exact lt_of_le_of_lt hle (hE_deg xG)
    have hm2_τ : ((m - 2 : ℕ) : ℝ) ≤ τ := le_trans (by exact_mod_cast (Nat.sub_le m 2)) hmτ
    exact coreOnly_pools_hamiltonConnected_pair huv hc hb hw hN hPack htoughH hdegH
      (hnbr_R u (Finset.mem_insert_self u {v}))
      (hnbr_R v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))
      (by omega) hm2_τ hτw P' hP'_disj hP'_ind hP'_conn hE'_deg

end CoreOnlyEngine

/-!
## Section 4: `K_{1,b+1}`-Free + `h`-Modulator & Kaiser–Vrána Hypergraph Line Graphs
-/

section StarFreeModulator

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Six-line Hall picker: if every demand `k : I` has at least `|I|` available choices in `avail k`,
there is an injective selection `f : I → W` with `f k ∈ avail k`. -/
private lemma exists_injective_of_card_ge {I W : Type*} [Fintype I] [DecidableEq I] [DecidableEq W]
    (avail : I → Finset W) (hcard : ∀ k : I, Fintype.card I ≤ (avail k).card) :
    ∃ f : I → W, Function.Injective f ∧ ∀ k : I, f k ∈ avail k := by
  refine (Finset.all_card_le_biUnion_card_iff_exists_injective avail).mp fun S => ?_
  by_cases hS : S.Nonempty
  · obtain ⟨k, hk⟩ := hS
    calc S.card ≤ Fintype.card I := Finset.card_le_univ S
      _ ≤ (avail k).card := hcard k
      _ ≤ (S.biUnion avail).card := Finset.card_le_card (Finset.subset_biUnion_of_mem avail hk)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Shared preparation inside `H = G - Z'` for Theorem 1 (both Hamiltonicity and
Hamilton-connectedness): packs `N ≥ 1` disjoint `mStar`-connected `α ≤ b` cores inside `V(H) \ D`,
extracts block reserves, Hall `18`-element core pools `Q` on `L = V(H) \ C` (including `D`), and
two vertex-disjoint core-spanning path families `T1_H, T2_H` routed completely inside `H - D`
(hence disjoint from `D`) leaving `≥ 2` free core children in `Q x` for every `x ∈ L`. -/
private theorem starFree_modulator_prep {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {c_conn d_conn b h : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hW_ne : Nonempty W)
    (hsfH : IsStarFree H (b + 1))
    (htoughH : IsTough H (tStar c_conn d_conn b h : ℝ))
    (hdegH : ∀ x : W, 2 * (tStar c_conn d_conn b h : ℝ) ≤ (H.degree x : ℝ))
    (D : Finset W) (hD_card : D.card ≤ 2 * h + 2) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (P : Fin N → Finset W)
      (D_cds : Fin N → Fin (sStar b) → Finset W)
      (blk : Fin N → Fin (b + 1) → Finset W)
      (T1_H T2_H : List (CorePath H (Finset.univ.biUnion P)))
      (Q : {x : W // x ∈ Finset.univ \ Finset.univ.biUnion P} → Finset W),
      (∀ i : Fin N, Disjoint (P i) D) ∧
      (∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, IndepNumLe (H.induce (P i : Set W)) b) ∧
      (∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_cds i j₁) (D_cds i j₂))) ∧
      (∀ i : Fin N, ∀ j : Fin (sStar b), IsCoreCDS H (P i) (D_cds i j)) ∧
      (∀ i : Fin N, Finset.univ.biUnion (D_cds i) ⊆ Finset.univ.biUnion (blk i)) ∧
      T1_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1_H) (pathListVerts T2_H) ∧
      (∀ hN : 1 ≤ N, (coreGraph hN P T1_H).Connected ∧ (coreGraph hN P T2_H).Connected) ∧
      Disjoint (pathListVerts (T1_H ++ T2_H)) D ∧
      (∀ x, ∀ y ∈ Q x, H.Adj x.1 y ∧ y ∈ Finset.univ.biUnion P) ∧
      Pairwise (fun x₁ x₂ => Disjoint (Q x₁) (Q x₂)) ∧
      (∀ x, 2 ≤ (Q x \ pathListVerts (T1_H ++ T2_H)).card) ∧
      (∀ i r, (pathListVerts (T1_H ++ T2_H) ∩ blk i r).card ≤ 1) ∧
      (∀ i r, ((Finset.univ.biUnion Q) ∩ blk i r).card ≤ 1) := by
  classical
  set m := mStar c_conn d_conn b
  set w := wStar c_conn d_conn b
  set W₀ := WStar c_conn d_conn b h
  set t := tStar c_conn d_conn b h
  have hm_pos : 1 ≤ m := mStar_pos hc hb
  have hw_pos : 1 ≤ w := wStar_pos hc hb
  have hW_pos : 1 ≤ W₀ := by unfold W₀ WStar; omega
  have hm5A : 5 * AStar b ≤ m := five_AStar_le_mStar hc
  -- Step 1: Maximal core packing inside `S = univ \ D`.
  obtain ⟨N, P, hP_subS, hP_disj, hP_ind, hP_conn, hE₀_deg⟩ :=
    starFree_maximal_core_packing hb hm_pos hsfH (Finset.univ \ D)
  let C : Finset W := Finset.univ.biUnion P
  let E₀ : Finset W := (Finset.univ \ D) \ C
  let L : Finset W := Finset.univ \ C
  have hP_disjD : ∀ i : Fin N, Disjoint (P i) D := fun i =>
    Finset.sdiff_disjoint.mono_left (hP_subS i)
  have hL_eq : L = E₀ ∪ D := by
    ext x
    simp only [L, E₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hxD : x ∈ D
    · simp only [hxD, not_true_eq_false, false_and, false_or, iff_true]
      intro hxC
      rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (hP_disjD i) hxi hxD
    · simp [hxD]
  have hL_deg : ∀ x : (L : Set W), (H.induce (L : Set W)).degree x < W₀ := by
    intro x
    have hsub : ((H.induce (L : Set W)).neighborFinset x).image Subtype.val ⊆
        (H.neighborFinset x.1 ∩ E₀) ∪ (H.neighborFinset x.1 ∩ D) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      have hadj : z.1 ∈ H.neighborFinset x.1 :=
        (H.mem_neighborFinset x.1 z.1).mpr (((H.induce (L : Set W)).mem_neighborFinset x z).mp hz)
      have hzL : z.1 ∈ E₀ ∪ D := by rw [← hL_eq]; exact z.2
      rcases Finset.mem_union.mp hzL with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hadj, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hadj, h2⟩)
    have hdeg_le : (H.induce (L : Set W)).degree x ≤
        (H.neighborFinset x.1 ∩ E₀).card + (H.neighborFinset x.1 ∩ D).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hcl : ((insert x.1 (H.neighborFinset x.1)) ∩ E₀).card < w := hE₀_deg x.1
    by_cases hxD : x.1 ∈ D
    · have h1 : (H.neighborFinset x.1 ∩ E₀).card ≤ w - 1 := by
        have hle := Finset.card_le_card
          (show H.neighborFinset x.1 ∩ E₀ ⊆ insert x.1 (H.neighborFinset x.1) ∩ E₀ from
            Finset.inter_subset_inter_right (Finset.subset_insert x.1 _))
        omega
      have h2 : (H.neighborFinset x.1 ∩ D).card ≤ D.card - 1 := by
        have hsubD : H.neighborFinset x.1 ∩ D ⊆ D.erase x.1 := by
          intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyn, hyD⟩
          exact Finset.mem_erase.mpr ⟨fun heq => H.loopless.irrefl x.1
            (heq ▸ (H.mem_neighborFinset x.1 y).mp hyn), hyD⟩
        exact le_trans (Finset.card_le_card hsubD) (by rw [Finset.card_erase_of_mem hxD])
      have hW_eq : W₀ = w + 2 * h + 2 := rfl
      omega
    · have hxE₀ : x.1 ∈ E₀ := by
        rcases Finset.mem_union.mp (by rw [← hL_eq]; exact x.2) with h1 | h2
        · exact h1
        · exact absurd h2 hxD
      have h1 : (H.neighborFinset x.1 ∩ E₀).card + 1 ≤ w - 1 := by
        have hins : insert x.1 (H.neighborFinset x.1 ∩ E₀) = insert x.1 (H.neighborFinset x.1) ∩ E₀ := by
          ext y; simp only [Finset.mem_insert, Finset.mem_inter]
          exact ⟨by rintro (rfl | ⟨h1, h2⟩); exact ⟨Or.inl rfl, hxE₀⟩; exact ⟨Or.inr h1, h2⟩,
            by rintro ⟨rfl | h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2⟩⟩
        have hxnot : x.1 ∉ H.neighborFinset x.1 ∩ E₀ := fun hm =>
          H.loopless.irrefl x.1 ((H.mem_neighborFinset x.1 x.1).mp (Finset.mem_inter.mp hm).1)
        rw [← Finset.card_insert_of_notMem hxnot, hins]
        omega
      have h2 : (H.neighborFinset x.1 ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
      have hW_eq : W₀ = w + 2 * h + 2 := rfl
      omega
  -- `N ≥ 1`: if `N = 0`, then `L = univ`, contradicting `δ(H) ≥ 2 * tStar > WStar`.
  have hN : 1 ≤ N := by
    by_contra hN0
    have hNeq : N = 0 := by omega
    obtain ⟨x₀⟩ := hW_ne
    have hCemp : C = ∅ := by
      ext y; simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_exists]
      intro i; exact absurd i.2 (by omega)
    have hLuniv : L = Finset.univ := by simp [L, hCemp]
    have hx₀L : x₀ ∈ L := by rw [hLuniv]; exact Finset.mem_univ x₀
    have hdeg_eq : H.degree x₀ = (H.induce (L : Set W)).degree ⟨x₀, hx₀L⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y hy => ⟨y, by rw [hLuniv]; exact Finset.mem_univ y⟩)
        (fun y hy => ((H.induce (L : Set W)).mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy))
        (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      intro z hz
      exact ⟨z.1, (H.mem_neighborFinset _ _).mpr (((H.induce (L : Set W)).mem_neighborFinset _ _).mp hz), rfl⟩
    have hlt := hL_deg ⟨x₀, hx₀L⟩
    rw [← hdeg_eq] at hlt
    have hge := hdegH x₀
    have hApos := AStar_pos hb
    have hWlt : W₀ < 2 * t := by
      have ht_eq : t = (18 * AStar b + 1) * W₀ := rfl
      nlinarith
    have hltR : (H.degree x₀ : ℝ) < (W₀ : ℝ) := by exact_mod_cast hlt
    have hWltR : (W₀ : ℝ) < 2 * (t : ℝ) := by exact_mod_cast hWlt
    linarith
  -- Step 2: Block reserves inside each core `P i`.
  have hres : ∀ i : Fin N,
      ∃ (D_c : Fin (sStar b) → Finset W) (blk : Fin (b + 1) → Finset W),
        Pairwise (fun j₁ j₂ => Disjoint (D_c j₁) (D_c j₂)) ∧
        (∀ j : Fin (sStar b), IsCoreCDS H (P i) (D_c j)) ∧
        (∀ r : Fin (b + 1), blk r ⊆ P i) ∧
        Pairwise (fun r₁ r₂ => Disjoint (blk r₁) (blk r₂)) ∧
        Finset.univ.biUnion D_c ⊆ Finset.univ.biUnion blk ∧
        ∀ r : Fin (b + 1), (blk r).card ≤ AStar b := by
    intro i
    obtain ⟨D', blk', hD'pw, hD'cds, hblk'pw, hsub', hcard'⟩ :=
      exists_block_partitioned_cds hb (hP_conn i) (hP_ind i) hm5A
    let D_c : Fin (sStar b) → Finset W := fun j => (D' j).image Subtype.val
    let blk : Fin (b + 1) → Finset W := fun r => (blk' r).image Subtype.val
    refine ⟨D_c, blk, fun j₁ j₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hD'pw h),
      fun j => isCoreCDS_of_isConnectedDominatingSet (hD'cds j),
      fun r z hz => by rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩; exact x.2,
      fun r₁ r₂ h => disjoint_image_of_inj_sf Subtype.val_injective (hblk'pw h), ?_, fun r => by
        rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hcard' r⟩
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
    rcases Finset.mem_image.mp hzj with ⟨x, hx, rfl⟩
    rcases Finset.mem_biUnion.mp (hsub' (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩)) with ⟨r, _, hxr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_image_of_mem Subtype.val hxr⟩
  choose D_cds blk hD_pw hD_cds hblk_sub hblk_pw hD_sub_blk hblk_card using hres
  -- Step 3: `W₀`-colorability of `H[L]` and Hall `18`-element core pools `Q` on `L`.
  have hL_col : (H.induce (L : Set W)).Colorable W₀ := colorable_of_maxDegree_lt hW_pos hL_deg
  have hexp : ∀ X : Finset W, X ⊆ L → X.Nonempty →
      18 * AStar b * X.card ≤ (X.biUnion (fun x => H.neighborFinset x) ∩ C).card := by
    intro X hXL hXne
    let Xsub : Finset (L : Set W) := X.attach.image (fun x => ⟨x.1, hXL x.2⟩)
    have hXsub_card : Xsub.card = X.card := by
      dsimp only [Xsub]
      rw [Finset.card_image_of_injective _ (fun a b' h => Subtype.ext (congrArg (fun z => z.1) h)),
        Finset.card_attach]
    have hXsub_ne : Xsub.Nonempty := by rw [← Finset.card_pos, hXsub_card]; exact Finset.card_pos.mpr hXne
    obtain ⟨Isub, hIsub_X, hIsub_ne, hIsub_ind, hXI⟩ := exists_indep_subset_of_colorable hL_col hXsub_ne
    let I : Finset W := Isub.image Subtype.val
    have hI_card : I.card = Isub.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hI_sub_X : I ⊆ X := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp (hIsub_X hy) with ⟨x, _, hxy⟩
      exact (congrArg Subtype.val hxy) ▸ x.2
    have hI_ind : H.IsIndepSet (I : Set W) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      exact hIsub_ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb')
        (fun h => hxy (congrArg Subtype.val h))
    have hNI_ge : (t : ℝ) * (I.card : ℝ) ≤ ((I.biUnion (fun x => H.neighborFinset x)).card : ℝ) := by
      by_cases hI1 : I.card = 1
      · obtain ⟨x, hxI⟩ := Finset.card_eq_one.mp hI1
        rw [hxI, Finset.singleton_biUnion, H.card_neighborFinset_eq_degree]
        simp only [Finset.card_singleton, Nat.cast_one]
        have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
        linarith [hdegH x]
      · have hIpos : 0 < I.card := Finset.card_pos.mpr (hIsub_ne.image Subtype.val)
        have hI2 : 1 < I.card := by omega
        obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp hI2
        have hncH : ∃ a b' : W, a ≠ b' ∧ ¬ H.Adj a b' :=
          ⟨a, b', hab, hI_ind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hab⟩
        exact htoughH.card_neighbor_indep_ge (Nat.cast_nonneg t) hncH (hIsub_ne.image Subtype.val) hI_ind
    have hNI_L : (I.biUnion (fun x => H.neighborFinset x) ∩ L).card ≤ (W₀ - 1) * I.card := by
      have hsub : I.biUnion (fun x => H.neighborFinset x) ∩ L ⊆
          Isub.biUnion (fun x => ((H.induce (L : Set W)).neighborFinset x).image Subtype.val) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzN, hzL⟩
        rcases Finset.mem_biUnion.mp hzN with ⟨x₀, hx₀I, hx₀z⟩
        rcases Finset.mem_image.mp hx₀I with ⟨x, hxIsub, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨x, hxIsub, Finset.mem_image.mpr ⟨⟨z, hzL⟩, ?_, rfl⟩⟩
        exact ((H.induce (L : Set W)).mem_neighborFinset x ⟨z, hzL⟩).mpr ((H.mem_neighborFinset x.1 z).mp hx₀z)
      calc (I.biUnion (fun x => H.neighborFinset x) ∩ L).card
          ≤ (Isub.biUnion (fun x => ((H.induce (L : Set W)).neighborFinset x).image Subtype.val)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ Isub, (((H.induce (L : Set W)).neighborFinset x).image Subtype.val).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ Isub, (W₀ - 1) := Finset.sum_le_sum fun x _ => by
            rw [Finset.card_image_of_injective _ Subtype.val_injective,
              (H.induce (L : Set W)).card_neighborFinset_eq_degree]
            have hdeg := hL_deg x; omega
        _ = (W₀ - 1) * I.card := by rw [Finset.sum_const, smul_eq_mul, hI_card, mul_comm]
    have hsplit : (I.biUnion (fun x => H.neighborFinset x)).card =
        (I.biUnion (fun x => H.neighborFinset x) ∩ C).card +
        (I.biUnion (fun x => H.neighborFinset x) ∩ L).card := by
      have hdisj : Disjoint (I.biUnion (fun x => H.neighborFinset x) ∩ C)
          (I.biUnion (fun x => H.neighborFinset x) ∩ L) :=
        Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter, L, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      by_cases hzC : z ∈ C <;> simp [hzC]
    have hIC_le := Finset.card_le_card (show I.biUnion (fun x => H.neighborFinset x) ∩ C ⊆
        X.biUnion (fun x => H.neighborFinset x) ∩ C from fun z hz => by
      rcases Finset.mem_inter.mp hz with ⟨h1, h2⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨x, hx, hxz⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hI_sub_X hx, hxz⟩, h2⟩)
    have hNI_R : ((I.biUnion (fun x => H.neighborFinset x)).card : ℝ) =
        ((I.biUnion (fun x => H.neighborFinset x) ∩ C).card : ℝ) +
        ((I.biUnion (fun x => H.neighborFinset x) ∩ L).card : ℝ) := by exact_mod_cast hsplit
    have hNI_L_R : ((I.biUnion (fun x => H.neighborFinset x) ∩ L).card : ℝ) ≤
        ((W₀ : ℝ) - 1) * (I.card : ℝ) := by
      have hcast : (((W₀ - 1) * I.card : ℕ) : ℝ) = ((W₀ : ℝ) - 1) * (I.card : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hW_pos, Nat.cast_one]
      rw [← hcast]; exact_mod_cast hNI_L
    have hXI_R : (X.card : ℝ) ≤ (W₀ : ℝ) * (I.card : ℝ) := by
      rw [← hXsub_card, hI_card]; exact_mod_cast hXI
    have ht_eq : (t : ℝ) = (18 * (AStar b : ℝ) + 1) * (W₀ : ℝ) := by
      have : t = (18 * AStar b + 1) * W₀ := rfl
      rw [this]; push_cast; ring
    have hI0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
    have hIC_R : (18 * (AStar b : ℝ)) * (X.card : ℝ) ≤
        ((X.biUnion (fun x => H.neighborFinset x) ∩ C).card : ℝ) := by
      have h1 : (18 * (AStar b : ℝ) * (W₀ : ℝ)) * (I.card : ℝ) ≤
          ((I.biUnion (fun x => H.neighborFinset x) ∩ C).card : ℝ) := by nlinarith
      have h2 : (18 * (AStar b : ℝ)) * (X.card : ℝ) ≤
          (18 * (AStar b : ℝ) * (W₀ : ℝ)) * (I.card : ℝ) := by
        have h18A0 : (0 : ℝ) ≤ 18 * (AStar b : ℝ) := by positivity
        nlinarith
      have h3 : ((I.biUnion (fun x => H.neighborFinset x) ∩ C).card : ℝ) ≤
          ((X.biUnion (fun x => H.neighborFinset x) ∩ C).card : ℝ) := by exact_mod_cast hIC_le
      linarith
    exact_mod_cast hIC_R
  obtain ⟨Q, hQ_card, hQ_adj_C, hQ_disj, hQ_blk⟩ :=
    exists_block_hall_pools (D_pool := 18) hb P hP_disj blk hblk_sub hblk_pw hblk_card L hexp
  -- Step 4: Route 2 core-spanning trees `T1_H, T2_H` completely inside `H₀ = deleteVerts H D`,
  -- leaving `≥ 2` free children in `Q x` for every `x ∈ L`.
  have htwo_trees : ∃ T1_H T2_H : List (CorePath H C),
      T1_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1_H) (pathListVerts T2_H) ∧
      (coreGraph hN P T1_H).Connected ∧
      (coreGraph hN P T2_H).Connected ∧
      Disjoint (pathListVerts (T1_H ++ T2_H)) D ∧
      (∀ x : {x : W // x ∈ L}, 2 ≤ (Q x \ pathListVerts (T1_H ++ T2_H)).card) ∧
      ∀ i r, (pathListVerts (T1_H ++ T2_H) ∩ blk i r).card ≤ 1 := by
    by_cases hN1 : N = 1
    · have hconn_empty : (coreGraph (G := H) hN P []).Connected := by
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        refine SimpleGraph.Connected.mk fun i j => ?_
        have hij : i = j := by ext; omega
        rw [hij]
      refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp, hconn_empty, hconn_empty,
        by simp, fun x => by simp [hQ_card x], fun _ _ => by simp⟩
    · have hN2 : 2 ≤ N := by omega
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      let WD := {z : W // z ∉ D}
      let H₀ : SimpleGraph WD := deleteVerts H D
      have htough₀ : IsTough H₀ (m : ℝ) := by
        have hdel := htoughH.of_deleteVerts D
        have hle : (m : ℝ) ≤ (t : ℝ) - (D.card : ℝ) / 2 := by
          have hD_R : (D.card : ℝ) ≤ 2 * (h : ℝ) + 2 := by exact_mod_cast hD_card
          have hA18 := AStar_ge hb
          have h1 : m + (h + 1) ≤ t := by
            have ht_eq : t = (18 * AStar b + 1) * (2 * b * m + 2 * h + 2) := rfl
            have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
            nlinarith
          have h1R : (m : ℝ) + ((h : ℝ) + 1) ≤ (t : ℝ) := by exact_mod_cast h1
          linarith
        exact hdel.mono hle
      let P₀ : Fin N → Finset WD := fun i => Finset.univ.filter (fun z : WD => z.1 ∈ P i)
      let blk₀ : Fin N → Fin (b + 1) → Finset WD := fun i r => Finset.univ.filter (fun z : WD => z.1 ∈ blk i r)
      have hP₀_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P₀ i) (P₀ j) := fun i j hij => by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact Finset.disjoint_left.mp (hP_disj hij) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hP₀_card : ∀ i : Fin N, m ≤ (P₀ i).card := fun i => by
        have heq : (P₀ i).card = (P i).card := by
          refine Finset.card_bij (fun z _ => z.1) (fun z hz => (Finset.mem_filter.mp hz).2)
            (fun _ _ _ _ h => Subtype.ext h) ?_
          intro z hz
          have hzD : z ∉ D := Finset.disjoint_left.mp (hP_disjD i) hz
          exact ⟨⟨z, hzD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, rfl⟩
        rw [heq]
        have hlt := (hP_conn i).1
        simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt; omega
      have hblk₀_sub : ∀ i r, blk₀ i r ⊆ P₀ i := fun i r z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk_sub i r (Finset.mem_filter.mp hz).2⟩
      have hblk₀_pw : ∀ i, Pairwise (fun r₁ r₂ => Disjoint (blk₀ i r₁) (blk₀ i r₂)) := by
        intro i r₁ r₂ hne
        rw [Finset.disjoint_left]; intro z h1 h2
        exact Finset.disjoint_left.mp (hblk_pw i hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hblk₀_card : ∀ i r, (blk₀ i r).card ≤ AStar b := fun i r => by
        have hsub : (blk₀ i r).image Subtype.val ⊆ blk i r := fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact (Finset.mem_filter.mp hy).2
        rw [← Finset.card_image_of_injective _ Subtype.val_injective]
        exact le_trans (Finset.card_le_card hsub) (hblk_card i r)
      have h4M3m : ((4 * (6 * (c_conn * 3 + d_conn)) : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hnat : 4 * (6 * (c_conn * 3 + d_conn)) ≤ m := by
          have hm_eq : m = 8 * (6 * (c_conn * 3 + d_conn)) * AStar b := by
            show mStar c_conn d_conn b = _; unfold mStar M3Star; ring
          have := AStar_pos hb; nlinarith
        exact_mod_cast hnat
      have h8M3A : 8 * (6 * (c_conn * 3 + d_conn)) * AStar b ≤ m := by
        show 8 * (6 * (c_conn * 3 + d_conn)) * AStar b ≤ mStar c_conn d_conn b
        unfold mStar M3Star; apply le_of_eq; ring
      obtain ⟨T3₀, hT3₀_tree, hT3₀_vdisj, hT3₀_blk⟩ :=
        extract_routed_trees_coreOnly hc hb (k := 3) (by omega) hm_pos hN2 hPack htough₀ le_rfl h4M3m h8M3A
          P₀ hP₀_disj hP₀_card blk₀ hblk₀_sub hblk₀_pw hblk₀_card
      -- Lift the 3 routed core trees from `H₀` into `H` via `Subtype.val`.
      let T3 : Fin 3 → List (List W) := fun j => (T3₀ j).map (fun p => p.map Subtype.val)
      have hlift_simple : ∀ (p : List WD), IsSimpleCorePath H₀ P₀ p → IsSimpleCorePath H P (p.map Subtype.val) := by
        intro p hp
        refine ⟨hp.1.map Subtype.val_injective,
          (List.isChain_map Subtype.val).mpr (hp.2.1.imp fun _ _ h => h),
          by simpa using hp.2.2.1, ?_, ?_⟩
        · obtain ⟨a, b', hab, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ := hp.2.2.2.1
          exact ⟨a, b', hab,
            ⟨u.1, (Finset.mem_filter.mp hu).2, by rw [List.head?_map, hhu]; rfl⟩,
            ⟨v.1, (Finset.mem_filter.mp hv).2, by rw [List.getLast?_map, hhv]; rfl⟩⟩
        · intro v hv hmem
          rw [← List.map_tail, ← List.map_dropLast] at hv
          rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
          rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
          exact hp.2.2.2.2 z hz
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
      have hT3_tree : ∀ j : Fin 3,
          (∀ p ∈ T3 j, IsSimpleCorePath H P p) ∧ (T3 j).length = N - 1 ∧ (coreEndpointGraph P (T3 j)).IsTree := by
        intro j
        refine ⟨fun p hp => by
            rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
            exact hlift_simple p₀ ((hT3₀_tree j).1 p₀ hp₀),
          by rw [List.length_map]; exact (hT3₀_tree j).2.1, ?_⟩
        have hgraph_eq : coreEndpointGraph P (T3 j) = coreEndpointGraph P₀ (T3₀ j) := by
          ext a b'; simp only [coreEndpointGraph, T3]
          constructor
          · rintro ⟨hab, _, hp, hd⟩
            rcases List.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
            refine ⟨hab, p₀, hp₀, ?_⟩
            rw [List.head?_map, List.getLast?_map] at hd
            rcases hd with ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ | ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
            · cases hhp : p₀.head? with
              | none => simp [hhp] at hhu
              | some u₀ =>
                cases hgp : p₀.getLast? with
                | none => simp [hgp] at hhv
                | some v₀ =>
                  simp only [hhp, Option.map_some, Option.some.injEq] at hhu
                  simp only [hgp, Option.map_some, Option.some.injEq] at hhv
                  exact Or.inl ⟨⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhu ▸ hu⟩, rfl⟩,
                    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhv ▸ hv⟩, rfl⟩⟩
            · cases hhp : p₀.head? with
              | none => simp [hhp] at hhu
              | some u₀ =>
                cases hgp : p₀.getLast? with
                | none => simp [hgp] at hhv
                | some v₀ =>
                  simp only [hhp, Option.map_some, Option.some.injEq] at hhu
                  simp only [hgp, Option.map_some, Option.some.injEq] at hhv
                  exact Or.inr ⟨⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhu ▸ hu⟩, rfl⟩,
                    ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhv ▸ hv⟩, rfl⟩⟩
          · rintro ⟨hab, p₀, hp₀, hd⟩
            refine ⟨hab, p₀.map Subtype.val, List.mem_map.mpr ⟨p₀, hp₀, rfl⟩, ?_⟩
            rw [List.head?_map, List.getLast?_map]
            rcases hd with ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ | ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
            · exact Or.inl ⟨⟨u.1, (Finset.mem_filter.mp hu).2, by rw [hhu]; rfl⟩,
                ⟨v.1, (Finset.mem_filter.mp hv).2, by rw [hhv]; rfl⟩⟩
            · exact Or.inr ⟨⟨u.1, (Finset.mem_filter.mp hu).2, by rw [hhu]; rfl⟩,
                ⟨v.1, (Finset.mem_filter.mp hv).2, by rw [hhv]; rfl⟩⟩
        rw [hgraph_eq]; exact (hT3₀_tree j).2.2
      let α := (j : Fin 3) × Fin (T3 j).length
      let paths : α → List W := fun e => (T3 e.1)[e.2]
      have hpaths_eq : ∀ e : α, paths e = ((T3₀ e.1)[e.2.1]'(by have := e.2.2; simpa [T3] using this)).map Subtype.val := by
        intro e; simp [paths, T3]
      have hpaths_simple : ∀ e : α, IsSimpleCorePath H P (paths e) := fun e =>
        (hT3_tree e.1).1 (paths e) (List.getElem_mem e.2.2)
      have hpaths_ext : ∀ e : α, IsExteriorPath H L (paths e) := fun e =>
        isExteriorPath_of_isSimpleCorePath_sf (hpaths_simple e)
      let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
      let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
      let T_sets : Fin 3 → Finset α := fun j => Finset.univ.filter (fun e : α => e.1 = j)
      have hT_sets_disj : Pairwise (fun j₁ j₂ => Disjoint (T_sets j₁) (T_sets j₂)) := by
        intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro e he1 he2
        exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
      have hT_sets_cover : Finset.univ.biUnion T_sets = Finset.univ := by ext e; simp [T_sets]
      have hT_sets_tree : ∀ j : Fin 3, IsSpanningTree src dst (T_sets j) := fun j =>
        sigma_trees_isSpanningTree_sf hN hP_disj T3 hT3_tree j
      have hpath_vdisj : Pairwise (fun e₁ e₂ : α => Disjoint (paths e₁).toFinset (paths e₂).toFinset) := by
        intro e₁ e₂ hne; rw [Finset.disjoint_left]; intro v hv1 hv2
        rw [List.mem_toFinset, hpaths_eq e₁, List.mem_map] at hv1
        rw [List.mem_toFinset, hpaths_eq e₂, List.mem_map] at hv2
        rcases hv1 with ⟨z₁, hz₁, rfl⟩
        rcases hv2 with ⟨z₂, hz₂, hzeq⟩
        have hz12 : z₁ = z₂ := Subtype.ext hzeq.symm
        subst hz12
        have hpne : (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) := by
          intro h; apply hne
          cases e₁; cases e₂; simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, hi⟩; congr 1; exact Fin.ext hi
        exact hT3₀_vdisj e₁.1 e₂.1
          ⟨e₁.2.1, by have := e₁.2.2; simpa [T3] using this⟩
          ⟨e₂.2.1, by have := e₂.2.2; simpa [T3] using this⟩ hpne z₁ hz₁ hz₂
      obtain ⟨T₁, T₂, hT₁₂_disj, hT₁_tree, hT₂_tree, hStage2⟩ :=
        stage2_select_two_trees (by omega : 2 ≤ 3) (E := L) (D := 18)
          Q (fun x => le_of_eq (hQ_card x)) hQ_disj src dst T_sets hT_sets_disj hT_sets_cover hT_sets_tree
          paths hpaths_ext hpath_vdisj
      let mkCP : α → CorePath H C := fun e => toCombCorePath_sf (paths e) (hpaths_simple e)
      let T1_list : List (CorePath H C) := T₁.toList.map mkCP
      let T2_list : List (CorePath H C) := T₂.toList.map mkCP
      have hverts_eq : ∀ F : Finset α, pathListVerts (F.toList.map mkCP) = F.biUnion (fun e => (paths e).toFinset) := by
        intro F; ext z
        simp only [mem_pathListVerts, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
        exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hz⟩ => ⟨e, he, hz⟩, fun ⟨e, he, hz⟩ => ⟨mkCP e, ⟨e, he, rfl⟩, hz⟩⟩
      have hT12_verts : pathListVerts (T1_list ++ T2_list) = (T₁ ∪ T₂).biUnion (fun e => (paths e).toFinset) := by
        rw [pathListVerts_append, hverts_eq T₁, hverts_eq T₂, ← Finset.union_biUnion]
      have hcoreGraph_eq : ∀ F : Finset α, edgeGraph src dst F = coreGraph hN P (F.toList.map mkCP) := by
        intro F; ext x y; simp only [edgeGraph, coreGraph]
        constructor
        · rintro ⟨hne, e, he, hd⟩
          exact ⟨hne, mkCP e, List.mem_map.mpr ⟨e, Finset.mem_toList.mpr he, rfl⟩, hd⟩
        · rintro ⟨hne, p, hp, hd⟩
          rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
          exact ⟨hne, e, Finset.mem_toList.mp he, hd⟩
      refine ⟨T1_list, T2_list,
        List.pairwise_map.mpr (T₁.nodup_toList.imp fun hne => hpath_vdisj hne),
        List.pairwise_map.mpr (T₂.nodup_toList.imp fun hne => hpath_vdisj hne), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [T1_list, T2_list]
        rw [hverts_eq T₁, hverts_eq T₂, Finset.disjoint_biUnion_left]
        intro e₁ he₁; rw [Finset.disjoint_biUnion_right]; intro e₂ he₂
        exact hpath_vdisj (fun heq => Finset.disjoint_left.mp hT₁₂_disj he₁ (heq ▸ he₂))
      · dsimp only [T1_list]; rw [← hcoreGraph_eq T₁]; exact hT₁_tree.2
      · dsimp only [T2_list]; rw [← hcoreGraph_eq T₂]; exact hT₂_tree.2
      · rw [hT12_verts, Finset.disjoint_left]
        intro v hv hvD
        rcases Finset.mem_biUnion.mp hv with ⟨e, _, hve⟩
        rw [List.mem_toFinset, hpaths_eq e, List.mem_map] at hve
        rcases hve with ⟨z, _, rfl⟩
        exact z.2 hvD
      · intro x
        have hQx_sdiff : Q x \ L = Q x := by
          refine Finset.sdiff_eq_self_of_disjoint ?_
          rw [Finset.disjoint_left]; intro y hyQ hyL
          exact (Finset.mem_sdiff.mp hyL).2 (hQ_adj_C x y hyQ).2
        have hbd := hStage2 x
        rw [hQx_sdiff, ← hT12_verts] at hbd
        norm_num at hbd
        have hhit_le : (Q x ∩ pathListVerts (T1_list ++ T2_list)).card ≤ 16 := by
          rw [Finset.inter_comm, pathListVerts_append]; exact_mod_cast hbd
        have hsdiff := Finset.card_sdiff_add_card_inter (Q x) (pathListVerts (T1_list ++ T2_list))
        have hQc := hQ_card x
        omega
      · intro i r
        rw [hT12_verts]
        refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
        rcases Finset.mem_inter.mp hv₁ with ⟨hv₁U, hv₁B⟩
        rcases Finset.mem_inter.mp hv₂ with ⟨hv₂U, hv₂B⟩
        rcases Finset.mem_biUnion.mp hv₁U with ⟨e₁, _, hv₁p⟩
        rcases Finset.mem_biUnion.mp hv₂U with ⟨e₂, _, hv₂p⟩
        rw [List.mem_toFinset, hpaths_eq e₁, List.mem_map] at hv₁p
        rw [List.mem_toFinset, hpaths_eq e₂, List.mem_map] at hv₂p
        rcases hv₁p with ⟨z₁, hz₁, rfl⟩
        rcases hv₂p with ⟨z₂, hz₂, rfl⟩
        have h1 : z₁ ∈ blk₀ i r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁B⟩
        have h2 : z₂ ∈ blk₀ i r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂B⟩
        exact congrArg Subtype.val (hT3₀_blk i r e₁.1 e₂.1
          ⟨e₁.2.1, by have := e₁.2.2; simpa [T3] using this⟩
          ⟨e₂.2.1, by have := e₂.2.2; simpa [T3] using this⟩ z₁ z₂ h1 h2 hz₁ hz₂)
  obtain ⟨T1_H, T2_H, hT1_pw, hT2_pw, hT12_disj, hT1_conn, hT2_conn, hW_disjD, hQ_free, hT12_blk⟩ := htwo_trees
  exact ⟨N, hN, P, D_cds, blk, T1_H, T2_H, Q, hP_disjD, fun i j hij => hP_disj hij, hP_ind,
    hD_pw, hD_cds, hD_sub_blk, hT1_pw, hT2_pw, hT12_disj, fun _ => ⟨hT1_conn, hT2_conn⟩,
    hW_disjD, hQ_adj_C, hQ_disj, hQ_free, hT12_blk, hQ_blk⟩

/-- **Theorem 1 (Hamiltonicity with `h`-vertex modulator to `K_{1,b+1}`-free):**
If `G` has order at least `3`, admits a modulator `Z` of size at most `h` such that `G - Z` is
`K_{1,b+1}`-free (`b ≥ 1`), and is `starModThreshold c_conn d_conn b h`-tough (which is
`O(b^5 + b^2 h)`), then `G` is Hamiltonian. -/
theorem starFree_modulator_hamiltonian
    {G : SimpleGraph V} {c_conn d_conn b h : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b h)) :
    G.IsHamiltonian := by
  classical
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonian_of_complete hcomp hcard
  · push Not at hcomp
    obtain ⟨Z, hZ_card, hZ_sf⟩ := hmod
    set t := tStar c_conn d_conn b h
    have hdegG : ∀ x : V, 2 * (t : ℝ) + (h : ℝ) ≤ (G.degree x : ℝ) := fun x => by
      have h1 := htough.minDegree_ge hcomp x
      unfold starModThreshold at h1
      linarith
    let VH := {v : V // v ∉ Z}
    let H : SimpleGraph VH := deleteVerts G Z
    have hsfH : IsStarFree H (b + 1) := hZ_sf
    have htoughH : IsTough H (t : ℝ) := by
      have hdel := htough.of_deleteVerts Z
      have hZR : (Z.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hZ_card
      exact hdel.mono (by unfold starModThreshold; linarith)
    have hdegH : ∀ x : VH, 2 * (t : ℝ) ≤ (H.degree x : ℝ) := by
      intro x
      have hsub : G.neighborFinset x.1 ⊆ (H.neighborFinset x).image Subtype.val ∪ Z := fun y hy => by
        by_cases hyZ : y ∈ Z
        · exact Finset.mem_union_right _ hyZ
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyZ⟩, (H.mem_neighborFinset x ⟨y, hyZ⟩).mpr ((G.mem_neighborFinset x.1 y).mp hy), rfl⟩)
      have hle : G.degree x.1 ≤ H.degree x + Z.card := by
        rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x.1).card
            ≤ ((H.neighborFinset x).image Subtype.val ∪ Z).card := Finset.card_le_card hsub
          _ ≤ ((H.neighborFinset x).image Subtype.val).card + Z.card := Finset.card_union_le _ _
          _ = (H.neighborFinset x).card + Z.card := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hG := hdegG x.1
      have hZR : (Z.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hZ_card
      have hleR : (G.degree x.1 : ℝ) ≤ (H.degree x : ℝ) + (Z.card : ℝ) := by exact_mod_cast hle
      linarith
    have hVH_ne : Nonempty VH := by
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hV_gt : Z.card < Fintype.card V := by
        have h1 : (G.degree v₀ : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast G.degree_lt_card_verts v₀
        have hG := hdegG v₀
        have hA := AStar_pos hb
        have hW := wStar_pos (d_conn := d_conn) hc hb
        have ht_pos : 1 ≤ t := by
          show 1 ≤ (18 * AStar b + 1) * (wStar c_conn d_conn b + 2 * h + 2); nlinarith
        have hZR : (Z.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hZ_card
        have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
        have : (Z.card : ℝ) < (Fintype.card V : ℝ) := by linarith
        exact_mod_cast this
      have hne : (Finset.univ \ Z).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := hne
      exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩⟩
    -- Pick 2 distinct anchors in `VH` for every `z ∈ Z` via Hall!
    let I := {z : V // z ∈ Z} × Fin 2
    let avail : I → Finset VH := fun p => Finset.univ.filter (fun x : VH => G.Adj p.1.1 x.1)
    have havail_ge : ∀ p : I, Fintype.card I ≤ (avail p).card := by
      intro p
      have hcardI : Fintype.card I ≤ 2 * h := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]; omega
      have hsub : G.neighborFinset p.1.1 ⊆ (avail p).image Subtype.val ∪ Z.erase p.1.1 := fun y hy => by
        by_cases hyZ : y ∈ Z
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun heq => G.loopless.irrefl p.1.1 (heq ▸ (G.mem_neighborFinset p.1.1 y).mp hy), hyZ⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset p.1.1 y).mp hy⟩, rfl⟩)
      have hle : G.degree p.1.1 ≤ (avail p).card + (Z.card - 1) := by
        rw [← G.card_neighborFinset_eq_degree]
        calc (G.neighborFinset p.1.1).card
            ≤ ((avail p).image Subtype.val ∪ Z.erase p.1.1).card := Finset.card_le_card hsub
          _ ≤ ((avail p).image Subtype.val).card + (Z.erase p.1.1).card := Finset.card_union_le _ _
          _ = (avail p).card + (Z.card - 1) := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem p.1.2]
      have h2h : 2 * h ≤ 2 * t := by
        have ht_eq : t = (18 * AStar b + 1) * (wStar c_conn d_conn b + 2 * h + 2) := rfl
        have := AStar_pos hb; nlinarith
      have hG := hdegG p.1.1
      have hleR : (G.degree p.1.1 : ℝ) ≤ ((avail p).card : ℝ) + (Z.card : ℝ) := by
        have : G.degree p.1.1 ≤ (avail p).card + Z.card := by omega
        exact_mod_cast this
      have hZR : (Z.card : ℝ) ≤ (h : ℝ) := by exact_mod_cast hZ_card
      have h2hR : (2 * h : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast h2h
      have hgeR : (2 * h : ℝ) ≤ ((avail p).card : ℝ) := by linarith
      have hgeN : 2 * h ≤ (avail p).card := by exact_mod_cast hgeR
      omega
    obtain ⟨anchor, hanchor_inj, hanchor_mem⟩ := exists_injective_of_card_ge avail havail_ge
    let D : Finset VH := Finset.univ.image anchor
    have hD_card : D.card ≤ 2 * h + 2 := by
      rw [Finset.card_image_of_injective _ hanchor_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin]
      omega
    -- Run shared prep on `(H, D)`.
    obtain ⟨N, hN, P, D_cds, blk, T1_H, T2_H, Q, hP_disjD, hP_disj, hP_ind,
      hD_pw, hD_cds, hD_sub_blk, hT1_pw, hT2_pw, hT12_disj, hconn_both, hW_disjD,
      hQ_adj_C, hQ_disj, hQ_free, hT12_blk, hQ_blk⟩ :=
      starFree_modulator_prep hc hb hPack hVH_ne hsfH htoughH hdegH D hD_card
    obtain ⟨hT1_conn, hT2_conn⟩ := hconn_both hN
    let CH : Finset VH := Finset.univ.biUnion P
    let LH : Finset VH := Finset.univ \ CH
    let WH : Finset VH := pathListVerts (T1_H ++ T2_H)
    have hD_sub_L : D ⊆ LH := fun x hxD => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC => by
      rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (hP_disjD i) hxi hxD⟩
    -- Pick one free core child `cAnc a ∈ Q a \ WH` for every anchor `a ∈ D`.
    have hcAnc_ex : ∀ k : I, ∃ c : VH,
        c ∈ Q ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩ \ WH := fun k =>
      Finset.card_pos.mp (by dsimp only [WH]; have := hQ_free ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩; omega)
    choose cAnc hcAnc_mem using hcAnc_ex
    have hcAnc_Q : ∀ k : I, cAnc k ∈ Q ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩ :=
      fun k => (Finset.mem_sdiff.mp (hcAnc_mem k)).1
    have hcAnc_notW : ∀ k : I, cAnc k ∉ WH := fun k => (Finset.mem_sdiff.mp (hcAnc_mem k)).2
    have hcAnc_C : ∀ k : I, cAnc k ∈ CH := fun k => (hQ_adj_C _ _ (hcAnc_Q k)).2
    have hcAnc_adj : ∀ k : I, H.Adj (anchor k) (cAnc k) := fun k => (hQ_adj_C _ _ (hcAnc_Q k)).1
    have hcAnc_inj : Function.Injective cAnc := by
      intro k₁ k₂ heq
      by_contra hne
      have ha_ne : (⟨anchor k₁, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₁))⟩ : {x : VH // x ∈ LH}) ≠
          ⟨anchor k₂, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₂))⟩ :=
        fun h => hne (hanchor_inj (congrArg Subtype.val h))
      exact Finset.disjoint_left.mp (hQ_disj ha_ne) (hcAnc_Q k₁) (heq ▸ hcAnc_Q k₂)
    -- Lift everything into `G` via `emb = Subtype.val : VH → V`.
    let emb : VH → V := Subtype.val
    have hemb_inj : Function.Injective emb := Subtype.val_injective
    let PG : Fin N → Finset V := fun i => (P i).image emb
    have hPG_disj : ∀ i j : Fin N, i ≠ j → Disjoint (PG i) (PG j) :=
      fun i j hij => disjoint_image_of_inj_sf hemb_inj (hP_disj i j hij)
    let CG : Finset V := Finset.univ.biUnion PG
    have hCG_eq : CG = CH.image emb := by
      ext v; simp only [CG, PG, CH, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨i, z, hz, hv⟩ => ⟨z, ⟨i, hz⟩, hv⟩, fun ⟨z, ⟨i, hz⟩, hv⟩ => ⟨i, z, hz, hv⟩⟩
    have hPG_ind : ∀ i : Fin N, IndepNumLe (G.induce (PG i : Set V)) b := by
      intro i s hs
      let f : ↥(PG i : Set V) → ↥(P i : Set VH) := fun x =>
        ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
      have hf_val : ∀ x, emb (f x).1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
      have hfinj : Function.Injective f := fun a b' h => Subtype.ext (by rw [← hf_val a, ← hf_val b', h])
      have hs'ind : (H.induce (P i : Set VH)).IsIndepSet ((s.image f : Finset _) : Set _) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
        have hadj' : G.Adj a.1 b'.1 := by rw [← hf_val a, ← hf_val b']; exact hadj
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') (fun h => hxy (congrArg f h)) hadj'
      have hle := hP_ind i (s.image f) hs'ind
      rwa [Finset.card_image_of_injective _ hfinj] at hle
    let DG : Fin N → Fin (sStar b) → Finset V := fun i j => (D_cds i j).image emb
    have hDG_pw : ∀ i, Pairwise (fun j₁ j₂ => Disjoint (DG i j₁) (DG i j₂)) :=
      fun i j₁ j₂ hne => disjoint_image_of_inj_sf hemb_inj (hD_pw i hne)
    have hDG_cds : ∀ i j, IsCoreCDS G (PG i) (DG i j) := by
      intro i j
      rcases hD_cds i j with ⟨hsub, hne, hconn, hdom⟩
      refine ⟨Finset.image_subset_image hsub, hne.image emb, ?_, ?_⟩
      · let e : (D_cds i j : Set VH) ≃ (DG i j : Set V) :=
          { toFun := fun z => ⟨emb z.1, Finset.mem_image_of_mem emb z.2⟩
            invFun := fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
            left_inv := fun z => Subtype.ext (hemb_inj (Finset.mem_image.mp (Finset.mem_image_of_mem emb z.2)).choose_spec.2)
            right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
        let iso : H.induce (D_cds i j : Set VH) ≃g G.induce (DG i j : Set V) :=
          { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
        exact iso.connected_iff.mp hconn
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        rcases hdom z hz with hmem | ⟨d, hd, hdz⟩
        · exact Or.inl (Finset.mem_image_of_mem emb hmem)
        · exact Or.inr ⟨emb d, Finset.mem_image_of_mem emb hd, hdz⟩
    let liftCP : CorePath H CH → CorePath G CG := fun p =>
      { verts := p.verts.map emb
        nodup := p.nodup.map hemb_inj
        chain := (List.isChain_map emb).mpr (p.chain.imp fun _ _ h => h)
        two_le_length := by simpa using p.two_le_length
        head_mem := by rw [List.head_map, hCG_eq]; exact Finset.mem_image_of_mem emb p.head_mem
        last_mem := by rw [List.getLast_map, hCG_eq]; exact Finset.mem_image_of_mem emb p.last_mem
        internal_not_mem := by
          intro x hx hxC
          rw [← List.map_tail, ← List.map_dropLast] at hx
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          rw [hCG_eq] at hxC
          rcases Finset.mem_image.mp hxC with ⟨z', hz', hzz'⟩
          exact p.internal_not_mem z hz (hemb_inj hzz' ▸ hz') }
    have hlift_vertSet : ∀ p : CorePath H CH, (liftCP p).vertSet = p.vertSet.image emb := by
      intro p; ext x; simp [liftCP, CorePath.vertSet]
    have hlift_listVerts : ∀ L : List (CorePath H CH),
        pathListVerts (L.map liftCP) = (pathListVerts L).image emb := by
      intro L; induction L with
      | nil => simp
      | cons p L ih => simp [ih, hlift_vertSet, Finset.image_union]
    -- Build compulsory 5-vertex `CorePath` for each `z ∈ Z`: `[c(a₁ z), a₁ z, z, a₂ z, c(a₂ z)]`.
    let mkZPath : {z : V // z ∈ Z} → CorePath G CG := fun z =>
      let a1 := anchor (z, 0)
      let a2 := anchor (z, 1)
      let c1 := cAnc (z, 0)
      let c2 := cAnc (z, 1)
      have ha12 : a1 ≠ a2 := fun h => by have := (Prod.mk.inj (hanchor_inj h)).2; exact absurd this (by decide)
      have hc12 : c1 ≠ c2 := fun h => by have := (Prod.mk.inj (hcAnc_inj h)).2; exact absurd this (by decide)
      have hca_ne : ∀ (k₁ k₂ : I), cAnc k₁ ≠ anchor k₂ := fun k₁ k₂ h =>
        (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₂)))).2 (h ▸ hcAnc_C k₁)
      have hnotZ : ∀ x : VH, emb x ≠ z.1 := fun x h => x.2 (by dsimp only [emb] at h; rw [h]; exact z.2)
      { verts := [emb c1, emb a1, z.1, emb a2, emb c2]
        nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => hca_ne (z, 0) (z, 0) (hemb_inj h), hnotZ c1,
              fun h => hca_ne (z, 0) (z, 1) (hemb_inj h), fun h => hc12 (hemb_inj h)⟩,
            ⟨hnotZ a1, fun h => ha12 (hemb_inj h), fun h => hca_ne (z, 1) (z, 0) (hemb_inj h).symm⟩,
            ⟨(hnotZ a2).symm, (hnotZ c2).symm⟩,
            fun h => hca_ne (z, 1) (z, 1) (hemb_inj h).symm⟩
        chain := by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨(hcAnc_adj (z, 0)).symm, (Finset.mem_filter.mp (hanchor_mem (z, 0))).2.symm,
            (Finset.mem_filter.mp (hanchor_mem (z, 1))).2, hcAnc_adj (z, 1)⟩
        two_le_length := by simp
        head_mem := by rw [hCG_eq]; exact Finset.mem_image_of_mem emb (hcAnc_C (z, 0))
        last_mem := by rw [hCG_eq]; exact Finset.mem_image_of_mem emb (hcAnc_C (z, 1))
        internal_not_mem := by
          intro x hx hxC
          simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hCG_eq] at hxC
          rcases Finset.mem_image.mp hxC with ⟨w, hwC, hwx⟩
          rcases hx with rfl | rfl | rfl
          · have h1 : w = anchor (z, 0) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z, 0))))).2 (h1 ▸ hwC)
          · exact hnotZ w hwx
          · have h1 : w = anchor (z, 1) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z, 1))))).2 (h1 ▸ hwC) }
    have hmkZ_verts : ∀ z : {z : V // z ∈ Z},
        (mkZPath z).vertSet = {emb (cAnc (z, 0)), emb (anchor (z, 0)), z.1, emb (anchor (z, 1)), emb (cAnc (z, 1))} := by
      intro z; ext v; simp [mkZPath, CorePath.vertSet]
    let Z_paths : List (CorePath G CG) := Z.attach.toList.map mkZPath
    have hZ_paths_pw : Z_paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
      refine List.pairwise_map.mpr (Z.attach.nodup_toList.imp fun {z₁ z₂} hne => ?_)
      have hzne : z₁.1 ≠ z₂.1 := fun h => hne (Subtype.ext h)
      have hnotZ : ∀ (x : VH) (z : {v : V // v ∈ Z}), emb x ≠ z.1 := fun x z h =>
        x.2 (by dsimp only [emb] at h; rw [h]; exact z.2)
      rw [hmkZ_verts z₁, hmkZ_verts z₂, Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      have hca : ∀ (k₁ k₂ : I), cAnc k₁ ≠ anchor k₂ := fun k₁ k₂ h =>
        (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₂)))).2 (h ▸ hcAnc_C k₁)
      have hc_eq : ∀ {j₁ j₂}, cAnc (z₁, j₁) = cAnc (z₂, j₂) → False :=
        fun h => hne (Prod.mk.inj (hcAnc_inj h)).1
      have ha_eq : ∀ {j₁ j₂}, anchor (z₁, j₁) = anchor (z₂, j₂) → False :=
        fun h => hne (Prod.mk.inj (hanchor_inj h)).1
      rcases hv1 with rfl | rfl | rfl | rfl | rfl <;> rcases hv2 with h | h | h | h | h
      · exact hc_eq (hemb_inj h)
      · exact hca _ _ (hemb_inj h)
      · exact hnotZ _ z₂ h
      · exact hca _ _ (hemb_inj h)
      · exact hc_eq (hemb_inj h)
      · exact hca _ _ (hemb_inj h).symm
      · exact ha_eq (hemb_inj h)
      · exact hnotZ _ z₂ h
      · exact ha_eq (hemb_inj h)
      · exact hca _ _ (hemb_inj h).symm
      · exact hnotZ _ z₁ h.symm
      · exact hnotZ _ z₁ h.symm
      · exact hzne h
      · exact hnotZ _ z₁ h.symm
      · exact hnotZ _ z₁ h.symm
      · exact hca _ _ (hemb_inj h).symm
      · exact ha_eq (hemb_inj h)
      · exact hnotZ _ z₂ h
      · exact ha_eq (hemb_inj h)
      · exact hca _ _ (hemb_inj h).symm
      · exact hc_eq (hemb_inj h)
      · exact hca _ _ (hemb_inj h)
      · exact hnotZ _ z₂ h
      · exact hca _ _ (hemb_inj h)
      · exact hc_eq (hemb_inj h)
    let T1_lift := T1_H.map liftCP
    let T2_lift := T2_H.map liftCP
    have hZ_disj_W : Disjoint (pathListVerts Z_paths) (pathListVerts (T1_lift ++ T2_lift)) := by
      rw [pathListVerts_append, hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union,
        ← pathListVerts_append T1_H T2_H, Finset.disjoint_left]
      intro v hvZ hvW
      rcases mem_pathListVerts.mp hvZ with ⟨p, hp, hvp⟩
      rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
      rcases Finset.mem_image.mp hvW with ⟨w, hwW, hvw⟩
      rw [hmkZ_verts z] at hvp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvp
      rcases hvp with rfl | rfl | rfl | rfl | rfl
      · exact hcAnc_notW (z, 0) (hemb_inj hvw ▸ hwW)
      · exact Finset.disjoint_left.mp hW_disjD (hemb_inj hvw ▸ hwW)
          (Finset.mem_image_of_mem anchor (Finset.mem_univ (z, 0)))
      · exact w.2 (by dsimp only [emb] at hvw; rw [hvw]; exact z.2)
      · exact Finset.disjoint_left.mp hW_disjD (hemb_inj hvw ▸ hwW)
          (Finset.mem_image_of_mem anchor (Finset.mem_univ (z, 1)))
      · exact hcAnc_notW (z, 1) (hemb_inj hvw ▸ hwW)
    let T1_all := Z_paths ++ T1_lift
    have hT1_lift_pw : T1_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      List.pairwise_map.mpr (hT1_pw.imp fun h => by
        rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
    have hT2_lift_pw : T2_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      List.pairwise_map.mpr (hT2_pw.imp fun h => by
        rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
    have hT12_lift_disj : Disjoint (pathListVerts T1_lift) (pathListVerts T2_lift) := by
      rw [hlift_listVerts, hlift_listVerts]; exact disjoint_image_of_inj_sf hemb_inj hT12_disj
    have hT1_all_pw : T1_all.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      pairwise_disj_append hZ_paths_pw hT1_lift_pw
        (hZ_disj_W.mono_right (fun x hx => by rw [pathListVerts_append]; exact Finset.mem_union_left _ hx))
    have hT12_all_disj : Disjoint (pathListVerts T1_all) (pathListVerts T2_lift) := by
      rw [pathListVerts_append]
      exact Finset.disjoint_union_left.mpr
        ⟨hZ_disj_W.mono_right (fun x hx => by rw [pathListVerts_append]; exact Finset.mem_union_right _ hx),
         hT12_lift_disj⟩
    have hcore_lift : ∀ (L : List (CorePath H CH)), coreGraph hN P L ≤ coreGraph hN PG (L.map liftCP) := by
      intro L i j ⟨hne, p, hp, hdir⟩
      refine ⟨hne, liftCP p, List.mem_map_of_mem hp, ?_⟩
      have hcore_eq : ∀ z ∈ CH, coreOf hN PG (emb z) = coreOf hN P z := fun z hz =>
        coreOf_eq_of_mem hN hPG_disj (Finset.mem_image_of_mem emb (mem_core_coreOf hN hz))
      have hs_eq : (liftCP p).startVert = emb p.startVert := by simp [CorePath.startVert, liftCP, List.head_map]
      have he_eq : (liftCP p).endVert = emb p.endVert := by simp [CorePath.endVert, liftCP, List.getLast_map]
      rw [hs_eq, he_eq, hcore_eq p.startVert p.startVert_mem_C, hcore_eq p.endVert p.endVert_mem_C]
      exact hdir
    have hT1_all_conn : (coreGraph hN PG T1_all).Connected :=
      (hT1_conn.mono (hcore_lift T1_H)).mono
        (show coreGraph hN PG T1_lift ≤ coreGraph hN PG T1_all from
          fun i j ⟨hne, p, hp, hd⟩ => ⟨hne, p, List.mem_append_right _ hp, hd⟩)
    have hT2_lift_conn : (coreGraph hN PG T2_lift).Connected := hT2_conn.mono (hcore_lift T2_H)
    -- Every vertex of `E_act = (univ \ CG) \ pathListInternals T1_all` is `emb z` with `z ∈ LH \ D`.
    have hE_act_char : ∀ v ∈ (Finset.univ \ CG) \ pathListInternals T1_all,
        ∃ z : VH, v = emb z ∧ z ∈ LH ∧ z ∉ D := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvE, hvNotT1⟩
      have hvNotC : v ∉ CG := (Finset.mem_sdiff.mp hvE).2
      have hvNotZpath : ∀ z : {z : V // z ∈ Z}, v ∉ (mkZPath z).vertSet := fun z hmem => by
        have hint : v ∈ (mkZPath z).internalSet := by
          rw [← (mkZPath z).vertSet_sdiff_C]; exact Finset.mem_sdiff.mpr ⟨hmem, hvNotC⟩
        have hmemL : mkZPath z ∈ Z_paths :=
          List.mem_map.mpr ⟨z, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
        have hmemInt : ∀ (L : List (CorePath G CG)), mkZPath z ∈ L → v ∈ (mkZPath z).internalSet → v ∈ pathListInternals L := by
          intro L; induction L with
          | nil => intro h; cases h
          | cons q L ih =>
            intro h hvi; rcases List.mem_cons.mp h with rfl | h
            · exact Finset.mem_union_left _ hvi
            · exact Finset.mem_union_right _ (ih h hvi)
        exact hvNotT1 (by rw [pathListInternals_append]; exact Finset.mem_union_left _ (hmemInt Z_paths hmemL hint))
      have hvNotZ : v ∉ Z := fun hvZ =>
        hvNotZpath ⟨v, hvZ⟩ (by rw [hmkZ_verts ⟨v, hvZ⟩]; simp)
      let z : VH := ⟨v, hvNotZ⟩
      have hzL : z ∈ LH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzC =>
        hvNotC (by rw [hCG_eq]; exact Finset.mem_image_of_mem emb hzC)⟩
      have hzNotD : z ∉ D := fun hzD => by
        rcases Finset.mem_image.mp hzD with ⟨⟨z₀, j⟩, _, hzEq⟩
        have hmem : v ∈ (mkZPath z₀).vertSet := by
          rw [hmkZ_verts z₀]
          fin_cases j
          · simp [show v = emb (anchor (z₀, 0)) from congrArg Subtype.val hzEq.symm]
          · simp [show v = emb (anchor (z₀, 1)) from congrArg Subtype.val hzEq.symm]
        exact hvNotZpath z₀ hmem
      exact ⟨z, rfl, hzL, hzNotD⟩
    let S_G : V → Finset V := fun v =>
      if hvZ : v ∉ Z then
        if hzL : (⟨v, hvZ⟩ : VH) ∈ LH then (Q ⟨⟨v, hvZ⟩, hzL⟩ \ WH).image emb else ∅
      else ∅
    have hSG_eq : ∀ (z : VH) (hzL : z ∈ LH), S_G (emb z) = (Q ⟨z, hzL⟩ \ WH).image emb := by
      rintro ⟨v, hvZ⟩ hzL
      dsimp only [S_G, emb]
      rw [dif_pos hvZ, dif_pos hzL]
    refine depth1_comb_and_absorb_hamiltonian hN hb PG hPG_disj hPG_ind DG hDG_pw hDG_cds
      T1_all T2_lift hT1_all_pw hT2_lift_pw hT12_all_disj hT1_all_conn hT2_lift_conn S_G ?_ ?_ ?_ ?_ ?_ ?_
    · intro v hv y hy
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char v hv
      rw [hSG_eq z hzL] at hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      change emb q ∈ CG; rw [hCG_eq]
      exact Finset.mem_image_of_mem emb (hQ_adj_C ⟨z, hzL⟩ q (Finset.mem_sdiff.mp hq).1).2
    · intro v hv
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char v hv
      rw [hSG_eq z hzL, Finset.card_image_of_injective _ hemb_inj]
      exact hQ_free ⟨z, hzL⟩
    · intro v hv y hy
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char v hv
      rw [hSG_eq z hzL] at hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      exact (hQ_adj_C ⟨z, hzL⟩ q (Finset.mem_sdiff.mp hq).1).1
    · intro v₁ hv₁ v₂ hv₂ hne
      obtain ⟨z₁, rfl, hz₁L, _⟩ := hE_act_char v₁ hv₁
      obtain ⟨z₂, rfl, hz₂L, _⟩ := hE_act_char v₂ hv₂
      rw [hSG_eq z₁ hz₁L, hSG_eq z₂ hz₂L]
      have hzne : (⟨z₁, hz₁L⟩ : {x : VH // x ∈ LH}) ≠ ⟨z₂, hz₂L⟩ :=
        fun h => hne (congrArg emb (congrArg Subtype.val h))
      exact disjoint_image_of_inj_sf hemb_inj ((hQ_disj hzne).mono Finset.sdiff_subset Finset.sdiff_subset)
    · intro v hv
      obtain ⟨z, rfl, hzL, hzNotD⟩ := hE_act_char v hv
      rw [hSG_eq z hzL, Finset.disjoint_left]
      intro y hyS hyW
      rcases Finset.mem_image.mp hyS with ⟨q, hq, rfl⟩
      rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqNotW⟩
      have hW_eq : pathListVerts (T1_all ++ T2_lift) = pathListVerts Z_paths ∪ WH.image emb := by
        rw [pathListVerts_append, pathListVerts_append, Finset.union_assoc,
          hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union, ← pathListVerts_append T1_H T2_H]
      rw [hW_eq] at hyW
      rcases Finset.mem_union.mp hyW with hzp | hwh
      · rcases mem_pathListVerts.mp hzp with ⟨p, hp, hqp⟩
        rcases List.mem_map.mp hp with ⟨z₀, _, rfl⟩
        rw [hmkZ_verts z₀] at hqp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqp
        have hqC : q ∈ CH := (hQ_adj_C ⟨z, hzL⟩ q hqQ).2
        rcases hqp with h | h | h | h | h
        · have hne : (⟨z, hzL⟩ : {x : VH // x ∈ LH}) ≠
              ⟨anchor (z₀, 0), hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 0)))⟩ :=
            fun heq => hzNotD (by
              have h1 : z = anchor (z₀, 0) := congrArg Subtype.val heq
              rw [h1]; exact Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 0)))
          exact Finset.disjoint_left.mp (hQ_disj hne) hqQ (hemb_inj h ▸ hcAnc_Q (z₀, 0))
        · exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 0))))).2
            (hemb_inj h ▸ hqC)
        · exact q.2 (by dsimp only [emb] at h; rw [h]; exact z₀.2)
        · exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 1))))).2
            (hemb_inj h ▸ hqC)
        · have hne : (⟨z, hzL⟩ : {x : VH // x ∈ LH}) ≠
              ⟨anchor (z₀, 1), hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 1)))⟩ :=
            fun heq => hzNotD (by
              have h1 : z = anchor (z₀, 1) := congrArg Subtype.val heq
              rw [h1]; exact Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 1)))
          exact Finset.disjoint_left.mp (hQ_disj hne) hqQ (hemb_inj h ▸ hcAnc_Q (z₀, 1))
      · rcases Finset.mem_image.mp hwh with ⟨q', hq'W, hqq'⟩
        exact hqNotW (hemb_inj hqq' ▸ hq'W)
    · intro i
      have hsub : (pathListVerts (T1_all ++ T2_lift) ∪
            ((Finset.univ \ CG) \ pathListInternals T1_all).biUnion S_G) ∩
            Finset.univ.biUnion (DG i) ⊆
          ((Finset.univ : Finset (Fin (b + 1))).biUnion
            (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).image emb := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvU, hvD⟩
        rcases Finset.mem_biUnion.mp hvD with ⟨j, _, hvj⟩
        rcases Finset.mem_image.mp hvj with ⟨w, hwD, rfl⟩
        rcases Finset.mem_biUnion.mp (hD_sub_blk i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hwD⟩)) with ⟨r, _, hwr⟩
        refine Finset.mem_image_of_mem emb (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
        rcases Finset.mem_union.mp hvU with hW | hS
        · have hW_eq : pathListVerts (T1_all ++ T2_lift) = pathListVerts Z_paths ∪ WH.image emb := by
            rw [pathListVerts_append, pathListVerts_append, Finset.union_assoc,
              hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union, ← pathListVerts_append T1_H T2_H]
          rw [hW_eq] at hW
          rcases Finset.mem_union.mp hW with hzp | hwh
          · rcases mem_pathListVerts.mp hzp with ⟨p, hp, hwp⟩
            rcases List.mem_map.mp hp with ⟨z₀, _, rfl⟩
            rw [hmkZ_verts z₀] at hwp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwp
            have hwC : w ∈ CH := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hD_cds i j).1 hwD⟩
            rcases hwp with h | h | h | h | h
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hwr⟩)
              exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hemb_inj h ▸ hcAnc_Q (z₀, 0)⟩
            · exact absurd (hemb_inj h ▸ hwC)
                (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 0))))).2
            · exact absurd (by dsimp only [emb] at h; rw [h]; exact z₀.2) w.2
            · exact absurd (hemb_inj h ▸ hwC)
                (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (z₀, 1))))).2
            · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, hwr⟩)
              exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hemb_inj h ▸ hcAnc_Q (z₀, 1)⟩
          · rcases Finset.mem_image.mp hwh with ⟨w', hw'W, hww'⟩
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hemb_inj hww' ▸ hw'W, hwr⟩)
        · rcases Finset.mem_biUnion.mp hS with ⟨y, hyAct, hwyS⟩
          obtain ⟨z, rfl, hzL, _⟩ := hE_act_char y hyAct
          rw [hSG_eq z hzL] at hwyS
          rcases Finset.mem_image.mp hwyS with ⟨q, hq, hqw⟩
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨⟨z, hzL⟩, Finset.mem_univ _, hemb_inj hqw ▸ (Finset.mem_sdiff.mp hq).1⟩, hwr⟩)
      calc ((pathListVerts (T1_all ++ T2_lift) ∪
              ((Finset.univ \ CG) \ pathListInternals T1_all).biUnion S_G) ∩
              Finset.univ.biUnion (DG i)).card
          ≤ (((Finset.univ : Finset (Fin (b + 1))).biUnion
              (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).image emb).card :=
            Finset.card_le_card hsub
        _ = ((Finset.univ : Finset (Fin (b + 1))).biUnion
              (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).card :=
            Finset.card_image_of_injective _ hemb_inj
        _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r).card + ((Finset.univ.biUnion Q) ∩ blk i r).card) :=
            Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
        _ ≤ ∑ _r : Fin (b + 1), (1 + 1) :=
            Finset.sum_le_sum fun r _ => Nat.add_le_add (hT12_blk i r) (hQ_blk i r)
        _ = 2 * b + 2 := by simp; ring

/-- **Theorem 1 (Hamilton-connectedness with `h`-vertex modulator to `K_{1,b+1}`-free):**
If `G` has order at least `3`, admits a modulator `Z` of size at most `h` such that `G - Z` is
`K_{1,b+1}`-free (`b ≥ 1`), and is `(starModThreshold c_conn d_conn b h + 1)`-tough, then `G`
is Hamilton-connected. -/
theorem starFree_modulator_hamiltonConnected
    {G : SimpleGraph V} {c_conn d_conn b h : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b h + 1)) :
    IsHamiltonConnected G := by
  classical
  intro u v huv
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonConnected_of_complete hcomp hcard u v huv
  · push Not at hcomp
    obtain ⟨Z, hZ_card, hZ_sf⟩ := hmod
    set t := tStar c_conn d_conn b h
    have hdegG : ∀ x : V, 2 * (t : ℝ) + (h : ℝ) + 2 ≤ (G.degree x : ℝ) := fun x => by
      have h1 := htough.minDegree_ge hcomp x
      unfold starModThreshold at h1
      linarith
    let Z' : Finset V := insert u (insert v Z)
    let Z₀ : Finset V := (Z.erase u).erase v
    have hZ'_card : Z'.card ≤ h + 2 := by
      calc Z'.card ≤ (insert v Z).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Z.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ h + 2 := by omega
    have hZ₀_card : Z₀.card ≤ h :=
      le_trans (Finset.card_le_card ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))) hZ_card
    have hZ'_mem : ∀ x : V, x ∈ Z' ↔ x = u ∨ x = v ∨ x ∈ Z₀ := by
      intro x; simp only [Z', Z₀, Finset.mem_insert, Finset.mem_erase]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv]
    let VH := {w : V // w ∉ Z'}
    let H : SimpleGraph VH := deleteVerts G Z'
    have hsfH : IsStarFree H (b + 1) := by
      have hsub : {w : V | w ∉ Z'} ⊆ (Zᶜ : Set V) := fun w hw hwZ =>
        hw (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwZ))
      let f : H ↪g G.induce (Zᶜ : Set V) :=
        { toFun := fun x => ⟨x.1, hsub x.2⟩
          inj' := fun a b' h => Subtype.ext (congrArg (fun z => z.1) h)
          map_rel_iff' := Iff.rfl }
      intro x I hI_nbr hI_ind
      let I' : Finset (Zᶜ : Set V) := I.image f
      have hI'sub : ∀ y ∈ I', (G.induce (Zᶜ : Set V)).Adj (f x) y := fun y hy => by
        rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact hI_nbr a ha
      have hI'ind : (G.induce (Zᶜ : Set V)).IsIndepSet (I' : Set (Zᶜ : Set V)) := by
        intro a ha b' hb' hab hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
        exact hI_ind (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg f h)) hadj
      have hlt := hZ_sf (f x) I' hI'sub hI'ind
      rwa [Finset.card_image_of_injective _ f.injective] at hlt
    have htoughH : IsTough H (t : ℝ) := by
      have hdel := htough.of_deleteVerts Z'
      have hZ'R : (Z'.card : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast hZ'_card
      exact hdel.mono (by unfold starModThreshold; linarith)
    have hdegH : ∀ x : VH, 2 * (t : ℝ) ≤ (H.degree x : ℝ) := by
      intro x
      have hsub : G.neighborFinset x.1 ⊆ (H.neighborFinset x).image Subtype.val ∪ Z' := fun y hy => by
        by_cases hyZ : y ∈ Z'
        · exact Finset.mem_union_right _ hyZ
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyZ⟩, (H.mem_neighborFinset x ⟨y, hyZ⟩).mpr ((G.mem_neighborFinset x.1 y).mp hy), rfl⟩)
      have hle : G.degree x.1 ≤ H.degree x + Z'.card := by
        rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x.1).card
            ≤ ((H.neighborFinset x).image Subtype.val ∪ Z').card := Finset.card_le_card hsub
          _ ≤ ((H.neighborFinset x).image Subtype.val).card + Z'.card := Finset.card_union_le _ _
          _ = (H.neighborFinset x).card + Z'.card := by rw [Finset.card_image_of_injective _ Subtype.val_injective]
      have hG := hdegG x.1
      have hZ'R : (Z'.card : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast hZ'_card
      have hleR : (G.degree x.1 : ℝ) ≤ (H.degree x : ℝ) + (Z'.card : ℝ) := by exact_mod_cast hle
      linarith
    have hVH_ne : Nonempty VH := by
      have h1 : (G.degree u : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast G.degree_lt_card_verts u
      have hG := hdegG u
      have hA := AStar_pos hb
      have hW := wStar_pos (d_conn := d_conn) hc hb
      have ht_pos : 1 ≤ t := by
        show 1 ≤ (18 * AStar b + 1) * (wStar c_conn d_conn b + 2 * h + 2); nlinarith
      have hZ'R : (Z'.card : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast hZ'_card
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      have hV_gt : Z'.card < Fintype.card V := by
        have : (Z'.card : ℝ) < (Fintype.card V : ℝ) := by linarith
        exact_mod_cast this
      have hne : (Finset.univ \ Z').Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ Z'), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := hne
      exact ⟨⟨w, (Finset.mem_sdiff.mp hw).2⟩⟩
    -- Pick distinct anchors in `VH`: 2 for each `z ∈ Z₀`, 1 for `u`, 1 for `v`.
    let I := ({z : V // z ∈ Z₀} × Fin 2) ⊕ Fin 2
    let targetOf : I → V
      | Sum.inl (z, _) => z.1
      | Sum.inr 0 => u
      | Sum.inr 1 => v
    have htarget_mem : ∀ k : I, targetOf k ∈ Z' := fun k => by
      cases k with
      | inl p => exact (hZ'_mem p.1.1).mpr (Or.inr (Or.inr p.1.2))
      | inr i => fin_cases i <;> simp [targetOf, Z']
    let avail : I → Finset VH := fun k => Finset.univ.filter (fun x : VH => G.Adj (targetOf k) x.1)
    have havail_ge : ∀ k : I, Fintype.card I ≤ (avail k).card := by
      intro k
      have hcardI : Fintype.card I ≤ 2 * h + 2 := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
        omega
      have hsub : G.neighborFinset (targetOf k) ⊆ (avail k).image Subtype.val ∪ Z'.erase (targetOf k) := fun y hy => by
        by_cases hyZ : y ∈ Z'
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun heq => G.loopless.irrefl _ (heq ▸ (G.mem_neighborFinset _ y).mp hy), hyZ⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ y).mp hy⟩, rfl⟩)
      have hle : G.degree (targetOf k) ≤ (avail k).card + Z'.card := by
        rw [← G.card_neighborFinset_eq_degree]
        calc (G.neighborFinset (targetOf k)).card
            ≤ ((avail k).image Subtype.val ∪ Z'.erase (targetOf k)).card := Finset.card_le_card hsub
          _ ≤ ((avail k).image Subtype.val).card + (Z'.erase (targetOf k)).card := Finset.card_union_le _ _
          _ ≤ (avail k).card + Z'.card := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective]
              exact Nat.add_le_add_left (Finset.card_le_card (Finset.erase_subset _ _)) _
      have h2h2 : 2 * h + 2 ≤ 2 * t := by
        have ht_eq : t = (18 * AStar b + 1) * (wStar c_conn d_conn b + 2 * h + 2) := rfl
        have := AStar_pos hb; nlinarith
      have hG := hdegG (targetOf k)
      have hZ'R : (Z'.card : ℝ) ≤ (h : ℝ) + 2 := by exact_mod_cast hZ'_card
      have hleR : (G.degree (targetOf k) : ℝ) ≤ ((avail k).card : ℝ) + (Z'.card : ℝ) := by exact_mod_cast hle
      have h2h2R : ((2 * h + 2 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast h2h2
      have hgeR : ((2 * h + 2 : ℕ) : ℝ) ≤ ((avail k).card : ℝ) := by linarith
      have hgeN : 2 * h + 2 ≤ (avail k).card := by exact_mod_cast hgeR
      omega
    obtain ⟨anchor, hanchor_inj, hanchor_mem⟩ := exists_injective_of_card_ge avail havail_ge
    let D : Finset VH := Finset.univ.image anchor
    have hD_card : D.card ≤ 2 * h + 2 := by
      rw [Finset.card_image_of_injective _ hanchor_inj, Finset.card_univ,
        Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      omega
    -- Run shared prep on `(H, D)`.
    obtain ⟨N, hN, P, D_cds, blk, T1_H, T2_H, Q, hP_disjD, hP_disj, hP_ind,
      hD_pw, hD_cds, hD_sub_blk, hT1_pw, hT2_pw, hT12_disj, hconn_both, hW_disjD,
      hQ_adj_C, hQ_disj, hQ_free, hT12_blk, hQ_blk⟩ :=
      starFree_modulator_prep hc hb hPack hVH_ne hsfH htoughH hdegH D hD_card
    obtain ⟨hT1_conn, hT2_conn⟩ := hconn_both hN
    let CH : Finset VH := Finset.univ.biUnion P
    let LH : Finset VH := Finset.univ \ CH
    let WH : Finset VH := pathListVerts (T1_H ++ T2_H)
    have hD_sub_L : D ⊆ LH := fun x hxD => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxC => by
      rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
      exact Finset.disjoint_left.mp (hP_disjD i) hxi hxD⟩
    have hcAnc_ex : ∀ k : I, ∃ c : VH,
        c ∈ Q ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩ \ WH := fun k =>
      Finset.card_pos.mp (by dsimp only [WH]; have := hQ_free ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩; omega)
    choose cAnc hcAnc_mem using hcAnc_ex
    have hcAnc_Q : ∀ k : I, cAnc k ∈ Q ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩ :=
      fun k => (Finset.mem_sdiff.mp (hcAnc_mem k)).1
    have hcAnc_notW : ∀ k : I, cAnc k ∉ WH := fun k => (Finset.mem_sdiff.mp (hcAnc_mem k)).2
    have hcAnc_C : ∀ k : I, cAnc k ∈ CH := fun k => (hQ_adj_C _ _ (hcAnc_Q k)).2
    have hcAnc_adj : ∀ k : I, H.Adj (anchor k) (cAnc k) := fun k => (hQ_adj_C _ _ (hcAnc_Q k)).1
    have hcAnc_inj : Function.Injective cAnc := by
      intro k₁ k₂ heq
      by_contra hne
      have ha_ne : (⟨anchor k₁, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₁))⟩ : {x : VH // x ∈ LH}) ≠
          ⟨anchor k₂, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₂))⟩ :=
        fun h => hne (hanchor_inj (congrArg Subtype.val h))
      exact Finset.disjoint_left.mp (hQ_disj ha_ne) (hcAnc_Q k₁) (heq ▸ hcAnc_Q k₂)
    have hca_ne : ∀ (k₁ k₂ : I), cAnc k₁ ≠ anchor k₂ := fun k₁ k₂ h =>
      (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k₂)))).2 (h ▸ hcAnc_C k₁)
    -- Lift into `Ghat = optionBridgeGraph G u v` via `emb = some ∘ Subtype.val`.
    refine hamiltonian_optionBridge_to_path huv ?_
    let Ghat : SimpleGraph (Option V) := optionBridgeGraph G u v
    let emb : VH → Option V := fun z => some z.1
    have hemb_inj : Function.Injective emb := fun a b' h => Subtype.ext (Option.some.inj h)
    have hemb_ne_none : ∀ z : VH, emb z ≠ none := fun _ => Option.some_ne_none _
    have hemb_ne_Z' : ∀ (z : VH) (w : V), w ∈ Z' → emb z ≠ some w := fun z w hw h => z.2 (Option.some.inj h ▸ hw)
    let P_hat : Fin N → Finset (Option V) := fun i => (P i).image emb
    have hP_hat_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P_hat i) (P_hat j) :=
      fun i j hij => disjoint_image_of_inj_sf hemb_inj (hP_disj i j hij)
    let C_hat : Finset (Option V) := Finset.univ.biUnion P_hat
    have hC_hat : C_hat = CH.image emb := by
      ext x; simp only [C_hat, P_hat, CH, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨i, z, hz, hx⟩ => ⟨z, ⟨i, hz⟩, hx⟩, fun ⟨z, ⟨i, hz⟩, hx⟩ => ⟨i, z, hz, hx⟩⟩
    have hP_hat_ind : ∀ i : Fin N, IndepNumLe (Ghat.induce (P_hat i : Set (Option V))) b := by
      intro i s hs
      let f : ↥(P_hat i : Set (Option V)) → ↥(P i : Set VH) := fun x =>
        ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
      have hf_val : ∀ x, emb (f x).1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
      have hfinj : Function.Injective f := fun a b' h => Subtype.ext (by rw [← hf_val a, ← hf_val b', h])
      have hs'ind : (H.induce (P i : Set VH)).IsIndepSet ((s.image f : Finset _) : Set _) := by
        intro x hx y hy hxy hadj
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
        have hadj' : Ghat.Adj a.1 b'.1 := by rw [← hf_val a, ← hf_val b']; exact hadj
        exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') (fun h => hxy (congrArg f h)) hadj'
      have hle := hP_ind i (s.image f) hs'ind
      rwa [Finset.card_image_of_injective _ hfinj] at hle
    let D_hat : Fin N → Fin (sStar b) → Finset (Option V) := fun i j => (D_cds i j).image emb
    have hD_hat_pw : ∀ i, Pairwise (fun j₁ j₂ => Disjoint (D_hat i j₁) (D_hat i j₂)) :=
      fun i j₁ j₂ hne => disjoint_image_of_inj_sf hemb_inj (hD_pw i hne)
    have hD_hat_cds : ∀ i j, IsCoreCDS Ghat (P_hat i) (D_hat i j) := by
      intro i j
      rcases hD_cds i j with ⟨hsub, hne, hconn, hdom⟩
      refine ⟨Finset.image_subset_image hsub, hne.image emb, ?_, ?_⟩
      · let e : (D_cds i j : Set VH) ≃ (D_hat i j : Set (Option V)) :=
          { toFun := fun z => ⟨emb z.1, Finset.mem_image_of_mem emb z.2⟩
            invFun := fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
            left_inv := fun z => Subtype.ext (hemb_inj (Finset.mem_image.mp (Finset.mem_image_of_mem emb z.2)).choose_spec.2)
            right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
        let iso : H.induce (D_cds i j : Set VH) ≃g Ghat.induce (D_hat i j : Set (Option V)) :=
          { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
        exact iso.connected_iff.mp hconn
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        rcases hdom z hz with hmem | ⟨d, hd, hdz⟩
        · exact Or.inl (Finset.mem_image_of_mem emb hmem)
        · exact Or.inr ⟨emb d, Finset.mem_image_of_mem emb hd, hdz⟩
    let liftCP : CorePath H CH → CorePath Ghat C_hat := fun p =>
      { verts := p.verts.map emb
        nodup := p.nodup.map hemb_inj
        chain := (List.isChain_map emb).mpr (p.chain.imp fun _ _ h => h)
        two_le_length := by simpa using p.two_le_length
        head_mem := by rw [List.head_map, hC_hat]; exact Finset.mem_image_of_mem emb p.head_mem
        last_mem := by rw [List.getLast_map, hC_hat]; exact Finset.mem_image_of_mem emb p.last_mem
        internal_not_mem := by
          intro x hx hxC
          rw [← List.map_tail, ← List.map_dropLast] at hx
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          rw [hC_hat] at hxC
          rcases Finset.mem_image.mp hxC with ⟨z', hz', hzz'⟩
          exact p.internal_not_mem z hz (hemb_inj hzz' ▸ hz') }
    have hlift_vertSet : ∀ p : CorePath H CH, (liftCP p).vertSet = p.vertSet.image emb := by
      intro p; ext x; simp [liftCP, CorePath.vertSet]
    have hlift_listVerts : ∀ L : List (CorePath H CH),
        pathListVerts (L.map liftCP) = (pathListVerts L).image emb := by
      intro L; induction L with
      | nil => simp
      | cons p L ih => simp [ih, hlift_vertSet, Finset.image_union]
    -- Compulsory 7-vertex bridge path `p_uv` through `some u - none - some v`.
    let p_uv : CorePath Ghat C_hat :=
      let au := anchor (Sum.inr 0)
      let av := anchor (Sum.inr 1)
      let cu := cAnc (Sum.inr 0)
      let cv := cAnc (Sum.inr 1)
      have hauv : au ≠ av := fun h => absurd (Sum.inr.inj (hanchor_inj h)) (by decide)
      have hcuv : cu ≠ cv := fun h => absurd (Sum.inr.inj (hcAnc_inj h)) (by decide)
      have huZ' : u ∈ Z' := Finset.mem_insert_self u _
      have hvZ' : v ∈ Z' := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      { verts := [emb cu, emb au, some u, none, some v, emb av, emb cv]
        nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => hca_ne _ _ (hemb_inj h), hemb_ne_Z' cu u huZ',
              hemb_ne_none cu, hemb_ne_Z' cu v hvZ',
              fun h => hca_ne _ _ (hemb_inj h), fun h => hcuv (hemb_inj h)⟩,
            ⟨hemb_ne_Z' au u huZ', hemb_ne_none au, hemb_ne_Z' au v hvZ',
              fun h => hauv (hemb_inj h), fun h => hca_ne _ _ (hemb_inj h).symm⟩,
            ⟨Option.some_ne_none u, fun h => huv (Option.some.inj h),
              (hemb_ne_Z' av u huZ').symm, (hemb_ne_Z' cv u huZ').symm⟩,
            ⟨(Option.some_ne_none v).symm, (hemb_ne_none av).symm, (hemb_ne_none cv).symm⟩,
            ⟨(hemb_ne_Z' av v hvZ').symm, (hemb_ne_Z' cv v hvZ').symm⟩,
            fun h => hca_ne _ _ (hemb_inj h).symm⟩
        chain := by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          refine ⟨(hcAnc_adj (Sum.inr 0)).symm, (Finset.mem_filter.mp (hanchor_mem (Sum.inr 0))).2.symm,
            Or.inl rfl, Or.inr rfl, (Finset.mem_filter.mp (hanchor_mem (Sum.inr 1))).2, hcAnc_adj (Sum.inr 1)⟩
        two_le_length := by simp
        head_mem := by rw [hC_hat]; exact Finset.mem_image_of_mem emb (hcAnc_C (Sum.inr 0))
        last_mem := by rw [hC_hat]; exact Finset.mem_image_of_mem emb (hcAnc_C (Sum.inr 1))
        internal_not_mem := by
          intro x hx hxC
          simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hC_hat] at hxC
          rcases Finset.mem_image.mp hxC with ⟨w, hwC, hwx⟩
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · have h1 : w = anchor (Sum.inr 0) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inr 0))))).2 (h1 ▸ hwC)
          · exact hemb_ne_Z' w u huZ' hwx
          · exact hemb_ne_none w hwx
          · exact hemb_ne_Z' w v hvZ' hwx
          · have h1 : w = anchor (Sum.inr 1) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inr 1))))).2 (h1 ▸ hwC) }
    have hp_uv_verts : p_uv.vertSet =
        {emb (cAnc (Sum.inr 0)), emb (anchor (Sum.inr 0)), some u, none, some v,
         emb (anchor (Sum.inr 1)), emb (cAnc (Sum.inr 1))} := by
      ext x; simp [p_uv, CorePath.vertSet]
    -- Compulsory 5-vertex `CorePath` for each `z ∈ Z₀`.
    let mkZPath : {z : V // z ∈ Z₀} → CorePath Ghat C_hat := fun z =>
      let a1 := anchor (Sum.inl (z, 0))
      let a2 := anchor (Sum.inl (z, 1))
      let c1 := cAnc (Sum.inl (z, 0))
      let c2 := cAnc (Sum.inl (z, 1))
      have ha12 : a1 ≠ a2 := fun h => absurd (Prod.mk.inj (Sum.inl.inj (hanchor_inj h))).2 (by decide)
      have hc12 : c1 ≠ c2 := fun h => absurd (Prod.mk.inj (Sum.inl.inj (hcAnc_inj h))).2 (by decide)
      have hzZ' : z.1 ∈ Z' := (hZ'_mem z.1).mpr (Or.inr (Or.inr z.2))
      { verts := [emb c1, emb a1, some z.1, emb a2, emb c2]
        nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          refine ⟨⟨fun h => hca_ne _ _ (hemb_inj h), hemb_ne_Z' c1 z.1 hzZ',
              fun h => hca_ne _ _ (hemb_inj h), fun h => hc12 (hemb_inj h)⟩,
            ⟨hemb_ne_Z' a1 z.1 hzZ', fun h => ha12 (hemb_inj h), fun h => hca_ne _ _ (hemb_inj h).symm⟩,
            ⟨(hemb_ne_Z' a2 z.1 hzZ').symm, (hemb_ne_Z' c2 z.1 hzZ').symm⟩,
            fun h => hca_ne _ _ (hemb_inj h).symm⟩
        chain := by
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨(hcAnc_adj (Sum.inl (z, 0))).symm, (Finset.mem_filter.mp (hanchor_mem (Sum.inl (z, 0)))).2.symm,
            (Finset.mem_filter.mp (hanchor_mem (Sum.inl (z, 1)))).2, hcAnc_adj (Sum.inl (z, 1))⟩
        two_le_length := by simp
        head_mem := by rw [hC_hat]; exact Finset.mem_image_of_mem emb (hcAnc_C (Sum.inl (z, 0)))
        last_mem := by rw [hC_hat]; exact Finset.mem_image_of_mem emb (hcAnc_C (Sum.inl (z, 1)))
        internal_not_mem := by
          intro x hx hxC
          simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx
          rw [hC_hat] at hxC
          rcases Finset.mem_image.mp hxC with ⟨w, hwC, hwx⟩
          rcases hx with rfl | rfl | rfl
          · have h1 : w = anchor (Sum.inl (z, 0)) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inl (z, 0)))))).2 (h1 ▸ hwC)
          · exact hemb_ne_Z' w z.1 hzZ' hwx
          · have h1 : w = anchor (Sum.inl (z, 1)) := hemb_inj hwx
            exact (Finset.mem_sdiff.mp (hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inl (z, 1)))))).2 (h1 ▸ hwC) }
    have hmkZ_verts : ∀ z : {z : V // z ∈ Z₀},
        (mkZPath z).vertSet = {emb (cAnc (Sum.inl (z, 0))), emb (anchor (Sum.inl (z, 0))), some z.1,
          emb (anchor (Sum.inl (z, 1))), emb (cAnc (Sum.inl (z, 1)))} := by
      intro z; ext x; simp [mkZPath, CorePath.vertSet]
    let Z_paths : List (CorePath Ghat C_hat) := Z₀.attach.toList.map mkZPath
    have hZ_paths_pw : Z_paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
      refine List.pairwise_map.mpr (Z₀.attach.nodup_toList.imp fun {z₁ z₂} hne => ?_)
      have hzne : z₁.1 ≠ z₂.1 := fun h => hne (Subtype.ext h)
      have hz₁Z' : z₁.1 ∈ Z' := (hZ'_mem z₁.1).mpr (Or.inr (Or.inr z₁.2))
      have hz₂Z' : z₂.1 ∈ Z' := (hZ'_mem z₂.1).mpr (Or.inr (Or.inr z₂.2))
      have hc_eq : ∀ {j₁ j₂}, cAnc (Sum.inl (z₁, j₁)) = cAnc (Sum.inl (z₂, j₂)) → False :=
        fun h => hne (Prod.mk.inj (Sum.inl.inj (hcAnc_inj h))).1
      have ha_eq : ∀ {j₁ j₂}, anchor (Sum.inl (z₁, j₁)) = anchor (Sum.inl (z₂, j₂)) → False :=
        fun h => hne (Prod.mk.inj (Sum.inl.inj (hanchor_inj h))).1
      rw [hmkZ_verts z₁, hmkZ_verts z₂, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h | h
      · exact hc_eq (hemb_inj h)
      · exact hca_ne _ _ (hemb_inj h)
      · exact hemb_ne_Z' _ z₂.1 hz₂Z' h
      · exact hca_ne _ _ (hemb_inj h)
      · exact hc_eq (hemb_inj h)
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact ha_eq (hemb_inj h)
      · exact hemb_ne_Z' _ z₂.1 hz₂Z' h
      · exact ha_eq (hemb_inj h)
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact hemb_ne_Z' _ z₁.1 hz₁Z' h.symm
      · exact hemb_ne_Z' _ z₁.1 hz₁Z' h.symm
      · exact hzne (Option.some.inj h)
      · exact hemb_ne_Z' _ z₁.1 hz₁Z' h.symm
      · exact hemb_ne_Z' _ z₁.1 hz₁Z' h.symm
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact ha_eq (hemb_inj h)
      · exact hemb_ne_Z' _ z₂.1 hz₂Z' h
      · exact ha_eq (hemb_inj h)
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact hc_eq (hemb_inj h)
      · exact hca_ne _ _ (hemb_inj h)
      · exact hemb_ne_Z' _ z₂.1 hz₂Z' h
      · exact hca_ne _ _ (hemb_inj h)
      · exact hc_eq (hemb_inj h)
    have hp_uv_disj_Z : ∀ p ∈ Z_paths, Disjoint p_uv.vertSet p.vertSet := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨z, _, rfl⟩
      have hz_ne_u : z.1 ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp z.2).2).1
      have hz_ne_v : z.1 ≠ v := (Finset.mem_erase.mp z.2).1
      have hzZ' : z.1 ∈ Z' := (hZ'_mem z.1).mpr (Or.inr (Or.inr z.2))
      have huZ' : u ∈ Z' := Finset.mem_insert_self u _
      have hvZ' : v ∈ Z' := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      rw [hp_uv_verts, hmkZ_verts z, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h | h
      · exact Sum.inl_ne_inr (hcAnc_inj (hemb_inj h)).symm
      · exact hca_ne _ _ (hemb_inj h)
      · exact hemb_ne_Z' _ z.1 hzZ' h
      · exact hca_ne _ _ (hemb_inj h)
      · exact Sum.inl_ne_inr (hcAnc_inj (hemb_inj h)).symm
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact Sum.inl_ne_inr (hanchor_inj (hemb_inj h)).symm
      · exact hemb_ne_Z' _ z.1 hzZ' h
      · exact Sum.inl_ne_inr (hanchor_inj (hemb_inj h)).symm
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact hemb_ne_Z' _ u huZ' h.symm
      · exact hemb_ne_Z' _ u huZ' h.symm
      · exact hz_ne_u (Option.some.inj h).symm
      · exact hemb_ne_Z' _ u huZ' h.symm
      · exact hemb_ne_Z' _ u huZ' h.symm
      · exact hemb_ne_none _ h.symm
      · exact hemb_ne_none _ h.symm
      · exact Option.some_ne_none _ h.symm
      · exact hemb_ne_none _ h.symm
      · exact hemb_ne_none _ h.symm
      · exact hemb_ne_Z' _ v hvZ' h.symm
      · exact hemb_ne_Z' _ v hvZ' h.symm
      · exact hz_ne_v (Option.some.inj h).symm
      · exact hemb_ne_Z' _ v hvZ' h.symm
      · exact hemb_ne_Z' _ v hvZ' h.symm
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact Sum.inl_ne_inr (hanchor_inj (hemb_inj h)).symm
      · exact hemb_ne_Z' _ z.1 hzZ' h
      · exact Sum.inl_ne_inr (hanchor_inj (hemb_inj h)).symm
      · exact hca_ne _ _ (hemb_inj h).symm
      · exact Sum.inl_ne_inr (hcAnc_inj (hemb_inj h)).symm
      · exact hca_ne _ _ (hemb_inj h)
      · exact hemb_ne_Z' _ z.1 hzZ' h
      · exact hca_ne _ _ (hemb_inj h)
      · exact Sum.inl_ne_inr (hcAnc_inj (hemb_inj h)).symm
    let Comp_paths : List (CorePath Ghat C_hat) := p_uv :: Z_paths
    have hComp_pw : Comp_paths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      List.pairwise_cons.mpr ⟨hp_uv_disj_Z, hZ_paths_pw⟩
    have hComp_emb : ∀ z : VH, emb z ∈ pathListVerts Comp_paths →
        z ∈ D ∨ ∃ k : I, z = cAnc k := by
      intro z hz
      rcases mem_pathListVerts.mp hz with ⟨p, hp, hzp⟩
      rcases List.mem_cons.mp hp with rfl | hpZ
      · rw [hp_uv_verts] at hzp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzp
        rcases hzp with h | h | h | h | h | h | h
        · exact Or.inr ⟨Sum.inr 0, hemb_inj h⟩
        · exact Or.inl (hemb_inj h ▸ Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inr 0)))
        · exact absurd h (hemb_ne_Z' z u (Finset.mem_insert_self u _))
        · exact absurd h (hemb_ne_none z)
        · exact absurd h (hemb_ne_Z' z v (Finset.mem_insert_of_mem (Finset.mem_insert_self v _)))
        · exact Or.inl (hemb_inj h ▸ Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inr 1)))
        · exact Or.inr ⟨Sum.inr 1, hemb_inj h⟩
      · rcases List.mem_map.mp hpZ with ⟨z₀, _, rfl⟩
        rw [hmkZ_verts z₀] at hzp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzp
        rcases hzp with h | h | h | h | h
        · exact Or.inr ⟨Sum.inl (z₀, 0), hemb_inj h⟩
        · exact Or.inl (hemb_inj h ▸ Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inl (z₀, 0))))
        · exact absurd h (hemb_ne_Z' z z₀.1 ((hZ'_mem z₀.1).mpr (Or.inr (Or.inr z₀.2))))
        · exact Or.inl (hemb_inj h ▸ Finset.mem_image_of_mem anchor (Finset.mem_univ (Sum.inl (z₀, 1))))
        · exact Or.inr ⟨Sum.inl (z₀, 1), hemb_inj h⟩
    let T1_lift := T1_H.map liftCP
    let T2_lift := T2_H.map liftCP
    have hComp_disj_W : Disjoint (pathListVerts Comp_paths) (pathListVerts (T1_lift ++ T2_lift)) := by
      rw [pathListVerts_append, hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union,
        ← pathListVerts_append T1_H T2_H, Finset.disjoint_left]
      intro x hxC hxW
      rcases Finset.mem_image.mp hxW with ⟨w, hwW, rfl⟩
      rcases hComp_emb w hxC with hwD | ⟨k, rfl⟩
      · exact Finset.disjoint_left.mp hW_disjD hwW hwD
      · exact hcAnc_notW k hwW
    let T1_all := Comp_paths ++ T1_lift
    have hT1_lift_pw : T1_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      List.pairwise_map.mpr (hT1_pw.imp fun h => by
        rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
    have hT2_lift_pw : T2_lift.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      List.pairwise_map.mpr (hT2_pw.imp fun h => by
        rw [hlift_vertSet, hlift_vertSet]; exact disjoint_image_of_inj_sf hemb_inj h)
    have hT12_lift_disj : Disjoint (pathListVerts T1_lift) (pathListVerts T2_lift) := by
      rw [hlift_listVerts, hlift_listVerts]; exact disjoint_image_of_inj_sf hemb_inj hT12_disj
    have hT1_all_pw : T1_all.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
      pairwise_disj_append hComp_pw hT1_lift_pw
        (hComp_disj_W.mono_right (fun x hx => by rw [pathListVerts_append]; exact Finset.mem_union_left _ hx))
    have hT12_all_disj : Disjoint (pathListVerts T1_all) (pathListVerts T2_lift) := by
      rw [pathListVerts_append]
      exact Finset.disjoint_union_left.mpr
        ⟨hComp_disj_W.mono_right (fun x hx => by rw [pathListVerts_append]; exact Finset.mem_union_right _ hx),
         hT12_lift_disj⟩
    have hcore_lift : ∀ (L : List (CorePath H CH)), coreGraph hN P L ≤ coreGraph hN P_hat (L.map liftCP) := by
      intro L i j ⟨hne, p, hp, hdir⟩
      refine ⟨hne, liftCP p, List.mem_map_of_mem hp, ?_⟩
      have hcore_eq : ∀ z ∈ CH, coreOf hN P_hat (emb z) = coreOf hN P z := fun z hz =>
        coreOf_eq_of_mem hN hP_hat_disj (Finset.mem_image_of_mem emb (mem_core_coreOf hN hz))
      have hs_eq : (liftCP p).startVert = emb p.startVert := by simp [CorePath.startVert, liftCP, List.head_map]
      have he_eq : (liftCP p).endVert = emb p.endVert := by simp [CorePath.endVert, liftCP, List.getLast_map]
      rw [hs_eq, he_eq, hcore_eq p.startVert p.startVert_mem_C, hcore_eq p.endVert p.endVert_mem_C]
      exact hdir
    have hT1_all_conn : (coreGraph hN P_hat T1_all).Connected :=
      (hT1_conn.mono (hcore_lift T1_H)).mono
        (show coreGraph hN P_hat T1_lift ≤ coreGraph hN P_hat T1_all from
          fun i j ⟨hne, p, hp, hd⟩ => ⟨hne, p, List.mem_append_right _ hp, hd⟩)
    have hT2_lift_conn : (coreGraph hN P_hat T2_lift).Connected := hT2_conn.mono (hcore_lift T2_H)
    have hE_act_char : ∀ x ∈ (Finset.univ \ C_hat) \ pathListInternals T1_all,
        ∃ z : VH, x = emb z ∧ z ∈ LH ∧ z ∉ D := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxE, hxNotT1⟩
      have hxNotC : x ∉ C_hat := (Finset.mem_sdiff.mp hxE).2
      have hxNotComp : x ∉ pathListVerts Comp_paths := fun hmem => by
        have hint : x ∈ pathListInternals Comp_paths := by
          rw [← pathListVerts_sdiff_C]; exact Finset.mem_sdiff.mpr ⟨hmem, hxNotC⟩
        exact hxNotT1 (by rw [pathListInternals_append]; exact Finset.mem_union_left _ hint)
      cases x with
      | none =>
        exact absurd (mem_pathListVerts.mpr ⟨p_uv, List.mem_cons_self, by rw [hp_uv_verts]; simp⟩) hxNotComp
      | some w =>
        have hwNotZ' : w ∉ Z' := fun hwZ' => by
          rcases (hZ'_mem w).mp hwZ' with rfl | rfl | hwZ₀
          · exact hxNotComp (mem_pathListVerts.mpr ⟨p_uv, List.mem_cons_self, by rw [hp_uv_verts]; simp⟩)
          · exact hxNotComp (mem_pathListVerts.mpr ⟨p_uv, List.mem_cons_self, by rw [hp_uv_verts]; simp⟩)
          · exact hxNotComp (mem_pathListVerts.mpr ⟨mkZPath ⟨w, hwZ₀⟩,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨w, hwZ₀⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩),
              by rw [hmkZ_verts ⟨w, hwZ₀⟩]; simp⟩)
        let z : VH := ⟨w, hwNotZ'⟩
        have hzL : z ∈ LH := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzC =>
          hxNotC (by rw [hC_hat]; exact Finset.mem_image_of_mem emb hzC)⟩
        have hzNotD : z ∉ D := fun hzD => by
          rcases Finset.mem_image.mp hzD with ⟨k, _, hkz⟩
          have hmem : emb z ∈ pathListVerts Comp_paths := by
            cases k with
            | inl p =>
              rcases p with ⟨z₀, j⟩
              refine mem_pathListVerts.mpr ⟨mkZPath z₀,
                List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z₀, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩), ?_⟩
              rw [hmkZ_verts z₀]
              fin_cases j
              · simp [show emb z = emb (anchor (Sum.inl (z₀, 0))) from congrArg emb hkz.symm]
              · simp [show emb z = emb (anchor (Sum.inl (z₀, 1))) from congrArg emb hkz.symm]
            | inr j =>
              refine mem_pathListVerts.mpr ⟨p_uv, List.mem_cons_self, ?_⟩
              rw [hp_uv_verts]
              fin_cases j
              · simp [show emb z = emb (anchor (Sum.inr 0)) from congrArg emb hkz.symm]
              · simp [show emb z = emb (anchor (Sum.inr 1)) from congrArg emb hkz.symm]
          exact hxNotComp hmem
        exact ⟨z, rfl, hzL, hzNotD⟩
    let S_hat : Option V → Finset (Option V) := fun x =>
      match x with
      | none => ∅
      | some w =>
        if hw : w ∉ Z' then
          if hzL : (⟨w, hw⟩ : VH) ∈ LH then (Q ⟨⟨w, hw⟩, hzL⟩ \ WH).image emb else ∅
        else ∅
    have hS_hat_eq : ∀ (z : VH) (hzL : z ∈ LH), S_hat (emb z) = (Q ⟨z, hzL⟩ \ WH).image emb := by
      rintro ⟨w, hw⟩ hzL; dsimp only [S_hat, emb]; rw [dif_pos hw, dif_pos hzL]
    refine depth1_comb_and_absorb_hamiltonian hN hb P_hat hP_hat_disj hP_hat_ind D_hat hD_hat_pw hD_hat_cds
      T1_all T2_lift hT1_all_pw hT2_lift_pw hT12_all_disj hT1_all_conn hT2_lift_conn S_hat ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx y hy
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char x hx
      rw [hS_hat_eq z hzL] at hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      change emb q ∈ C_hat; rw [hC_hat]
      exact Finset.mem_image_of_mem emb (hQ_adj_C ⟨z, hzL⟩ q (Finset.mem_sdiff.mp hq).1).2
    · intro x hx
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char x hx
      rw [hS_hat_eq z hzL, Finset.card_image_of_injective _ hemb_inj]
      exact hQ_free ⟨z, hzL⟩
    · intro x hx y hy
      obtain ⟨z, rfl, hzL, _⟩ := hE_act_char x hx
      rw [hS_hat_eq z hzL] at hy
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      exact (hQ_adj_C ⟨z, hzL⟩ q (Finset.mem_sdiff.mp hq).1).1
    · intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨z₁, rfl, hz₁L, _⟩ := hE_act_char x₁ hx₁
      obtain ⟨z₂, rfl, hz₂L, _⟩ := hE_act_char x₂ hx₂
      rw [hS_hat_eq z₁ hz₁L, hS_hat_eq z₂ hz₂L]
      have hzne : (⟨z₁, hz₁L⟩ : {x : VH // x ∈ LH}) ≠ ⟨z₂, hz₂L⟩ :=
        fun h => hne (congrArg emb (congrArg Subtype.val h))
      exact disjoint_image_of_inj_sf hemb_inj ((hQ_disj hzne).mono Finset.sdiff_subset Finset.sdiff_subset)
    · intro x hx
      obtain ⟨z, rfl, hzL, hzNotD⟩ := hE_act_char x hx
      rw [hS_hat_eq z hzL, Finset.disjoint_left]
      intro y hyS hyW
      rcases Finset.mem_image.mp hyS with ⟨q, hq, rfl⟩
      rcases Finset.mem_sdiff.mp hq with ⟨hqQ, hqNotW⟩
      have hW_eq : pathListVerts (T1_all ++ T2_lift) = pathListVerts Comp_paths ∪ WH.image emb := by
        rw [pathListVerts_append, pathListVerts_append, Finset.union_assoc,
          hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union, ← pathListVerts_append T1_H T2_H]
      rw [hW_eq] at hyW
      rcases Finset.mem_union.mp hyW with hcp | hwh
      · rcases hComp_emb q hcp with hqD | ⟨k, rfl⟩
        · exact (Finset.mem_sdiff.mp (hD_sub_L hqD)).2 (hQ_adj_C ⟨z, hzL⟩ q hqQ).2
        · have hne : (⟨z, hzL⟩ : {x : VH // x ∈ LH}) ≠
              ⟨anchor k, hD_sub_L (Finset.mem_image_of_mem anchor (Finset.mem_univ k))⟩ :=
            fun heq => hzNotD (by
              have h1 : z = anchor k := congrArg Subtype.val heq
              rw [h1]; exact Finset.mem_image_of_mem anchor (Finset.mem_univ k))
          exact Finset.disjoint_left.mp (hQ_disj hne) hqQ (hcAnc_Q k)
      · rcases Finset.mem_image.mp hwh with ⟨q', hq'W, hqq'⟩
        exact hqNotW (hemb_inj hqq' ▸ hq'W)
    · intro i
      have hsub : (pathListVerts (T1_all ++ T2_lift) ∪
            ((Finset.univ \ C_hat) \ pathListInternals T1_all).biUnion S_hat) ∩
            Finset.univ.biUnion (D_hat i) ⊆
          ((Finset.univ : Finset (Fin (b + 1))).biUnion
            (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).image emb := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxU, hxD⟩
        rcases Finset.mem_biUnion.mp hxD with ⟨j, _, hxj⟩
        rcases Finset.mem_image.mp hxj with ⟨w, hwD, rfl⟩
        rcases Finset.mem_biUnion.mp (hD_sub_blk i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hwD⟩)) with ⟨r, _, hwr⟩
        refine Finset.mem_image_of_mem emb (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
        rcases Finset.mem_union.mp hxU with hW | hS
        · have hW_eq : pathListVerts (T1_all ++ T2_lift) = pathListVerts Comp_paths ∪ WH.image emb := by
            rw [pathListVerts_append, pathListVerts_append, Finset.union_assoc,
              hlift_listVerts T1_H, hlift_listVerts T2_H, ← Finset.image_union, ← pathListVerts_append T1_H T2_H]
          rw [hW_eq] at hW
          rcases Finset.mem_union.mp hW with hcp | hwh
          · rcases hComp_emb w hcp with hwD' | ⟨k, rfl⟩
            · have hwC : w ∈ CH := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hD_cds i j).1 hwD⟩
              exact absurd hwC (Finset.mem_sdiff.mp (hD_sub_L hwD')).2
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                ⟨Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hcAnc_Q k⟩, hwr⟩)
          · rcases Finset.mem_image.mp hwh with ⟨w', hw'W, hww'⟩
            exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hemb_inj hww' ▸ hw'W, hwr⟩)
        · rcases Finset.mem_biUnion.mp hS with ⟨y, hyAct, hxyS⟩
          obtain ⟨z, rfl, hzL, _⟩ := hE_act_char y hyAct
          rw [hS_hat_eq z hzL] at hxyS
          rcases Finset.mem_image.mp hxyS with ⟨q, hq, hqw⟩
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨⟨z, hzL⟩, Finset.mem_univ _, hemb_inj hqw ▸ (Finset.mem_sdiff.mp hq).1⟩, hwr⟩)
      calc ((pathListVerts (T1_all ++ T2_lift) ∪
              ((Finset.univ \ C_hat) \ pathListInternals T1_all).biUnion S_hat) ∩
              Finset.univ.biUnion (D_hat i)).card
          ≤ (((Finset.univ : Finset (Fin (b + 1))).biUnion
              (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).image emb).card :=
            Finset.card_le_card hsub
        _ = ((Finset.univ : Finset (Fin (b + 1))).biUnion
              (fun r => (WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r))).card :=
            Finset.card_image_of_injective _ hemb_inj
        _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r) ∪ ((Finset.univ.biUnion Q) ∩ blk i r)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ r : Fin (b + 1), ((WH ∩ blk i r).card + ((Finset.univ.biUnion Q) ∩ blk i r).card) :=
            Finset.sum_le_sum fun r _ => Finset.card_union_le _ _
        _ ≤ ∑ _r : Fin (b + 1), (1 + 1) :=
            Finset.sum_le_sum fun r _ => Nat.add_le_add (hT12_blk i r) (hQ_blk i r)
        _ = 2 * b + 2 := by simp; ring

/-- **Toughness bound for `K_{1,d}`-free graphs:**
If `G` is `K_{1,d}`-free (`d ≥ 2`) and `k`-connected, then `G` is `k / (d - 1)`-tough. -/
theorem starFree_isTough_of_isKConnected
    {G : SimpleGraph V} {d k : ℕ}
    (hd : 2 ≤ d) (hsf : IsStarFree G d) (hconn : IsKConnected G k) :
    IsTough G ((k : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
  classical
  intro S hS
  let H := deleteVerts G S
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard_comp : numComponents H = Fintype.card H.ConnectedComponent := by
    unfold numComponents; exact Nat.card_eq_fintype_card
  have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by rwa [← hcard_comp]
  have hnonempty_comp : Nonempty H.ConnectedComponent := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀, _⟩ := (Nonempty.some hnonempty_comp).exists_rep
  let adjComp (s : V) (C : H.ConnectedComponent) : Prop :=
    ∃ x : {v : V // v ∉ S}, H.connectedComponentMk x = C ∧ G.Adj s x.1
  -- Lower bound: every component `C` of `G - S` has at least `k` neighbors in `S`.
  have hlow : ∀ C : H.ConnectedComponent, k ≤ (S.filter (fun s => adjComp s C)).card := by
    intro C
    by_contra hlt
    push Not at hlt
    let N := S.filter (fun s => adjComp s C)
    have hNsub : N ⊆ S := Finset.filter_subset _ _
    have hconnN : (deleteVerts G N).Connected := hconn.2 N hlt
    obtain ⟨x, hxC⟩ := C.exists_rep
    have hne_exists : ∃ C' : H.ConnectedComponent, C' ≠ C := by
      by_contra hall; push Not at hall
      have hle1 : Fintype.card H.ConnectedComponent ≤ 1 := by
        rw [Fintype.card_le_one_iff]; intro a b; rw [hall a, hall b]
      omega
    obtain ⟨C', hC'ne⟩ := hne_exists
    obtain ⟨y, hyC'⟩ := C'.exists_rep
    let x' : {v : V // v ∉ N} := ⟨x.1, fun hxN => x.2 (hNsub hxN)⟩
    let y' : {v : V // v ∉ N} := ⟨y.1, fun hyN => y.2 (hNsub hyN)⟩
    obtain ⟨p⟩ := hconnN x' y'
    have hstay : ∀ {a b : {v : V // v ∉ N}} (q : (deleteVerts G N).Walk a b),
        ∀ (ha : a.1 ∉ S), H.connectedComponentMk ⟨a.1, ha⟩ = C →
        ∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = C := by
      intro a b q
      induction q with
      | nil => intro ha hC; exact ⟨ha, hC⟩
      | @cons u w z huw q' ih =>
        intro hu hC
        have hw_not_S : w.1 ∉ S := fun hwS =>
          w.2 (Finset.mem_filter.mpr ⟨hwS, ⟨⟨u.1, hu⟩, hC, G.symm.symm _ _ huw⟩⟩)
        have hHw : H.connectedComponentMk ⟨w.1, hw_not_S⟩ = C := by
          rw [← hC]
          exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G.symm.symm _ _ huw))
        exact ih hw_not_S hHw
    obtain ⟨_, hyC⟩ := hstay p x.2 hxC
    exact hC'ne (hyC'.symm.trans hyC)
  -- Upper bound: every `s ∈ S` has neighbors in at most `d - 1` components of `G - S`.
  have hhigh : ∀ s ∈ S,
      (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card ≤ d - 1 := by
    intro s _
    let comps := Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)
    let pick (C : H.ConnectedComponent) : {v : V // v ∉ S} :=
      if h : adjComp s C then Classical.choose h else x₀
    have hpick : ∀ C ∈ comps, H.connectedComponentMk (pick C) = C ∧ G.Adj s (pick C).1 := by
      intro C hC
      have hadj : adjComp s C := (Finset.mem_filter.mp hC).2
      simpa [pick, hadj] using Classical.choose_spec hadj
    let L : Finset V := comps.image (fun C => (pick C).1)
    have hinj : Set.InjOn (fun C => (pick C).1) (comps : Set H.ConnectedComponent) := by
      intro C₁ hC₁ C₂ hC₂ heq
      rw [← (hpick C₁ hC₁).1, ← (hpick C₂ hC₂).1, Subtype.ext heq]
    have hLcard : L.card = comps.card := Finset.card_image_of_injOn hinj
    have hL_nbr : ∀ y ∈ L, G.Adj s y := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨C, hC, rfl⟩; exact (hpick C hC).2
    have hL_ind : G.IsIndepSet (L : Set V) := by
      intro u hu v hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨C₂, hC₂, rfl⟩
      have hCeq : C₁ = C₂ := by
        rw [← (hpick C₁ hC₁).1, ← (hpick C₂ hC₂).1]
        exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
      exact huv (by rw [hCeq])
    have hlt : L.card < d := hsf s L hL_nbr hL_ind
    change comps.card ≤ d - 1
    omega
  -- Double counting pairs `(s, C)` with `s ∈ S` and `adjComp s C`.
  have hdouble : ∑ C : H.ConnectedComponent, (S.filter (fun s => adjComp s C)).card =
      ∑ s ∈ S, (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hnat : k * Fintype.card H.ConnectedComponent ≤ (d - 1) * S.card := by
    calc k * Fintype.card H.ConnectedComponent
        = ∑ _C : H.ConnectedComponent, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ C : H.ConnectedComponent, (S.filter (fun s => adjComp s C)).card :=
          Finset.sum_le_sum fun C _ => hlow C
      _ = ∑ s ∈ S, (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card := hdouble
      _ ≤ ∑ _s ∈ S, (d - 1) := Finset.sum_le_sum fun s hs => hhigh s hs
      _ = (d - 1) * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hcard_comp]
  have hdpos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
  have hreal : (k : ℝ) * (Fintype.card H.ConnectedComponent : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ hdpos]
  linarith

/-- **Corollary 2 (Connectivity implies Hamiltonicity for `K_{1,r+1}`-free graphs):**
Every `K_{1,r+1}`-free graph (`r ≥ 1`) with order at least `3` and connectivity
`κ(G) ≥ r * starModThreshold c_conn d_conn r 0` (which is `O(r^6)`) is Hamiltonian. -/
theorem starFree_connectivity_hamiltonian
    {G : SimpleGraph V} {c_conn d_conn r k : ℕ}
    (hc : 1 ≤ c_conn) (hr : 1 ≤ r)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hsf : IsStarFree G (r + 1))
    (hconn : IsKConnected G k)
    (hk : (r : ℝ) * starModThreshold c_conn d_conn r 0 ≤ (k : ℝ)) :
    G.IsHamiltonian := by
  have htough : IsTough G (starModThreshold c_conn d_conn r 0) := by
    have h1 := starFree_isTough_of_isKConnected (by omega : 2 ≤ r + 1) hsf hconn
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hle : starModThreshold c_conn d_conn r 0 ≤ (k : ℝ) / ((r + 1 - 1 : ℕ) : ℝ) := by
      simp only [Nat.add_sub_cancel]
      rw [le_div_iff₀ hrpos]; linarith
    exact h1.mono hle
  refine starFree_modulator_hamiltonian hc hr hPack hcard ⟨∅, by simp, ?_⟩ htough
  intro x I hI_nbr hI_ind
  let I' : Finset V := I.image Subtype.val
  have hI'sub : ∀ y ∈ I', G.Adj x.1 y := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact hI_nbr a ha
  have hI'ind : G.IsIndepSet (I' : Set V) := by
    intro a ha b' hb' hab hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
    exact hI_ind (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg Subtype.val h)) hadj
  have hlt := hsf x.1 I' hI'sub hI'ind
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hlt

/-- **Connectivity implies Hamilton-connectedness for `K_{1,r+1}`-free graphs.** -/
theorem starFree_connectivity_hamiltonConnected
    {G : SimpleGraph V} {c_conn d_conn r k : ℕ}
    (hc : 1 ≤ c_conn) (hr : 1 ≤ r)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hsf : IsStarFree G (r + 1))
    (hconn : IsKConnected G k)
    (hk : (r : ℝ) * (starModThreshold c_conn d_conn r 0 + 1) ≤ (k : ℝ)) :
    IsHamiltonConnected G := by
  have htough : IsTough G (starModThreshold c_conn d_conn r 0 + 1) := by
    have h1 := starFree_isTough_of_isKConnected (by omega : 2 ≤ r + 1) hsf hconn
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hle : starModThreshold c_conn d_conn r 0 + 1 ≤ (k : ℝ) / ((r + 1 - 1 : ℕ) : ℝ) := by
      simp only [Nat.add_sub_cancel]
      rw [le_div_iff₀ hrpos]; linarith
    exact h1.mono hle
  refine starFree_modulator_hamiltonConnected hc hr hPack hcard ⟨∅, by simp, ?_⟩ htough
  intro x I hI_nbr hI_ind
  let I' : Finset V := I.image Subtype.val
  have hI'sub : ∀ y ∈ I', G.Adj x.1 y := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact hI_nbr a ha
  have hI'ind : G.IsIndepSet (I' : Set V) := by
    intro a ha b' hb' hab hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
    exact hI_ind (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg Subtype.val h)) hadj
  have hlt := hsf x.1 I' hI'sub hI'ind
  rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hlt

/-- **Kaiser–Vrána Conjecture 1.4 (Line graphs of rank-`r` hypergraphs):**
If `H` is a finite rank-`r` hypergraph (`r ≥ 1`) with at least `3` hyperedges whose line graph
`L(H)` is `k`-connected with `k ≥ r * starModThreshold c_conn d_conn r 0` (which is `O(r^6)` at
`c_conn = 6, d_conn = 6`), then `L(H)` is Hamiltonian. -/
theorem kaiserVrana_rankR_lineGraph_hamiltonian
    {U E : Type u} [Fintype E] [DecidableEq E] [DecidableEq U]
    {c_conn d_conn r k : ℕ}
    (hc : 1 ≤ c_conn) (hr : 1 ≤ r)
    (hPack : TConnectorPacker c_conn d_conn)
    (edges : E → Finset U) (hrank : ∀ e : E, (edges e).card ≤ r)
    (hcard : 3 ≤ Fintype.card E)
    (hconn : IsKConnected (hypergraphLineGraph edges) k)
    (hk : (r : ℝ) * starModThreshold c_conn d_conn r 0 ≤ (k : ℝ)) :
    (hypergraphLineGraph edges).IsHamiltonian :=
  starFree_connectivity_hamiltonian hc hr hPack hcard (hypergraphLineGraph_isStarFree edges hrank) hconn hk

/-- **Kaiser–Vrána (Hamilton-connectedness for line graphs of rank-`r` hypergraphs).** -/
theorem kaiserVrana_rankR_lineGraph_hamiltonConnected
    {U E : Type u} [Fintype E] [DecidableEq E] [DecidableEq U]
    {c_conn d_conn r k : ℕ}
    (hc : 1 ≤ c_conn) (hr : 1 ≤ r)
    (hPack : TConnectorPacker c_conn d_conn)
    (edges : E → Finset U) (hrank : ∀ e : E, (edges e).card ≤ r)
    (hcard : 3 ≤ Fintype.card E)
    (hconn : IsKConnected (hypergraphLineGraph edges) k)
    (hk : (r : ℝ) * (starModThreshold c_conn d_conn r 0 + 1) ≤ (k : ℝ)) :
    IsHamiltonConnected (hypergraphLineGraph edges) :=
  starFree_connectivity_hamiltonConnected hc hr hPack hcard (hypergraphLineGraph_isStarFree edges hrank) hconn hk

/-- **Concrete `c_conn = 6, d_conn = 6` instantiation of Theorem 1 (Hamiltonicity):**
`18,000,000 b^5 + 1000 b^2 h`-toughness suffices for `K_{1,b+1}`-free + `h`-modulator graphs. -/
theorem starFree_modulator_hamiltonian_6_6
    {G : SimpleGraph V} {b h : ℕ} (hb : 1 ≤ b)
    (hPack : TConnectorPacker 6 6)
    (hcard : 3 ≤ Fintype.card V)
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (htough : IsTough G (18000000 * (b : ℝ) ^ 5 + 1000 * (b : ℝ) ^ 2 * (h : ℝ))) :
    G.IsHamiltonian :=
  starFree_modulator_hamiltonian (by omega) hb hPack hcard hmod
    (htough.mono (starModThreshold_6_6_le hb))

/-- **Concrete `c_conn = 6, d_conn = 6` instantiation of Kaiser–Vrána Conjecture 1.4:**
`18,000,000 r^6`-connectivity forces Hamiltonicity in line graphs of rank-`r` hypergraphs. -/
theorem kaiserVrana_rankR_lineGraph_hamiltonian_6_6
    {U E : Type u} [Fintype E] [DecidableEq E] [DecidableEq U]
    {r k : ℕ} (hr : 1 ≤ r)
    (hPack : TConnectorPacker 6 6)
    (edges : E → Finset U) (hrank : ∀ e : E, (edges e).card ≤ r)
    (hcard : 3 ≤ Fintype.card E)
    (hconn : IsKConnected (hypergraphLineGraph edges) k)
    (hk : 18000000 * (r : ℝ) ^ 6 ≤ (k : ℝ)) :
    (hypergraphLineGraph edges).IsHamiltonian := by
  refine kaiserVrana_rankR_lineGraph_hamiltonian (by omega) hr hPack edges hrank hcard hconn ?_
  have h1 := starModThreshold_6_6_le (h := 0) hr
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  simp only [Nat.cast_zero, mul_zero, add_zero] at h1
  calc (r : ℝ) * starModThreshold 6 6 r 0
      ≤ (r : ℝ) * (18000000 * (r : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h1 hr0
    _ = 18000000 * (r : ℝ) ^ 6 := by ring
    _ ≤ (k : ℝ) := hk

end StarFreeModulator

/-!
## Section 5: Clique-Join Extension (Lemma 3.1)
-/

section CliqueJoinExtension

variable {V₁ : Type u} [Fintype V₁] [DecidableEq V₁]

/-- Core packing in a clique join `J = A ∨ K_k` where `A` is `K_{1,b+1}`-free and `V₁` is nonempty:
if `δ(J) ≥ 2τ > 2bm - 1 + m`, then `J` admits `N ≥ 1` disjoint `m`-connected `α ≤ b` cores
whose exterior `E = V(J) \ C` lies in `V(A)` and has `Δ(J[E]) < 2bm`. -/
theorem cliqueJoin_core_packing
    {A : SimpleGraph V₁} [DecidableRel A.Adj] {b m k : ℕ} {τ : ℝ}
    [DecidableRel (graphJoin A (⊤ : SimpleGraph (Fin k))).Adj]
    (hb : 1 ≤ b) (hm : 1 ≤ m)
    (hV₁_ne : Nonempty V₁)
    (hsfA : IsStarFree A (b + 1))
    (hdeg : ∀ x : V₁ ⊕ Fin k, 2 * τ ≤ ((graphJoin A (⊤ : SimpleGraph (Fin k))).degree x : ℝ))
    (hτ_gt : ((2 * b * m - 1 + m : ℕ) : ℝ) < 2 * τ) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (P : Fin N → Finset (V₁ ⊕ Fin k)),
      (∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, IndepNumLe ((graphJoin A (⊤ : SimpleGraph (Fin k))).induce (P i : Set _)) b) ∧
      (∀ i : Fin N, IsKConnected ((graphJoin A (⊤ : SimpleGraph (Fin k))).induce (P i : Set _)) m) ∧
      ∀ x : ↥((Finset.univ \ coreUnion P : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k)),
        ((graphJoin A (⊤ : SimpleGraph (Fin k))).induce
          ((Finset.univ \ coreUnion P : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k))).degree x < 2 * b * m := by
  classical
  let J : SimpleGraph (V₁ ⊕ Fin k) := graphJoin A (⊤ : SimpleGraph (Fin k))
  let K_set : Finset (V₁ ⊕ Fin k) := (Finset.univ : Finset (Fin k)).image Sum.inr
  obtain ⟨N_A, P_A, _, hPA_disj, hPA_ind, hPA_conn, hEA_deg⟩ :=
    starFree_maximal_core_packing hb hm hsfA (Finset.univ : Finset V₁)
  -- Helper: every `Sum.inr j` is adjacent in `J` to every other vertex of `V₁ ⊕ Fin k`.
  have hinr_univ : ∀ (j : Fin k) (y : V₁ ⊕ Fin k), Sum.inr j ≠ y → J.Adj (Sum.inr j) y := by
    intro j y hne
    cases y with
    | inl _ => trivial
    | inr j' => exact fun h => hne (congrArg Sum.inr h)
  -- Helper: any subset of `V₁` induced in `A` is isomorphic to its `Sum.inl` image induced in `J`.
  have hinl_iso : ∀ U : Finset V₁,
      A.induce (U : Set V₁) ≃g J.induce ((U.image Sum.inl : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k)) := by
    intro U
    let e : ↥(U : Set V₁) ≃ ↥((U.image Sum.inl : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k)) :=
      { toFun := fun x => ⟨Sum.inl x.1, Finset.mem_image_of_mem Sum.inl x.2⟩
        invFun := fun y =>
          ⟨(Finset.mem_image.mp y.2).choose, (Finset.mem_image.mp y.2).choose_spec.1⟩
        left_inv := fun x => Subtype.ext (Sum.inl.inj
          (Finset.mem_image.mp (Finset.mem_image_of_mem Sum.inl x.2)).choose_spec.2)
        right_inv := fun y => Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
    exact { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
  by_cases hNA : 1 ≤ N_A
  · -- Case 1: `N_A ≥ 1` — absorb `K_set` into core `0`!
    let P : Fin N_A → Finset (V₁ ⊕ Fin k) := fun i =>
      if i.1 = 0 then (P_A i).image Sum.inl ∪ K_set else (P_A i).image Sum.inl
    have hK_disj_inl : ∀ U : Finset V₁, Disjoint (U.image Sum.inl) K_set := fun U => by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    have hP_disj : ∀ i j : Fin N_A, i ≠ j → Disjoint (P i) (P j) := by
      intro i j hij
      have hinl_disj : Disjoint ((P_A i).image (Sum.inl : V₁ → V₁ ⊕ Fin k)) ((P_A j).image Sum.inl) :=
        disjoint_image_of_inj_sf Sum.inl_injective (hPA_disj hij)
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
      · simp only [P, if_pos hi0, if_neg hj0]
        exact Finset.disjoint_union_left.mpr ⟨hinl_disj, (hK_disj_inl (P_A j)).symm⟩
      · simp only [P, if_neg hi0, if_pos hj0]
        exact Finset.disjoint_union_right.mpr ⟨hinl_disj, hK_disj_inl (P_A i)⟩
      · simp only [P, if_neg hi0, if_neg hj0]; exact hinl_disj
    have hP_ind : ∀ i : Fin N_A, IndepNumLe (J.induce (P i : Set _)) b := by
      intro i s hs
      by_cases hi0 : i.1 = 0
      · by_cases hhitK : ∃ x ∈ s, x.1 ∈ K_set
        · obtain ⟨x, hxs, hxK⟩ := hhitK
          rcases Finset.mem_image.mp hxK with ⟨j, _, hxj⟩
          have hle1 : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b' hb' => by
            have ha_eq : a = x := by
              by_contra hne
              have hadj : J.Adj x.1 a.1 := hxj ▸ hinr_univ j a.1 (fun h => hne (Subtype.ext (hxj.symm.trans h).symm))
              exact hs (Finset.mem_coe.mpr hxs) (Finset.mem_coe.mpr ha) (Ne.symm hne) hadj
            have hb_eq : b' = x := by
              by_contra hne
              have hadj : J.Adj x.1 b'.1 := hxj ▸ hinr_univ j b'.1 (fun h => hne (Subtype.ext (hxj.symm.trans h).symm))
              exact hs (Finset.mem_coe.mpr hxs) (Finset.mem_coe.mpr hb') (Ne.symm hne) hadj
            exact ha_eq.trans hb_eq.symm
          omega
        · push Not at hhitK
          have hx_in : ∀ x : {x : ↥(P i : Set (V₁ ⊕ Fin k)) // x ∈ s}, x.1.1 ∈ (P_A i).image Sum.inl := fun x => by
            have hmem : x.1.1 ∈ P i := x.1.2
            simp only [P, if_pos hi0, Finset.mem_union] at hmem
            exact hmem.resolve_right (hhitK x.1 x.2)
          let f : {x : ↥(P i : Set (V₁ ⊕ Fin k)) // x ∈ s} → ↥(P_A i : Set V₁) := fun x =>
            ⟨(Finset.mem_image.mp (hx_in x)).choose, (Finset.mem_image.mp (hx_in x)).choose_spec.1⟩
          have hf_val : ∀ x, Sum.inl (f x).1 = x.1.1 := fun x =>
            (Finset.mem_image.mp (hx_in x)).choose_spec.2
          have hfinj : Function.Injective f := fun a b' h =>
            Subtype.ext (Subtype.ext (by rw [← hf_val a, ← hf_val b', h]))
          have hindA : (A.induce (P_A i : Set V₁)).IsIndepSet
              (((Finset.univ : Finset {x : ↥(P i : Set _) // x ∈ s}).image f : Finset _) : Set _) := by
            intro u hu v hv huv hadj
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b', _, rfl⟩
            have hadjJ : J.Adj a.1.1 b'.1.1 := by rw [← hf_val a, ← hf_val b']; exact hadj
            exact hs (Finset.mem_coe.mpr a.2) (Finset.mem_coe.mpr b'.2)
              (fun h => huv (congrArg f (Subtype.ext h))) hadjJ
          have hle := hPA_ind i _ hindA
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_coe] at hle
          exact hle
      · have hPi : P i = (P_A i).image Sum.inl := by simp [P, hi0]
        let iso := hinl_iso (P_A i)
        let f : ↥(P i : Set _) → ↥(P_A i : Set V₁) := fun x => iso.symm ⟨x.1, hPi ▸ x.2⟩
        have hfinj : Function.Injective f := fun a b' h => Subtype.ext (congrArg (fun z => z.1) (iso.symm.injective h))
        have hindA : (A.induce (P_A i : Set V₁)).IsIndepSet ((s.image f : Finset _) : Set _) := by
          intro u hu v hv huv hadj
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨b', hb', rfl⟩
          have hadjJ := iso.symm.map_rel_iff.mp hadj
          exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') (fun h => huv (congrArg f h)) hadjJ
        have hle := hPA_ind i (s.image f) hindA
        rwa [Finset.card_image_of_injective _ hfinj] at hle
    have hP_conn : ∀ i : Fin N_A, IsKConnected (J.induce (P i : Set _)) m := by
      intro i
      by_cases hi0 : i.1 = 0
      · have hPi : P i = (P_A i).image Sum.inl ∪ K_set := by simp [P, hi0]
        have hcard_gt : m < Fintype.card ↥(P i : Set (V₁ ⊕ Fin k)) := by
          have h1 : m < (P_A i).card := by simpa using (hPA_conn i).1
          have h2 : (P_A i).card ≤ (P i).card := by
            rw [hPi, Finset.card_union_of_disjoint (hK_disj_inl (P_A i)),
              Finset.card_image_of_injective _ Sum.inl_injective]; omega
          simpa using lt_of_lt_of_le h1 h2
        refine ⟨hcard_gt, fun S hS => ?_⟩
        by_cases hKrem : ∃ j : Fin k, ∃ hj : Sum.inr j ∈ P i, (⟨Sum.inr j, hj⟩ : ↥(P i : Set _)) ∉ S
        · obtain ⟨j, hj, hjS⟩ := hKrem
          let y₀ : {x : ↥(P i : Set _) // x ∉ S} := ⟨⟨Sum.inr j, hj⟩, hjS⟩
          have : Nonempty {x : ↥(P i : Set _) // x ∉ S} := ⟨y₀⟩
          refine SimpleGraph.Connected.mk fun a b' => ?_
          have hreach : ∀ x : {x : ↥(P i : Set _) // x ∉ S},
              (deleteVerts (J.induce (P i : Set _)) S).Reachable y₀ x := fun x => by
            by_cases hxy : y₀ = x
            · rw [hxy]
            · exact SimpleGraph.Adj.reachable (hinr_univ j x.1.1 (fun h => hxy (Subtype.ext (Subtype.ext h))))
          exact (hreach a).symm.trans (hreach b')
        · push Not at hKrem
          let S_A : Finset ↥(P_A i : Set V₁) :=
            Finset.univ.filter (fun z : ↥(P_A i : Set V₁) =>
              ∃ hz : Sum.inl z.1 ∈ P i, (⟨Sum.inl z.1, hz⟩ : ↥(P i : Set _)) ∈ S)
          have hSA_lt : S_A.card < m := by
            let g : ↥(P_A i : Set V₁) → ↥(P i : Set (V₁ ⊕ Fin k)) := fun z =>
              ⟨Sum.inl z.1, by rw [hPi]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl z.2)⟩
            have hginj : Function.Injective g := fun a b' h => Subtype.ext (Sum.inl.inj (congrArg (fun z => z.1) h))
            have hsub : S_A.image g ⊆ S := by
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
              obtain ⟨_, hmem⟩ := (Finset.mem_filter.mp hz).2
              exact hmem
            rw [← Finset.card_image_of_injective S_A hginj]
            exact lt_of_le_of_lt (Finset.card_le_card hsub) hS
          have hconnA := (hPA_conn i).2 S_A hSA_lt
          have hx_inl : ∀ x : {x : ↥(P i : Set (V₁ ⊕ Fin k)) // x ∉ S}, x.1.1 ∈ (P_A i).image Sum.inl := by
            intro x
            have hmem : x.1.1 ∈ (P_A i).image Sum.inl ∪ K_set := hPi ▸ x.1.2
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact h1
            · rcases Finset.mem_image.mp h2 with ⟨j, _, hjx⟩
              have hxe : x.1 = ⟨Sum.inr j, hjx ▸ x.1.2⟩ := Subtype.ext hjx.symm
              exact absurd (hxe ▸ hKrem j (hjx ▸ x.1.2)) x.2
          let e : {x : ↥(P i : Set (V₁ ⊕ Fin k)) // x ∉ S} ≃ {z : ↥(P_A i : Set V₁) // z ∉ S_A} :=
            { toFun := fun x =>
                ⟨⟨(Finset.mem_image.mp (hx_inl x)).choose, (Finset.mem_image.mp (hx_inl x)).choose_spec.1⟩, fun hmem => by
                  obtain ⟨hz, hSmem⟩ := (Finset.mem_filter.mp hmem).2
                  have heq : (⟨Sum.inl (Finset.mem_image.mp (hx_inl x)).choose, hz⟩ : ↥(P i : Set (V₁ ⊕ Fin k))) = x.1 :=
                    Subtype.ext (Finset.mem_image.mp (hx_inl x)).choose_spec.2
                  exact x.2 (heq ▸ hSmem)⟩
              invFun := fun z =>
                have hzP : Sum.inl z.1.1 ∈ P i := by rw [hPi]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl z.1.2)
                ⟨⟨Sum.inl z.1.1, hzP⟩, fun hSmem => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzP, hSmem⟩)⟩
              left_inv := fun x => Subtype.ext (Subtype.ext (Finset.mem_image.mp (hx_inl x)).choose_spec.2)
              right_inv := fun z => Subtype.ext (Subtype.ext (Sum.inl.inj
                (Finset.mem_image.mp (hx_inl _)).choose_spec.2)) }
          let iso : deleteVerts (J.induce (P i : Set (V₁ ⊕ Fin k))) S ≃g deleteVerts (A.induce (P_A i : Set V₁)) S_A :=
            { toEquiv := e
              map_rel_iff' := fun {a b'} => by
                have ha : Sum.inl (e a).1.1 = a.1.1 := (Finset.mem_image.mp (hx_inl a)).choose_spec.2
                have hb' : Sum.inl (e b').1.1 = b'.1.1 := (Finset.mem_image.mp (hx_inl b')).choose_spec.2
                show A.Adj (e a).1.1 (e b').1.1 ↔ J.Adj a.1.1 b'.1.1
                rw [← ha, ← hb']; rfl }
          exact iso.connected_iff.mpr hconnA
      · have hPi : P i = (P_A i).image Sum.inl := by simp [P, hi0]
        let iso := hinl_iso (P_A i)
        have hconn_img : IsKConnected (J.induce (((P_A i).image Sum.inl : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k))) m := by
          refine ⟨by rw [← Fintype.card_congr iso.toEquiv]; exact (hPA_conn i).1, fun S hS => ?_⟩
          let S' := S.image iso.symm
          have hS'_lt : S'.card < m := by rwa [Finset.card_image_of_injective _ iso.symm.injective]
          have hconnA := (hPA_conn i).2 S' hS'_lt
          let e' : {x : ↥(P_A i : Set V₁) // x ∉ S'} ≃
              {y : ↥(((P_A i).image Sum.inl : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k)) // y ∉ S} :=
            { toFun := fun x => ⟨iso x.1, fun h => x.2 (Finset.mem_image.mpr ⟨iso x.1, h, iso.symm_apply_apply x.1⟩)⟩
              invFun := fun y => ⟨iso.symm y.1, fun h => by
                rcases Finset.mem_image.mp h with ⟨y', hy', heq⟩
                exact y.2 (iso.symm.injective heq ▸ hy')⟩
              left_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (iso.apply_symm_apply y.1) }
          let iso' : deleteVerts (A.induce (P_A i : Set V₁)) S' ≃g
              deleteVerts (J.induce (((P_A i).image Sum.inl : Finset (V₁ ⊕ Fin k)) : Set (V₁ ⊕ Fin k))) S :=
            { toEquiv := e', map_rel_iff' := fun {a b'} => iso.map_rel_iff }
          exact iso'.connected_iff.mp hconnA
        rw [hPi]; exact hconn_img
    refine ⟨N_A, hNA, P, hP_disj, hP_ind, hP_conn, fun x => ?_⟩
    have hx_notK : x.1 ∉ K_set := fun hxK => (Finset.mem_sdiff.mp x.2).2 (by
      refine Finset.mem_biUnion.mpr ⟨⟨0, hNA⟩, Finset.mem_univ _, ?_⟩
      simp [P, hxK])
    obtain ⟨v, hxv⟩ : ∃ v : V₁, x.1 = Sum.inl v := by
      cases hx : x.1 with
      | inl v => exact ⟨v, rfl⟩
      | inr j => exact absurd (hx ▸ Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j)) hx_notK
    let E_A : Finset V₁ := Finset.univ \ Finset.univ.biUnion P_A
    have hE_eq : Finset.univ \ coreUnion P = E_A.image Sum.inl := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, coreUnion, Finset.mem_biUnion,
        not_exists, E_A, Finset.mem_image]
      cases z with
      | inl u =>
        constructor
        · intro hu
          refine ⟨u, fun i hui => hu i ?_, rfl⟩
          by_cases hi0 : i.1 = 0
          · simp only [P, if_pos hi0]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hui)
          · simp only [P, if_neg hi0]; exact Finset.mem_image_of_mem Sum.inl hui
        · rintro ⟨u', hu', huu'⟩ i hi
          have heq : u' = u := Sum.inl.inj huu'
          subst heq
          by_cases hi0 : i.1 = 0
          · simp only [P, if_pos hi0, Finset.mem_union] at hi
            rcases hi with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨w, hw, hwu⟩
              exact hu' i (Sum.inl.inj hwu ▸ hw)
            · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
          · simp only [P, if_neg hi0] at hi
            rcases Finset.mem_image.mp hi with ⟨w, hw, hwu⟩
            exact hu' i (Sum.inl.inj hwu ▸ hw)
      | inr j =>
        constructor
        · intro hj
          exfalso; apply hj ⟨0, hNA⟩
          simp only [P, ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j))
        · rintro ⟨_, _, h⟩; exact False.elim (Sum.inl_ne_inr h)
    let E_J : Finset (V₁ ⊕ Fin k) := Finset.univ \ coreUnion P
    have hsub : (((J.induce (E_J : Set (V₁ ⊕ Fin k))).neighborFinset x)).card ≤
        ((insert v (A.neighborFinset v)) ∩ E_A).card := by
      have hy_img : ∀ y : ↥(E_J : Set (V₁ ⊕ Fin k)), y.1 ∈ E_A.image Sum.inl := fun y => by
        rw [← hE_eq]; exact y.2
      let g : ↥(E_J : Set (V₁ ⊕ Fin k)) → V₁ := fun y => (Finset.mem_image.mp (hy_img y)).choose
      have hg_val : ∀ y, Sum.inl (g y) = y.1 := fun y => (Finset.mem_image.mp (hy_img y)).choose_spec.2
      have hg_EA : ∀ y, g y ∈ E_A := fun y => (Finset.mem_image.mp (hy_img y)).choose_spec.1
      have hginj : Function.Injective g := fun a b' h => Subtype.ext (by rw [← hg_val a, ← hg_val b', h])
      have hsub' : ((J.induce (E_J : Set (V₁ ⊕ Fin k))).neighborFinset x).image g ⊆ insert v (A.neighborFinset v) ∩ E_A := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        have hadjJ : J.Adj x.1 y.1 := ((J.induce (E_J : Set (V₁ ⊕ Fin k))).mem_neighborFinset x y).mp hy
        rw [hxv, ← hg_val y] at hadjJ
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ((A.mem_neighborFinset v (g y)).mpr hadjJ), hg_EA y⟩
      rw [← Finset.card_image_of_injective _ hginj]
      exact Finset.card_le_card hsub'
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt hsub (hEA_deg v)
  · -- Case 2: `N_A = 0`!
    have hNA0 : N_A = 0 := by omega
    have hEA_univ : (Finset.univ : Finset V₁) \ Finset.univ.biUnion P_A = Finset.univ := by
      ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists, iff_true]
      intro i; exact absurd i.2 (by omega)
    have hA_deg : ∀ v : V₁, A.degree v < 2 * b * m := fun v => by
      have h1 := hEA_deg v
      rw [hEA_univ, Finset.inter_univ] at h1
      rw [← A.card_neighborFinset_eq_degree]
      exact lt_of_le_of_lt (Finset.card_le_card (Finset.subset_insert v _)) h1
    by_cases hmk : m < k
    · -- Subcase 2a: `m < k` — `K_set` is a single `m`-connected `α ≤ 1 ≤ b` core!
      let P : Fin 1 → Finset (V₁ ⊕ Fin k) := fun _ => K_set
      have hP_disj : ∀ i j : Fin 1, i ≠ j → Disjoint (P i) (P j) := fun i j hij =>
        absurd (Subsingleton.elim i j) hij
      have hP_ind : ∀ i : Fin 1, IndepNumLe (J.induce (P i : Set _)) b := fun _ s hs => by
        have hle1 : s.card ≤ 1 := Finset.card_le_one.mpr fun a ha b' hb' => by
          by_contra hne
          rcases Finset.mem_image.mp a.2 with ⟨j, _, hja⟩
          have hadj : J.Adj a.1 b'.1 := hja ▸ hinr_univ j b'.1 (fun h => hne (Subtype.ext (hja.symm.trans h)))
          exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hne hadj
        omega
      have hP_conn : ∀ i : Fin 1, IsKConnected (J.induce (P i : Set _)) m := fun _ => by
        have hcardK : Fintype.card ↥(K_set : Set (V₁ ⊕ Fin k)) = k := by
          simp only [Finset.coe_sort_coe, Fintype.card_coe, K_set,
            Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
        refine ⟨by rw [hcardK]; exact hmk, fun S hS => ?_⟩
        have hne : (Finset.univ \ S).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcardK]; omega
        obtain ⟨y₀, hy₀⟩ := hne
        have : Nonempty {x : ↥(K_set : Set _) // x ∉ S} := ⟨⟨y₀, (Finset.mem_sdiff.mp hy₀).2⟩⟩
        refine SimpleGraph.Connected.mk fun a b' => ?_
        by_cases hab : a = b'
        · rw [hab]
        · rcases Finset.mem_image.mp a.1.2 with ⟨j, _, hja⟩
          refine SimpleGraph.Adj.reachable ?_
          show J.Adj a.1.1 b'.1.1
          rw [← hja]
          exact hinr_univ j b'.1.1 (fun h => hab (Subtype.ext (Subtype.ext (hja.symm.trans h))))
      refine ⟨1, le_rfl, P, hP_disj, hP_ind, hP_conn, fun x => ?_⟩
      have hE_eq : Finset.univ \ coreUnion P = (Finset.univ : Finset V₁).image Sum.inl := by
        ext z; cases z with
        | inl v =>
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, coreUnion, P, Finset.mem_biUnion,
            K_set, Finset.mem_image]
          exact ⟨fun _ => ⟨v, rfl⟩, fun _ ⟨_, j, hj⟩ => Sum.inl_ne_inr hj.symm⟩
        | inr j =>
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, coreUnion, P, Finset.mem_biUnion,
            K_set, Finset.mem_image, reduceCtorEq, and_false, exists_false, iff_false, not_not]
          exact ⟨0, j, rfl⟩
      let E_J : Finset (V₁ ⊕ Fin k) := Finset.univ \ coreUnion P
      have hy_img : ∀ y : ↥(E_J : Set (V₁ ⊕ Fin k)), y.1 ∈ (Finset.univ : Finset V₁).image Sum.inl := fun y => by
        rw [← hE_eq]; exact y.2
      obtain ⟨v, hxv⟩ : ∃ v : V₁, x.1 = Sum.inl v := by
        rcases Finset.mem_image.mp (hy_img x) with ⟨v, _, hvx⟩; exact ⟨v, hvx.symm⟩
      let g : ↥(E_J : Set (V₁ ⊕ Fin k)) → V₁ := fun y => (Finset.mem_image.mp (hy_img y)).choose
      have hg_val : ∀ y, Sum.inl (g y) = y.1 := fun y => (Finset.mem_image.mp (hy_img y)).choose_spec.2
      have hginj : Function.Injective g := fun a b' h => Subtype.ext (by rw [← hg_val a, ← hg_val b', h])
      have hsub : ((J.induce (E_J : Set (V₁ ⊕ Fin k))).neighborFinset x).image g ⊆ A.neighborFinset v := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
        have hadjJ : J.Adj x.1 y.1 := ((J.induce (E_J : Set (V₁ ⊕ Fin k))).mem_neighborFinset x y).mp hy
        rw [hxv, ← hg_val y] at hadjJ
        exact (A.mem_neighborFinset v (g y)).mpr hadjJ
      have hle : (J.induce (E_J : Set (V₁ ⊕ Fin k))).degree x ≤ A.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← Finset.card_image_of_injective _ hginj]
        exact Finset.card_le_card hsub
      exact lt_of_le_of_lt hle (hA_deg v)
    · -- Subcase 2b: `k ≤ m` — impossible because `deg_J(inl v) ≤ (2bm - 1) + k < 2τ`!
      exfalso
      obtain ⟨v⟩ := hV₁_ne
      have hsub : J.neighborFinset (Sum.inl v) ⊆ (A.neighborFinset v).image Sum.inl ∪ K_set := by
        intro z hz
        have hadj : J.Adj (Sum.inl v) z := (J.mem_neighborFinset _ _).mp hz
        cases z with
        | inl u => exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl ((A.mem_neighborFinset v u).mpr hadj))
        | inr j => exact Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr (Finset.mem_univ j))
      have hdeg_le : J.degree (Sum.inl v) ≤ A.degree v + k := by
        rw [← J.card_neighborFinset_eq_degree, ← A.card_neighborFinset_eq_degree]
        calc (J.neighborFinset (Sum.inl v)).card
            ≤ ((A.neighborFinset v).image Sum.inl ∪ K_set).card := Finset.card_le_card hsub
          _ ≤ ((A.neighborFinset v).image Sum.inl).card + K_set.card := Finset.card_union_le _ _
          _ = (A.neighborFinset v).card + k := by
              rw [Finset.card_image_of_injective _ Sum.inl_injective,
                Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have h1 : A.degree v < 2 * b * m := hA_deg v
      have h2 : J.degree (Sum.inl v) ≤ 2 * b * m - 1 + m := by omega
      have h2R : (J.degree (Sum.inl v) : ℝ) ≤ ((2 * b * m - 1 + m : ℕ) : ℝ) := by exact_mod_cast h2
      linarith [hdeg (Sum.inl v)]

/-- **Lemma 3.1 (Clique-Join Extension — Hamiltonicity):**
If `A` is `K_{1,b+1}`-free (`b ≥ 1`), `J = A ∨ K_k` has order at least `3`, and `J` is
`cliqueJoinThreshold c_conn d_conn b`-tough, then `J` is Hamiltonian. -/
theorem cliqueJoin_starFree_hamiltonian
    {A : SimpleGraph V₁} {c_conn d_conn b k : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card (V₁ ⊕ Fin k))
    (hsfA : IsStarFree A (b + 1))
    (htough : IsTough (graphJoin A (⊤ : SimpleGraph (Fin k))) (cliqueJoinThreshold c_conn d_conn b)) :
    (graphJoin A (⊤ : SimpleGraph (Fin k))).IsHamiltonian := by
  classical
  let J := graphJoin A (⊤ : SimpleGraph (Fin k))
  by_cases hcomp : ∀ x y : V₁ ⊕ Fin k, x ≠ y → J.Adj x y
  · exact isHamiltonian_of_complete hcomp hcard
  · push Not at hcomp
    set m := mJoin c_conn d_conn b
    set w := wJoin c_conn d_conn b
    set τ := cliqueJoinThreshold c_conn d_conn b
    have hm_pos : 1 ≤ m := mJoin_pos hc hb
    have hw_pos : 1 ≤ w := wJoin_pos hc hb
    have hV₁_ne : Nonempty V₁ := by
      obtain ⟨x, y, hne, hnadj⟩ := hcomp
      cases x with
      | inl v => exact ⟨v⟩
      | inr j =>
        cases y with
        | inl v => exact ⟨v⟩
        | inr j' => exact absurd (fun h => hne (congrArg Sum.inr h)) hnadj
    have hdeg : ∀ x, 2 * τ ≤ (J.degree x : ℝ) := fun x => htough.minDegree_ge hcomp x
    have hτ_gt : ((2 * b * m - 1 + m : ℕ) : ℝ) < 2 * τ := by
      have hA18 := AStar_ge hb
      have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
      have hsub : 2 * b * m - 1 ≤ 2 * b * m := Nat.sub_le _ 1
      have hnat : 2 * b * m - 1 + m < 2 * ((20 * AStar b + 1) * (2 * b * m)) := by nlinarith
      have hτ_eq : τ = (((20 * AStar b + 1) * (2 * b * m) : ℕ) : ℝ) := rfl
      rw [hτ_eq]; exact_mod_cast hnat
    obtain ⟨N, hN, P, hP_disj, hP_ind, hP_conn, hE_deg⟩ :=
      cliqueJoin_core_packing hb hm_pos hV₁_ne hsfA hdeg hτ_gt
    have hm_ge : 8 * M3Star c_conn d_conn * AStar b ≤ m := by
      show 8 * M3Star c_conn d_conn * AStar b ≤ 8 * M5Join c_conn d_conn * AStar b
      unfold M3Star M5Join; nlinarith
    have hmτ : (m : ℝ) ≤ τ := by
      have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
      have hnat : m ≤ (20 * AStar b + 1) * (2 * b * m) := by
        have := AStar_pos hb; nlinarith
      have hτ_eq : τ = (((20 * AStar b + 1) * (2 * b * m) : ℕ) : ℝ) := rfl
      rw [hτ_eq]; exact_mod_cast hnat
    have hτw : (((18 * AStar b + 1) * w : ℕ) : ℝ) ≤ τ := by
      have hnat : (18 * AStar b + 1) * w ≤ (20 * AStar b + 1) * w := by nlinarith
      have hτ_eq : τ = (((20 * AStar b + 1) * w : ℕ) : ℝ) := rfl
      rw [hτ_eq]; exact_mod_cast hnat
    exact coreOnly_pools_hamiltonian hc hb hw_pos hN hPack htough hcomp hm_ge hmτ hτw
      P hP_disj hP_ind hP_conn hE_deg

/-- **Lemma 3.1 (Clique-Join Extension — Hamilton-Connectedness):**
If `A` is `K_{1,b+1}`-free (`b ≥ 1`), `J = A ∨ K_k` has order at least `3`, and `J` is
`(cliqueJoinThreshold c_conn d_conn b + 1)`-tough, then `J` is Hamilton-connected. -/
theorem cliqueJoin_starFree_hamiltonConnected
    {A : SimpleGraph V₁} {c_conn d_conn b k : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card (V₁ ⊕ Fin k))
    (hsfA : IsStarFree A (b + 1))
    (htough : IsTough (graphJoin A (⊤ : SimpleGraph (Fin k))) (cliqueJoinThreshold c_conn d_conn b + 1)) :
    IsHamiltonConnected (graphJoin A (⊤ : SimpleGraph (Fin k))) := by
  classical
  let J := graphJoin A (⊤ : SimpleGraph (Fin k))
  intro u v huv
  by_cases hcomp : ∀ x y : V₁ ⊕ Fin k, x ≠ y → J.Adj x y
  · exact isHamiltonConnected_of_complete hcomp hcard u v huv
  · push Not at hcomp
    set m := mJoin c_conn d_conn b
    set w := wJoin c_conn d_conn b
    set τ := cliqueJoinThreshold c_conn d_conn b
    have hm_pos : 1 ≤ m := mJoin_pos hc hb
    have hw_pos : 1 ≤ w := wJoin_pos hc hb
    have hdegJ : ∀ x, 2 * (τ + 1) ≤ (J.degree x : ℝ) := fun x => htough.minDegree_ge hcomp x
    let R : Finset (V₁ ⊕ Fin k) := {u, v}
    have hR_card : R.card = 2 := Finset.card_pair huv
    let VH := {z : V₁ ⊕ Fin k // z ∉ R}
    let H : SimpleGraph VH := deleteVerts J R
    have htoughH : IsTough H τ := by
      have hdel := htough.of_deleteVerts R
      rw [hR_card] at hdel
      exact hdel.mono (by norm_num)
    have hdegH : ∀ x : VH, 2 * τ ≤ (H.degree x : ℝ) := by
      intro x
      have hsub : J.neighborFinset x.1 ⊆ (H.neighborFinset x).image Subtype.val ∪ R := fun y hy => by
        by_cases hyR : y ∈ R
        · exact Finset.mem_union_right _ hyR
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyR⟩, (H.mem_neighborFinset x ⟨y, hyR⟩).mpr ((J.mem_neighborFinset x.1 y).mp hy), rfl⟩)
      have hle : J.degree x.1 ≤ H.degree x + 2 := by
        rw [← J.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
        calc (J.neighborFinset x.1).card
            ≤ ((H.neighborFinset x).image Subtype.val ∪ R).card := Finset.card_le_card hsub
          _ ≤ ((H.neighborFinset x).image Subtype.val).card + R.card := Finset.card_union_le _ _
          _ = (H.neighborFinset x).card + 2 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, hR_card]
      have hleR : (J.degree x.1 : ℝ) ≤ (H.degree x : ℝ) + 2 := by exact_mod_cast hle
      linarith [hdegJ x.1]
    have hnbr_R : ∀ w₀ ∈ R, 2 * AStar b ≤ (Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).card := by
      intro w₀ hw₀
      have hsub : J.neighborFinset w₀ ⊆
          (Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).image Subtype.val ∪ R.erase w₀ := fun y hy => by
        by_cases hyR : y ∈ R
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
            ⟨fun heq => J.loopless.irrefl w₀ (heq ▸ (J.mem_neighborFinset w₀ y).mp hy), hyR⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨y, hyR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (J.mem_neighborFinset w₀ y).mp hy⟩, rfl⟩)
      have hle : J.degree w₀ ≤ (Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).card + 1 := by
        rw [← J.card_neighborFinset_eq_degree]
        calc (J.neighborFinset w₀).card
            ≤ ((Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).image Subtype.val ∪ R.erase w₀).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).image Subtype.val).card + (R.erase w₀).card :=
              Finset.card_union_le _ _
          _ = (Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).card + 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hw₀, hR_card]
      have h2A : (2 * AStar b : ℝ) ≤ 2 * (τ + 1) - 1 := by
        have hnat : 2 * AStar b ≤ 2 * ((20 * AStar b + 1) * w) := by nlinarith
        have hτ_eq : τ = (((20 * AStar b + 1) * w : ℕ) : ℝ) := rfl
        have hR' : (2 * AStar b : ℝ) ≤ 2 * τ := by rw [hτ_eq]; exact_mod_cast hnat
        linarith
      have hleR : (J.degree w₀ : ℝ) ≤ ((Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).card : ℝ) + 1 := by
        exact_mod_cast hle
      have : (2 * AStar b : ℝ) ≤ ((Finset.univ.filter (fun x : VH => J.Adj w₀ x.1)).card : ℝ) := by
        linarith [hdegJ w₀]
      exact_mod_cast this
    have hNu := hnbr_R u (Finset.mem_insert_self u {v})
    have hNv := hnbr_R v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    -- `H = deleteVerts (A ∨ K_k) {u, v}` is isomorphic to `A' ∨ K_{k'}`!
    let V₁' := {a : V₁ // Sum.inl a ∉ R}
    let A' : SimpleGraph V₁' := A.induce {a : V₁ | Sum.inl a ∉ R}
    let K' : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => Sum.inr j ∉ R)
    let eK : {j : Fin k // j ∈ K'} ≃ Fin K'.card := K'.equivFin
    let J' : SimpleGraph (V₁' ⊕ Fin K'.card) := graphJoin A' (⊤ : SimpleGraph (Fin K'.card))
    let eH : VH ≃ V₁' ⊕ Fin K'.card :=
      { toFun := fun x => match hx : x.1 with
          | Sum.inl a => Sum.inl ⟨a, hx ▸ x.2⟩
          | Sum.inr j => Sum.inr (eK ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx ▸ x.2⟩⟩)
        invFun := fun y => match y with
          | Sum.inl a => ⟨Sum.inl a.1, a.2⟩
          | Sum.inr i => ⟨Sum.inr (eK.symm i).1, (Finset.mem_filter.mp (eK.symm i).2).2⟩
        left_inv := fun x => by
          rcases x with ⟨a | j, hx⟩ <;> simp
        right_inv := fun y => by
          rcases y with a | i <;> simp }
    let iso : H ≃g J' :=
      { toEquiv := eH
        map_rel_iff' := fun {x y} => by
          rcases x with ⟨a | j, hx⟩ <;> rcases y with ⟨a' | j', hy⟩
          · rfl
          · simp [eH, J', graphJoin, H, deleteVerts, J]
          · simp [eH, J', graphJoin, H, deleteVerts, J]
          · show eK ⟨j, _⟩ ≠ eK ⟨j', _⟩ ↔ j ≠ j'
            simp [eK.injective.eq_iff] }
    by_cases hV₁'_ne : Nonempty V₁'
    · -- Nonempty `V₁'`: pack cores in `J'`, pull back to `H`, and call `coreOnly_pools_hamiltonConnected_pair`!
      have hsfA' : IsStarFree A' (b + 1) := by
        intro x I hI_nbr hI_ind
        let I' : Finset V₁ := I.image Subtype.val
        have hI'nbr : ∀ y ∈ I', A.Adj x.1 y := fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact hI_nbr a ha
        have hI'ind : A.IsIndepSet (I' : Set V₁) := by
          intro a ha b' hb' hab hadj
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
          exact hI_ind (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀) (fun h => hab (congrArg Subtype.val h)) hadj
        have hlt := hsfA x.1 I' hI'nbr hI'ind
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hlt
      have hdegJ' : ∀ y : V₁' ⊕ Fin K'.card, 2 * τ ≤ (J'.degree y : ℝ) := fun y => by
        have hdeq : J'.degree y = H.degree (iso.symm y) := by
          rw [← J'.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun z _ => iso.symm z) (fun z hz =>
            (H.mem_neighborFinset _ _).mpr (iso.symm.map_rel_iff.mpr ((J'.mem_neighborFinset _ _).mp hz)))
            (fun _ _ _ _ h => iso.symm.injective h) ?_
          intro z hz
          exact ⟨iso z, (J'.mem_neighborFinset _ _).mpr (by
            rw [← iso.apply_symm_apply y]; exact iso.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hz)),
            iso.symm_apply_apply z⟩
        rw [hdeq]; exact hdegH (iso.symm y)
      have hτ_gt : ((2 * b * m - 1 + m : ℕ) : ℝ) < 2 * τ := by
        have hA18 := AStar_ge hb
        have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
        have hsub : 2 * b * m - 1 ≤ 2 * b * m := Nat.sub_le _ 1
        have hnat : 2 * b * m - 1 + m < 2 * ((20 * AStar b + 1) * (2 * b * m)) := by nlinarith
        have hτ_eq : τ = (((20 * AStar b + 1) * (2 * b * m) : ℕ) : ℝ) := rfl
        rw [hτ_eq]; exact_mod_cast hnat
      obtain ⟨N, hN, P', hP'_disj, hP'_ind, hP'_conn, hE'_deg⟩ :=
        cliqueJoin_core_packing hb hm_pos hV₁'_ne hsfA' hdegJ' hτ_gt
      let P : Fin N → Finset VH := fun i => (P' i).image iso.symm
      have hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j) := fun i j hij =>
        disjoint_image_of_inj_sf iso.symm.injective (hP'_disj i j hij)
      have hP_ind : ∀ i : Fin N, IndepNumLe (H.induce (P i : Set VH)) b := fun i s hs => by
        let f : ↥(P i : Set VH) → ↥(P' i : Set _) := fun x =>
          ⟨iso x.1, by
            rcases Finset.mem_image.mp x.2 with ⟨y, hy, hyx⟩
            have h1 : iso x.1 = y := by rw [← hyx, iso.apply_symm_apply]
            exact h1 ▸ hy⟩
        have hfinj : Function.Injective f := fun a b' h =>
          Subtype.ext (iso.injective (congrArg (fun z => z.1) h))
        have hind : (J'.induce (P' i : Set _)).IsIndepSet ((s.image f : Finset _) : Set _) := by
          intro x hx y hy hxy hadj
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
          exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') (fun h => hxy (congrArg f h))
            (iso.map_rel_iff.mp hadj)
        have hle := hP'_ind i (s.image f) hind
        rwa [Finset.card_image_of_injective _ hfinj] at hle
      have hP_conn : ∀ i : Fin N, IsKConnected (H.induce (P i : Set VH)) m := fun i => by
        let eP : ↥(P' i : Set _) ≃ ↥(P i : Set VH) :=
          { toFun := fun y => ⟨iso.symm y.1, Finset.mem_image_of_mem iso.symm y.2⟩
            invFun := fun x => ⟨iso x.1, by
              rcases Finset.mem_image.mp x.2 with ⟨y, hy, hyx⟩
              have h1 : iso x.1 = y := by rw [← hyx, iso.apply_symm_apply]
              exact h1 ▸ hy⟩
            left_inv := fun y => Subtype.ext (iso.apply_symm_apply y.1)
            right_inv := fun x => Subtype.ext (iso.symm_apply_apply x.1) }
        let isoP : J'.induce (P' i : Set _) ≃g H.induce (P i : Set VH) :=
          { toEquiv := eP, map_rel_iff' := fun {a b'} => iso.symm.map_rel_iff }
        refine ⟨by rw [← Fintype.card_congr isoP.toEquiv]; exact (hP'_conn i).1, fun S hS => ?_⟩
        let S' := S.image isoP.symm
        have hS'_lt : S'.card < m := by rwa [Finset.card_image_of_injective _ isoP.symm.injective]
        have hconn' := (hP'_conn i).2 S' hS'_lt
        let e' : {y : ↥(P' i : Set _) // y ∉ S'} ≃ {x : ↥(P i : Set VH) // x ∉ S} :=
          { toFun := fun y => ⟨isoP y.1, fun h => y.2 (Finset.mem_image.mpr ⟨isoP y.1, h, isoP.symm_apply_apply y.1⟩)⟩
            invFun := fun x => ⟨isoP.symm x.1, fun h => by
              rcases Finset.mem_image.mp h with ⟨x', hx', heq⟩
              exact x.2 (isoP.symm.injective heq ▸ hx')⟩
            left_inv := fun y => Subtype.ext (isoP.symm_apply_apply y.1)
            right_inv := fun x => Subtype.ext (isoP.apply_symm_apply x.1) }
        let iso' : deleteVerts (J'.induce (P' i : Set _)) S' ≃g deleteVerts (H.induce (P i : Set VH)) S :=
          { toEquiv := e', map_rel_iff' := fun {a b'} => isoP.map_rel_iff }
        exact iso'.connected_iff.mp hconn'
      have hE_deg : ∀ x : ↥((Finset.univ \ coreUnion P : Finset VH) : Set VH),
          (H.induce ((Finset.univ \ coreUnion P : Finset VH) : Set VH)).degree x < w := by
        intro x
        have hx' : iso x.1 ∈ Finset.univ \ coreUnion P' := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => (Finset.mem_sdiff.mp x.2).2 ?_⟩
          rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_image.mpr ⟨iso x.1, hi, iso.symm_apply_apply x.1⟩⟩
        let x' : ↥((Finset.univ \ coreUnion P' : Finset _) : Set _) := ⟨iso x.1, hx'⟩
        have hdeq : (H.induce ((Finset.univ \ coreUnion P : Finset VH) : Set VH)).degree x =
            (J'.induce ((Finset.univ \ coreUnion P' : Finset _) : Set _)).degree x' := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => ⟨iso y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
              (Finset.mem_sdiff.mp y.2).2 (by
                rcases Finset.mem_biUnion.mp hm with ⟨i, _, hi⟩
                exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                  Finset.mem_image.mpr ⟨iso y.1, hi, iso.symm_apply_apply y.1⟩⟩)⟩⟩)
            (fun y hy => ((J'.induce _).mem_neighborFinset x' _).mpr (iso.map_rel_iff.mpr (((H.induce _).mem_neighborFinset x y).mp hy)))
            (fun _ _ _ _ h => Subtype.ext (iso.injective (congrArg (fun z => z.1) h))) ?_
          intro z hz
          have hzE : iso.symm z.1 ∈ Finset.univ \ coreUnion P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
            (Finset.mem_sdiff.mp z.2).2 (by
              rcases Finset.mem_biUnion.mp hm with ⟨i, _, hi⟩
              rcases Finset.mem_image.mp hi with ⟨w₀, hw₀, hw₀eq⟩
              exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, iso.symm.injective hw₀eq ▸ hw₀⟩)⟩
          refine ⟨⟨iso.symm z.1, hzE⟩, ((H.induce _).mem_neighborFinset x _).mpr ?_,
            Subtype.ext (iso.apply_symm_apply z.1)⟩
          have hadjJ' : J'.Adj (iso x.1) (iso (iso.symm z.1)) := by
            rw [iso.apply_symm_apply]; exact ((J'.induce _).mem_neighborFinset x' z).mp hz
          exact iso.map_rel_iff.mp hadjJ'
        rw [hdeq]; exact hE'_deg x'
      have hmτ : (m : ℝ) ≤ τ := by
        have hbm : m ≤ b * m := Nat.le_mul_of_pos_left m (by omega)
        have hnat : m ≤ (20 * AStar b + 1) * (2 * b * m) := by have := AStar_pos hb; nlinarith
        have hτ_eq : τ = (((20 * AStar b + 1) * (2 * b * m) : ℕ) : ℝ) := rfl
        rw [hτ_eq]; exact_mod_cast hnat
      exact coreOnly_pools_hamiltonConnected_pair huv hc hb hw_pos hN hPack htoughH hdegH hNu hNv
        le_rfl hmτ le_rfl P hP_disj hP_ind hP_conn hE_deg
    · -- Empty `V₁'`: `H` is complete on `≥ 2 * AStar b ≥ 36 ≥ 3` vertices!
      have hH_comp : ∀ a b' : VH, a ≠ b' → H.Adj a b' := fun a b' hab => by
        rw [← iso.map_rel_iff]
        cases ha : iso a with
        | inl x => exact absurd ⟨x⟩ hV₁'_ne
        | inr i =>
          cases hb' : iso b' with
          | inl x => exact absurd ⟨x⟩ hV₁'_ne
          | inr j =>
            show i ≠ j
            intro hij; apply hab; apply iso.injective; rw [ha, hb', hij]
      have hVH_card3 : 3 ≤ Fintype.card VH := by
        have h1 : 2 * AStar b ≤ Fintype.card VH := le_trans hNu (Finset.card_le_univ _)
        have hA18 := AStar_ge hb; omega
      have hNu_pos : (Finset.univ.filter (fun x : VH => J.Adj u x.1)).Nonempty :=
        Finset.card_pos.mp (by have := AStar_pos hb; omega)
      obtain ⟨x, hx⟩ := hNu_pos
      have hNv_gt1 : 1 < (Finset.univ.filter (fun y : VH => J.Adj v y.1)).card := by
        have := AStar_pos hb; omega
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Finset.univ.filter (fun y : VH => J.Adj v y.1), y ≠ x := by
        obtain ⟨a, ha, b', hb', hab⟩ := Finset.one_lt_card.mp hNv_gt1
        by_cases hax : a = x
        · exact ⟨b', hb', hax ▸ hab.symm⟩
        · exact ⟨a, ha, hax⟩
      obtain ⟨q, hq_ham⟩ := isHamiltonConnected_of_complete hH_comp hVH_card3 x y hxy.symm
      let embH : H →g J := { toFun := Subtype.val, map_rel' := fun h => h }
      have hux : J.Adj u x.1 := (Finset.mem_filter.mp hx).2
      have hyv : J.Adj y.1 v := (Finset.mem_filter.mp hy).2.symm
      let p : J.Walk u v := SimpleGraph.Walk.cons hux ((q.map embH).concat hyv)
      refine ⟨p, ?_⟩
      have hq_path : q.IsPath := hq_ham.isPath
      have hp_supp : p.support = u :: (q.support.map Subtype.val) ++ [v] := by
        have hmap : (q.map embH).support = q.support.map Subtype.val := by
          rw [SimpleGraph.Walk.support_map]; rfl
        simp [p, SimpleGraph.Walk.support_concat, hmap]
      have hp_nd : p.support.Nodup := by
        rw [hp_supp, List.cons_append, List.nodup_cons, List.nodup_append]
        refine ⟨?_, ⟨hq_path.support_nodup.map Subtype.val_injective, List.nodup_singleton v, ?_⟩⟩
        · intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨z, _, hzu⟩
            exact z.2 (by rw [hzu]; exact Finset.mem_insert_self u {v})
          · exact huv (List.mem_singleton.mp h2)
        · intro a ha b' hb' hab
          subst hab
          have hbv : a = v := List.mem_singleton.mp hb'
          rcases List.mem_map.mp ha with ⟨z, _, hza⟩
          exact z.2 (by rw [hza, hbv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      refine (SimpleGraph.Walk.isPath_def p |>.mpr hp_nd).isHamiltonian_of_mem fun z => ?_
      rw [hp_supp, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton]
      by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases hzv : z = v
        · exact Or.inr (Or.inr hzv)
        · have hzR : z ∉ R := by simp [R, hzu, hzv]
          exact Or.inr (Or.inl (List.mem_map.mpr ⟨⟨z, hzR⟩, hq_ham.mem_support ⟨z, hzR⟩, rfl⟩))

end CliqueJoinExtension

/-!
## Section 6: Complete-Join Transfer (Lemma 3.2)
-/

section CompleteJoinTransfer

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A graph `G` is a complete join of induced subgraphs on `parts : Fin s → Finset V` if `parts`
partitions `V` and every pair of vertices in distinct parts is adjacent in `G`. -/
def IsCompleteJoinDecomp (G : SimpleGraph V) {s : ℕ} (parts : Fin s → Finset V) : Prop :=
  Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
  Finset.univ.biUnion parts = Finset.univ ∧
  ∀ i j : Fin s, i ≠ j → ∀ u ∈ parts i, ∀ v ∈ parts j, G.Adj u v

/-- Supergraph obtained from `G` by turning `B ⊆ V` into a clique. -/
private def cliqueCompleteOn (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ∈ B ∧ v ∈ B ∧ u ≠ v)
  symm := ⟨fun _ _ h => h.elim (fun h1 => Or.inl h1.symm) (fun ⟨hu, hv, hne⟩ => Or.inr ⟨hv, hu, hne.symm⟩)⟩
  loopless := ⟨fun u h => h.elim (G.loopless.irrefl u) (fun ⟨_, _, hne⟩ => hne rfl)⟩

omit [Fintype V] [DecidableEq V] in
private lemma le_cliqueCompleteOn (G : SimpleGraph V) (B : Finset V) : G ≤ cliqueCompleteOn G B :=
  fun _ _ h => Or.inl h

/-- When every vertex of `Bᶜ` is adjacent to every vertex of `B`, `cliqueCompleteOn G B` is
isomorphic to `graphJoin (G.induce (Bᶜ : Set V)) K_{|B|}`. -/
private noncomputable def cliqueCompleteOnIso (G : SimpleGraph V) (B : Finset V)
    (hcross : ∀ a ∉ B, ∀ b ∈ B, G.Adj a b) :
    cliqueCompleteOn G B ≃g
      graphJoin (G.induce ((Finset.univ \ B : Finset V) : Set V)) (⊤ : SimpleGraph (Fin B.card)) := by
  classical
  let eB : {b : V // b ∈ B} ≃ Fin B.card := B.equivFin
  let e : V ≃ ↥((Finset.univ \ B : Finset V) : Set V) ⊕ Fin B.card :=
    { toFun := fun v =>
        if hv : v ∈ B then Sum.inr (eB ⟨v, hv⟩)
        else Sum.inl ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      invFun := fun
        | Sum.inl x => x.1
        | Sum.inr i => (eB.symm i).1
      left_inv := fun v => by
        by_cases hv : v ∈ B <;> simp [hv]
      right_inv := fun x => by
        cases x with
        | inl a =>
          have ha : a.1 ∉ B := (Finset.mem_sdiff.mp a.2).2
          simp [ha]
        | inr i =>
          have hi : (eB.symm i).1 ∈ B := (eB.symm i).2
          simp [hi] }
  refine { toEquiv := e, map_rel_iff' := fun {u v} => ?_ }
  by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
  · simp only [e, Equiv.coe_fn_mk, dif_pos hu, dif_pos hv, graphJoin, SimpleGraph.top_adj,
      ne_eq, cliqueCompleteOn]
    constructor
    · intro hne
      exact Or.inr ⟨hu, hv, fun h => hne (congrArg eB (Subtype.ext h))⟩
    · intro h heq
      have hsub : u = v := congrArg Subtype.val (eB.injective heq)
      rcases h with hadj | ⟨_, _, hne⟩
      · exact G.loopless.irrefl u (hsub ▸ hadj)
      · exact hne hsub
  · simp only [e, Equiv.coe_fn_mk, dif_pos hu, dif_neg hv, graphJoin, cliqueCompleteOn, true_iff]
    exact Or.inl (hcross v hv u hu).symm
  · simp only [e, Equiv.coe_fn_mk, dif_neg hu, dif_pos hv, graphJoin, cliqueCompleteOn, true_iff]
    exact Or.inl (hcross u hu v hv)
  · simp only [e, Equiv.coe_fn_mk, dif_neg hu, dif_neg hv, graphJoin, SimpleGraph.induce_adj,
      cliqueCompleteOn]
    simp [hu]

/-- Extract the maximal contiguous nonempty sublists of elements in `A` from a list `L`. -/
private def aRuns (A : Finset V) : List V → List (List V)
  | [] => []
  | [x] => if x ∈ A then [[x]] else []
  | x :: y :: rest =>
    if x ∈ A then
      if y ∈ A then
        match aRuns A (y :: rest) with
        | [] => [[x]]
        | p :: ps => (x :: p) :: ps
      else [x] :: aRuns A (y :: rest)
    else aRuns A (y :: rest)

private lemma aRuns_props {G : SimpleGraph V} (A : Finset V) :
    ∀ L : List V,
      (∀ p ∈ aRuns A L, p ≠ [] ∧ ∀ x ∈ p, x ∈ A) ∧
      (L.IsChain (cliqueCompleteOn G (Finset.univ \ A)).Adj →
        ∀ p ∈ aRuns A L, p.IsChain G.Adj) ∧
      (aRuns A L).flatten = L.filter (fun x => decide (x ∈ A)) ∧
      (∀ (x : V) (xs : List V), L = x :: xs → x ∈ A →
        ∃ p ps, aRuns A L = p :: ps ∧ ∃ hp : p ≠ [], p.head hp = x) ∧
      (∀ (hL : L ≠ []), L.getLast hL ∈ A →
        ∃ hr : aRuns A L ≠ [], ∃ hp : (aRuns A L).getLast hr ≠ [],
          ((aRuns A L).getLast hr).getLast hp = L.getLast hL) ∧
      (aRuns A L).length +
        (if L.head?.any (fun x => decide (x ∉ A)) then 1 else 0) +
        (if L.getLast?.any (fun x => decide (x ∉ A)) then 1 else 0) ≤
        (L.filter (fun x => decide (x ∉ A))).length + 1
  | [] => by simp [aRuns]
  | [x] => by
    by_cases hx : x ∈ A
    · refine ⟨by simp [aRuns, hx], by simp [aRuns, hx], by simp [aRuns, hx], ?_, ?_, by simp [aRuns, hx]⟩
      · intro x' xs h _; rcases List.cons.inj h with ⟨rfl, rfl⟩
        exact ⟨[x], [], by simp [aRuns, hx], by simp, rfl⟩
      · intro _ _; exact ⟨by simp [aRuns, hx], by simp [aRuns, hx], by simp [aRuns, hx]⟩
    · refine ⟨by simp [aRuns, hx], by simp [aRuns, hx], by simp [aRuns, hx], ?_, ?_, by simp [aRuns, hx]⟩
      · intro x' xs h hx'; rcases List.cons.inj h with ⟨rfl, rfl⟩; exact absurd hx' hx
      · intro _ h; simp at h; exact absurd h hx
  | x :: y :: rest => by
    obtain ⟨ih_ne, ih_ch, ih_flat, ih_hd, ih_last, ih_len⟩ := aRuns_props A (y :: rest)
    have hJ_A : ∀ a b, a ∈ A → b ∈ A → (cliqueCompleteOn G (Finset.univ \ A)).Adj a b → G.Adj a b := by
      intro a b ha hb h; rcases h with h1 | ⟨h2, _, _⟩
      · exact h1
      · exact absurd ha (Finset.mem_sdiff.mp h2).2
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ A
      · obtain ⟨p₀, ps₀, hruns_eq, hp₀_ne, hp₀_hd⟩ := ih_hd y rest rfl hy
        have hself : aRuns A (x :: y :: rest) = (x :: p₀) :: ps₀ := by
          simp [aRuns, hx, hy, hruns_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rw [hself, List.mem_cons] at hp
          rcases hp with rfl | hps
          · refine ⟨List.cons_ne_nil _ _, fun z hz => ?_⟩
            rcases List.mem_cons.mp hz with rfl | hzp
            · exact hx
            · exact (ih_ne p₀ (hruns_eq ▸ List.mem_cons_self)).2 z hzp
          · exact ih_ne p (hruns_eq ▸ List.mem_cons_of_mem _ hps)
        · intro hch p hp
          have hch_tail : (y :: rest).IsChain (cliqueCompleteOn G (Finset.univ \ A)).Adj :=
            (List.isChain_cons_cons.mp hch).2
          have hxyJ := (List.isChain_cons_cons.mp hch).1
          rw [hself, List.mem_cons] at hp
          rcases hp with rfl | hps
          · have hp₀_ch := ih_ch hch_tail p₀ (hruns_eq ▸ List.mem_cons_self)
            exact hp₀_ch.cons_of_ne_nil hp₀_ne (hp₀_hd.symm ▸ hJ_A x y hx hy hxyJ)
          · exact ih_ch hch_tail p (hruns_eq ▸ List.mem_cons_of_mem _ hps)
        · rw [hself, List.flatten_cons, List.cons_append, ← List.flatten_cons, ← hruns_eq, ih_flat]
          simp [hx]
        · intro x' xs heq _; rcases List.cons.inj heq with ⟨rfl, rfl⟩
          exact ⟨x :: p₀, ps₀, hself, List.cons_ne_nil _ _, rfl⟩
        · intro hne hgl
          have hgl' : (y :: rest).getLast (List.cons_ne_nil _ _) ∈ A := by simpa using hgl
          obtain ⟨hr', hp', hlast'⟩ := ih_last (List.cons_ne_nil _ _) hgl'
          refine ⟨by rw [hself]; exact List.cons_ne_nil _ _, ?_, ?_⟩
          · cases ps₀ with
            | nil => simp [hself]
            | cons q qs => simpa [hself, hruns_eq] using hp'
          · cases ps₀ with
            | nil =>
              have hp₀_last : p₀.getLast hp₀_ne = (y :: rest).getLast (List.cons_ne_nil _ _) := by
                simpa [hruns_eq] using hlast'
              simp only [hself, List.getLast_singleton, List.getLast_cons hp₀_ne, hp₀_last]
              exact (List.getLast_cons (List.cons_ne_nil _ _)).symm
            | cons q qs =>
              have hlast_eq : (p₀ :: q :: qs).getLast (List.cons_ne_nil _ _) =
                  (q :: qs).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
              have hlast_self : ((x :: p₀) :: q :: qs).getLast (List.cons_ne_nil _ _) =
                  (q :: qs).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
              simpa [hself, hruns_eq, hlast_eq, hlast_self] using hlast'
        · have hgl_eq : (x :: y :: rest).getLast? = (y :: rest).getLast? := List.getLast?_cons_cons
          have hfilt_x : (List.filter (fun z => decide (z ∉ A)) (x :: y :: rest)).length =
              (List.filter (fun z => decide (z ∉ A)) (y :: rest)).length := by
            rw [List.filter_cons]; simp [hx]
          have hhd_x : (x :: y :: rest).head?.any (fun z => decide (z ∉ A)) = false := by simp [hx]
          have hhd_y : (y :: rest).head?.any (fun z => decide (z ∉ A)) = false := by simp [hy]
          rw [hself, List.length_cons, hhd_x, hgl_eq, hfilt_x]
          rw [hruns_eq, List.length_cons, hhd_y] at ih_len
          exact ih_len
      · have hself : aRuns A (x :: y :: rest) = [x] :: aRuns A (y :: rest) := by
          simp [aRuns, hx, hy]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rw [hself, List.mem_cons] at hp
          rcases hp with rfl | hps
          · exact ⟨List.cons_ne_nil _ _, fun z hz => by rw [List.mem_singleton.mp hz]; exact hx⟩
          · exact ih_ne p hps
        · intro hch p hp
          have hch_tail := (List.isChain_cons_cons.mp hch).2
          rw [hself, List.mem_cons] at hp
          rcases hp with rfl | hps
          · exact List.isChain_singleton _
          · exact ih_ch hch_tail p hps
        · rw [hself, List.flatten_cons, ih_flat]; simp [hx]
        · intro x' xs heq _; rcases List.cons.inj heq with ⟨rfl, rfl⟩
          exact ⟨[x], aRuns A (y :: rest), hself, List.cons_ne_nil _ _, rfl⟩
        · intro hne hgl
          have hgl' : (y :: rest).getLast (List.cons_ne_nil _ _) ∈ A := by simpa using hgl
          obtain ⟨hr', hp', hlast'⟩ := ih_last (List.cons_ne_nil _ _) hgl'
          refine ⟨by rw [hself]; exact List.cons_ne_nil _ _, ?_, ?_⟩
          · simpa [hself, List.getLast_cons hr'] using hp'
          · simp only [hself, List.getLast_cons hr', hlast']
            exact (List.getLast_cons (List.cons_ne_nil _ _)).symm
        · have hgl_eq : (x :: y :: rest).getLast? = (y :: rest).getLast? := List.getLast?_cons_cons
          have hfilt_x : (List.filter (fun z => decide (z ∉ A)) (x :: y :: rest)).length =
              (List.filter (fun z => decide (z ∉ A)) (y :: rest)).length := by
            rw [List.filter_cons]; simp [hx]
          have hhd_x : (x :: y :: rest).head?.any (fun z => decide (z ∉ A)) = false := by simp [hx]
          have hhd_y : (y :: rest).head?.any (fun z => decide (z ∉ A)) = true := by simp [hy]
          rw [hself, List.length_cons, hhd_x, hgl_eq, hfilt_x]
          rw [hhd_y] at ih_len
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [↓reduceIte] at ih_len
          omega
    · have hself : aRuns A (x :: y :: rest) = aRuns A (y :: rest) := by
        simp [aRuns, hx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hself]; exact ih_ne
      · intro hch; rw [hself]; exact ih_ch (List.isChain_cons_cons.mp hch).2
      · rw [hself, ih_flat]; simp [hx]
      · intro x' xs heq hx'; rcases List.cons.inj heq with ⟨rfl, rfl⟩; exact absurd hx' hx
      · intro hne hgl
        have hgl' : (y :: rest).getLast (List.cons_ne_nil _ _) ∈ A := by simpa using hgl
        obtain ⟨hr', hp', hlast'⟩ := ih_last (List.cons_ne_nil _ _) hgl'
        refine ⟨by rw [hself]; exact hr', by simpa [hself] using hp', ?_⟩
        simpa [hself] using hlast'
      · have hgl_eq : (x :: y :: rest).getLast? = (y :: rest).getLast? := List.getLast?_cons_cons
        have hfilt_x : (List.filter (fun z => decide (z ∉ A)) (x :: y :: rest)).length =
            (List.filter (fun z => decide (z ∉ A)) (y :: rest)).length + 1 := by
          rw [List.filter_cons]; simp [hx]
        have hhd_x : (x :: y :: rest).head?.any (fun z => decide (z ∉ A)) = true := by simp [hx]
        rw [hself, hhd_x, hgl_eq, hfilt_x]
        simp only [↓reduceIte]
        omega

omit [Fintype V] [DecidableEq V] in
/-- Clean endpoint-preserving splitter on nonempty lists of nonempty `G.Adj`-chains. -/
private lemma split_nonempty_chains {G : SimpleGraph V} :
    ∀ (d : ℕ) (ps : List (List V)),
      ps ≠ [] →
      (∀ p ∈ ps, p ≠ [] ∧ p.IsChain G.Adj) →
      ps.length + d ≤ ps.flatten.length →
      ∃ qs : List (List V),
        qs ≠ [] ∧
        qs.length = ps.length + d ∧
        qs.flatten = ps.flatten ∧
        (∀ q ∈ qs, q ≠ [] ∧ q.IsChain G.Adj) ∧
        (∀ (hqs : qs ≠ []) (hps : ps ≠ [])
           (hqh : qs.head hqs ≠ []) (hph : ps.head hps ≠ [])
           (hql : qs.getLast hqs ≠ []) (hpl : ps.getLast hps ≠ []),
           (qs.head hqs).head hqh = (ps.head hps).head hph ∧
           (qs.getLast hqs).getLast hql = (ps.getLast hps).getLast hpl) := by
  intro d
  induction d with
  | zero =>
    intro ps hps_ne hps_ok _
    exact ⟨ps, hps_ne, by simp, rfl, hps_ok, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  | succ d ih =>
    intro ps hps_ne hps_ok hle
    -- One step: split a single chain of length ≥ 2 into `[x]` and `y :: rest`.
    have hex_ge2 : ∀ L : List (List V),
        (∀ p ∈ L, p ≠ [] ∧ p.IsChain G.Adj) →
        L.length < L.flatten.length →
        ∃ L' : List (List V),
          L' ≠ [] ∧
          L'.length = L.length + 1 ∧
          L'.flatten = L.flatten ∧
          (∀ q ∈ L', q ≠ [] ∧ q.IsChain G.Adj) ∧
          (∀ (hL' : L' ≠ []) (hL : L ≠ [])
             (hqh : L'.head hL' ≠ []) (hph : L.head hL ≠ [])
             (hql : L'.getLast hL' ≠ []) (hpl : L.getLast hL ≠ []),
             (L'.head hL').head hqh = (L.head hL).head hph ∧
             (L'.getLast hL').getLast hql = (L.getLast hL).getLast hpl) := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons p rest ihL =>
        intro hok hlt
        rcases hok p List.mem_cons_self with ⟨hp_ne, hp_ch⟩
        cases p with
        | nil => exact absurd rfl hp_ne
        | cons x xs =>
          cases xs with
          | nil =>
            have hrest_lt : rest.length < rest.flatten.length := by
              simp only [List.length_cons, List.flatten_cons, List.length_append, List.length_nil] at hlt
              omega
            obtain ⟨rest', hrest'_ne, hrest'_len, hrest'_flat, hrest'_ok, hrest'_ep⟩ :=
              ihL (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hrest_lt
            have hrest_ne : rest ≠ [] := by intro h; subst h; simp at hrest_lt
            refine ⟨[x] :: rest', List.cons_ne_nil _ _, by simp [hrest'_len],
              by simp [hrest'_flat], ?_, ?_⟩
            · intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
              · exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩
              · exact hrest'_ok q hqr
            · intro _ _ _ _ hql hpl
              refine ⟨rfl, ?_⟩
              have h1 : ([x] :: rest').getLast (List.cons_ne_nil _ _) = rest'.getLast hrest'_ne :=
                List.getLast_cons hrest'_ne
              have h2 : ([x] :: rest).getLast (List.cons_ne_nil _ _) = rest.getLast hrest_ne :=
                List.getLast_cons hrest_ne
              have hql' : rest'.getLast hrest'_ne ≠ [] := (hrest'_ok _ (List.getLast_mem hrest'_ne)).1
              have hpl' : rest.getLast hrest_ne ≠ [] := (hok _ (List.mem_cons_of_mem _ (List.getLast_mem hrest_ne))).1
              have hep := (hrest'_ep hrest'_ne hrest_ne
                (hrest'_ok _ (List.head_mem hrest'_ne)).1
                (hok _ (List.mem_cons_of_mem _ (List.head_mem hrest_ne))).1 hql' hpl').2
              simpa [h1, h2] using hep
          | cons y ys =>
            refine ⟨[x] :: (y :: ys) :: rest, List.cons_ne_nil _ _, by simp, by simp, ?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩
              · rcases List.mem_cons.mp hq' with rfl | hqr
                · exact ⟨List.cons_ne_nil _ _, (List.isChain_cons_cons.mp hp_ch).2⟩
                · exact hok q (List.mem_cons_of_mem _ hqr)
            · intro _ _ _ _ _ _
              refine ⟨rfl, ?_⟩
              cases rest with
              | nil => simp
              | cons r rs => simp
    have hlt : ps.length < ps.flatten.length := by omega
    obtain ⟨ps₁, hps₁_ne, hps₁_len, hps₁_flat, hps₁_ok, hps₁_ep⟩ := hex_ge2 ps hps_ok hlt
    have hle₁ : ps₁.length + d ≤ ps₁.flatten.length := by rw [hps₁_len, hps₁_flat]; omega
    obtain ⟨qs, hqs_ne, hqs_len, hqs_flat, hqs_ok, hqs_ep⟩ := ih ps₁ hps₁_ne hps₁_ok hle₁
    refine ⟨qs, hqs_ne, by omega, hqs_flat.trans hps₁_flat, hqs_ok, fun hqs hps hqh hph hql hpl => ?_⟩
    have hp1h : ps₁.head hps₁_ne ≠ [] := (hps₁_ok _ (List.head_mem hps₁_ne)).1
    have hp1l : ps₁.getLast hps₁_ne ≠ [] := (hps₁_ok _ (List.getLast_mem hps₁_ne)).1
    have h1 := hqs_ep hqs hps₁_ne hqh hp1h hql hp1l
    have h2 := hps₁_ep hps₁_ne hps hp1h hph hp1l hpl
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Interleave two equal-length lists of chains `ps` (in `A`) and `qs` (in `B`):
`p_0 ++ q_0 ++ p_1 ++ q_1 ++ ...`. -/
private def interleaveEq : List (List V) → List (List V) → List V
  | [], _ => []
  | _, [] => []
  | p :: ps, q :: qs => p ++ q ++ interleaveEq ps qs

omit [Fintype V] [DecidableEq V] in
private lemma interleaveEq_spec {G : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ∀ (ps qs : List (List V)),
      ps.length = qs.length →
      (∀ p ∈ ps, p ≠ [] ∧ p.IsChain G.Adj ∧ ∀ x ∈ p, x ∈ A) →
      (∀ q ∈ qs, q ≠ [] ∧ q.IsChain G.Adj ∧ ∀ y ∈ q, y ∈ B) →
      ps.flatten.Nodup →
      qs.flatten.Nodup →
      (interleaveEq ps qs).IsChain G.Adj ∧
      (interleaveEq ps qs).Nodup ∧
      (∀ v, v ∈ interleaveEq ps qs ↔ v ∈ ps.flatten ∨ v ∈ qs.flatten) ∧
      (∀ (hps : ps ≠ []) (hqs : qs ≠ []),
        ∃ (hL : interleaveEq ps qs ≠ [])
          (hp : ps.head hps ≠ []) (hq : qs.getLast hqs ≠ []),
          (interleaveEq ps qs).head hL = (ps.head hps).head hp ∧
          (interleaveEq ps qs).getLast hL = (qs.getLast hqs).getLast hq) := by
  intro ps
  induction ps with
  | nil =>
    intro qs hlen _ _ _ _
    cases qs with
    | nil =>
      refine ⟨List.isChain_nil, List.nodup_nil, by simp [interleaveEq], fun h _ => absurd rfl h⟩
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro qs hlen hps_ok hqs_ok hps_nd hqs_nd
    cases qs with
    | nil => simp at hlen
    | cons q qs =>
      have hlen' : ps.length = qs.length := by simpa using hlen
      rcases hps_ok p List.mem_cons_self with ⟨hp_ne, hp_ch, hp_A⟩
      rcases hqs_ok q List.mem_cons_self with ⟨hq_ne, hq_ch, hq_B⟩
      have hps_nd' : p.Nodup ∧ ps.flatten.Nodup ∧ ∀ a ∈ p, ∀ b ∈ ps.flatten, a ≠ b := by
        simpa [List.flatten_cons, List.nodup_append] using hps_nd
      have hqs_nd' : q.Nodup ∧ qs.flatten.Nodup ∧ ∀ a ∈ q, ∀ b ∈ qs.flatten, a ≠ b := by
        simpa [List.flatten_cons, List.nodup_append] using hqs_nd
      obtain ⟨ih_ch, ih_nd, ih_mem, ih_ep⟩ := ih qs hlen'
        (fun r hr => hps_ok r (List.mem_cons_of_mem _ hr))
        (fun r hr => hqs_ok r (List.mem_cons_of_mem _ hr))
        hps_nd'.2.1 hqs_nd'.2.1
      have hmem : ∀ v, v ∈ interleaveEq (p :: ps) (q :: qs) ↔
          v ∈ (p :: ps).flatten ∨ v ∈ (q :: qs).flatten := fun v => by
        simp only [interleaveEq, List.mem_append, List.flatten_cons, ih_mem v]
        tauto
      have hpq_ch : (p ++ q).IsChain G.Adj := by
        refine hp_ch.append hq_ch fun x hx y hy => ?_
        have hxA : x ∈ A := hp_A x (List.mem_of_getLast? hx)
        have hyB : y ∈ B := hq_B y (List.mem_of_head? hy)
        exact hcross x hxA y hyB
      have hch : (interleaveEq (p :: ps) (q :: qs)).IsChain G.Adj := by
        dsimp only [interleaveEq]
        refine hpq_ch.append ih_ch fun x hx y hy => ?_
        have hql : (p ++ q).getLast? = q.getLast? := by
          rw [List.getLast?_append_of_ne_nil _ hq_ne]
        rw [hql] at hx
        have hxB : x ∈ B := hq_B x (List.mem_of_getLast? hx)
        cases hps_c : ps with
        | nil =>
          cases hqs_c : qs with
          | nil => simp [hps_c, hqs_c, interleaveEq] at hy
          | cons _ _ => simp [hps_c, hqs_c] at hlen'
        | cons p' ps' =>
          cases hqs_c : qs with
          | nil => simp [hps_c, hqs_c] at hlen'
          | cons q' qs' =>
            have hps_ne : ps ≠ [] := by simp [hps_c]
            have hqs_ne : qs ≠ [] := by simp [hqs_c]
            obtain ⟨hL, hp', _, hhd, _⟩ := ih_ep hps_ne hqs_ne
            rw [List.head?_eq_some_head hL, Option.mem_def, Option.some.injEq] at hy
            rw [← hy, hhd]
            have hyA : (ps.head hps_ne).head hp' ∈ A :=
              (hps_ok (ps.head hps_ne) (List.mem_cons_of_mem _ (List.head_mem hps_ne))).2.2 _ (List.head_mem hp')
            exact (hcross _ hyA x hxB).symm
      have hnd : (interleaveEq (p :: ps) (q :: qs)).Nodup := by
        dsimp only [interleaveEq]
        rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨hps_nd'.1, hqs_nd'.1, fun a ha b hb hab =>
            Finset.disjoint_left.mp hdisj (hp_A a ha) (hab ▸ hq_B b hb)⟩, ih_nd, ?_⟩
        intro a ha b hb hab
        subst hab
        rcases List.mem_append.mp ha with hap | haq
        · rcases (ih_mem a).mp hb with h1 | h2
          · exact hps_nd'.2.2 a hap a h1 rfl
          · have haB : a ∈ B := by
              rcases List.mem_flatten.mp h2 with ⟨r, hr, har⟩
              exact (hqs_ok r (List.mem_cons_of_mem _ hr)).2.2 a har
            exact Finset.disjoint_left.mp hdisj (hp_A a hap) haB
        · rcases (ih_mem a).mp hb with h1 | h2
          · have haA : a ∈ A := by
              rcases List.mem_flatten.mp h1 with ⟨r, hr, har⟩
              exact (hps_ok r (List.mem_cons_of_mem _ hr)).2.2 a har
            exact Finset.disjoint_left.mp hdisj haA (hq_B a haq)
          · exact hqs_nd'.2.2 a haq a h2 rfl
      refine ⟨hch, hnd, hmem, fun _ _ => ?_⟩
      have hne_self : interleaveEq (p :: ps) (q :: qs) ≠ [] := by
        dsimp only [interleaveEq]
        intro h; exact hp_ne (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1
      refine ⟨hne_self, hp_ne, ?_, ?_, ?_⟩
      · cases qs with
        | nil => exact hq_ne
        | cons q' qs' =>
          have hmem_gl := List.getLast_mem (List.cons_ne_nil q' qs')
          simpa using (hqs_ok _ (List.mem_cons_of_mem _ hmem_gl)).1
      · have hpq_ne : p ++ q ≠ [] := List.append_ne_nil_of_left_ne_nil hp_ne q
        have hne' : p ++ q ++ interleaveEq ps qs ≠ [] := List.append_ne_nil_of_left_ne_nil hpq_ne _
        calc (interleaveEq (p :: ps) (q :: qs)).head hne_self
            = (p ++ q ++ interleaveEq ps qs).head hne' := rfl
          _ = (p ++ q).head hpq_ne := List.head_append_of_ne_nil hpq_ne
          _ = p.head hp_ne := List.head_append_of_ne_nil hp_ne
      · by_cases hps_empty : ps = []
        · have hqs_empty : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen', hps_empty]; rfl)
          subst hps_empty; subst hqs_empty
          change (p ++ q ++ []).getLast _ = q.getLast hq_ne
          simp only [List.append_nil]
          exact List.getLast_append_of_ne_nil _ hq_ne
        · have hqs_ne : qs ≠ [] := fun h => hps_empty (List.eq_nil_of_length_eq_zero (by rw [hlen', h]; rfl))
          obtain ⟨hL, _, hql, _, hgl⟩ := ih_ep hps_empty hqs_ne
          have hgl_self : (interleaveEq (p :: ps) (q :: qs)).getLast hne_self =
              (interleaveEq ps qs).getLast hL := by
            change (p ++ q ++ interleaveEq ps qs).getLast _ = (interleaveEq ps qs).getLast hL
            exact List.getLast_append_of_ne_nil _ hL
          have hgl_qs : (q :: qs).getLast (List.cons_ne_nil _ _) = qs.getLast hqs_ne :=
            List.getLast_cons hqs_ne
          rw [hgl_self, hgl]
          congr 1
          exact hgl_qs.symm

omit [Fintype V] in
/-- Build a Hamiltonian `u-v` walk from a spanning `Nodup` `G.Adj`-chain starting at `u` and
ending at `v`. -/
private lemma hamiltonian_walk_of_chain {G : SimpleGraph V} {u v : V}
    (L : List V) (hne : L ≠ []) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hhd : L.head hne = u) (hgl : L.getLast hne = v) (hcov : ∀ x : V, x ∈ L) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  let w := walkOfChain G L hne hch
  have hsupp : w.support = L := walkOfChain_support G L hne hch
  subst hhd; subst hgl
  refine ⟨w, ?_⟩
  have hpath : w.IsPath := (SimpleGraph.Walk.isPath_def w).mpr (hsupp.symm ▸ hnd)
  exact hpath.isHamiltonian_of_mem fun x => hsupp.symm ▸ hcov x

/-- Interleave `p₀ :: ps'` (length `m + 1`, in `A`) with `qs` (length `m`, in `B`) to produce a
Hamiltonian path from `p₀.head` to `(p₀ :: ps').getLast.getLast`. -/
private lemma hamiltonian_path_interleavePlusOne {G : SimpleGraph V} {A B : Finset V} {u v : V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (ps qs : List (List V))
    (hps_ne : ps ≠ []) (hlen : ps.length = qs.length + 1)
    (hps_ok : ∀ p ∈ ps, p ≠ [] ∧ p.IsChain G.Adj ∧ ∀ x ∈ p, x ∈ A)
    (hqs_ok : ∀ q ∈ qs, q ≠ [] ∧ q.IsChain G.Adj ∧ ∀ y ∈ q, y ∈ B)
    (hps_nd : ps.flatten.Nodup) (hqs_nd : qs.flatten.Nodup)
    (hps_cov : ∀ a ∈ A, a ∈ ps.flatten) (hqs_cov : ∀ b ∈ B, b ∈ qs.flatten)
    (hu : (ps.head hps_ne).head (hps_ok _ (List.head_mem hps_ne)).1 = u)
    (hv : (ps.getLast hps_ne).getLast (hps_ok _ (List.getLast_mem hps_ne)).1 = v) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  cases ps with
  | nil => exact absurd rfl hps_ne
  | cons p₀ ps' =>
    rcases hps_ok p₀ List.mem_cons_self with ⟨hp₀_ne, hp₀_ch, hp₀_A⟩
    have hlen' : qs.length = ps'.length := by simpa using hlen.symm
    cases qs with
    | nil =>
      cases ps' with
      | nil =>
        have hBemp : B = ∅ := by
          ext b; simp only [Finset.notMem_empty, iff_false]
          intro hb; exact absurd (hqs_cov b hb) (by simp)
        have hcov : ∀ x : V, x ∈ p₀ := fun x => by
          have hx : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx with hxA | hxB
          · simpa using hps_cov x hxA
          · simp [hBemp] at hxB
        exact hamiltonian_walk_of_chain p₀ hp₀_ne (by simpa using hps_nd) hp₀_ch hu (by simpa using hv) hcov
      | cons _ _ => simp at hlen'
    | cons q₀ qs' =>
      have hqs_ne : q₀ :: qs' ≠ [] := List.cons_ne_nil _ _
      have hps'_ne : ps' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
      have hps_nd' : p₀.Nodup ∧ ps'.flatten.Nodup ∧ ∀ a ∈ p₀, ∀ b ∈ ps'.flatten, a ≠ b := by
        simpa [List.flatten_cons, List.nodup_append] using hps_nd
      obtain ⟨hrest_ch, hrest_nd, hrest_mem, hrest_ep⟩ :=
        interleaveEq_spec hdisj.symm (fun b hb a ha => (hcross a ha b hb).symm)
          (q₀ :: qs') ps' hlen' hqs_ok (fun r hr => hps_ok r (List.mem_cons_of_mem _ hr))
          hqs_nd hps_nd'.2.1
      obtain ⟨hL_ne, hq₀_ne, hpl_ne, hL_hd, hL_gl⟩ := hrest_ep hqs_ne hps'_ne
      let L : List V := p₀ ++ interleaveEq (q₀ :: qs') ps'
      have hL_full_ne : L ≠ [] := List.append_ne_nil_of_left_ne_nil hp₀_ne _
      have hL_ch : L.IsChain G.Adj := by
        refine hp₀_ch.append hrest_ch fun x hx y hy => ?_
        have hxA : x ∈ A := hp₀_A x (List.mem_of_getLast? hx)
        rw [List.head?_eq_some_head hL_ne, Option.mem_def, Option.some.injEq] at hy
        rw [← hy, hL_hd]
        have hyB : q₀.head hq₀_ne ∈ B := (hqs_ok q₀ List.mem_cons_self).2.2 _ (List.head_mem hq₀_ne)
        exact hcross x hxA _ hyB
      have hL_nd : L.Nodup := by
        rw [List.nodup_append]
        refine ⟨hps_nd'.1, hrest_nd, fun a ha b hb hab => ?_⟩
        subst hab
        rcases (hrest_mem a).mp hb with hB | hA
        · rcases List.mem_flatten.mp hB with ⟨r, hr, har⟩
          exact Finset.disjoint_left.mp hdisj (hp₀_A a ha) ((hqs_ok r hr).2.2 a har)
        · exact hps_nd'.2.2 a ha a hA rfl
      have hL_hd_eq : L.head hL_full_ne = u := by
        dsimp only [L]; rw [List.head_append_of_ne_nil hp₀_ne]; exact hu
      have hL_gl_eq : L.getLast hL_full_ne = v := by
        dsimp only [L]; rw [List.getLast_append_of_ne_nil _ hL_ne, hL_gl]
        have hgl_eq : (p₀ :: ps').getLast hps_ne = ps'.getLast hps'_ne := List.getLast_cons hps'_ne
        simpa [hgl_eq] using hv
      have hL_cov : ∀ x : V, x ∈ L := fun x => by
        have hx : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x
        dsimp only [L]; rw [List.mem_append, hrest_mem x]
        rcases Finset.mem_union.mp hx with hxA | hxB
        · have hmemA : x ∈ p₀ ++ ps'.flatten := by simpa only [List.flatten_cons] using hps_cov x hxA
          rcases List.mem_append.mp hmemA with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl (hqs_cov x hxB))
      exact hamiltonian_walk_of_chain L hL_full_ne hL_nd hL_ch hL_hd_eq hL_gl_eq hL_cov

/-- Spanning complete multipartite subgraph `H ≤ G` from a complete-join decomposition:
has `α(H) ≤ a` and `κ(H) ≥ n - a` where `a = max_i |parts i|`. -/
private lemma completeMultipartite_chvatal_erdos
    {G : SimpleGraph V} {s : ℕ} {parts : Fin s → Finset V}
    (hdecomp : IsCompleteJoinDecomp G parts)
    (hcard : 3 ≤ Fintype.card V) :
    let a := Finset.univ.sup (fun i : Fin s => (parts i).card)
    ∃ H : SimpleGraph V,
      H ≤ G ∧
      IndepNumLe H a ∧
      IsKConnected H (Fintype.card V - a) := by
  classical
  rcases hdecomp with ⟨hpw, hcov, hcross⟩
  let a := Finset.univ.sup (fun i : Fin s => (parts i).card)
  let H : SimpleGraph V :=
    { Adj := fun u v => ∃ i j : Fin s, i ≠ j ∧ u ∈ parts i ∧ v ∈ parts j
      symm := ⟨fun _ _ ⟨i, j, hij, hu, hv⟩ => ⟨j, i, hij.symm, hv, hu⟩⟩
      loopless := ⟨fun u ⟨i, j, hij, hu, hv⟩ => Finset.disjoint_left.mp (hpw hij) hu hv⟩ }
  have hpartOf : ∀ v : V, ∃ i : Fin s, v ∈ parts i := fun v => by
    have hv : v ∈ Finset.univ.biUnion parts := by rw [hcov]; exact Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvi⟩
    exact ⟨i, hvi⟩
  have hle : H ≤ G := fun u v ⟨i, j, hij, hu, hv⟩ => hcross i j hij u hu v hv
  have hind : IndepNumLe H a := by
    intro I hI
    by_cases hIne : I.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hIne
      obtain ⟨i₀, hi₀⟩ := hpartOf u₀
      have hsub : I ⊆ parts i₀ := by
        intro v hv
        by_cases hvu : v = u₀
        · exact hvu ▸ hi₀
        · obtain ⟨j, hj⟩ := hpartOf v
          by_cases hji : j = i₀
          · exact hji ▸ hj
          · exact absurd ⟨i₀, j, Ne.symm hji, hi₀, hj⟩
              (hI (Finset.mem_coe.mpr hu₀) (Finset.mem_coe.mpr hv) (Ne.symm hvu))
      exact le_trans (Finset.card_le_card hsub) (Finset.le_sup (f := fun i : Fin s => (parts i).card) (Finset.mem_univ i₀))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hIne]; simp
  have ha_pos : 1 ≤ a := by
    have hpos : 0 < Fintype.card V := by omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨i₀, hi₀⟩ := hpartOf v₀
    have h1 : 1 ≤ (parts i₀).card := Finset.card_pos.mpr ⟨v₀, hi₀⟩
    exact le_trans h1 (Finset.le_sup (f := fun i : Fin s => (parts i).card) (Finset.mem_univ i₀))
  have hconn : IsKConnected H (Fintype.card V - a) := by
    refine ⟨by omega, fun S hS => ?_⟩
    have hrem : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]; omega
    obtain ⟨x₀, hx₀⟩ := hrem
    have hx₀S : x₀ ∉ S := (Finset.mem_sdiff.mp hx₀).2
    obtain ⟨i₀, hi₀⟩ := hpartOf x₀
    have hi₀_le : (parts i₀).card ≤ a := Finset.le_sup (f := fun i : Fin s => (parts i).card) (Finset.mem_univ i₀)
    have hrem₂ : (Finset.univ \ (parts i₀ ∪ S)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h1 := Finset.card_union_le (parts i₀) S
      omega
    obtain ⟨y₀, hy₀⟩ := hrem₂
    have hy₀_not : y₀ ∉ parts i₀ ∪ S := (Finset.mem_sdiff.mp hy₀).2
    have hy₀_notP : y₀ ∉ parts i₀ := fun h => hy₀_not (Finset.mem_union_left _ h)
    have hy₀S : y₀ ∉ S := fun h => hy₀_not (Finset.mem_union_right _ h)
    obtain ⟨j₀, hj₀⟩ := hpartOf y₀
    have hj₀_ne : j₀ ≠ i₀ := fun h => hy₀_notP (h ▸ hj₀)
    let x' : {v : V // v ∉ S} := ⟨x₀, hx₀S⟩
    let y' : {v : V // v ∉ S} := ⟨y₀, hy₀S⟩
    have hxy : (deleteVerts H S).Adj x' y' := ⟨i₀, j₀, hj₀_ne.symm, hi₀, hj₀⟩
    have : Nonempty {v : V // v ∉ S} := ⟨x'⟩
    have hreach : ∀ z : {v : V // v ∉ S}, (deleteVerts H S).Reachable x' z := fun z => by
      obtain ⟨k, hk⟩ := hpartOf z.1
      by_cases hki : k = i₀
      · have hkj : j₀ ≠ k := hki.symm ▸ hj₀_ne
        exact hxy.reachable.trans (show (deleteVerts H S).Adj y' z from ⟨j₀, k, hkj, hj₀, hk⟩).reachable
      · exact (show (deleteVerts H S).Adj x' z from ⟨i₀, k, Ne.symm hki, hi₀, hk⟩).reachable
    exact SimpleGraph.Connected.mk fun a b => (hreach a).symm.trans (hreach b)
  exact ⟨H, hle, hind, hconn⟩

/-- **Lemma 3.2 (Complete-Join Transfer — Hamiltonicity):**
Let `𝒜` be any graph class and `t > 1` such that every `t`-tough clique join `A ∨ K_k` of order
at least `3` with `A ∈ 𝒜` is Hamiltonian. Then every `t`-tough complete join `G` of order at
least `3` whose parts lie in `𝒜` is Hamiltonian. -/
theorem completeJoin_transfer_hamiltonian
    {𝒜 : ∀ {W : Type u} [Fintype W] [DecidableEq W], SimpleGraph W → Prop} {t : ℝ}
    (ht : 1 < t)
    (hCliqueJoin : ∀ {W : Type u} [Fintype W] [DecidableEq W] (A : SimpleGraph W) (k : ℕ),
      3 ≤ Fintype.card (W ⊕ Fin k) → 𝒜 A →
      IsTough (graphJoin A (⊤ : SimpleGraph (Fin k))) t →
      (graphJoin A (⊤ : SimpleGraph (Fin k))).IsHamiltonian)
    {G : SimpleGraph V} {s : ℕ} {parts : Fin s → Finset V}
    (hcard : 3 ≤ Fintype.card V)
    (hdecomp : IsCompleteJoinDecomp G parts)
    (hparts : ∀ i : Fin s, 𝒜 (G.induce (parts i : Set V)))
    (htough : IsTough G t) :
    G.IsHamiltonian := by
  classical
  set n := Fintype.card V
  set a := Finset.univ.sup (fun i : Fin s => (parts i).card)
  by_cases hbal : 2 * a ≤ n
  · -- Balanced case: spanning complete multipartite subgraph `H ≤ G` satisfies `α(H) ≤ κ(H)`.
    obtain ⟨H, hHG, hHind, hHconn⟩ := completeMultipartite_chvatal_erdos hdecomp hcard
    have hHconn_a : IsKConnected H a :=
      ⟨lt_of_le_of_lt (by omega : a ≤ n - a) hHconn.1, fun S hS => hHconn.2 S (by omega)⟩
    have hHham : H.IsHamiltonian := chvatal_erdos_hamiltonian hcard hHconn_a hHind
    intro hne1
    obtain ⟨v₀, c, hc⟩ := hHham hne1
    refine ⟨v₀, c.map (SimpleGraph.Hom.ofLE hHG), ?_⟩
    exact hc.map Function.bijective_id
  · -- Unbalanced case: a unique majority part `A = parts i₀` has `a > n / 2`!
    push Not at hbal
    have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
      have hpos : 0 < n := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hv : v₀ ∈ Finset.univ.biUnion parts := by rw [hdecomp.2.1]; exact Finset.mem_univ v₀
      rcases Finset.mem_biUnion.mp hv with ⟨i₀, _, _⟩
      exact ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hs_ne (fun i : Fin s => (parts i).card)
    let A : Finset V := parts i₀
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = a := hi₀_eq.symm
    have hcrossAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := fun x hx y hy => by
      have hyU : y ∈ Finset.univ.biUnion parts := by rw [hdecomp.2.1]; exact Finset.mem_univ y
      rcases Finset.mem_biUnion.mp hyU with ⟨j, _, hyj⟩
      have hji : i₀ ≠ j := fun h => (Finset.mem_sdiff.mp hy).2 (by show y ∈ parts i₀; rw [h]; exact hyj)
      exact hdecomp.2.2 i₀ j hji x hx y hyj
    have hcross_notB : ∀ x ∉ B, ∀ y ∈ B, G.Adj x y := fun x hx y hy => by
      have hxA : x ∈ A := by
        by_contra hnot; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
      exact hcrossAB x hxA y hy
    let J : SimpleGraph V := cliqueCompleteOn G B
    have hJ_tough : IsTough J t := htough.mono_graph (le_cliqueCompleteOn G B) (by linarith)
    let iso := cliqueCompleteOnIso G B hcross_notB
    have hA_eq_sdiff : Finset.univ \ B = A := by
      ext x; simp [B]
    have hA_iso : G.induce ((Finset.univ \ B : Finset V) : Set V) ≃g G.induce (A : Set V) :=
      { toFun := fun x => ⟨x.1, hA_eq_sdiff ▸ x.2⟩
        invFun := fun x => ⟨x.1, hA_eq_sdiff.symm ▸ x.2⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun x => by ext; rfl
        map_rel_iff' := Iff.rfl }
    let iso₂ : J ≃g graphJoin (G.induce (A : Set V)) (⊤ : SimpleGraph (Fin B.card)) :=
      iso.trans
        { toEquiv := Equiv.sumCongr hA_iso.toEquiv (Equiv.refl _)
          map_rel_iff' := fun {x y} => by
            rcases x with x | x <;> rcases y with y | y
            · exact hA_iso.map_rel_iff
            · rfl
            · rfl
            · rfl }
    have hJ_card : 3 ≤ Fintype.card (↥(A : Set V) ⊕ Fin B.card) := by
      rw [← Fintype.card_congr iso₂.toEquiv]; exact hcard
    have hJ_ham_join := hCliqueJoin (G.induce (A : Set V)) B.card hJ_card (hparts i₀)
      (hJ_tough.of_iso iso₂)
    have hJ_ham : J.IsHamiltonian := isHamiltonian_of_iso iso₂.symm hJ_ham_join
    by_cases hBemp : B = ∅
    · -- `B = ∅`: `J = G`, done immediately!
      have hJG : J = G := by ext x y; simp [J, cliqueCompleteOn, hBemp]
      rwa [← hJG]
    · -- `B` nonempty: `1 ≤ k = B.card < A.card`!
      have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBemp
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hBne
      have hAB_card : A.card + B.card = n := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
        have := Finset.card_le_univ A; omega
      have hk_lt_a : B.card < A.card := by omega
      obtain ⟨b₀, hb₀⟩ := hBne
      obtain ⟨v₀, c, hc⟩ := hJ_ham (by omega)
      let c₀ := c.rotate b₀ (hc.mem_support b₀)
      have hc₀ : c₀.IsHamiltonianCycle := hc.rotate (hc.mem_support b₀)
      -- Drop the repeated end vertex `b₀` from `c₀.support` to get a `Nodup` spanning chain starting at `b₀`.
      let L : List V := c₀.support.dropLast
      have hL_cons : c₀.support = L ++ [b₀] := by
        have hne : c₀.support ≠ [] := SimpleGraph.Walk.support_ne_nil c₀
        have hgl : c₀.support.getLast hne = b₀ := SimpleGraph.Walk.getLast_support c₀
        conv_lhs => rw [← List.dropLast_append_getLast hne, hgl]
      have hL_nd : L.Nodup := by
        have h1 := hc₀.isCycle.support_nodup
        cases hce : c₀ with
        | nil => exact absurd hce hc₀.isCycle.ne_nil
        | cons h q =>
          have hq_nd : q.support.Nodup := by simpa [hce, SimpleGraph.Walk.support_cons] using h1
          have hL_perm : L.Perm q.support := by
            have hsup : c₀.support = b₀ :: q.support := by rw [hce, SimpleGraph.Walk.support_cons]
            have hq_ne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
            have hq_gl : q.support.getLast hq_ne = b₀ := SimpleGraph.Walk.getLast_support q
            have hq_eq : q.support = q.support.dropLast ++ [b₀] := by
              conv_lhs => rw [← List.dropLast_append_getLast hq_ne, hq_gl]
            have hL_eq : L = b₀ :: q.support.dropLast := by
              dsimp only [L]; rw [hsup, List.dropLast_cons_of_ne_nil hq_ne]
            rw [hL_eq]
            conv_rhs => rw [hq_eq]
            exact (List.perm_append_singleton b₀ q.support.dropLast).symm
          exact hL_perm.nodup_iff.mpr hq_nd
      have hL_ch : L.IsChain J.Adj :=
        (walk_support_isChain_sf c₀).prefix (List.dropLast_prefix c₀.support)
      have hL_cov : ∀ x : V, x ∈ L := fun x => by
        have hx := hc₀.mem_support x
        rw [hL_cons, List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | hxb
        · exact h1
        · rw [hxb]
          cases hce : c₀ with
          | nil => exact absurd hce hc₀.isCycle.ne_nil
          | cons _ q =>
            have hsup : c₀.support = b₀ :: q.support := by rw [hce, SimpleGraph.Walk.support_cons]
            have hq_ne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
            show b₀ ∈ c₀.support.dropLast
            rw [hsup, List.dropLast_cons_of_ne_nil hq_ne]
            exact List.mem_cons_self
      have hL_hd : L.head? = some b₀ := by
        cases hce : c₀ with
        | nil => exact absurd hce hc₀.isCycle.ne_nil
        | cons _ q =>
          have hsup : c₀.support = b₀ :: q.support := by rw [hce, SimpleGraph.Walk.support_cons]
          have hq_ne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
          dsimp only [L]; rw [hsup, List.dropLast_cons_of_ne_nil hq_ne]; rfl
      -- Extract `A`-runs from `L`.
      obtain ⟨hr_ne, hr_ch, hr_flat, _, _, hr_len⟩ := aRuns_props (G := G) A L
      let ps := aRuns A L
      have hflat_nd : ps.flatten.Nodup := by rw [hr_flat]; exact hL_nd.filter _
      have hflat_mem : ∀ x : V, x ∈ ps.flatten ↔ x ∈ A := fun x => by
        rw [hr_flat, List.mem_filter]; simp [hL_cov x]
      have hflat_len : ps.flatten.length = A.card := by
        rw [← List.toFinset_card_of_nodup hflat_nd]
        congr 1; ext x; simp [hflat_mem x]
      have hfiltB_len : (L.filter (fun x => decide (x ∉ A))).length = B.card := by
        have hndB := hL_nd.filter (fun x => decide (x ∉ A))
        rw [← List.toFinset_card_of_nodup hndB]
        congr 1; ext x; simp [B, hL_cov x]
      have hb₀_notA : b₀ ∉ A := (Finset.mem_sdiff.mp hb₀).2
      have hps_le_k : ps.length ≤ B.card := by
        have hhd_b : L.head?.any (fun x => decide (x ∉ A)) = true := by rw [hL_hd]; simp [hb₀_notA]
        rw [hhd_b, hfiltB_len] at hr_len
        simp only [↓reduceIte] at hr_len
        dsimp only [ps]; omega
      have hps_ne : ps ≠ [] := by
        intro h; rw [h] at hflat_len; simp at hflat_len; omega
      obtain ⟨qsA, hqsA_ne, hqsA_len, hqsA_flat, hqsA_ok, _⟩ :=
        split_nonempty_chains (B.card - ps.length) ps hps_ne
          (fun p hp => ⟨(hr_ne p hp).1, hr_ch hL_ch p hp⟩) (by rw [hflat_len]; omega)
      have hqsA_inA : ∀ p ∈ qsA, ∀ x ∈ p, x ∈ A := fun p hp x hx => by
        rw [← hflat_mem x, ← hqsA_flat]; exact List.mem_flatten.mpr ⟨p, hp, hx⟩
      let qsB : List (List V) := B.toList.map (fun b => [b])
      have hqsB_len : qsA.length = qsB.length := by
        rw [hqsA_len, List.length_map, Finset.length_toList]; omega
      have hqsB_flat : qsB.flatten = B.toList := by
        dsimp only [qsB]; clear * -; induction B.toList with
        | nil => rfl
        | cons x xs ih => simp [ih]
      obtain ⟨hcyc_ch, hcyc_nd, hcyc_mem, hcyc_ep⟩ :=
        interleaveEq_spec (G := G) Finset.disjoint_sdiff hcrossAB qsA qsB hqsB_len
          (fun p hp => ⟨(hqsA_ok p hp).1, (hqsA_ok p hp).2, hqsA_inA p hp⟩)
          (fun q hq => by
            rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
            exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
              fun y hy => by rw [List.mem_singleton.mp hy]; exact Finset.mem_toList.mp hb⟩)
          (hqsA_flat ▸ hflat_nd) (hqsB_flat ▸ B.nodup_toList)
      have hqsB_ne : qsB ≠ [] := by intro h; rw [h] at hqsB_len; simp at hqsB_len; exact hqsA_ne hqsB_len
      obtain ⟨hLcyc_ne, hqAh, hqBl, hcyc_hd, hcyc_gl⟩ := hcyc_ep hqsA_ne hqsB_ne
      have hcyc_cov : ∀ x : V, x ∈ interleaveEq qsA qsB := fun x => by
        rw [hcyc_mem, hqsA_flat, hqsB_flat, hflat_mem, Finset.mem_toList]
        by_cases hxA : x ∈ A
        · exact Or.inl hxA
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
      have hcyc_len : 3 ≤ (interleaveEq qsA qsB).length := by
        have h1 : (interleaveEq qsA qsB).toFinset = Finset.univ := by
          ext x; simp [hcyc_cov x]
        rw [← List.toFinset_card_of_nodup hcyc_nd, h1, Finset.card_univ]; exact hcard
      have hcyc_close : G.Adj ((interleaveEq qsA qsB).getLast hLcyc_ne) ((interleaveEq qsA qsB).head hLcyc_ne) := by
        rw [hcyc_gl, hcyc_hd]
        have hhdA : (qsA.head hqsA_ne).head hqAh ∈ A :=
          hqsA_inA _ (List.head_mem hqsA_ne) _ (List.head_mem hqAh)
        have hglB : (qsB.getLast hqsB_ne).getLast hqBl ∈ B := by
          rcases List.mem_map.mp (List.getLast_mem hqsB_ne) with ⟨b, hb, hbeq⟩
          have hmem : (qsB.getLast hqsB_ne).getLast hqBl ∈ [b] := by
            rw [hbeq]; exact List.getLast_mem hqBl
          rw [List.mem_singleton.mp hmem]; exact Finset.mem_toList.mp hb
        exact (hcrossAB _ hhdA _ hglB).symm
      exact isHamiltonian_of_cycle_list (interleaveEq qsA qsB) hcyc_len hcyc_nd hcyc_ch hcyc_close hcyc_cov

/-- **Lemma 3.2 (Complete-Join Transfer — Hamilton-Connectedness):**
Let `𝒜` be any graph class and `t > 1` such that every `t`-tough clique join `A ∨ K_k` of order
at least `3` with `A ∈ 𝒜` is Hamilton-connected. Then every `t`-tough complete join `G` of order
at least `3` whose parts lie in `𝒜` is Hamilton-connected. -/
theorem completeJoin_transfer_hamiltonConnected
    {𝒜 : ∀ {W : Type u} [Fintype W] [DecidableEq W], SimpleGraph W → Prop} {t : ℝ}
    (ht : 1 < t)
    (hCliqueJoin : ∀ {W : Type u} [Fintype W] [DecidableEq W] (A : SimpleGraph W) (k : ℕ),
      3 ≤ Fintype.card (W ⊕ Fin k) → 𝒜 A →
      IsTough (graphJoin A (⊤ : SimpleGraph (Fin k))) t →
      IsHamiltonConnected (graphJoin A (⊤ : SimpleGraph (Fin k))))
    {G : SimpleGraph V} {s : ℕ} {parts : Fin s → Finset V}
    (hcard : 3 ≤ Fintype.card V)
    (hdecomp : IsCompleteJoinDecomp G parts)
    (hparts : ∀ i : Fin s, 𝒜 (G.induce (parts i : Set V)))
    (htough : IsTough G t) :
    IsHamiltonConnected G := by
  classical
  set n := Fintype.card V
  set a := Finset.univ.sup (fun i : Fin s => (parts i).card)
  by_cases hbal : 2 * a + 1 ≤ n
  · -- Strictly balanced case (`2a ≤ n - 1`): `α(H) + 1 ≤ κ(H)`, Chvátal–Erdős applies!
    obtain ⟨H, hHG, hHind, hHconn⟩ := completeMultipartite_chvatal_erdos hdecomp hcard
    have hHconn_a1 : IsKConnected H (a + 1) :=
      ⟨lt_of_le_of_lt (by omega : a + 1 ≤ n - a) hHconn.1, fun S hS => hHconn.2 S (by omega)⟩
    have hHhc : IsHamiltonConnected H := chvatal_erdos_hamiltonConnected hcard hHconn_a1 hHind
    intro u v huv
    obtain ⟨p, hp⟩ := hHhc u v huv
    refine ⟨p.map (SimpleGraph.Hom.ofLE hHG), ?_⟩
    exact (hp.isPath.map Function.injective_id).isHamiltonian_of_mem fun x => by
      rw [SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨x, hp.mem_support x, rfl⟩
  · -- Either `2a > n` (majority part) OR `2a = n` (exact `k + k` bipartition)!
    push Not at hbal
    have hs_ne : (Finset.univ : Finset (Fin s)).Nonempty := by
      have hpos : 0 < n := by omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hv : v₀ ∈ Finset.univ.biUnion parts := by rw [hdecomp.2.1]; exact Finset.mem_univ v₀
      rcases Finset.mem_biUnion.mp hv with ⟨i₀, _, _⟩
      exact ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hs_ne (fun i : Fin s => (parts i).card)
    let A : Finset V := parts i₀
    let B : Finset V := Finset.univ \ A
    have hA_card : A.card = a := hi₀_eq.symm
    have hAB_card : A.card + B.card = n := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
      have := Finset.card_le_univ A; omega
    have hAB_union : A ∪ B = Finset.univ := by ext x; simp [B]
    have hcrossAB : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y := fun x hx y hy => by
      have hyU : y ∈ Finset.univ.biUnion parts := by rw [hdecomp.2.1]; exact Finset.mem_univ y
      rcases Finset.mem_biUnion.mp hyU with ⟨j, _, hyj⟩
      have hji : i₀ ≠ j := fun h => (Finset.mem_sdiff.mp hy).2 (by show y ∈ parts i₀; rw [h]; exact hyj)
      exact hdecomp.2.2 i₀ j hji x hx y hyj
    by_cases hgt : n < 2 * a
    · -- Unbalanced majority part `a > n / 2` (`k = B.card < A.card`)!
      have hcross_notB : ∀ x ∉ B, ∀ y ∈ B, G.Adj x y := fun x hx y hy => by
        have hxA : x ∈ A := by by_contra hnot; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩)
        exact hcrossAB x hxA y hy
      let J : SimpleGraph V := cliqueCompleteOn G B
      have hJ_tough : IsTough J t := htough.mono_graph (le_cliqueCompleteOn G B) (by linarith)
      let iso := cliqueCompleteOnIso G B hcross_notB
      have hA_eq_sdiff : Finset.univ \ B = A := by ext x; simp [B]
      have hA_iso : G.induce ((Finset.univ \ B : Finset V) : Set V) ≃g G.induce (A : Set V) :=
        { toFun := fun x => ⟨x.1, hA_eq_sdiff ▸ x.2⟩
          invFun := fun x => ⟨x.1, hA_eq_sdiff.symm ▸ x.2⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun x => by ext; rfl
          map_rel_iff' := Iff.rfl }
      let iso₂ : J ≃g graphJoin (G.induce (A : Set V)) (⊤ : SimpleGraph (Fin B.card)) :=
        iso.trans
          { toEquiv := Equiv.sumCongr hA_iso.toEquiv (Equiv.refl _)
            map_rel_iff' := fun {x y} => by
              rcases x with x | x <;> rcases y with y | y
              · exact hA_iso.map_rel_iff
              · rfl
              · rfl
              · rfl }
      have hJ_card : 3 ≤ Fintype.card (↥(A : Set V) ⊕ Fin B.card) := by
        rw [← Fintype.card_congr iso₂.toEquiv]; exact hcard
      have hJ_hc : IsHamiltonConnected J :=
        isHamiltonConnected_of_iso iso₂.symm
          (hCliqueJoin (G.induce (A : Set V)) B.card hJ_card (hparts i₀) (hJ_tough.of_iso iso₂))
      by_cases hBemp : B = ∅
      · have hJG : J = G := by ext x y; simp [J, cliqueCompleteOn, hBemp]
        rwa [← hJG]
      · have hBpos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBemp)
        -- Helper for `u ∈ A, v ∈ B` (reused in reverse for `u ∈ B, v ∈ A`!).
        have hAB_case : ∀ u v : V, u ≠ v → u ∈ A → v ∈ B → ∃ p : G.Walk u v, p.IsHamiltonian := by
          intro u v huv huA hvB
          obtain ⟨pJ, hpJ⟩ := hJ_hc u v huv
          let L := pJ.support
          have hL_ne : L ≠ [] := SimpleGraph.Walk.support_ne_nil pJ
          have hL_nd : L.Nodup := hpJ.isPath.support_nodup
          have hL_ch : L.IsChain J.Adj := walk_support_isChain_sf pJ
          have hL_cov : ∀ x : V, x ∈ L := hpJ.mem_support
          have hL_hd : L.head hL_ne = u := SimpleGraph.Walk.head_support pJ
          have hL_gl : L.getLast hL_ne = v := SimpleGraph.Walk.getLast_support pJ
          obtain ⟨hr_ne, hr_ch, hr_flat, hr_hd, _, hr_len⟩ := aRuns_props (G := G) A L
          let ps := aRuns A L
          have hflat_nd : ps.flatten.Nodup := by rw [hr_flat]; exact hL_nd.filter _
          have hflat_mem : ∀ x : V, x ∈ ps.flatten ↔ x ∈ A := fun x => by
            rw [hr_flat, List.mem_filter]; simp [hL_cov x]
          have hflat_len : ps.flatten.length = A.card := by
            rw [← List.toFinset_card_of_nodup hflat_nd]; congr 1; ext x; simp [hflat_mem x]
          have hfiltB_len : (L.filter (fun x => decide (x ∉ A))).length = B.card := by
            rw [← List.toFinset_card_of_nodup (hL_nd.filter _)]; congr 1; ext x; simp [B, hL_cov x]
          have hv_notA : v ∉ A := (Finset.mem_sdiff.mp hvB).2
          have hps_le : ps.length ≤ B.card := by
            have hgl_v : L.getLast?.any (fun x => decide (x ∉ A)) = true := by
              rw [List.getLast?_eq_some_getLast hL_ne, hL_gl]; simp [hv_notA]
            rw [hgl_v, hfiltB_len] at hr_len
            simp only [↓reduceIte] at hr_len
            dsimp only [ps]; omega
          obtain ⟨p₀, ps₀, hps_eq, hp₀_ne, hp₀_hd⟩ := hr_hd u L.tail (by
            conv_lhs => rw [← List.cons_head_tail hL_ne, hL_hd]) huA
          have hps_ne : ps ≠ [] := by dsimp only [ps]; rw [hps_eq]; exact List.cons_ne_nil _ _
          obtain ⟨qsA, hqsA_ne, hqsA_len, hqsA_flat, hqsA_ok, hqsA_ep⟩ :=
            split_nonempty_chains (B.card - ps.length) ps hps_ne
              (fun p hp => ⟨(hr_ne p hp).1, hr_ch hL_ch p hp⟩) (by rw [hflat_len]; omega)
          have hqsA_inA : ∀ p ∈ qsA, ∀ x ∈ p, x ∈ A := fun p hp x hx => by
            rw [← hflat_mem x, ← hqsA_flat]; exact List.mem_flatten.mpr ⟨p, hp, hx⟩
          let bList : List V := (B.erase v).toList ++ [v]
          have hbList_nd : bList.Nodup := by
            rw [List.nodup_append]
            refine ⟨(B.erase v).nodup_toList, List.nodup_singleton v, fun a ha b hb hab => ?_⟩
            subst hab; rw [List.mem_singleton.mp hb] at ha
            exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 rfl
          have hbList_mem : ∀ x : V, x ∈ bList ↔ x ∈ B := fun x => by
            simp only [bList, List.mem_append, Finset.mem_toList, Finset.mem_erase, List.mem_singleton]
            by_cases hxv : x = v <;> simp [hxv, hvB]
          have hbList_len : bList.length = B.card := by
            rw [← List.toFinset_card_of_nodup hbList_nd]; congr 1; ext x; simp [hbList_mem x]
          let qsB : List (List V) := bList.map (fun b => [b])
          have hqsB_len : qsA.length = qsB.length := by
            rw [hqsA_len, List.length_map, hbList_len]; omega
          have hqsB_flat : qsB.flatten = bList := by
            dsimp only [qsB]; clear * -; induction bList with
            | nil => rfl
            | cons x xs ih => simp [ih]
          have hqsB_ne : qsB ≠ [] := by
            intro h; rw [h] at hqsB_len; simp at hqsB_len; exact hqsA_ne hqsB_len
          obtain ⟨hch, hnd, hmem, hep⟩ :=
            interleaveEq_spec (G := G) Finset.disjoint_sdiff hcrossAB qsA qsB hqsB_len
              (fun p hp => ⟨(hqsA_ok p hp).1, (hqsA_ok p hp).2, hqsA_inA p hp⟩)
              (fun q hq => by
                rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
                exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                  fun y hy => by rw [List.mem_singleton.mp hy]; exact (hbList_mem b).mp hb⟩)
              (hqsA_flat ▸ hflat_nd) (hqsB_flat ▸ hbList_nd)
          obtain ⟨hL_res_ne, hqAh, hqBl, hres_hd, hres_gl⟩ := hep hqsA_ne hqsB_ne
          have hps_h : ps.head hps_ne ≠ [] := by simpa [ps, hps_eq] using hp₀_ne
          have hps_l : ps.getLast hps_ne ≠ [] := (hr_ne _ (List.getLast_mem hps_ne)).1
          have hqsA_l : qsA.getLast hqsA_ne ≠ [] := (hqsA_ok _ (List.getLast_mem hqsA_ne)).1
          have hhd_u : (interleaveEq qsA qsB).head hL_res_ne = u := by
            rw [hres_hd, (hqsA_ep hqsA_ne hps_ne hqAh hps_h hqsA_l hps_l).1]
            simpa [ps, hps_eq] using hp₀_hd
          have hgl_v : (interleaveEq qsA qsB).getLast hL_res_ne = v := by
            rw [hres_gl]
            have hglB : qsB.getLast hqsB_ne = [v] := by
              simp only [qsB, bList, List.getLast_map, List.getLast_append_singleton]
            simp [hglB]
          have hcov_all : ∀ x : V, x ∈ interleaveEq qsA qsB := fun x => by
            rw [hmem, hqsA_flat, hqsB_flat, hflat_mem, hbList_mem]
            by_cases hxA : x ∈ A
            · exact Or.inl hxA
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
          exact hamiltonian_walk_of_chain _ hL_res_ne hnd hch hhd_u hgl_v hcov_all
        intro u v huv
        by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
        · -- Both `u, v ∈ A`: split `aRuns` to `B.card + 1` chains, interleave with `B` singletons!
          obtain ⟨pJ, hpJ⟩ := hJ_hc u v huv
          let L := pJ.support
          have hL_ne : L ≠ [] := SimpleGraph.Walk.support_ne_nil pJ
          have hL_nd : L.Nodup := hpJ.isPath.support_nodup
          have hL_ch : L.IsChain J.Adj := walk_support_isChain_sf pJ
          have hL_cov : ∀ x : V, x ∈ L := hpJ.mem_support
          have hL_hd : L.head hL_ne = u := SimpleGraph.Walk.head_support pJ
          have hL_gl : L.getLast hL_ne = v := SimpleGraph.Walk.getLast_support pJ
          obtain ⟨hr_ne, hr_ch, hr_flat, hr_hd, hr_last, hr_len⟩ := aRuns_props (G := G) A L
          let ps := aRuns A L
          have hflat_nd : ps.flatten.Nodup := by rw [hr_flat]; exact hL_nd.filter _
          have hflat_mem : ∀ x : V, x ∈ ps.flatten ↔ x ∈ A := fun x => by
            rw [hr_flat, List.mem_filter]; simp [hL_cov x]
          have hflat_len : ps.flatten.length = A.card := by
            rw [← List.toFinset_card_of_nodup hflat_nd]; congr 1; ext x; simp [hflat_mem x]
          have hfiltB_len : (L.filter (fun x => decide (x ∉ A))).length = B.card := by
            rw [← List.toFinset_card_of_nodup (hL_nd.filter _)]; congr 1; ext x; simp [B, hL_cov x]
          have hps_le : ps.length ≤ B.card + 1 := by rw [hfiltB_len] at hr_len; dsimp only [ps]; omega
          obtain ⟨p₀, ps₀, hps_eq, hp₀_ne, hp₀_hd⟩ := hr_hd u L.tail (by
            conv_lhs => rw [← List.cons_head_tail hL_ne, hL_hd]) huA
          have hps_ne : ps ≠ [] := by dsimp only [ps]; rw [hps_eq]; exact List.cons_ne_nil _ _
          obtain ⟨hr_ne', hp_gl_ne, hps_gl⟩ := hr_last hL_ne (hL_gl.symm ▸ hvA)
          obtain ⟨qsA, hqsA_ne, hqsA_len, hqsA_flat, hqsA_ok, hqsA_ep⟩ :=
            split_nonempty_chains (B.card + 1 - ps.length) ps hps_ne
              (fun p hp => ⟨(hr_ne p hp).1, hr_ch hL_ch p hp⟩) (by rw [hflat_len]; omega)
          have hqsA_inA : ∀ p ∈ qsA, ∀ x ∈ p, x ∈ A := fun p hp x hx => by
            rw [← hflat_mem x, ← hqsA_flat]; exact List.mem_flatten.mpr ⟨p, hp, hx⟩
          let qsB : List (List V) := B.toList.map (fun b => [b])
          have hqsB_flat : qsB.flatten = B.toList := by
            dsimp only [qsB]; clear * -; induction B.toList with
            | nil => rfl
            | cons x xs ih => simp [ih]
          have hps_h : ps.head hps_ne ≠ [] := by simpa [ps, hps_eq] using hp₀_ne
          have hqsA_h : qsA.head hqsA_ne ≠ [] := (hqsA_ok _ (List.head_mem hqsA_ne)).1
          have hqsA_l : qsA.getLast hqsA_ne ≠ [] := (hqsA_ok _ (List.getLast_mem hqsA_ne)).1
          have hep := hqsA_ep hqsA_ne hps_ne hqsA_h hps_h hqsA_l hp_gl_ne
          refine hamiltonian_path_interleavePlusOne Finset.disjoint_sdiff hAB_union hcrossAB qsA qsB hqsA_ne
            (by rw [hqsA_len, List.length_map, Finset.length_toList]; omega)
            (fun p hp => ⟨(hqsA_ok p hp).1, (hqsA_ok p hp).2, hqsA_inA p hp⟩)
            (fun q hq => by
              rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
              exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                fun y hy => by rw [List.mem_singleton.mp hy]; exact Finset.mem_toList.mp hb⟩)
            (hqsA_flat ▸ hflat_nd) (hqsB_flat ▸ B.nodup_toList)
            (fun a ha => by rw [hqsA_flat]; exact (hflat_mem a).mpr ha)
            (fun b hb => by rw [hqsB_flat]; exact Finset.mem_toList.mpr hb)
            (by rw [hep.1]; simpa [ps, hps_eq] using hp₀_hd)
            (by rw [hep.2]; simpa [hL_gl] using hps_gl)
        · -- `u ∈ A, v ∈ B`
          exact hAB_case u v huv huA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)
        · -- `u ∈ B, v ∈ A`: reverse `v-u` path!
          obtain ⟨p, hp⟩ := hAB_case v u huv.symm hvA (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩)
          exact ⟨p.reverse, fun w => by rw [SimpleGraph.Walk.support_reverse, List.count_reverse]; exact hp w⟩
        · -- Both `u, v ∈ B`: `B.card ≥ 2`, split `aRuns` to `B.card - 1`, interleave with `B` singletons!
          have huB : u ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩
          have hvB : v ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
          have hB2 : 2 ≤ B.card := by
            have hsub : ({u, v} : Finset V) ⊆ B := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            have h2 := Finset.card_le_card hsub
            rwa [Finset.card_pair huv] at h2
          obtain ⟨pJ, hpJ⟩ := hJ_hc u v huv
          let L := pJ.support
          have hL_ne : L ≠ [] := SimpleGraph.Walk.support_ne_nil pJ
          have hL_nd : L.Nodup := hpJ.isPath.support_nodup
          have hL_ch : L.IsChain J.Adj := walk_support_isChain_sf pJ
          have hL_cov : ∀ x : V, x ∈ L := hpJ.mem_support
          have hL_hd : L.head hL_ne = u := SimpleGraph.Walk.head_support pJ
          have hL_gl : L.getLast hL_ne = v := SimpleGraph.Walk.getLast_support pJ
          obtain ⟨hr_ne, hr_ch, hr_flat, _, _, hr_len⟩ := aRuns_props (G := G) A L
          let ps := aRuns A L
          have hflat_nd : ps.flatten.Nodup := by rw [hr_flat]; exact hL_nd.filter _
          have hflat_mem : ∀ x : V, x ∈ ps.flatten ↔ x ∈ A := fun x => by
            rw [hr_flat, List.mem_filter]; simp [hL_cov x]
          have hflat_len : ps.flatten.length = A.card := by
            rw [← List.toFinset_card_of_nodup hflat_nd]; congr 1; ext x; simp [hflat_mem x]
          have hfiltB_len : (L.filter (fun x => decide (x ∉ A))).length = B.card := by
            rw [← List.toFinset_card_of_nodup (hL_nd.filter _)]; congr 1; ext x; simp [B, hL_cov x]
          have hps_le : ps.length ≤ B.card - 1 := by
            have hhd_u : L.head?.any (fun x => decide (x ∉ A)) = true := by
              rw [List.head?_eq_some_head hL_ne, hL_hd]; simp [huA]
            have hgl_v : L.getLast?.any (fun x => decide (x ∉ A)) = true := by
              rw [List.getLast?_eq_some_getLast hL_ne, hL_gl]; simp [hvA]
            rw [hhd_u, hgl_v, hfiltB_len] at hr_len
            simp only [↓reduceIte] at hr_len
            dsimp only [ps]; omega
          have hps_ne : ps ≠ [] := by intro h; rw [h] at hflat_len; simp at hflat_len; omega
          obtain ⟨qsA, _, hqsA_len, hqsA_flat, hqsA_ok, _⟩ :=
            split_nonempty_chains (B.card - 1 - ps.length) ps hps_ne
              (fun p hp => ⟨(hr_ne p hp).1, hr_ch hL_ch p hp⟩) (by rw [hflat_len]; omega)
          have hqsA_inA : ∀ p ∈ qsA, ∀ x ∈ p, x ∈ A := fun p hp x hx => by
            rw [← hflat_mem x, ← hqsA_flat]; exact List.mem_flatten.mpr ⟨p, hp, hx⟩
          let Bmid : Finset V := (B.erase u).erase v
          let bList : List V := u :: Bmid.toList ++ [v]
          have hbList_nd : bList.Nodup := by
            dsimp only [bList]
            rw [List.cons_append, List.nodup_cons, List.nodup_append]
            refine ⟨fun hm => ?_, ⟨Bmid.nodup_toList, List.nodup_singleton v, fun a ha b hb hab => ?_⟩⟩
            · rcases List.mem_append.mp hm with h1 | h2
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h1)).2).1 rfl
              · exact huv (List.mem_singleton.mp h2)
            · subst hab; rw [List.mem_singleton.mp hb] at ha
              exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 rfl
          have hbList_mem : ∀ x : V, x ∈ bList ↔ x ∈ B := fun x => by
            simp only [bList, Bmid, List.cons_append, List.mem_cons, List.mem_append,
              Finset.mem_toList, Finset.mem_erase]
            by_cases hxu : x = u <;> by_cases hxv : x = v <;> simp [hxu, hxv, huB, hvB]
          have hbList_len : bList.length = B.card := by
            rw [← List.toFinset_card_of_nodup hbList_nd]; congr 1; ext x; simp [hbList_mem x]
          let qsB : List (List V) := bList.map (fun b => [b])
          have hqsB_ne : qsB ≠ [] := by simp [qsB, bList]
          have hqsB_flat : qsB.flatten = bList := by
            dsimp only [qsB]; clear * -; induction bList with
            | nil => rfl
            | cons x xs ih => simp [ih]
          have hBA_union : B ∪ A = Finset.univ := by rw [Finset.union_comm]; exact hAB_union
          refine hamiltonian_path_interleavePlusOne Finset.disjoint_sdiff.symm hBA_union
            (fun b hb a ha => (hcrossAB a ha b hb).symm) qsB qsA hqsB_ne
            (by rw [List.length_map, hbList_len, hqsA_len]; omega)
            (fun q hq => by
              rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
              exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                fun y hy => by rw [List.mem_singleton.mp hy]; exact (hbList_mem b).mp hb⟩)
            (fun p hp => ⟨(hqsA_ok p hp).1, (hqsA_ok p hp).2, hqsA_inA p hp⟩)
            (hqsB_flat ▸ hbList_nd) (hqsA_flat ▸ hflat_nd)
            (fun b hb => by rw [hqsB_flat]; exact (hbList_mem b).mpr hb)
            (fun a ha => by rw [hqsA_flat]; exact (hflat_mem a).mpr ha)
            (by simp [qsB, bList])
            (by
              have hgl : qsB.getLast hqsB_ne = [v] := by
                simp only [qsB, bList, List.cons_append, List.getLast_map,
                  List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
                  List.getLast_append_singleton]
              simp [hgl])
    · -- Exact balanced bipartition `n = 2 * a`, `|A| = |B| = a ≥ 2`!
      have hAB_eq : A.card = B.card := by omega
      have ha2 : 2 ≤ A.card := by omega
      -- Helper: for any partition `(X, Y)` with `|X| = |Y| ≥ 2` and all cross-edges,
      -- `t`-toughness (`t > 1`) forces an edge inside `Y`, giving a Hamilton path for any `u ≠ v` in `X`!
      have hsame_side : ∀ (X Y : Finset V), Disjoint X Y → X ∪ Y = Finset.univ →
          X.card = Y.card → 2 ≤ X.card →
          (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) →
          ∀ u ∈ X, ∀ v ∈ X, u ≠ v → ∃ p : G.Walk u v, p.IsHamiltonian := by
        intro X Y hdisjXY hunionXY hcardXY hX2 hcrossXY u huX v hvX huv
        have hY_edge : ∃ x ∈ Y, ∃ y ∈ Y, G.Adj x y := by
          by_contra hno
          push Not at hno
          -- If `G[Y]` has no edges, deleting `X` leaves `|Y| ≥ 2` isolated components!
          let H := deleteVerts G X
          let hY_equiv : {w : V // w ∉ X} ≃ {w : V // w ∈ Y} :=
            { toFun := fun w => ⟨w.1, by
                have h : w.1 ∈ X ∪ Y := by rw [hunionXY]; exact Finset.mem_univ w.1
                exact (Finset.mem_union.mp h).resolve_left w.2⟩
              invFun := fun w => ⟨w.1, fun hwX => Finset.disjoint_left.mp hdisjXY hwX w.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hH_edgeless : ∀ a b : {w : V // w ∉ X}, ¬ H.Adj a b := fun a b hadj => by
            have haY : a.1 ∈ Y := (hY_equiv a).2
            have hbY : b.1 ∈ Y := (hY_equiv b).2
            exact hno a.1 haY b.1 hbY hadj
          have hcomp_inj : Function.Injective H.connectedComponentMk := fun a b heq => by
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
            cases p with
            | nil => rfl
            | cons h _ => exact absurd h (hH_edgeless _ _)
          have : Finite H.ConnectedComponent := Finite.of_surjective H.connectedComponentMk Quot.exists_rep
          let : Fintype H.ConnectedComponent := Fintype.ofFinite _
          have hnc_eq : numComponents H = Y.card := by
            unfold numComponents
            rw [Nat.card_eq_fintype_card,
              Fintype.card_congr (Equiv.ofBijective H.connectedComponentMk ⟨hcomp_inj, Quot.exists_rep⟩).symm,
              Fintype.card_congr hY_equiv, Fintype.card_coe]
          have hnc2 : 2 ≤ numComponents H := by omega
          have hbd := htough X hnc2
          rw [hnc_eq, ← hcardXY] at hbd
          have hXpos : (0 : ℝ) < (X.card : ℝ) := by exact_mod_cast (by omega : 0 < X.card)
          nlinarith
        obtain ⟨x, hxY, y, hyY, hxy_adj⟩ := hY_edge
        have hxy_ne : x ≠ y := G.ne_of_adj hxy_adj
        let Xmid : Finset V := (X.erase u).erase v
        let xList : List V := u :: Xmid.toList ++ [v]
        have hxList_nd : xList.Nodup := by
          dsimp only [xList]
          rw [List.cons_append, List.nodup_cons, List.nodup_append]
          refine ⟨fun hm => ?_, ⟨Xmid.nodup_toList, List.nodup_singleton v, fun a ha b hb hab => ?_⟩⟩
          · rcases List.mem_append.mp hm with h1 | h2
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h1)).2).1 rfl
            · exact huv (List.mem_singleton.mp h2)
          · subst hab; rw [List.mem_singleton.mp hb] at ha
            exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 rfl
        have hxList_mem : ∀ w : V, w ∈ xList ↔ w ∈ X := fun w => by
          simp only [xList, Xmid, List.cons_append, List.mem_cons, List.mem_append,
            Finset.mem_toList, Finset.mem_erase]
          by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv, huX, hvX]
        have hxList_len : xList.length = X.card := by
          rw [← List.toFinset_card_of_nodup hxList_nd]; congr 1; ext w; simp [hxList_mem w]
        let Yrem : Finset V := (Y.erase x).erase y
        let qsX : List (List V) := xList.map (fun w => [w])
        let qsY : List (List V) := [x, y] :: Yrem.toList.map (fun w => [w])
        have hqsX_ne : qsX ≠ [] := by simp [qsX, xList]
        have hqsX_flat : qsX.flatten = xList := by
          dsimp only [qsX]; clear * -; induction xList with
          | nil => rfl
          | cons w ws ih => simp [ih]
        have hqsY_flat : qsY.flatten = x :: y :: Yrem.toList := by
          dsimp only [qsY]; rw [List.flatten_cons]
          have h1 : (Yrem.toList.map (fun w => [w])).flatten = Yrem.toList := by
            clear * -; induction Yrem.toList with
            | nil => rfl
            | cons w ws ih => simp [ih]
          rw [h1]; rfl
        have hqsY_nd : qsY.flatten.Nodup := by
          rw [hqsY_flat, List.nodup_cons, List.nodup_cons]
          refine ⟨fun h => ?_, fun h => ?_, Yrem.nodup_toList⟩
          · rcases List.mem_cons.mp h with h1 | h2
            · exact hxy_ne h1
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h2)).2).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl
        have hqsY_mem : ∀ w : V, w ∈ qsY.flatten ↔ w ∈ Y := fun w => by
          rw [hqsY_flat]
          simp only [Yrem, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
          by_cases hwx : w = x <;> by_cases hwy : w = y <;> simp [hwx, hwy, hxY, hyY]
        have hYrem_card : Yrem.card = Y.card - 2 := by
          have hy_in : y ∈ Y.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyY⟩
          rw [show Yrem = (Y.erase x).erase y from rfl, Finset.card_erase_of_mem hy_in,
            Finset.card_erase_of_mem hxY]; omega
        refine hamiltonian_path_interleavePlusOne hdisjXY hunionXY hcrossXY qsX qsY hqsX_ne
          (by
            simp only [qsX, qsY, List.length_map, List.length_cons, Finset.length_toList, hxList_len, hYrem_card]
            omega)
          (fun p hp => by
            rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
            exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
              fun z hz => by rw [List.mem_singleton.mp hz]; exact (hxList_mem w).mp hw⟩)
          (fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hqr
            · refine ⟨List.cons_ne_nil _ _, by simp [hxy_adj], fun z hz => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl <;> assumption
            · rcases List.mem_map.mp hqr with ⟨w, hw, rfl⟩
              exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                fun z hz => by
                  rw [List.mem_singleton.mp hz]
                  exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_toList.mp hw)).2).2⟩)
          (hqsX_flat ▸ hxList_nd) hqsY_nd
          (fun w hw => by rw [hqsX_flat]; exact (hxList_mem w).mpr hw)
          (fun w hw => (hqsY_mem w).mpr hw)
          (by simp [qsX, xList])
          (by
            have hgl : qsX.getLast hqsX_ne = [v] := by
              simp only [qsX, xList, List.cons_append, List.getLast_map,
                List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
                List.getLast_append_singleton]
            simp [hgl])
      -- Helper for opposite sides in exact `k + k` bipartition!
      have hopp_side : ∀ u ∈ A, ∀ v ∈ B, ∃ p : G.Walk u v, p.IsHamiltonian := by
        intro u huA v hvB
        let aList : List V := u :: (A.erase u).toList
        let bList : List V := (B.erase v).toList ++ [v]
        have haList_nd : aList.Nodup :=
          List.nodup_cons.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1 rfl, (A.erase u).nodup_toList⟩
        have hbList_nd : bList.Nodup := by
          rw [List.nodup_append]
          refine ⟨(B.erase v).nodup_toList, List.nodup_singleton v, fun a ha b hb hab => ?_⟩
          subst hab; rw [List.mem_singleton.mp hb] at ha
          exact (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1 rfl
        have haList_mem : ∀ w, w ∈ aList ↔ w ∈ A := fun w => by
          simp only [aList, List.mem_cons, Finset.mem_toList, Finset.mem_erase]
          by_cases hwu : w = u <;> simp [hwu, huA]
        have hbList_mem : ∀ w, w ∈ bList ↔ w ∈ B := fun w => by
          simp only [bList, List.mem_append, Finset.mem_toList, Finset.mem_erase, List.mem_singleton]
          by_cases hwv : w = v <;> simp [hwv, hvB]
        have haList_len : aList.length = A.card := by
          rw [← List.toFinset_card_of_nodup haList_nd]; congr 1; ext w; simp [haList_mem w]
        have hbList_len : bList.length = B.card := by
          rw [← List.toFinset_card_of_nodup hbList_nd]; congr 1; ext w; simp [hbList_mem w]
        let qsA := aList.map (fun w => [w])
        let qsB := bList.map (fun w => [w])
        have hqsA_flat : qsA.flatten = aList := by
          dsimp only [qsA]; clear * -; induction aList with | nil => rfl | cons x xs ih => simp [ih]
        have hqsB_flat : qsB.flatten = bList := by
          dsimp only [qsB]; clear * -; induction bList with | nil => rfl | cons x xs ih => simp [ih]
        obtain ⟨hch, hnd, hmem, hep⟩ :=
          interleaveEq_spec (G := G) Finset.disjoint_sdiff hcrossAB qsA qsB
            (by rw [List.length_map, List.length_map, haList_len, hbList_len, hAB_eq])
            (fun p hp => by
              rcases List.mem_map.mp hp with ⟨w, hw, rfl⟩
              exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                fun z hz => by rw [List.mem_singleton.mp hz]; exact (haList_mem w).mp hw⟩)
            (fun q hq => by
              rcases List.mem_map.mp hq with ⟨w, hw, rfl⟩
              exact ⟨List.cons_ne_nil _ _, List.isChain_singleton _,
                fun z hz => by rw [List.mem_singleton.mp hz]; exact (hbList_mem w).mp hw⟩)
            (hqsA_flat ▸ haList_nd) (hqsB_flat ▸ hbList_nd)
        have hqsA_ne : qsA ≠ [] := by simp [qsA, aList]
        have hqsB_ne : qsB ≠ [] := by simp [qsB, bList]
        obtain ⟨hL_ne, _, _, hhd, hgl⟩ := hep hqsA_ne hqsB_ne
        have hhd_u : (interleaveEq qsA qsB).head hL_ne = u := by rw [hhd]; simp [qsA, aList]
        have hgl_v : (interleaveEq qsA qsB).getLast hL_ne = v := by
          rw [hgl]
          have hglB : qsB.getLast hqsB_ne = [v] := by
            simp only [qsB, bList, List.getLast_map, List.getLast_append_singleton]
          simp [hglB]
        have hcov : ∀ x : V, x ∈ interleaveEq qsA qsB := fun x => by
          rw [hmem, hqsA_flat, hqsB_flat, haList_mem, hbList_mem]
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩)
        exact hamiltonian_walk_of_chain _ hL_ne hnd hch hhd_u hgl_v hcov
      intro u v huv
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
      · exact hsame_side A B Finset.disjoint_sdiff hAB_union hAB_eq ha2 hcrossAB u huA v hvA huv
      · exact hopp_side u huA v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩)
      · obtain ⟨p, hp⟩ := hopp_side v hvA u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩)
        exact ⟨p.reverse, fun w => by rw [SimpleGraph.Walk.support_reverse, List.count_reverse]; exact hp w⟩
      · exact hsame_side B A Finset.disjoint_sdiff.symm (by rw [Finset.union_comm]; exact hAB_union)
          hAB_eq.symm (by omega) (fun b hb a ha => (hcrossAB a ha b hb).symm)
          u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huA⟩)
          v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩) huv

end CompleteJoinTransfer

/-!
## Section 7: Co-Component Dichotomy (Lemma 3.3) and `(K_{1,d} ∪ P_1)`-Free Theorem (Theorem 3.4)
-/

section StarPlusIsolateFree

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Lemma 3.3 (Co-Component Dichotomy):**
For every `d ≥ 2`, every co-connected `(K_{1,d} ∪ P_1)`-free graph is either `K_{1,d}`-free
or has independence number at most `d^2 - 1`. -/
theorem coConnected_starPlusIsolate_dichotomy
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d)
    (hco : IsCoConnected G)
    (hfree : IsStarPlusIsolateFree G d) :
    IsStarFree G d ∨ IndepNumLe G (d ^ 2 - 1) := by
  classical
  by_cases hind : IndepNumLe G (d ^ 2 - 1)
  · exact Or.inr hind
  · left
    -- There exists an independent set `I` with `|I| ≥ d^2`.
    have hexI : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ d ^ 2 ≤ I.card := by
      by_contra hno
      push Not at hno
      apply hind
      intro I hI
      have hlt := hno I hI
      omega
    obtain ⟨I, hI_ind, hI_card⟩ := hexI
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by nlinarith)
    -- Every `x ∉ I` has either `|N_G(x) ∩ I| ≤ d - 1` or is complete to `I`.
    have hdich : ∀ x : V, x ∉ I →
        (G.neighborFinset x ∩ I).card ≤ d - 1 ∨ ∀ y ∈ I, G.Adj x y := by
      intro x hxI
      by_contra hboth
      push Not at hboth
      obtain ⟨hge, w, hwI, hnw⟩ := hboth
      have hge_d : d ≤ (G.neighborFinset x ∩ I).card := by omega
      obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hge_d
      have hK_nbr : ∀ y ∈ K, G.Adj x y := fun y hy =>
        (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp (hK_sub hy)).1
      have hK_inI : K ⊆ I := hK_sub.trans Finset.inter_subset_right
      have hK_ind : G.IsIndepSet (K : Set V) :=
        hI_ind.mono (Finset.coe_subset.mpr hK_inI)
      have hwx : w ≠ x := fun h => hxI (h ▸ hwI)
      have hwK : w ∉ K := fun hw => hnw (hK_nbr w hw)
      have hw_nadj : ∀ y ∈ K, ¬ G.Adj w y := fun y hy =>
        hI_ind (Finset.mem_coe.mpr hwI) (Finset.mem_coe.mpr (hK_inI hy)) (fun h => hwK (h ▸ hy))
      exact hfree ⟨x, w, K, hK_card, hK_nbr, hK_ind, hwx, fun hadj => hnw hadj.symm, hw_nadj⟩
    let L_set : Finset V := Finset.univ.filter (fun x => x ∉ I ∧ (G.neighborFinset x ∩ I).card ≤ d - 1)
    let H_set : Finset V := Finset.univ.filter (fun x => x ∉ I ∧ ∀ y ∈ I, G.Adj x y)
    let A : Finset V := I ∪ L_set
    -- Every `h ∈ H_set` is adjacent in `G` to every `a ∈ A`.
    have hH_comp_A : ∀ h ∈ H_set, ∀ a ∈ A, G.Adj h a := by
      intro h hh a ha
      obtain ⟨hhI, hh_all⟩ := (Finset.mem_filter.mp hh).2
      rcases Finset.mem_union.mp ha with haI | haL
      · exact hh_all a haI
      · obtain ⟨haI, ha_deg⟩ := (Finset.mem_filter.mp haL).2
        by_contra hnha
        have hrem_card : d ≤ (I \ (G.neighborFinset a ∩ I)).card := by
          have hsub : G.neighborFinset a ∩ I ⊆ I := Finset.inter_subset_right
          rw [Finset.card_sdiff_of_subset hsub]
          have hd2 : d + (d - 1) ≤ d ^ 2 := by have := Nat.sub_le d 1; nlinarith
          omega
        obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hrem_card
        have hK_inI : K ⊆ I := hK_sub.trans Finset.sdiff_subset
        have hK_nbr : ∀ y ∈ K, G.Adj h y := fun y hy => hh_all y (hK_inI hy)
        have hK_ind : G.IsIndepSet (K : Set V) := hI_ind.mono (Finset.coe_subset.mpr hK_inI)
        have hah : a ≠ h := by
          intro heq; subst heq
          have hle1 : (G.neighborFinset a ∩ I).card = I.card := by
            congr 1; ext y; simp only [Finset.mem_inter, G.mem_neighborFinset]
            exact ⟨fun h => h.2, fun hy => ⟨hh_all y hy, hy⟩⟩
          have hdlt : d - 1 < d ^ 2 := by have := Nat.sub_le d 1; nlinarith
          omega
        have ha_nadj : ∀ y ∈ K, ¬ G.Adj a y := fun y hy hay =>
          (Finset.mem_sdiff.mp (hK_sub hy)).2 (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a y).mpr hay, hK_inI hy⟩)
        exact hfree ⟨h, a, K, hK_card, hK_nbr, hK_ind, hah, fun hadj => hnha hadj.symm, ha_nadj⟩
    -- Co-connectedness forces `H_set = ∅`, hence every `x ∉ I` lies in `L_set`.
    have hH_empty : H_set = ∅ := by
      ext h
      simp only [Finset.notMem_empty, iff_false]
      intro hhH
      obtain ⟨a₀, ha₀I⟩ := hI_ne
      have ha₀A : a₀ ∈ A := Finset.mem_union_left _ ha₀I
      obtain ⟨w⟩ := SimpleGraph.Connected.preconnected hco a₀ h
      -- Along any walk in `Gᶜ` starting in `A`, every vertex stays in `A`!
      have hstay : ∀ {u v : V} (p : Gᶜ.Walk u v), u ∈ A → v ∈ A := by
        intro u v p
        induction p with
        | nil => intro hu; exact hu
        | @cons x y z hxy q ih =>
          intro hxA
          apply ih
          by_contra hyNotA
          have hyI : y ∉ I := fun h => hyNotA (Finset.mem_union_left _ h)
          have hyH : y ∈ H_set := by
            rcases hdich y hyI with hlow | hall
            · exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyI, hlow⟩)) hyNotA
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyI, hall⟩
          have hGxy : G.Adj x y := (hH_comp_A y hyH x hxA).symm
          exact hxy.2 hGxy
      have hhA : h ∈ A := hstay w ha₀A
      obtain ⟨hhI, hh_all⟩ := (Finset.mem_filter.mp hhH).2
      rcases Finset.mem_union.mp hhA with h1 | h2
      · exact hhI h1
      · have hlow := (Finset.mem_filter.mp h2).2.2
        have hfull : G.neighborFinset h ∩ I = I := by
          ext y; simp only [Finset.mem_inter, G.mem_neighborFinset]
          exact ⟨fun h => h.2, fun hy => ⟨hh_all y hy, hy⟩⟩
        rw [hfull] at hlow
        have hdlt : d - 1 < d ^ 2 := by have := Nat.sub_le d 1; nlinarith
        omega
    -- Every vertex `x : V` has `|N_G(x) ∩ I| ≤ d - 1`!
    have hall_low : ∀ x : V, (G.neighborFinset x ∩ I).card ≤ d - 1 := by
      intro x
      by_cases hxI : x ∈ I
      · have hemp : G.neighborFinset x ∩ I = ∅ := by
          ext y; simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          intro hxy hyI
          exact hI_ind (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) (G.ne_of_adj hxy) hxy
        simp [hemp]
      · rcases hdich x hxI with hlow | hall
        · exact hlow
        · have hxH : x ∈ H_set := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxI, hall⟩
          rw [hH_empty] at hxH; simp at hxH
    -- Hence `G` is `K_{1,d}`-free!
    intro c K hK_nbr hK_ind
    by_contra hge
    push Not at hge
    obtain ⟨K₀, hK₀_sub, hK₀_card⟩ := Finset.exists_subset_card_eq hge
    have hK₀_nbr : ∀ y ∈ K₀, G.Adj c y := fun y hy => hK_nbr y (hK₀_sub hy)
    have hK₀_ind : G.IsIndepSet (K₀ : Set V) := hK_ind.mono (Finset.coe_subset.mpr hK₀_sub)
    let W : Finset V := insert c K₀
    have hc_notK₀ : c ∉ K₀ := fun hc => G.loopless.irrefl c (hK₀_nbr c hc)
    have hW_card : W.card = d + 1 := by rw [Finset.card_insert_of_notMem hc_notK₀, hK₀_card]
    let U : Finset V := W.biUnion (fun x => G.neighborFinset x ∩ I)
    have hU_lt : U.card < I.card := by
      have hU_le : U.card ≤ (d + 1) * (d - 1) := by
        calc U.card ≤ ∑ x ∈ W, (G.neighborFinset x ∩ I).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ W, (d - 1) := Finset.sum_le_sum fun x _ => hall_low x
          _ = W.card * (d - 1) := by simp
          _ = (d + 1) * (d - 1) := by rw [hW_card]
      have hmul : (d + 1) * (d - 1) = d ^ 2 - 1 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
        have : (2 + k + 1) * (2 + k - 1) = (2 + k) ^ 2 - 1 := by
          zify [show 1 ≤ 2 + k by omega, show 1 ≤ (2 + k) ^ 2 by nlinarith]; ring
        exact this
      rw [hmul] at hU_le
      have hd2_pos : 1 ≤ d ^ 2 := by nlinarith
      omega
    have hrem_ne : (I \ U).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : U ⊆ I := by
        intro y hy; rcases Finset.mem_biUnion.mp hy with ⟨x, _, hxy⟩; exact (Finset.mem_inter.mp hxy).2
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨w, hw⟩ := hrem_ne
    rcases Finset.mem_sdiff.mp hw with ⟨hwI, hwNotU⟩
    have hK₀_ne : K₀.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀⟩ := hK₀_ne
    have hwc : w ≠ c := by
      intro rfl
      apply hwNotU
      exact Finset.mem_biUnion.mpr ⟨y₀, Finset.mem_insert_of_mem hy₀,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y₀ w).mpr (hK₀_nbr y₀ hy₀).symm, hwI⟩⟩
    have hncw : ¬ G.Adj c w := fun hcw => hwNotU (Finset.mem_biUnion.mpr ⟨c, Finset.mem_insert_self c K₀,
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c w).mpr hcw, hwI⟩⟩)
    have hnwK₀ : ∀ y ∈ K₀, ¬ G.Adj w y := fun y hy hwy =>
      hwNotU (Finset.mem_biUnion.mpr ⟨y, Finset.mem_insert_of_mem hy,
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hwy.symm, hwI⟩⟩)
    exact hfree ⟨c, w, K₀, hK₀_card, hK₀_nbr, hK₀_ind, hwc, fun hadj => hncw hadj.symm, hnwK₀⟩

/-- Every `(K_{1,d} ∪ P_1)`-free graph (`d ≥ 2`) decomposes along its co-components as a complete
join of `K_{1, d^2}`-free graphs. -/
theorem starPlusIsolate_coComponent_decomp
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d)
    (hfree : IsStarPlusIsolateFree G d) :
    ∃ (s : ℕ) (parts : Fin s → Finset V),
      IsCompleteJoinDecomp G parts ∧
      ∀ i : Fin s, IsStarFree (G.induce (parts i : Set V)) (d ^ 2) := by
  classical
  have : Finite Gᶜ.ConnectedComponent := Finite.of_surjective Gᶜ.connectedComponentMk Quot.exists_rep
  let : Fintype Gᶜ.ConnectedComponent := Fintype.ofFinite _
  let s : ℕ := Fintype.card Gᶜ.ConnectedComponent
  let e : Fin s ≃ Gᶜ.ConnectedComponent := (Fintype.equivFin Gᶜ.ConnectedComponent).symm
  let parts : Fin s → Finset V := fun i => Finset.univ.filter (fun v : V => Gᶜ.connectedComponentMk v = e i)
  refine ⟨s, parts, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]; intro v hv1 hv2
    exact hij (e.injective ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2))
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, parts, Finset.mem_filter, iff_true]
    exact ⟨e.symm (Gᶜ.connectedComponentMk v), by simp⟩
  · intro i j hij u hu v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have huv : u ≠ v := fun h => hij (e.injective (hu'.symm.trans (h ▸ hv')))
    by_contra hnadj
    have hcadj : Gᶜ.Adj u v := ⟨huv, hnadj⟩
    exact hij (e.injective (hu'.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hcadj.reachable).trans hv')))
  · intro i
    have hco_i : IsCoConnected (G.induce (parts i : Set V)) := by
      obtain ⟨x₀, hx₀⟩ := (e i).exists_rep
      have : Nonempty ↥(parts i : Set V) := ⟨⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩⟩
      refine SimpleGraph.Connected.mk fun a b => ?_
      have hreach : Gᶜ.Reachable a.1 b.1 :=
        SimpleGraph.ConnectedComponent.eq.mp ((Finset.mem_filter.mp a.2).2.trans (Finset.mem_filter.mp b.2).2.symm)
      obtain ⟨p⟩ := hreach
      have hlift : ∀ {u v : V} (q : Gᶜ.Walk u v) (hu : u ∈ parts i) (hv : v ∈ parts i),
          (G.induce (parts i : Set V))ᶜ.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        intro u v q
        induction q with
        | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy q' ih =>
          intro hx hz
          have hy : y ∈ parts i := Finset.mem_filter.mpr ⟨Finset.mem_univ y,
            (SimpleGraph.ConnectedComponent.eq.mpr hxy.reachable).symm.trans (Finset.mem_filter.mp hx).2⟩
          have hadj : (G.induce (parts i : Set V))ᶜ.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
            ⟨fun h => hxy.1 (congrArg Subtype.val h), hxy.2⟩
          exact hadj.reachable.trans (ih hy hz)
      exact hlift p a.2 b.2
    have hfree_i : IsStarPlusIsolateFree (G.induce (parts i : Set V)) d := hfree.induce (parts i : Set V)
    rcases coConnected_starPlusIsolate_dichotomy hd hco_i hfree_i with hsf_d | hind_d2
    · exact hsf_d.mono (by nlinarith : d ≤ d ^ 2)
    · have hd2 : 4 ≤ d ^ 2 := by nlinarith
      have hsucc : d ^ 2 - 1 + 1 = d ^ 2 := by omega
      rw [← hsucc]
      exact isStarFree_of_indepNumLe hind_d2

/-- **Theorem 3.4 (Hamiltonicity for `(K_{1,d} ∪ P_1)`-free graphs):**
For every `d ≥ 2`, every `starPlusIsolateThreshold c_conn d_conn d`-tough (which is
`O(d^{10}) ≤ O(d^{14})`) `(K_{1,d} ∪ P_1)`-free graph of order at least `3` is Hamiltonian. -/
theorem starPlusIsolate_tough_hamiltonian
    {G : SimpleGraph V} {c_conn d_conn d : ℕ}
    (hc : 1 ≤ c_conn) (hd : 2 ≤ d)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold c_conn d_conn d)) :
    G.IsHamiltonian := by
  set b : ℕ := d ^ 2 - 1
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have hb : 1 ≤ b := by omega
  have hb1 : b + 1 = d ^ 2 := by omega
  obtain ⟨s, parts, hdecomp, hparts⟩ := starPlusIsolate_coComponent_decomp hd hfree
  refine completeJoin_transfer_hamiltonian
    (𝒜 := fun H => IsStarFree H (b + 1))
    (one_lt_cliqueJoinThreshold hc hb)
    (fun A k hkcard hAsf hAtough => cliqueJoin_starFree_hamiltonian hc hb hPack hkcard hAsf hAtough)
    hcard hdecomp (fun i => by rw [hb1]; exact hparts i) htough

/-- **Theorem 3.4 (Hamilton-connectedness for `(K_{1,d} ∪ P_1)`-free graphs):**
For every `d ≥ 2`, every `(starPlusIsolateThreshold c_conn d_conn d + 1)`-tough
`(K_{1,d} ∪ P_1)`-free graph of order at least `3` is Hamilton-connected. -/
theorem starPlusIsolate_tough_hamiltonConnected
    {G : SimpleGraph V} {c_conn d_conn d : ℕ}
    (hc : 1 ≤ c_conn) (hd : 2 ≤ d)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold c_conn d_conn d + 1)) :
    IsHamiltonConnected G := by
  set b : ℕ := d ^ 2 - 1
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have hb : 1 ≤ b := by omega
  have hb1 : b + 1 = d ^ 2 := by omega
  obtain ⟨s, parts, hdecomp, hparts⟩ := starPlusIsolate_coComponent_decomp hd hfree
  have ht1 : 1 < cliqueJoinThreshold c_conn d_conn b + 1 := by
    linarith [one_lt_cliqueJoinThreshold (d_conn := d_conn) hc hb]
  refine completeJoin_transfer_hamiltonConnected
    (𝒜 := fun H => IsStarFree H (b + 1)) ht1
    (fun A k hkcard hAsf hAtough => cliqueJoin_starFree_hamiltonConnected hc hb hPack hkcard hAsf hAtough)
    hcard hdecomp (fun i => by rw [hb1]; exact hparts i) htough

/-- **Theorem 3.4 (`r`-Hamiltonicity for `(K_{1,d} ∪ P_1)`-free graphs):**
For `d ≥ 2` and `r ≥ 0`, every `(starPlusIsolateThreshold c_conn d_conn d + r / 2)`-tough
`(K_{1,d} ∪ P_1)`-free graph of order at least `r + 3` is `r`-Hamiltonian. -/
theorem starPlusIsolate_tough_rHamiltonian
    {G : SimpleGraph V} {c_conn d_conn d r : ℕ}
    (hc : 1 ≤ c_conn) (hd : 2 ≤ d)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold c_conn d_conn d + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hfreeS : IsStarPlusIsolateFree (deleteVerts G S) d := hfree.induce {v : V | v ∉ S}
  have htoughS : IsTough (deleteVerts G S) (starPlusIsolateThreshold c_conn d_conn d) := by
    have hdel := htough.of_deleteVerts S
    have hSR : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starPlusIsolate_tough_hamiltonian hc hd hPack hcardS hfreeS htoughS

/-- **Theorem 3.4 (`r`-Hamilton-connectedness for `(K_{1,d} ∪ P_1)`-free graphs):**
For `d ≥ 2` and `r ≥ 0`, every `(starPlusIsolateThreshold c_conn d_conn d + r / 2 + 1)`-tough
`(K_{1,d} ∪ P_1)`-free graph of order at least `r + 3` is `r`-Hamilton-connected. -/
theorem starPlusIsolate_tough_rHamiltonConnected
    {G : SimpleGraph V} {c_conn d_conn d r : ℕ}
    (hc : 1 ≤ c_conn) (hd : 2 ≤ d)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold c_conn d_conn d + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hfreeS : IsStarPlusIsolateFree (deleteVerts G S) d := hfree.induce {v : V | v ∉ S}
  have htoughS : IsTough (deleteVerts G S) (starPlusIsolateThreshold c_conn d_conn d + 1) := by
    have hdel := htough.of_deleteVerts S
    have hSR : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starPlusIsolate_tough_hamiltonConnected hc hd hPack hcardS hfreeS htoughS

/-- Concrete `c_conn = 6, d_conn = 6` instantiation of Theorem 3.4 (Hamiltonicity). -/
theorem starPlusIsolate_tough_hamiltonian_6_6
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d)
    (hPack : TConnectorPacker 6 6)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold 6 6 d)) :
    G.IsHamiltonian :=
  starPlusIsolate_tough_hamiltonian (by omega) hd hPack hcard hfree htough

/-- Concrete `c_conn = 6, d_conn = 6` instantiation of Theorem 3.4 (Hamilton-connectedness). -/
theorem starPlusIsolate_tough_hamiltonConnected_6_6
    {G : SimpleGraph V} {d : ℕ} (hd : 2 ≤ d)
    (hPack : TConnectorPacker 6 6)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarPlusIsolateFree G d)
    (htough : IsTough G (starPlusIsolateThreshold 6 6 d + 1)) :
    IsHamiltonConnected G :=
  starPlusIsolate_tough_hamiltonConnected (by omega) hd hPack hcard hfree htough

end StarPlusIsolateFree

end BoundedTreeAlphaToughness

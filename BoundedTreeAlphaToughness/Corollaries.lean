import BoundedTreeAlphaToughness.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Corollaries: `r`-Hamiltonicity and Bounded Induced-Tree Bounds

This module establishes the standalone corollaries of the main toughness theorem:
- `rHamiltonian_of_main`: `r`-Hamiltonicity from a black-box Hamiltonicity threshold `g(b)`.
- `maxInducedTreeLe_isTough`: toughness bound `τ(G) ≥ κ(G) / (t - 1)` when `t(G) ≤ t` (`t ≥ 2`).
- `maxInducedTreeLe_hasTreeAlphaLe`: broom tree-decomposition bound `tree-α(G) ≤ t.choose 2`
  when `t(G) ≤ t` (`t ≥ 2`).
- `inducedTree_chvatal_erdos_of_main`: Chvátal–Erdős-type Hamiltonicity for bounded induced trees.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

section BasicHelpers

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Toughness is monotone decreasing in the threshold `τ`. -/
lemma IsTough.mono {G : SimpleGraph V} {τ₁ τ₂ : ℝ} (h : IsTough G τ₂) (hle : τ₁ ≤ τ₂) :
    IsTough G τ₁ := by
  intro S hS
  have h0 : (0 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := Nat.cast_nonneg _
  calc τ₁ * (numComponents (deleteVerts G S) : ℝ)
      ≤ τ₂ * (numComponents (deleteVerts G S) : ℝ) := mul_le_mul_of_nonneg_right hle h0
    _ ≤ (S.card : ℝ) := h S hS

omit [Fintype V] in
/-- Transferring `HasTreeAlphaLe` backwards along a graph isomorphism. -/
private lemma hasTreeAlphaLe_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {b : ℕ}
    (e : G ≃g H) (hH : HasTreeAlphaLe H b) :
    HasTreeAlphaLe G b := by
  classical
  obtain ⟨D, hD⟩ := hH
  refine ⟨{
    I := D.I
    instFintype := D.instFintype
    instDecidableEq := D.instDecidableEq
    T := D.T
    isTree := D.isTree
    bag := fun i => (D.bag i).image e.symm
    cover := fun v => by
      obtain ⟨i, hi⟩ := D.cover (e v)
      exact ⟨i, Finset.mem_image.mpr ⟨e v, hi, e.symm_apply_apply v⟩⟩
    edge_mem := fun u v huv => by
      obtain ⟨i, hu, hv⟩ := D.edge_mem (e.map_rel_iff.mpr huv)
      exact ⟨i, Finset.mem_image.mpr ⟨e u, hu, e.symm_apply_apply u⟩,
        Finset.mem_image.mpr ⟨e v, hv, e.symm_apply_apply v⟩⟩
    running_intersection := fun v => by
      have heq : {i : D.I | v ∈ (D.bag i).image e.symm} = {i : D.I | e v ∈ D.bag i} := by
        ext i
        constructor
        · intro hi
          rcases Finset.mem_image.mp hi with ⟨w, hw, rfl⟩
          simpa using hw
        · intro hi
          exact Finset.mem_image.mpr ⟨e v, hi, e.symm_apply_apply v⟩
      rw [heq]
      exact D.running_intersection (e v)
  }, ?_⟩
  intro i s hs hind
  let s' : Finset W := s.image e
  have hs'sub : s' ⊆ D.bag i := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp (hs hv) with ⟨w', hw', hww'⟩
    have : e v = w' := by simp [← hww']
    simpa [this] using hw'
  have hs'ind : H.IsIndepSet (s' : Set W) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg e h)
    intro hadj
    exact hind (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv (e.map_rel_iff.mp hadj)
  have hcard : s'.card = s.card := Finset.card_image_of_injective s e.injective
  rw [← hcard]
  exact hD i s' hs'sub hs'ind

private lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m + m.choose 2 := by
  simpa [Nat.choose_one_right] using Nat.choose_succ_succ m 1

/-- Isomorphism `(G.induce C).induce S ≃g G.induce (S.image Subtype.val)`. -/
private def induceImageIso {G : SimpleGraph V} (C : Finset V) (S : Finset (C : Set V)) :
    (G.induce (C : Set V)).induce (S : Set (C : Set V)) ≃g
      G.induce ((S.image Subtype.val : Finset V) : Set V) where
  toFun x := ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp x.2))⟩
  invFun y :=
    have hyC : y.1 ∈ (C : Set V) := by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, _, hxy⟩
      rw [← hxy]
      exact x.2
    ⟨⟨y.1, hyC⟩, by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, hx, hxy⟩
      have hxeq : (⟨y.1, hyC⟩ : (C : Set V)) = x := Subtype.ext hxy.symm
      exact Finset.mem_coe.mpr (hxeq ▸ hx)⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

end BasicHelpers

section RHamiltonian

/-- **Corollary (`r`-Hamiltonicity):** if `tree-α(H) ≤ b` and `g(b)`-toughness force
Hamiltonicity on graphs of order at least `3`, then `tree-α(G) ≤ b` and
`(g(b) + r / 2)`-toughness on a graph of order at least `r + 3` imply `r`-Hamiltonicity. -/
theorem rHamiltonian_of_main {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b r : ℕ} (g : ℕ → ℝ)
    (hMain : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      3 ≤ Fintype.card W → HasTreeAlphaLe H b → IsTough H (g b) → H.IsHamiltonian)
    (hcard : r + 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (g b + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have htreeS : HasTreeAlphaLe (deleteVerts G S) b :=
    htree.induce {v : V | v ∉ S}
  have htoughS : IsTough (deleteVerts G S) (g b) := by
    have hdel := htough.of_deleteVerts S
    have hle : g b ≤ g b + (r : ℝ) / 2 - (S.card : ℝ) / 2 := by
      have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
      linarith
    exact hdel.mono hle
  exact hMain (deleteVerts G S) hcardS htreeS htoughS

end RHamiltonian

section InducedTreeHelpers

variable {V : Type*}

/-- Any positive-length walk ending at `b` contains a neighbor of `b` in its support. -/
private lemma exists_adj_mem_support_of_length_pos {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hpos : 0 < p.length) :
    ∃ z ∈ p.support, G.Adj z b := by
  induction p with
  | nil => simp at hpos
  | @cons x y z hxy q ih =>
    cases q with
    | nil =>
      exact ⟨x, SimpleGraph.Walk.start_mem_support _, hxy⟩
    | cons hq r =>
      obtain ⟨w, hw, hwb⟩ := ih (by simp)
      exact ⟨w, List.mem_cons_of_mem x hw, hwb⟩

/-- No cycle can start at a vertex with a unique neighbor. -/
private lemma not_isCycle_of_unique_neighbor {G : SimpleGraph V} {v₀ u₀ : V}
    (hne : v₀ ≠ u₀) (huniq : ∀ w, G.Adj v₀ w → w = u₀) (c : G.Walk v₀ v₀) :
    ¬ c.IsCycle := by
  intro hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w₁ _ h₁ q =>
    have hw₁ : w₁ = u₀ := huniq w₁ h₁
    subst w₁
    cases q with
    | nil => exact hne rfl
    | @cons _ w₂ _ h₂ r =>
      have hlen : 3 ≤ (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ r)).length :=
        hc.three_le_length
      have hrpos : 0 < r.length := by
        simp only [SimpleGraph.Walk.length_cons] at hlen
        omega
      obtain ⟨z, hz_mem, hzv⟩ := exists_adj_mem_support_of_length_pos r hrpos
      have hzu : z = u₀ := huniq z (G.symm.symm _ _ hzv)
      have hnodup := hc.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
      exact hnodup.1 (hzu ▸ hz_mem)

/-- Lifting a walk whose support stays in a set `S` into `G.induce S`. -/
private def liftWalkToInduce {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S),
      (G.induce S).Walk ⟨a, hp a p.start_mem_support⟩ ⟨b, hp b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hp =>
    .cons (show (G.induce S).Adj ⟨_, hp _ (SimpleGraph.Walk.start_mem_support _)⟩
      ⟨_, hp _ (List.mem_cons_of_mem _ q.start_mem_support)⟩ from h)
      (liftWalkToInduce S q (fun x hx => hp x (List.mem_cons_of_mem _ hx)))

private lemma liftWalkToInduce_map {G : SimpleGraph V} (S : Set V) {a b : V}
    (p : G.Walk a b) (hp : ∀ x ∈ p.support, x ∈ S) :
    (liftWalkToInduce S p hp).map (Embedding.induce S).toHom = p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp [liftWalkToInduce, ih]

/-- Pulling back `IsCycle` along a graph homomorphism. -/
private lemma isCycle_of_map {W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : H →g G) {a : V} {p : H.Walk a a} (hp : (p.map f).IsCycle) :
    p.IsCycle :=
  { edges_nodup := by
      have h := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at h
      exact List.Nodup.of_map _ h
    ne_nil := by
      intro hnil
      subst hnil
      exact hp.ne_nil rfl
    support_nodup := by
      have h := hp.support_nodup
      rw [SimpleGraph.Walk.support_map, ← List.map_tail] at h
      exact List.Nodup.of_map _ h }

/-- A singleton induces a tree. -/
private lemma isTree_singleton [DecidableEq V] (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).IsTree := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, by simp⟩⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = v := by simpa using ha
    have hb' : b = v := by simpa using hb
    subst ha'; subst hb'
    exact SimpleGraph.Reachable.refl _
  · intro ⟨a, ha⟩ c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons _ b _ hab _ =>
      have ha' : a = v := by simpa using ha
      have hb' : b.1 = v := by simpa using b.2
      have hG : G.Adj a b.1 := hab
      rw [ha', hb'] at hG
      exact G.loopless.irrefl v hG

/-- Attaching a leaf `v ∉ A` with a unique neighbor `u ∈ A` to an induced tree preserves `IsTree`. -/
private lemma isTree_attach_leaf [DecidableEq V] {G : SimpleGraph V} {A : Finset V} {u v : V}
    (hA : (G.induce (A : Set V)).IsTree)
    (hv : v ∉ A) (hu : u ∈ A) (huv : G.Adj v u)
    (huniq : ∀ w ∈ A, G.Adj v w → w = u) :
    (G.induce ((insert v A : Finset V) : Set V)).IsTree := by
  let A' : Finset V := insert v A
  let F : SimpleGraph (A' : Set V) := G.induce (A' : Set V)
  let F₀ : SimpleGraph (A : Set V) := G.induce (A : Set V)
  let v₀ : (A' : Set V) := ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v A)⟩
  let u₀ : (A' : Set V) := ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu)⟩
  have hne_vu : v₀ ≠ u₀ := fun h => hv (by
    have hval : v = u := congrArg Subtype.val h
    exact hval ▸ hu)
  let inc : F₀ →g F :=
    { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun h => h }
  have huniqF : ∀ w : (A' : Set V), F.Adj v₀ w → w = u₀ := by
    intro w hw
    have hw_mem : w.1 ∈ A' := Finset.mem_coe.mp w.2
    rcases Finset.mem_insert.mp hw_mem with hvw | hwA
    · have hw' : G.Adj v w.1 := hw
      rw [hvw] at hw'
      exact absurd hw' (G.loopless.irrefl v)
    · exact Subtype.ext (huniq w.1 hwA hw)
  have : Nonempty (A' : Set V) := ⟨v₀⟩
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · -- Connectedness
    have hreach_u : ∀ x : (A' : Set V), F.Reachable u₀ x := by
      intro x
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hxv | hxA
      · have hx : x = v₀ := Subtype.ext hxv
        subst hx
        exact SimpleGraph.Adj.reachable (G.symm.symm _ _ huv)
      · obtain ⟨p⟩ := hA.connected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨x.1, Finset.mem_coe.mpr hxA⟩
        have hreach : F.Reachable (inc ⟨u, Finset.mem_coe.mpr hu⟩) (inc ⟨x.1, Finset.mem_coe.mpr hxA⟩) :=
          ⟨p.map inc⟩
        simpa [inc, u₀] using hreach
    intro x y
    exact (hreach_u x).symm.trans (hreach_u y)
  · -- Acyclicity
    intro x c hc
    by_cases hv_mem : v₀ ∈ c.support
    · exact not_isCycle_of_unique_neighbor hne_vu huniqF (c.rotate v₀ hv_mem) (hc.rotate hv_mem)
    · -- `c` avoids `v₀`, hence lifts to a cycle in `F₀ = G.induce A`.
      have hsub : ∀ z ∈ c.support, z.1 ∈ (A : Set V) := by
        intro z hz
        have hzne : z ≠ v₀ := fun h => hv_mem (h ▸ hz)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp z.2) with hzv | hzA
        · exact absurd (Subtype.ext hzv) hzne
        · exact Finset.mem_coe.mpr hzA
      let embA' : F →g G := (Embedding.induce (G := G) (A' : Set V)).toHom
      let cG := c.map embA'
      have hcG : cG.IsCycle := hc.map (Embedding.induce (G := G) (A' : Set V)).injective
      have hcG_mem : ∀ w ∈ cG.support, w ∈ (A : Set V) := by
        intro w hw
        dsimp only [cG] at hw
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
        rcases hw with ⟨z, hz, rfl⟩
        exact hsub z hz
      let c₀ := liftWalkToInduce (A : Set V) cG hcG_mem
      have hc₀ : c₀.IsCycle := isCycle_of_map (Embedding.induce (G := G) (A : Set V)).toHom
        (by rw [liftWalkToInduce_map]; exact hcG)
      exact hA.isAcyclic c₀ hc₀

/-- Attaching an independent set of leaves all adjacent only to `u ∈ A` to an induced tree `A`
produces an induced tree `A ∪ I`. -/
private lemma isTree_attach_leaves [DecidableEq V] {G : SimpleGraph V} {A I : Finset V} {u : V}
    (hA : (G.induce (A : Set V)).IsTree)
    (hu : u ∈ A) (hdisj : Disjoint A I)
    (hind : G.IsIndepSet (I : Set V))
    (hadj : ∀ x ∈ I, G.Adj x u)
    (huniq : ∀ x ∈ I, ∀ w ∈ A, G.Adj x w → w = u) :
    (G.induce ((A ∪ I : Finset V) : Set V)).IsTree := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.union_empty]
    exact hA
  | @insert x I' hx ih =>
    have hdisj' : Disjoint A I' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert x I') hdisj
    have hind' : G.IsIndepSet (I' : Set V) :=
      hind.mono (by intro y hy; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy)))
    have hadj' : ∀ y ∈ I', G.Adj y u := fun y hy => hadj y (Finset.mem_insert_of_mem hy)
    have huniq' : ∀ y ∈ I', ∀ w ∈ A, G.Adj y w → w = u :=
      fun y hy => huniq y (Finset.mem_insert_of_mem hy)
    have htree' : (G.induce ((A ∪ I' : Finset V) : Set V)).IsTree := ih hdisj' hind' hadj' huniq'
    have hx_not_mem : x ∉ A ∪ I' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hxA | hxI'
      · exact Finset.disjoint_left.mp hdisj hxA (Finset.mem_insert_self x I')
      · exact hx hxI'
    have hu_mem : u ∈ A ∪ I' := Finset.mem_union_left I' hu
    have hxu : G.Adj x u := hadj x (Finset.mem_insert_self x I')
    have hxuniq : ∀ w ∈ A ∪ I', G.Adj x w → w = u := by
      intro w hw hxw
      rcases Finset.mem_union.mp hw with hwA | hwI'
      · exact huniq x (Finset.mem_insert_self x I') w hwA hxw
      · have hne : x ≠ w := fun h => hx (h ▸ hwI')
        exact absurd hxw (hind (Finset.mem_coe.mpr (Finset.mem_insert_self x I'))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hwI')) hne)
    have hstep := isTree_attach_leaf htree' hx_not_mem hu_mem hxu hxuniq
    have heq : insert x (A ∪ I') = A ∪ insert x I' := by
      ext y; simp
    rw [heq] at hstep
    exact hstep

end InducedTreeHelpers

section ToughnessBound

/-- **Proposition (Induced-tree toughness bound):** if every induced tree in `G` has at most `t`
vertices (`t ≥ 2`) and `G` is `k`-connected, then `G` is `k / (t - 1)`-tough. -/
theorem maxInducedTreeLe_isTough {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t k : ℕ}
    (ht : 2 ≤ t) (hTree : MaxInducedTreeLe G t) (hConn : IsKConnected G k) :
    IsTough G ((k : ℝ) / ((t - 1 : ℕ) : ℝ)) := by
  classical
  intro S hS
  let H := deleteVerts G S
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk Quot.exists_rep
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hcard_comp : numComponents H = Fintype.card H.ConnectedComponent := by
    unfold numComponents
    exact Nat.card_eq_fintype_card
  have hcard2 : 2 ≤ Fintype.card H.ConnectedComponent := by rwa [← hcard_comp]
  have hnonempty_comp : Nonempty H.ConnectedComponent :=
    Fintype.card_pos_iff.mp (by omega)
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
    have hconnN : (deleteVerts G N).Connected := hConn.2 N hlt
    obtain ⟨x, hxC⟩ := C.exists_rep
    have hne_exists : ∃ C' : H.ConnectedComponent, C' ≠ C := by
      by_contra hall
      push Not at hall
      have hle1 : Fintype.card H.ConnectedComponent ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hall a, hall b]
      omega
    obtain ⟨C', hC'ne⟩ := hne_exists
    obtain ⟨y, hyC'⟩ := C'.exists_rep
    let x' : {v : V // v ∉ N} := ⟨x.1, fun hxN => x.2 (hNsub hxN)⟩
    let y' : {v : V // v ∉ N} := ⟨y.1, fun hyN => y.2 (hNsub hyN)⟩
    obtain ⟨p⟩ := hconnN x' y'
    -- Any walk in `G - N` starting in `C` cannot enter `S` and therefore stays in `C`.
    have hstay : ∀ {a b : {v : V // v ∉ N}} (q : (deleteVerts G N).Walk a b),
        ∀ (ha : a.1 ∉ S), H.connectedComponentMk ⟨a.1, ha⟩ = C →
        ∃ hb : b.1 ∉ S, H.connectedComponentMk ⟨b.1, hb⟩ = C := by
      intro a b q
      induction q with
      | nil =>
        intro ha hC
        exact ⟨ha, hC⟩
      | @cons u w z huw q' ih =>
        intro hu hC
        have hw_not_S : w.1 ∉ S := by
          intro hwS
          have hadj : adjComp w.1 C := ⟨⟨u.1, hu⟩, hC, G.symm.symm _ _ huw⟩
          exact w.2 (Finset.mem_filter.mpr ⟨hwS, hadj⟩)
        have hHw : H.connectedComponentMk ⟨w.1, hw_not_S⟩ = C := by
          rw [← hC]
          exact SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (G.symm.symm _ _ huw))
        exact ih hw_not_S hHw
    obtain ⟨hyS, hyC⟩ := hstay p x.2 hxC
    exact hC'ne (hyC'.symm.trans hyC)
  -- Upper bound: every `s ∈ S` has neighbors in at most `t - 1` components of `G - S`.
  have hhigh : ∀ s ∈ S,
      (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card ≤ t - 1 := by
    intro s hs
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
      have h1 := (hpick C₁ hC₁).1
      have h2 := (hpick C₂ hC₂).1
      have hpeq : pick C₁ = pick C₂ := Subtype.ext heq
      rw [← h1, ← h2, hpeq]
    have hLcard : L.card = comps.card := Finset.card_image_of_injOn hinj
    have hs_not_L : s ∉ L := by
      intro hsL
      rcases Finset.mem_image.mp hsL with ⟨C, hC, hEq⟩
      exact G.loopless.irrefl s (hEq ▸ (hpick C hC).2)
    have hLind : G.IsIndepSet (L : Set V) := by
      intro u hu v hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨C₁, hC₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨C₂, hC₂, rfl⟩
      have hCeq : C₁ = C₂ := by
        rw [← (hpick C₁ hC₁).1, ← (hpick C₂ hC₂).1]
        exact SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj)
      exact huv (by rw [hCeq])
    have hStarTree : (G.induce ((({s} : Finset V) ∪ L : Finset V) : Set V)).IsTree := by
      apply isTree_attach_leaves (isTree_singleton G s) (Finset.mem_singleton_self s)
      · exact Finset.disjoint_singleton_left.mpr hs_not_L
      · exact hLind
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨C, hC, rfl⟩
        exact G.symm.symm _ _ (hpick C hC).2
      · intro _ _ w hw _
        exact Finset.mem_singleton.mp hw
    have hStarCard : (({s} : Finset V) ∪ L).card ≤ t := hTree _ hStarTree
    have hcard_eq : (({s} : Finset V) ∪ L).card = comps.card + 1 := by
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hs_not_L, hLcard]
    show comps.card ≤ t - 1
    omega
  -- Double counting pairs `(s, C)` with `s ∈ S` adjacent to `C`.
  have hsum_eq :
      ∑ C : H.ConnectedComponent, (S.filter (fun s => adjComp s C)).card =
      ∑ s ∈ S, (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hnat : k * numComponents H ≤ (t - 1) * S.card := by
    have h1 : Fintype.card H.ConnectedComponent * k ≤
        ∑ C : H.ConnectedComponent, (S.filter (fun s => adjComp s C)).card := by
      calc Fintype.card H.ConnectedComponent * k
          = ∑ _C : H.ConnectedComponent, k := by simp
        _ ≤ ∑ C : H.ConnectedComponent, (S.filter (fun s => adjComp s C)).card :=
            Finset.sum_le_sum (fun C _ => hlow C)
    have h2 : ∑ s ∈ S, (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card ≤
        S.card * (t - 1) := by
      calc ∑ s ∈ S, (Finset.univ.filter (fun C : H.ConnectedComponent => adjComp s C)).card
          ≤ ∑ _s ∈ S, (t - 1) := Finset.sum_le_sum (fun s hs => hhigh s hs)
        _ = S.card * (t - 1) := by simp
    rw [hcard_comp]
    linarith
  have hreal : (k : ℝ) * (numComponents H : ℝ) ≤ ((t - 1 : ℕ) : ℝ) * (S.card : ℝ) := by
    exact_mod_cast hnat
  have htpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    have : 0 < t - 1 := by omega
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_iff₀ htpos]
  linarith

end ToughnessBound

section TreeDecompositionGluing

/-- Gluing tree decompositions of pairwise disjoint, pairwise anticomplete subsets `comp k`
covering `W \ Y` onto a new root bag `Y` yields a tree decomposition of `H` with
tree-independence number at most `a + b`. -/
private lemma glueDecomps {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {Y : Finset W} {ι : Type} [Fintype ι] [DecidableEq ι]
    {comp : ι → Finset W} {a b : ℕ}
    (hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (comp k₁) (comp k₂))
    (hcover : ∀ w : W, w ∈ Y ∨ ∃ k, w ∈ comp k)
    (hanti : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ u ∈ comp k₁, ∀ v ∈ comp k₂, ¬ H.Adj u v)
    (hY : ∀ s : Finset W, s ⊆ Y → H.IsIndepSet (s : Set W) → s.card ≤ a)
    (hD : ∀ k, HasTreeAlphaLe (H.induce (comp k : Set W)) b) :
    HasTreeAlphaLe H (a + b) := by
  classical
  let D : (k : ι) → TreeDecomposition (H.induce (comp k : Set W)) :=
    fun k => Classical.choose (hD k)
  have hD_bound : ∀ k (i : (D k).I) (s : Finset (comp k : Set W)),
      s ⊆ (D k).bag i → (H.induce (comp k : Set W)).IsIndepSet (s : Set (comp k : Set W)) →
      s.card ≤ b :=
    fun k => Classical.choose_spec (hD k)
  let root : (k : ι) → (D k).I :=
    fun k => Nonempty.some (D k).isTree.connected.nonempty
  let I' : Type := Option (Σ k : ι, (D k).I)
  let adj' : I' → I' → Prop
    | none, none => False
    | none, some ⟨k, i⟩ => i = root k
    | some ⟨k, i⟩, none => i = root k
    | some ⟨k₁, i₁⟩, some ⟨k₂, i₂⟩ => ∃ h : k₁ = k₂, (D k₂).T.Adj (h ▸ i₁) i₂
  let T' : SimpleGraph I' :=
    { Adj := adj'
      symm := ⟨by
        rintro (_ | ⟨k₁, i₁⟩) (_ | ⟨k₂, i₂⟩) h
        · exact h
        · exact h
        · exact h
        · rcases h with ⟨rfl, hadj⟩
          exact ⟨rfl, (D k₁).T.symm.symm _ _ hadj⟩⟩
      loopless := ⟨by
        rintro (_ | ⟨k, i⟩) h
        · exact h
        · rcases h with ⟨_, hadj⟩
          exact (D k).T.loopless.irrefl i hadj⟩ }
  let embed (k : ι) : (D k).T →g T' :=
    { toFun := fun i => some ⟨k, i⟩
      map_rel' := fun h => ⟨rfl, h⟩ }
  -- Any walk in `T'` from `some ⟨k, j⟩` to `none` passes through `some ⟨k, root k⟩`.
  have hvisit_root : ∀ {k : ι} {u v : I'} (q : T'.Walk u v),
      v = none → ∀ j : (D k).I, u = some ⟨k, j⟩ → some ⟨k, root k⟩ ∈ q.support := by
    intro k u v q
    induction q with
    | nil =>
      intro hv j hj
      exact absurd (hj.symm.trans hv) (by simp)
    | @cons x y z hxy q' ih =>
      intro hv j hj
      subst hj
      cases y with
      | none =>
        have hjr : j = root k := hxy
        subst hjr
        exact SimpleGraph.Walk.start_mem_support _
      | some p =>
        rcases p with ⟨k', j'⟩
        rcases hxy with ⟨rfl, _⟩
        exact List.mem_cons_of_mem _ (ih hv j' rfl)
  -- Lifting a walk in `T'` that avoids `none` back into `(D k).T`.
  have hlift_branch : ∀ {k : ι} {u v : I'} (q : T'.Walk u v),
      none ∉ q.support → ∀ (i : (D k).I), u = some ⟨k, i⟩ →
      ∃ (j : (D k).I) (q₀ : (D k).T.Walk i j),
        v = some ⟨k, j⟩ ∧
        q₀.edges.map (Sym2.map (embed k)) = q.edges ∧
        q₀.support.map (embed k) = q.support ∧
        q₀.length = q.length := by
    intro k u v q
    induction q with
    | nil =>
      intro _ i hu
      exact ⟨i, .nil, hu, rfl, by simp [embed, hu], rfl⟩
    | @cons x y z hxy q' ih =>
      intro hnone i hx
      subst hx
      cases y with
      | none =>
        exfalso
        exact hnone (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      | some p =>
        rcases p with ⟨k', i'⟩
        rcases hxy with ⟨rfl, hadj⟩
        have hnone' : none ∉ q'.support := fun hm => hnone (List.mem_cons_of_mem _ hm)
        obtain ⟨j, q₀, hz, hedges, hsupp, hlen⟩ := ih hnone' i' rfl
        refine ⟨j, .cons hadj q₀, hz, ?_, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, hedges]
          rfl
        · simp only [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]
          rfl
        · simp [hlen]
  -- No cycle in `T'` can start at `none`.
  have hno_cycle_none : ∀ c' : T'.Walk none none, ¬ c'.IsCycle := by
    intro c' hc'
    cases c' with
    | nil => exact hc'.ne_nil rfl
    | @cons _ w₁ _ h₁ p =>
      cases w₁ with
      | none => exact h₁
      | some p₁ =>
        rcases p₁ with ⟨k, i₁⟩
        have hi₁ : i₁ = root k := h₁
        subst hi₁
        cases p with
        | @cons _ w₂ _ h₂ r =>
          have hnodup := hc'.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hnodup
          have hlen := hc'.three_le_length
          cases w₂ with
          | none =>
            cases r with
            | nil => simp at hlen
            | cons _ r' =>
              have hmem_end : none ∈ r'.support := SimpleGraph.Walk.end_mem_support r'
              simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
              exact hnodup.2.1 hmem_end
          | some p₂ =>
            rcases p₂ with ⟨k₂, i₂⟩
            rcases h₂ with ⟨rfl, _⟩
            exact hnodup.1 (hvisit_root r rfl i₂ rfl)
  have hT'tree : T'.IsTree := by
    have : Nonempty I' := ⟨none⟩
    refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
    · -- Connectedness of `T'`
      have hreach_none : ∀ z : I', T'.Reachable none z := by
        rintro (_ | ⟨k, i⟩)
        · exact SimpleGraph.Reachable.refl none
        · have h1 : T'.Reachable none (some ⟨k, root k⟩) :=
            SimpleGraph.Adj.reachable (show T'.Adj none (some ⟨k, root k⟩) from rfl)
          obtain ⟨p⟩ := (D k).isTree.connected (root k) i
          exact h1.trans ⟨p.map (embed k)⟩
      intro x y
      exact (hreach_none x).symm.trans (hreach_none y)
    · -- Acyclicity of `T'`
      intro x c hc
      by_cases hnone : none ∈ c.support
      · exact hno_cycle_none (c.rotate none hnone) (hc.rotate hnone)
      · -- `c` avoids `none`, hence lives inside a single branch `(D k).T`.
        cases hx : x with
        | none =>
          exact hnone (hx ▸ SimpleGraph.Walk.start_mem_support c)
        | some p =>
          rcases p with ⟨k, i⟩
          obtain ⟨j, c₀, hj, hedges, hsupp, hlen⟩ := hlift_branch c hnone i hx
          have hij : i = j := by
            have : (some ⟨k, i⟩ : I') = some ⟨k, j⟩ := hx.symm.trans hj
            injection this with hsig
            exact eq_of_heq (Sigma.mk.inj hsig).2
          subst hij
          have hc₀ : c₀.IsCycle :=
            { edges_nodup := List.Nodup.of_map _ (hedges.symm ▸ hc.edges_nodup)
              ne_nil := by
                intro hnil
                subst hnil
                have := hc.three_le_length
                simp at hlen
                omega
              support_nodup := by
                have htail : c₀.support.tail.map (embed k) = c.support.tail := by
                  rw [List.map_tail, hsupp]
                exact List.Nodup.of_map _ (htail.symm ▸ hc.support_nodup) }
          exact (D k).isTree.isAcyclic c₀ hc₀
  let bag' : I' → Finset W
    | none => Y
    | some ⟨k, i⟩ => Y ∪ ((D k).bag i).image Subtype.val
  refine ⟨{
    I := I'
    instFintype := inferInstance
    instDecidableEq := inferInstance
    T := T'
    isTree := hT'tree
    bag := bag'
    cover := fun w => by
      rcases hcover w with hwY | ⟨k, hwk⟩
      · exact ⟨none, hwY⟩
      · obtain ⟨i, hi⟩ := (D k).cover ⟨w, Finset.mem_coe.mpr hwk⟩
        exact ⟨some ⟨k, i⟩, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, _⟩, hi, rfl⟩)⟩
    edge_mem := fun u v huv => by
      by_cases huY : u ∈ Y
      · by_cases hvY : v ∈ Y
        · exact ⟨none, huY, hvY⟩
        · rcases (hcover v).resolve_left hvY with ⟨k, hvk⟩
          obtain ⟨i, hi⟩ := (D k).cover ⟨v, Finset.mem_coe.mpr hvk⟩
          exact ⟨some ⟨k, i⟩, Finset.mem_union_left _ huY,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, _⟩, hi, rfl⟩)⟩
      · by_cases hvY : v ∈ Y
        · rcases (hcover u).resolve_left huY with ⟨k, huk⟩
          obtain ⟨i, hi⟩ := (D k).cover ⟨u, Finset.mem_coe.mpr huk⟩
          exact ⟨some ⟨k, i⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, _⟩, hi, rfl⟩),
            Finset.mem_union_left _ hvY⟩
        · rcases (hcover u).resolve_left huY with ⟨k₁, hu₁⟩
          rcases (hcover v).resolve_left hvY with ⟨k₂, hv₂⟩
          have hk : k₁ = k₂ := by
            by_contra hne
            exact hanti k₁ k₂ hne u hu₁ v hv₂ huv
          subst hk
          obtain ⟨i, hui, hvi⟩ := (D k₁).edge_mem
            (show (H.induce (comp k₁ : Set W)).Adj ⟨u, Finset.mem_coe.mpr hu₁⟩
              ⟨v, Finset.mem_coe.mpr hv₂⟩ from huv)
          exact ⟨some ⟨k₁, i⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, _⟩, hui, rfl⟩),
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, _⟩, hvi, rfl⟩)⟩
    running_intersection := fun w => by
      by_cases hwY : w ∈ Y
      · -- `w ∈ Y` belongs to every bag of `T'`.
        have hall : ∀ z : I', w ∈ bag' z := by
          rintro (_ | ⟨k, i⟩)
          · exact hwY
          · exact Finset.mem_union_left _ hwY
        let toSub : T' →g T'.induce {z : I' | w ∈ bag' z} :=
          { toFun := fun z => ⟨z, hall z⟩
            map_rel' := fun h => h }
        have : Nonempty {z : I' | w ∈ bag' z} := ⟨⟨none, hall none⟩⟩
        refine SimpleGraph.Connected.mk ?_
        intro a b
        obtain ⟨p⟩ := hT'tree.connected a.1 b.1
        exact ⟨p.map toSub⟩
      · -- `w ∉ Y` belongs to a unique component `comp k`, so its bags lie inside branch `k`.
        rcases (hcover w).resolve_left hwY with ⟨k, hwk⟩
        have hchar : ∀ z : I', w ∈ bag' z ↔ ∃ i : (D k).I, z = some ⟨k, i⟩ ∧
            ⟨w, Finset.mem_coe.mpr hwk⟩ ∈ (D k).bag i := by
          rintro (_ | ⟨k', i'⟩)
          · simp [bag', hwY]
          · constructor
            · intro hmem
              rcases Finset.mem_union.mp hmem with hY' | himg
              · exact absurd hY' hwY
              · rcases Finset.mem_image.mp himg with ⟨⟨w', hw'⟩, hi', rfl⟩
                have hk' : k' = k := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (hdisj k' k hne) (Finset.mem_coe.mp hw') hwk
                subst hk'
                exact ⟨i', rfl, hi'⟩
            · rintro ⟨i, heq, hi⟩
              injection heq with hsig
              have hki : k' = k := (Sigma.mk.inj hsig).1
              subst hki
              have hii : i' = i := eq_of_heq (Sigma.mk.inj hsig).2
              subst hii
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨w, _⟩, hi, rfl⟩)
        have hconnk := (D k).running_intersection ⟨w, Finset.mem_coe.mpr hwk⟩
        let embSub : ((D k).T.induce {i : (D k).I | ⟨w, Finset.mem_coe.mpr hwk⟩ ∈ (D k).bag i}) →g
            (T'.induce {z : I' | w ∈ bag' z}) :=
          { toFun := fun x => ⟨some ⟨k, x.1⟩, (hchar _).mpr ⟨x.1, rfl, x.2⟩⟩
            map_rel' := fun h => ⟨rfl, h⟩ }
        obtain ⟨i₀⟩ := hconnk.nonempty
        have : Nonempty {z : I' | w ∈ bag' z} := ⟨embSub i₀⟩
        refine SimpleGraph.Connected.mk ?_
        intro a b
        obtain ⟨ia, ha_eq, hia⟩ := (hchar a.1).mp a.2
        obtain ⟨ib, hb_eq, hib⟩ := (hchar b.1).mp b.2
        obtain ⟨p⟩ := hconnk ⟨ia, hia⟩ ⟨ib, hib⟩
        have ha : a = embSub ⟨ia, hia⟩ := Subtype.ext ha_eq
        have hb : b = embSub ⟨ib, hib⟩ := Subtype.ext hb_eq
        rw [ha, hb]
        exact ⟨p.map embSub⟩
  }, ?_⟩
  -- Tree-independence number bound `≤ a + b`.
  rintro (_ | ⟨k, i⟩) s hs hind
  · exact le_trans (hY s hs hind) (Nat.le_add_right a b)
  · let s₁ : Finset W := s.filter (· ∈ Y)
    let s₂ : Finset W := s.filter (· ∉ Y)
    have hsplit : s.card = s₁.card + s₂.card :=
      (Finset.card_filter_add_card_filter_not (s := s) (p := (· ∈ Y))).symm
    have hs₁ : s₁.card ≤ a :=
      hY s₁ (fun x hx => (Finset.mem_filter.mp hx).2)
        (hind.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1))
    let s₂' : Finset (comp k : Set W) := ((D k).bag i).filter (fun x => x.1 ∈ s₂)
    have himg : s₂'.image Subtype.val = s₂ := by
      ext w
      simp only [s₂', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hx₂⟩, rfl⟩
        exact hx₂
      · intro hw₂
        have hw_s : w ∈ s := (Finset.mem_filter.mp hw₂).1
        have hw_notY : w ∉ Y := (Finset.mem_filter.mp hw₂).2
        rcases Finset.mem_union.mp (hs hw_s) with hY' | himg'
        · exact absurd hY' hw_notY
        · rcases Finset.mem_image.mp himg' with ⟨x, hxi, rfl⟩
          exact ⟨x, ⟨hxi, hw₂⟩, rfl⟩
    have hs₂card : s₂.card = s₂'.card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    have hs₂ind : (H.induce (comp k : Set W)).IsIndepSet (s₂' : Set (comp k : Set W)) := by
      intro x hx y hy hxy
      have hx_s : x.1 ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2).1
      have hy_s : y.1 ∈ s := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2).1
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      exact hind (Finset.mem_coe.mpr hx_s) (Finset.mem_coe.mpr hy_s) hne
    have hs₂ : s₂.card ≤ b := by
      rw [hs₂card]
      exact hD_bound k i s₂' (Finset.filter_subset _ _) hs₂ind
    omega

/-- In a connected graph `H`, every connected component of `H - Y` (for nonempty `Y`) has an edge
to `Y`. -/
private lemma exists_edge_to_separator {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {Y : Finset W}
    (hconn : H.Connected) (hY : Y.Nonempty)
    (C : (deleteVerts H Y).ConnectedComponent) :
    ∃ u ∈ Y, ∃ z : {w : W // w ∉ Y},
      (deleteVerts H Y).connectedComponentMk z = C ∧ H.Adj u z.1 := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨x, hx⟩ := C.exists_rep
  obtain ⟨p⟩ := hconn x.1 y
  have hwalk : ∀ {a b : W} (q : H.Walk a b),
      (ha : a ∉ Y) → (deleteVerts H Y).connectedComponentMk ⟨a, ha⟩ = C → b ∈ Y →
      ∃ u ∈ Y, ∃ z : {w : W // w ∉ Y},
        (deleteVerts H Y).connectedComponentMk z = C ∧ H.Adj u z.1 := by
    intro a b q
    induction q with
    | nil =>
      intro ha _ hb
      exact absurd hb ha
    | @cons v w z hvw q' ih =>
      intro hv hC hz
      by_cases hw : w ∈ Y
      · exact ⟨w, hw, ⟨v, hv⟩, hC, H.symm.symm _ _ hvw⟩
      · have hCw : (deleteVerts H Y).connectedComponentMk ⟨w, hw⟩ = C := by
          rw [← hC]
          exact SimpleGraph.ConnectedComponent.eq.mpr
            (SimpleGraph.Adj.reachable (H.symm.symm _ _ hvw))
        exact ih hw hCw hz
  exact hwalk p x.2 hx hy

/-- Vertex set (as a `Finset`) of a connected component of `H - Y`. -/
private noncomputable def compFinset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (Y : Finset W) (C : (deleteVerts H Y).ConnectedComponent) : Finset W :=
  letI := Classical.propDecidable
  Finset.univ.filter (fun w => ∃ hw : w ∉ Y, (deleteVerts H Y).connectedComponentMk ⟨w, hw⟩ = C)

private lemma mem_compFinset {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {Y : Finset W} {C : (deleteVerts H Y).ConnectedComponent} {w : W} :
    w ∈ compFinset H Y C ↔ ∃ hw : w ∉ Y, (deleteVerts H Y).connectedComponentMk ⟨w, hw⟩ = C := by
  classical
  simp [compFinset]

/-- Gluing tree decompositions over the connected components of `H - Y`. -/
private lemma glueDecomps_components {W : Type u} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (Y : Finset W) {a b : ℕ}
    (hY : ∀ s : Finset W, s ⊆ Y → H.IsIndepSet (s : Set W) → s.card ≤ a)
    (hC : ∀ C : (deleteVerts H Y).ConnectedComponent,
      HasTreeAlphaLe (H.induce (compFinset H Y C : Set W)) b) :
    HasTreeAlphaLe H (a + b) := by
  classical
  let R := deleteVerts H Y
  have : Finite R.ConnectedComponent :=
    Finite.of_surjective R.connectedComponentMk Quot.exists_rep
  let : Fintype R.ConnectedComponent := Fintype.ofFinite _
  let e : R.ConnectedComponent ≃ Fin (Fintype.card R.ConnectedComponent) :=
    Fintype.equivFin R.ConnectedComponent
  let comp : Fin (Fintype.card R.ConnectedComponent) → Finset W :=
    fun k => compFinset H Y (e.symm k)
  refine glueDecomps (comp := comp) ?_ ?_ ?_ hY ?_
  · intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases mem_compFinset.mp hw₁ with ⟨_, h₁⟩
    rcases mem_compFinset.mp hw₂ with ⟨_, h₂⟩
    exact hne (e.symm.injective (h₁.symm.trans h₂))
  · intro w
    by_cases hw : w ∈ Y
    · exact Or.inl hw
    · right
      refine ⟨e (R.connectedComponentMk ⟨w, hw⟩), mem_compFinset.mpr ⟨hw, ?_⟩⟩
      simp [R]
  · intro k₁ k₂ hne u hu v hv hadj
    rcases mem_compFinset.mp hu with ⟨hu_not, h₁⟩
    rcases mem_compFinset.mp hv with ⟨hv_not, h₂⟩
    have hreach : R.Reachable ⟨u, hu_not⟩ ⟨v, hv_not⟩ := SimpleGraph.Adj.reachable hadj
    have hce : R.connectedComponentMk ⟨u, hu_not⟩ = R.connectedComponentMk ⟨v, hv_not⟩ :=
      SimpleGraph.ConnectedComponent.eq.mpr hreach
    exact hne (e.symm.injective (h₁.symm.trans (hce.trans h₂)))
  · intro k
    exact hC (e.symm k)

/-- Every vertex in the support of a walk is reachable from its start vertex. -/
private lemma reachable_of_mem_support {W : Type*} {H : SimpleGraph W} {a b z : W}
    (p : H.Walk a b) (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact SimpleGraph.Reachable.refl _
  | cons h q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact SimpleGraph.Reachable.refl _
    · exact (SimpleGraph.Adj.reachable h).trans (ih hz')

/-- Each connected component `C` of `H - Y` induces a connected nonempty subgraph of `H`. -/
private lemma compFinset_nonempty_and_connected {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (Y : Finset W) (C : (deleteVerts H Y).ConnectedComponent) :
    (compFinset H Y C).Nonempty ∧ (H.induce (compFinset H Y C : Set W)).Connected := by
  classical
  let R := deleteVerts H Y
  let S := compFinset H Y C
  obtain ⟨x, hx⟩ := C.exists_rep
  have hxS : x.1 ∈ S := mem_compFinset.mpr ⟨x.2, hx⟩
  have : Nonempty (S : Set W) := ⟨⟨x.1, Finset.mem_coe.mpr hxS⟩⟩
  refine ⟨⟨x.1, hxS⟩, SimpleGraph.Connected.mk ?_⟩
  intro a b
  rcases mem_compFinset.mp (Finset.mem_coe.mp a.2) with ⟨ha, haC⟩
  rcases mem_compFinset.mp (Finset.mem_coe.mp b.2) with ⟨hb, hbC⟩
  have hreach : R.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ :=
    SimpleGraph.ConnectedComponent.eq.mp (haC.trans hbC.symm)
  obtain ⟨p⟩ := hreach
  have hstay : ∀ z ∈ p.support, z.1 ∈ (S : Set W) := by
    intro z hz
    have hrz : R.Reachable ⟨a.1, ha⟩ z := reachable_of_mem_support p hz
    have hzC : R.connectedComponentMk z = C :=
      (SimpleGraph.ConnectedComponent.eq.mpr hrz).symm.trans haC
    exact Finset.mem_coe.mpr (mem_compFinset.mpr ⟨z.2, hzC⟩)
  let pH := p.map (Embedding.induce (G := H) {w : W | w ∉ Y}).toHom
  have hpH : ∀ w ∈ pH.support, w ∈ (S : Set W) := by
    intro w hw
    dsimp only [pH] at hw
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨z, hz, rfl⟩
    exact hstay z hz
  exact ⟨liftWalkToInduce (S : Set W) pH hpH⟩

end TreeDecompositionGluing

section BroomBound

/-- Inductive broom step at depth `P.card`: given a nonempty connected subset `C ⊆ V` disjoint
from an induced tree `P` whose only vertex with neighbors in `C` is `u ∈ P` (which has at least
one neighbor in `C`), `G[C]` has tree-independence number at most `(t - P.card + 1).choose 2`. -/
private lemma broom_step {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (hTree : MaxInducedTreeLe G t) :
    ∀ n : ℕ, ∀ (C P : Finset V) (u : V),
      C.card ≤ n →
      C.Nonempty →
      (G.induce (C : Set V)).Connected →
      u ∈ P →
      (G.induce (P : Set V)).IsTree →
      Disjoint P C →
      (∀ x ∈ C, ∀ w ∈ P, G.Adj x w → w = u) →
      (∃ x ∈ C, G.Adj u x) →
      HasTreeAlphaLe (G.induce (C : Set V)) ((t - P.card + 1).choose 2) := by
  classical
  intro n
  induction n with
  | zero =>
    intro C _ _ hle hne
    have := hne.card_pos
    omega
  | succ n ih =>
    intro C P u hle hne hconn hu hPtree hdisj huniq hadj_u
    let H := G.induce (C : Set V)
    let Y : Finset (C : Set V) := Finset.univ.filter (fun x => G.Adj u x.1)
    have hYne : Y.Nonempty := by
      rcases hadj_u with ⟨x, hxC, hux⟩
      exact ⟨⟨x, Finset.mem_coe.mpr hxC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
    -- Every independent subset of `Y` has size at most `t - P.card` by attaching it to `P` at `u`.
    have hYind : ∀ s : Finset (C : Set V), s ⊆ Y → H.IsIndepSet (s : Set (C : Set V)) →
        s.card ≤ t - P.card := by
      intro s hs hind
      let sV : Finset V := s.image Subtype.val
      have hsV_sub : sV ⊆ C := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        exact Finset.mem_coe.mp x.2
      have hdisj_sV : Disjoint P sV := Finset.disjoint_of_subset_right hsV_sub hdisj
      have hsV_ind : G.IsIndepSet (sV : Set V) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
        exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
      have hsV_adj : ∀ x ∈ sV, G.Adj x u := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact G.symm.symm _ _ (Finset.mem_filter.mp (hs ha)).2
      have hsV_uniq : ∀ x ∈ sV, ∀ w ∈ P, G.Adj x w → w = u :=
        fun x hx => huniq x (hsV_sub hx)
      have hBroom : (G.induce ((P ∪ sV : Finset V) : Set V)).IsTree :=
        isTree_attach_leaves hPtree hu hdisj_sV hsV_ind hsV_adj hsV_uniq
      have hcard_le : (P ∪ sV).card ≤ t := hTree _ hBroom
      rw [Finset.card_union_of_disjoint hdisj_sV,
        Finset.card_image_of_injective s Subtype.val_injective] at hcard_le
      omega
    -- Since `Y` is nonempty, `P.card + 1 ≤ t`.
    have hPt : P.card + 1 ≤ t := by
      obtain ⟨y₀, hy₀⟩ := hYne
      have hy₀_not_P : y₀.1 ∉ P :=
        Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp y₀.2)
      have hy₀_adj : G.Adj y₀.1 u := G.symm.symm _ _ (Finset.mem_filter.mp hy₀).2
      have htree1 : (G.induce ((insert y₀.1 P : Finset V) : Set V)).IsTree :=
        isTree_attach_leaf hPtree hy₀_not_P hu hy₀_adj (huniq y₀.1 (Finset.mem_coe.mp y₀.2))
      have hle1 : (insert y₀.1 P).card ≤ t := hTree _ htree1
      rw [Finset.card_insert_of_notMem hy₀_not_P] at hle1
      omega
    rw [choose_two_succ (t - P.card)]
    apply glueDecomps_components Y hYind
    intro comp
    let S : Finset (C : Set V) := compFinset H Y comp
    let C' : Finset V := S.image Subtype.val
    let eIso := induceImageIso (G := G) C S
    have hSC : S.Nonempty ∧ (H.induce (S : Set (C : Set V))).Connected :=
      compFinset_nonempty_and_connected Y comp
    have hC'sub : C' ⊆ C := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact Finset.mem_coe.mp x.2
    have hC'card : C'.card ≤ n := by
      have hdisjYS : Disjoint Y S := by
        rw [Finset.disjoint_left]
        intro x hxY hxS
        rcases mem_compFinset.mp hxS with ⟨hxnot, _⟩
        exact hxnot hxY
      have hSlt : S.card < Fintype.card (C : Set V) := by
        have hsum : Y.card + S.card ≤ Fintype.card (C : Set V) := by
          rw [← Finset.card_union_of_disjoint hdisjYS]
          exact Finset.card_le_univ _
        have := hYne.card_pos
        omega
      have hCcard : Fintype.card (C : Set V) = C.card :=
        Fintype.card_of_subtype C (fun _ => Finset.mem_coe)
      have hC'eq : C'.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
      omega
    have hC'ne : C'.Nonempty := hSC.1.image Subtype.val
    have hC'conn : (G.induce (C' : Set V)).Connected := by
      have : Nonempty (C' : Set V) := ⟨eIso (Nonempty.some hSC.2.nonempty)⟩
      refine SimpleGraph.Connected.mk ?_
      intro a b
      obtain ⟨p⟩ := hSC.2 (eIso.symm a) (eIso.symm b)
      have ha : eIso (eIso.symm a) = a := eIso.apply_symm_apply a
      have hb : eIso (eIso.symm b) = b := eIso.apply_symm_apply b
      rw [← ha, ← hb]
      exact ⟨p.map eIso.toHom⟩
    -- Pick a pivot `u' ∈ Y` adjacent to some vertex `z ∈ comp`.
    obtain ⟨u', hu'Y, z, hzcomp, hu'z⟩ := exists_edge_to_separator hconn hYne comp
    let P' : Finset V := insert u'.1 P
    have hu'_not_P : u'.1 ∉ P :=
      Finset.disjoint_right.mp hdisj (Finset.mem_coe.mp u'.2)
    have hP'card : P'.card = P.card + 1 := Finset.card_insert_of_notMem hu'_not_P
    have hP'tree : (G.induce (P' : Set V)).IsTree :=
      isTree_attach_leaf hPtree hu'_not_P hu (G.symm.symm _ _ (Finset.mem_filter.mp hu'Y).2)
        (huniq u'.1 (Finset.mem_coe.mp u'.2))
    have hP'disj : Disjoint P' C' := by
      rw [Finset.disjoint_insert_left]
      refine ⟨?_, Finset.disjoint_of_subset_right hC'sub hdisj⟩
      intro hu'C'
      rcases Finset.mem_image.mp hu'C' with ⟨x, hxS, hxu⟩
      have : x = u' := Subtype.ext hxu
      subst this
      rcases mem_compFinset.mp hxS with ⟨hxnot, _⟩
      exact hxnot hu'Y
    have hP'uniq : ∀ x ∈ C', ∀ w ∈ P', G.Adj x w → w = u'.1 := by
      intro x hxC' w hwP' hxw
      rcases Finset.mem_insert.mp hwP' with rfl | hwP
      · rfl
      · have hwu : w = u := huniq x (hC'sub hxC') w hwP hxw
        subst hwu
        rcases Finset.mem_image.mp hxC' with ⟨a, haS, rfl⟩
        rcases mem_compFinset.mp haS with ⟨hanot, _⟩
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, G.symm.symm _ _ hxw⟩) hanot
    have hadj_u' : ∃ x ∈ C', G.Adj u'.1 x := by
      refine ⟨z.1.1, Finset.mem_image_of_mem _ ?_, hu'z⟩
      exact mem_compFinset.mpr ⟨z.2, hzcomp⟩
    have hrec := ih C' P' u'.1 hC'card hC'ne hC'conn (Finset.mem_insert_self _ _)
      hP'tree hP'disj hP'uniq hadj_u'
    have hidx : t - P'.card + 1 = t - P.card := by
      rw [hP'card]
      omega
    rw [hidx] at hrec
    exact hasTreeAlphaLe_of_iso eIso hrec

/-- Connected case of the broom bound: every nonempty connected induced subgraph `G[C]`
with `t(G) ≤ t` (`t ≥ 2`) has tree-independence number at most `t.choose 2`. -/
private lemma broom_connected {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) (hTree : MaxInducedTreeLe G t)
    {C : Finset V} (hne : C.Nonempty) (hconn : (G.induce (C : Set V)).Connected) :
    HasTreeAlphaLe (G.induce (C : Set V)) (t.choose 2) := by
  classical
  let H := G.induce (C : Set V)
  obtain ⟨v₁, hv₁C⟩ := hne
  let Y : Finset (C : Set V) := Finset.univ.filter (fun x => x.1 = v₁ ∨ G.Adj v₁ x.1)
  have hv₁Y : (⟨v₁, Finset.mem_coe.mpr hv₁C⟩ : (C : Set V)) ∈ Y :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  have hYne : Y.Nonempty := ⟨⟨v₁, Finset.mem_coe.mpr hv₁C⟩, hv₁Y⟩
  have hYind : ∀ s : Finset (C : Set V), s ⊆ Y → H.IsIndepSet (s : Set (C : Set V)) →
      s.card ≤ t - 1 := by
    intro s hs hind
    let sV : Finset V := s.image Subtype.val
    have hcard : sV.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hsV_ind : G.IsIndepSet (sV : Set V) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
      exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h => hxy (congrArg Subtype.val h))
    by_cases hv₁_mem : v₁ ∈ sV
    · have hsV_sub : sV ⊆ {v₁} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        rcases (Finset.mem_filter.mp (hs ha)).2 with heq | hadj
        · rw [heq]
          exact Finset.mem_singleton_self v₁
        · have hne' : v₁ ≠ a.1 := G.ne_of_adj hadj
          exact absurd hadj (hsV_ind (Finset.mem_coe.mpr hv₁_mem) (Finset.mem_coe.mpr hx) hne')
      have hle1 : sV.card ≤ 1 := by
        calc sV.card ≤ ({v₁} : Finset V).card := Finset.card_le_card hsV_sub
          _ = 1 := Finset.card_singleton v₁
      omega
    · have hStar : (G.induce ((({v₁} : Finset V) ∪ sV : Finset V) : Set V)).IsTree := by
        apply isTree_attach_leaves (isTree_singleton G v₁) (Finset.mem_singleton_self v₁)
        · exact Finset.disjoint_singleton_left.mpr hv₁_mem
        · exact hsV_ind
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          rcases (Finset.mem_filter.mp (hs ha)).2 with heq | hadj
          · exact absurd (heq ▸ hx) hv₁_mem
          · exact G.symm.symm _ _ hadj
        · intro _ _ w hw _
          exact Finset.mem_singleton.mp hw
      have hle_t : (({v₁} : Finset V) ∪ sV).card ≤ t := hTree _ hStar
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hv₁_mem, hcard] at hle_t
      omega
  have hchoose : (t - 1) + (t - 1).choose 2 = t.choose 2 := by
    have h := choose_two_succ (t - 1)
    have ht1 : t - 1 + 1 = t := by omega
    rw [ht1] at h
    omega
  rw [← hchoose]
  apply glueDecomps_components Y hYind
  intro comp
  let S : Finset (C : Set V) := compFinset H Y comp
  let C' : Finset V := S.image Subtype.val
  let eIso := induceImageIso (G := G) C S
  have hSC := compFinset_nonempty_and_connected Y comp
  have hC'ne : C'.Nonempty := hSC.1.image Subtype.val
  have hC'conn : (G.induce (C' : Set V)).Connected := by
    have : Nonempty (C' : Set V) := ⟨eIso (Nonempty.some hSC.2.nonempty)⟩
    refine SimpleGraph.Connected.mk ?_
    intro a b
    obtain ⟨p⟩ := hSC.2 (eIso.symm a) (eIso.symm b)
    have ha : eIso (eIso.symm a) = a := eIso.apply_symm_apply a
    have hb : eIso (eIso.symm b) = b := eIso.apply_symm_apply b
    rw [← ha, ← hb]
    exact ⟨p.map eIso.toHom⟩
  obtain ⟨u', hu'Y, z, hzcomp, hu'z⟩ := exists_edge_to_separator hconn hYne comp
  have hu'ne : u'.1 ≠ v₁ := by
    intro heq
    have hadj : G.Adj v₁ z.1.1 := heq ▸ hu'z
    exact z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hadj⟩)
  have hv₁u' : G.Adj v₁ u'.1 :=
    (Finset.mem_filter.mp hu'Y).2.resolve_left hu'ne
  let P : Finset V := insert u'.1 {v₁}
  have hPtree : (G.induce (P : Set V)).IsTree :=
    isTree_attach_leaf (isTree_singleton G v₁)
      (by simpa using hu'ne) (Finset.mem_singleton_self v₁) (G.symm.symm _ _ hv₁u')
      (fun w hw _ => Finset.mem_singleton.mp hw)
  have hPcard : P.card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hu'ne), Finset.card_singleton]
  have hPdisj : Disjoint P C' := by
    rw [Finset.disjoint_left]
    intro w hwP hwC'
    rcases Finset.mem_image.mp hwC' with ⟨a, haS, rfl⟩
    rcases mem_compFinset.mp haS with ⟨hanot, _⟩
    rcases Finset.mem_insert.mp hwP with hwu' | hwv₁
    · have : a = u' := Subtype.ext hwu'
      exact hanot (this ▸ hu'Y)
    · have hav₁ : a.1 = v₁ := Finset.mem_singleton.mp hwv₁
      exact hanot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hav₁⟩)
  have hPuniq : ∀ x ∈ C', ∀ w ∈ P, G.Adj x w → w = u'.1 := by
    intro x hxC' w hwP hxw
    rcases Finset.mem_insert.mp hwP with rfl | hwv₁
    · rfl
    · have hw : w = v₁ := Finset.mem_singleton.mp hwv₁
      subst hw
      rcases Finset.mem_image.mp hxC' with ⟨a, haS, rfl⟩
      rcases mem_compFinset.mp haS with ⟨hanot, _⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, Or.inr (G.symm.symm _ _ hxw)⟩) hanot
  have hadj_u' : ∃ x ∈ C', G.Adj u'.1 x := by
    refine ⟨z.1.1, Finset.mem_image_of_mem _ ?_, hu'z⟩
    exact mem_compFinset.mpr ⟨z.2, hzcomp⟩
  have hrec := broom_step hTree C'.card C' P u'.1 le_rfl hC'ne hC'conn
    (Finset.mem_insert_self _ _) hPtree hPdisj hPuniq hadj_u'
  have hidx : t - P.card + 1 = t - 1 := by
    rw [hPcard]
    omega
  rw [hidx] at hrec
  exact hasTreeAlphaLe_of_iso eIso hrec

/-- **Proposition (Induced-tree broom bound):** if every induced tree in `G` has at most `t`
vertices (`t ≥ 2`), then `tree-α(G) ≤ t.choose 2`. -/
theorem maxInducedTreeLe_hasTreeAlphaLe {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : ℕ} (ht : 2 ≤ t) (hTree : MaxInducedTreeLe G t) :
    HasTreeAlphaLe G (t.choose 2) := by
  have h0 : 0 + t.choose 2 = t.choose 2 := Nat.zero_add _
  rw [← h0]
  apply glueDecomps_components (∅ : Finset V)
  · intro s hs _
    have hs0 : s = ∅ := Finset.subset_empty.mp hs
    simp [hs0]
  · intro comp
    have hSC := compFinset_nonempty_and_connected (∅ : Finset V) comp
    exact broom_connected ht hTree hSC.1 hSC.2

end BroomBound

section InducedTreeChvatalErdos

/-- **Corollary (Induced-tree Chvátal–Erdős):** combining `maxInducedTreeLe_isTough` and
`maxInducedTreeLe_hasTreeAlphaLe` with a black-box Hamiltonicity threshold `g`, every
`k`-connected graph on at least `3` vertices with `t(G) ≤ t` (`t ≥ 2`) and
`(t - 1) * g(t.choose 2) ≤ k` is Hamiltonian. -/
theorem inducedTree_chvatal_erdos_of_main {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t k : ℕ} (g : ℕ → ℝ)
    (hMain : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      3 ≤ Fintype.card W → HasTreeAlphaLe H (t.choose 2) → IsTough H (g (t.choose 2)) →
        H.IsHamiltonian)
    (ht : 2 ≤ t)
    (hcard : 3 ≤ Fintype.card V)
    (hTree : MaxInducedTreeLe G t)
    (hConn : IsKConnected G k)
    (hk : ((t - 1 : ℕ) : ℝ) * g (t.choose 2) ≤ (k : ℝ)) :
    G.IsHamiltonian := by
  have htree : HasTreeAlphaLe G (t.choose 2) :=
    maxInducedTreeLe_hasTreeAlphaLe ht hTree
  have htough_div : IsTough G ((k : ℝ) / ((t - 1 : ℕ) : ℝ)) :=
    maxInducedTreeLe_isTough ht hTree hConn
  have htpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    have : 0 < t - 1 := by omega
    exact_mod_cast this
  have hle : g (t.choose 2) ≤ (k : ℝ) / ((t - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ htpos]
    linarith
  exact hMain G hcard htree (htough_div.mono hle)

end InducedTreeChvatalErdos

end BoundedTreeAlphaToughness

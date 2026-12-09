import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Link 1: Toughness Bounds, Bounded-Treewidth Degeneracy, and Core Packing

Proves:
- `IsTough.minDegree_ge`: minimum degree `≥ 2τ` in noncomplete `τ`-tough graphs.
- `IsTough.card_neighbor_indep_ge`: `|N(I)| ≥ τ |I|` for nonempty independent sets `I`.
- `hasTreewidthLt_exists_low_degree`: every nonempty graph with bags `< w` has a vertex of
  degree `< w`.
- `hasTreewidthLt_exists_acyclic_orient`: acyclic ordering of max in-degree `≤ w - 1`,
  `w`-colorability, and large independent subsets.
- `exists_core_packing` & `core_packing_pos_of_tough`: maximal packing of bag-contained
  `m`-connected cores leaving exterior treewidth `< 2bm`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

section ToughnessBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- If `x ∉ S` has all its neighbors in `S`, then `x` is isolated in `deleteVerts G S`. -/
private lemma eq_of_reachable_deleteVerts_of_neighbors_subset {G : SimpleGraph V}
    {S : Finset V} {x : {v : V // v ∉ S}}
    (hN : ∀ y : V, G.Adj x.1 y → y ∈ S)
    {z : {v : V // v ∉ S}} (hr : (deleteVerts G S).Reachable x z) :
    z = x := by
  by_contra hne
  obtain ⟨y, hy⟩ := hr.nonempty_neighborSet_left (Ne.symm hne)
  exact y.2 (hN y.1 hy)

/-- Every vertex in a noncomplete `τ`-tough graph has degree at least `2τ`. -/
theorem IsTough.minDegree_ge {G : SimpleGraph V} [DecidableRel G.Adj] {τ : ℝ}
    (hτ : IsTough G τ) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) (v : V) :
    2 * τ ≤ (G.degree v : ℝ) := by
  by_cases hτ0 : τ < 0
  · have hdeg : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    linarith
  push Not at hτ0
  by_cases hnon : ∃ w : V, w ≠ v ∧ ¬ G.Adj v w
  · obtain ⟨w, hwne, hwnadj⟩ := hnon
    let S : Finset V := G.neighborFinset v
    have hvS : v ∉ S := G.notMem_neighborFinset_self v
    have hwS : w ∉ S := by
      simpa [S, SimpleGraph.mem_neighborFinset] using hwnadj
    let cv := (deleteVerts G S).connectedComponentMk ⟨v, hvS⟩
    let cw := (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩
    have hne : cv ≠ cw := by
      intro heq
      have hr : (deleteVerts G S).Reachable ⟨v, hvS⟩ ⟨w, hwS⟩ :=
        ConnectedComponent.exact heq
      have hzw := eq_of_reachable_deleteVerts_of_neighbors_subset
        (fun y hy => (G.mem_neighborFinset v y).mpr hy) hr
      exact hwne (congrArg Subtype.val hzw)
    have h2 : 2 ≤ numComponents (deleteVerts G S) := by
      let f : Fin 2 → (deleteVerts G S).ConnectedComponent := ![cv, cw]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hne
        · exact absurd hab.symm hne
        · rfl
      have hle := Nat.card_le_card_of_injective f hf
      simpa [numComponents] using hle
    have hG := hτ S h2
    have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast h2
    have hScard : S.card = G.degree v := (G.card_neighborFinset_eq_degree (v := v))
    rw [hScard] at hG
    nlinarith
  · push Not at hnon
    -- `v` is adjacent to every other vertex, so `G.degree v = Fintype.card V - 1`.
    obtain ⟨u, w, huwne, huwnadj⟩ := hnc
    let S : Finset V := Finset.univ \ {u, w}
    have huS : u ∉ S := by simp [S]
    have hwS : w ∉ S := by simp [S]
    have hNu : ∀ y : V, G.Adj u y → y ∈ S := by
      intro y hy
      simp only [S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
      exact ⟨fun h => G.ne_of_adj hy h.symm, fun h => huwnadj (h ▸ hy)⟩
    let cu := (deleteVerts G S).connectedComponentMk ⟨u, huS⟩
    let cw := (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩
    have hne : cu ≠ cw := by
      intro heq
      have hr := ConnectedComponent.exact heq
      have hzw := eq_of_reachable_deleteVerts_of_neighbors_subset hNu hr
      exact huwne (congrArg Subtype.val hzw).symm
    have h2 : 2 ≤ numComponents (deleteVerts G S) := by
      let f : Fin 2 → (deleteVerts G S).ConnectedComponent := ![cu, cw]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab hne
        · exact absurd hab.symm hne
        · rfl
      have hle := Nat.card_le_card_of_injective f hf
      simpa [numComponents] using hle
    have hG := hτ S h2
    have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast h2
    have hNv : G.neighborFinset v = Finset.univ.erase v := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
      constructor
      · exact fun h => (G.ne_of_adj h).symm
      · exact fun h => hnon y h
    have hdeg : G.degree v = Fintype.card V - 1 := by
      rw [← G.card_neighborFinset_eq_degree, hNv, card_erase_of_mem (mem_univ v), card_univ]
    have hScard : S.card = Fintype.card V - 2 := by
      rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_pair huwne]
    have hSdeg : S.card ≤ G.degree v := by omega
    have hSdegr : (S.card : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hSdeg
    nlinarith

/-- In a noncomplete `τ`-tough graph (`τ ≥ 0`), every nonempty independent set `I` has at least
`τ * |I|` neighbors. -/
theorem IsTough.card_neighbor_indep_ge {G : SimpleGraph V} [DecidableRel G.Adj] {τ : ℝ}
    (hτ : IsTough G τ) (hτ0 : 0 ≤ τ) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    {I : Finset V} (hIne : I.Nonempty) (hI : G.IsIndepSet (I : Set V)) :
    τ * (I.card : ℝ) ≤ ((I.biUnion (fun x => G.neighborFinset x)).card : ℝ) := by
  by_cases h1 : I.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hdeg := hτ.minDegree_ge hnc x
    rw [Finset.singleton_biUnion, G.card_neighborFinset_eq_degree]
    simp only [card_singleton, Nat.cast_one]
    linarith
  · have hI2 : 2 ≤ I.card := by
      have hpos : 0 < I.card := Finset.card_pos.mpr hIne
      omega
    let S : Finset V := I.biUnion (fun x => G.neighborFinset x)
    have hdisj : ∀ x ∈ I, x ∉ S := by
      intro x hx hxS
      rcases Finset.mem_biUnion.mp hxS with ⟨y, hyI, hxy⟩
      rw [SimpleGraph.mem_neighborFinset] at hxy
      exact hI (Finset.mem_coe.mpr hyI) (Finset.mem_coe.mpr hx) (G.ne_of_adj hxy) hxy
    let f : {x : V // x ∈ I} → (deleteVerts G S).ConnectedComponent :=
      fun x => (deleteVerts G S).connectedComponentMk ⟨x.1, hdisj x.1 x.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hr := ConnectedComponent.exact hab
      have hNa : ∀ y : V, G.Adj a.1 y → y ∈ S := fun y hy =>
        Finset.mem_biUnion.mpr ⟨a.1, a.2, (G.mem_neighborFinset a.1 y).mpr hy⟩
      have hba := eq_of_reachable_deleteVerts_of_neighbors_subset hNa hr
      exact Subtype.ext (congrArg Subtype.val hba).symm
    have hIcard : I.card ≤ numComponents (deleteVerts G S) := by
      have hle := Nat.card_le_card_of_injective f hf
      simpa [numComponents] using hle
    have h2 : 2 ≤ numComponents (deleteVerts G S) := le_trans hI2 hIcard
    have hG := hτ S h2
    have hIr : (I.card : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast hIcard
    nlinarith

end ToughnessBounds

section BoundedTreewidth

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- Induced subgraph monotonicity of `HasTreewidthLt`. -/
lemma HasTreewidthLt.induce {H : SimpleGraph W} {w : ℕ} (htw : HasTreewidthLt H w)
    (P : Set W) [Fintype P] [DecidableEq P] :
    HasTreewidthLt (H.induce P) w := by
  classical
  obtain ⟨D, hD⟩ := htw
  refine ⟨{
    I := D.I
    instFintype := D.instFintype
    instDecidableEq := D.instDecidableEq
    T := D.T
    isTree := D.isTree
    bag := fun i => Finset.univ.filter (fun x : P => (x : W) ∈ D.bag i)
    cover := fun x => by
      obtain ⟨i, hi⟩ := D.cover x.1
      exact ⟨i, by simp [hi]⟩
    edge_mem := fun u v huv => by
      obtain ⟨i, hu, hv⟩ := D.edge_mem huv
      exact ⟨i, by simpa using hu, by simpa using hv⟩
    running_intersection := fun x => by
      have heq : {i : D.I | x ∈ Finset.univ.filter (fun y : P => (y : W) ∈ D.bag i)} =
          {i : D.I | (x : W) ∈ D.bag i} := by
        ext i; simp
      rw [heq]
      exact D.running_intersection x.1
  }, ?_⟩
  intro i
  have hsub : (Finset.univ.filter (fun x : P => (x : W) ∈ D.bag i)).image Subtype.val ⊆
      D.bag i := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    simpa using hx
  have hcard : (Finset.univ.filter (fun x : P => (x : W) ∈ D.bag i)).card ≤ (D.bag i).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hsub
  exact lt_of_le_of_lt hcard (hD i)

/-- Every internal vertex of a path has at least two distinct neighbors on the path. -/
private lemma exists_two_adj_of_mem_path_interior {α : Type*} {G : SimpleGraph α}
    {u v x : α} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ y z : α, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact absurd hx hxu
  | @cons a b c hab q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact absurd rfl hxu
    · by_cases hxb : x = b
      · subst hxb
        cases q with
        | nil => exact absurd rfl hxv
        | @cons _ d _ hbd q' =>
          have hnodup := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          have had : a ≠ d := fun h => hnodup.1.2 (h ▸ Walk.start_mem_support q')
          exact ⟨a, d, had, hab.symm, hbd⟩
      · exact ih hp.of_cons hxq hxb hxv

/-- A degree-1 vertex cannot be an internal vertex of any path. -/
private lemma notMem_path_support_of_degree_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} [DecidableRel T.Adj] {l u v : α}
    (hdeg : T.degree l = 1) (hlu : l ≠ u) (hlv : l ≠ v)
    {p : T.Walk u v} (hp : p.IsPath) :
    l ∉ p.support := by
  intro hl
  obtain ⟨y, z, hyz, hly, hlz⟩ := exists_two_adj_of_mem_path_interior hp hl hlu hlv
  have hsub : ({y, z} : Finset α) ⊆ T.neighborFinset l := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hly
    · exact hlz
  have h2 : 2 ≤ T.degree l := by
    rw [← T.card_neighborFinset_eq_degree, ← Finset.card_pair hyz]
    exact Finset.card_le_card hsub
  omega

/-- Lift a walk in `G` whose support avoids `l` into `G.induce {i | i ≠ l}`. -/
private lemma reachable_induce_ne_of_walk {α : Type*} {G : SimpleGraph α} {l : α}
    {a b : α} (ha : a ≠ l) (hb : b ≠ l) (p : G.Walk a b) (hl : l ∉ p.support) :
    (G.induce {i : α | i ≠ l}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy q ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or] at hl
    have hy : y ≠ l := fun h => hl.2 (h ▸ Walk.start_mem_support q)
    have hstep : (G.induce {i : α | i ≠ l}).Adj ⟨x, ha⟩ ⟨y, hy⟩ := hxy
    exact hstep.reachable.trans (ih hy hb hl.2)

/-- Deleting a leaf bag whose contents are contained in its parent bag yields a smaller
tree decomposition. -/
private def eraseLeafTD {H : SimpleGraph W} (D : TreeDecomposition H)
    [DecidableRel D.T.Adj] {l p : D.I}
    (hdeg : D.T.degree l = 1) (hlp : D.T.Adj l p) (hsub : D.bag l ⊆ D.bag p) :
    TreeDecomposition H where
  I := {i : D.I // i ≠ l}
  instFintype := inferInstance
  instDecidableEq := inferInstance
  T := D.T.induce {i : D.I | i ≠ l}
  isTree := by
    refine ⟨?_, D.isTree.isAcyclic.induce _⟩
    have hpl : p ≠ l := (D.T.ne_of_adj hlp).symm
    have : Nonempty {i : D.I // i ≠ l} := ⟨⟨p, hpl⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨q, hq⟩ := (D.isTree.connected a.1 b.1).exists_isPath
    have hlq := notMem_path_support_of_degree_eq_one hdeg a.2.symm b.2.symm hq
    exact reachable_induce_ne_of_walk a.2 b.2 q hlq
  bag := fun i => D.bag i.1
  cover := fun v => by
    obtain ⟨i, hi⟩ := D.cover v
    by_cases hil : i = l
    · subst hil
      exact ⟨⟨p, (D.T.ne_of_adj hlp).symm⟩, hsub hi⟩
    · exact ⟨⟨i, hil⟩, hi⟩
  edge_mem := fun u v huv => by
    obtain ⟨i, hu, hv⟩ := D.edge_mem huv
    by_cases hil : i = l
    · subst hil
      exact ⟨⟨p, (D.T.ne_of_adj hlp).symm⟩, hsub hu, hsub hv⟩
    · exact ⟨⟨i, hil⟩, hu, hv⟩
  running_intersection := fun v => by
    have hpl : p ≠ l := (D.T.ne_of_adj hlp).symm
    have : Nonempty {i : {j : D.I // j ≠ l} | v ∈ D.bag i.1} := by
      obtain ⟨i, hi⟩ := D.cover v
      by_cases hil : i = l
      · subst hil; exact ⟨⟨⟨p, hpl⟩, hsub hi⟩⟩
      · exact ⟨⟨⟨i, hil⟩, hi⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨q, hq⟩ := (D.running_intersection v ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩).exists_isPath
    let emb : D.T.induce {i : D.I | v ∈ D.bag i} ↪g D.T := Embedding.induce _
    let qT : D.T.Walk a.1.1 b.1.1 := q.map emb.toHom
    have hqT : qT.IsPath := hq.map emb.injective
    have hlqT : l ∉ qT.support :=
      notMem_path_support_of_degree_eq_one hdeg a.1.2.symm b.1.2.symm hqT
    -- Lift `q` into `(D.T.induce {i | i ≠ l}).induce {i | v ∈ D.bag i.1}`.
    have hlift : ∀ (x y : {i : D.I // v ∈ D.bag i})
        (hx : x.1 ≠ l) (hy : y.1 ≠ l)
        (r : (D.T.induce {i : D.I | v ∈ D.bag i}).Walk x y),
        l ∉ (r.map emb.toHom).support →
        ((D.T.induce {i : D.I | i ≠ l}).induce {i : {j : D.I // j ≠ l} | v ∈ D.bag i.1}).Reachable
          ⟨⟨x.1, hx⟩, x.2⟩ ⟨⟨y.1, hy⟩, y.2⟩ := by
      intro x y hx hy r hr
      induction r with
      | nil => exact Reachable.refl _
      | @cons x₁ x₂ x₃ h₁₂ r' ih =>
        simp only [Walk.map_cons, Walk.support_cons, List.mem_cons, not_or] at hr
        have hx₂ : x₂.1 ≠ l := by
          intro h
          have : emb.toHom x₂ ∈ (r'.map emb.toHom).support := Walk.start_mem_support _
          exact hr.2 (h ▸ this)
        have hstep :
            ((D.T.induce {i : D.I | i ≠ l}).induce {i : {j : D.I // j ≠ l} | v ∈ D.bag i.1}).Adj
              ⟨⟨x₁.1, hx⟩, x₁.2⟩ ⟨⟨x₂.1, hx₂⟩, x₂.2⟩ := h₁₂
        exact hstep.reachable.trans (ih hx₂ hy hr.2)
    exact hlift ⟨a.1.1, a.2⟩ ⟨b.1.1, b.2⟩ a.1.2 b.1.2 q hlqT

/-- Every nonempty graph with a tree decomposition of bag size `< w` has a vertex of degree `< w`. -/
theorem hasTreewidthLt_exists_low_degree {H : SimpleGraph W} [DecidableRel H.Adj] {w : ℕ}
    (htw : HasTreewidthLt H w) (hW : Nonempty W) :
    ∃ v : W, H.degree v < w := by
  obtain ⟨D, hD⟩ := htw
  suffices ∀ n : ℕ, ∀ D : TreeDecomposition H,
      Fintype.card D.I = n → (∀ i : D.I, (D.bag i).card < w) → ∃ v : W, H.degree v < w from
    this (Fintype.card D.I) D rfl hD
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hcard hbag
    classical
    by_cases hnt : Nontrivial D.I
    · obtain ⟨l, hdeg⟩ := D.isTree.exists_vert_degree_one_of_nontrivial
      have hcardN : (D.T.neighborFinset l).card = 1 := by
        rw [D.T.card_neighborFinset_eq_degree, hdeg]
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcardN
      have hlp : D.T.Adj l p := by
        have : p ∈ D.T.neighborFinset l := by rw [hp]; simp
        exact (D.T.mem_neighborFinset l p).mp this
      have huniq : ∀ j : D.I, D.T.Adj l j → j = p := by
        intro j hlj
        have : j ∈ D.T.neighborFinset l := (D.T.mem_neighborFinset l j).mpr hlj
        rw [hp, mem_singleton] at this
        exact this
      by_cases hsub : D.bag l ⊆ D.bag p
      · let D' := eraseLeafTD D hdeg hlp hsub
        have hcard' : Fintype.card D'.I < n := by
          rw [← hcard]
          change Fintype.card {i : D.I // i ≠ l} < Fintype.card D.I
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have hpos : 0 < Fintype.card D.I := Fintype.card_pos_iff.mpr D.isTree.connected.nonempty
          omega
        exact ih (Fintype.card D'.I) hcard' D' rfl (fun i => hbag i.1)
      · obtain ⟨v, hvl, hvp⟩ := Finset.not_subset.mp hsub
        refine ⟨v, ?_⟩
        have hNsub : H.neighborFinset v ⊆ D.bag l := by
          intro u hu
          have huv : H.Adj v u := (H.mem_neighborFinset v u).mp hu
          obtain ⟨j, hvj, huj⟩ := D.edge_mem huv
          by_cases hjl : j = l
          · exact hjl ▸ huj
          · obtain ⟨q⟩ := D.running_intersection v ⟨l, hvl⟩ ⟨j, hvj⟩
            cases q with
            | nil => exact absurd rfl hjl
            | @cons _ k _ hlk _ =>
              have hkp : k.1 = p := huniq k.1 hlk
              exact absurd (hkp ▸ k.2) hvp
        have hle : H.degree v ≤ (D.bag l).card := by
          rw [← H.card_neighborFinset_eq_degree]
          exact Finset.card_le_card hNsub
        exact lt_of_le_of_lt hle (hbag l)
    · -- `D.I` is subsingleton, so a single bag covers all of `W`.
      rw [not_nontrivial_iff_subsingleton] at hnt
      obtain ⟨v₀⟩ := hW
      obtain ⟨i₀, hi₀⟩ := D.cover v₀
      refine ⟨v₀, ?_⟩
      have hNsub : H.neighborFinset v₀ ⊆ D.bag i₀ := by
        intro u _
        obtain ⟨j, huj⟩ := D.cover u
        rwa [Subsingleton.elim j i₀] at huj
      have hle : H.degree v₀ ≤ (D.bag i₀).card := by
        rw [← H.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hNsub
      exact lt_of_le_of_lt hle (hbag i₀)

/-- Helper: inductive construction of an acyclic ordering with in-degree `≤ w - 1` from
`HasTreewidthLt H w`. -/
private lemma hasTreewidthLt_exists_ordering {H : SimpleGraph W} [DecidableRel H.Adj] {w : ℕ}
    (htw : HasTreewidthLt H w) :
    ∃ ord : W ≃ Fin (Fintype.card W),
      ∀ v : W, (Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v)).card ≤ w - 1 := by
  suffices ∀ n : ℕ, ∀ (U : Type _) [Fintype U] [DecidableEq U] (G : SimpleGraph U)
      [DecidableRel G.Adj], Fintype.card U = n → HasTreewidthLt G w →
      ∃ ord : U ≃ Fin (Fintype.card U),
        ∀ v : U, (Finset.univ.filter (fun u : U => G.Adj u v ∧ ord u < ord v)).card ≤ w - 1 from
    this (Fintype.card W) W H rfl htw
  intro n
  induction n with
  | zero =>
    intro U _ _ G _ hcard _
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨Fintype.equivFin U, fun v => isEmptyElim v⟩
  | succ k ih =>
    intro U _ _ G _ hcard htwG
    have hne : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀deg⟩ := hasTreewidthLt_exists_low_degree htwG hne
    let U' := {x : U // x ≠ v₀}
    let G' : SimpleGraph U' := G.induce {x : U | x ≠ v₀}
    have hcard' : Fintype.card U' = k := by
      change Fintype.card {x : U // x ≠ v₀} = k
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have htw' : HasTreewidthLt G' w := htwG.induce _
    obtain ⟨ord', hord'⟩ := ih U' G' hcard' htw'
    -- Place `v₀` last (`⟨k, _⟩`), keeping `ord'` on `U'`.
    let eSplit : U ≃ Option U' :=
      { toFun := fun x => if hx : x = v₀ then none else some ⟨x, hx⟩
        invFun := fun o => o.elim v₀ Subtype.val
        left_inv := fun x => by by_cases hx : x = v₀ <;> simp [hx]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some y => simp [y.2] }
    let eOpt : Option U' ≃ Fin (k + 1) :=
      { toFun := fun o => o.elim (Fin.last k) (fun y => (ord' y).castLT (by omega))
        invFun := fun i =>
          if hi : i.1 < k then some (ord'.symm ⟨i.1, by omega⟩) else none
        left_inv := fun o => by
          cases o with
          | none => simp [Fin.last]
          | some y =>
            have hy : (ord' y).1 < k := by rw [← hcard']; exact (ord' y).2
            simp [hy]
        right_inv := fun i => by
          by_cases hi : i.1 < k
          · simp [hi]
          · simp only [hi, ↓reduceDIte, Option.elim_none]
            ext
            have := i.2
            simp only [Fin.val_last]
            omega }
    let ord : U ≃ Fin (Fintype.card U) :=
      (eSplit.trans eOpt).trans (finCongr hcard.symm)
    have hord_v0 : (ord v₀).1 = k := by
      simp [ord, eSplit, eOpt, Fin.last]
    have hord_ne : ∀ y : U', (ord y.1).1 = (ord' y).1 := by
      intro y
      simp [ord, eSplit, eOpt, y.2]
    refine ⟨ord, fun v => ?_⟩
    by_cases hv : v = v₀
    · rcases hv with rfl
      have hsub : Finset.univ.filter (fun u : U => G.Adj u v ∧ ord u < ord v) ⊆
          G.neighborFinset v := by
        intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        exact (G.mem_neighborFinset v u).mpr hu.1.symm
      have hle : (Finset.univ.filter (fun u : U => G.Adj u v ∧ ord u < ord v)).card ≤
          G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card hsub
      omega
    · let v' : U' := ⟨v, hv⟩
      let S := Finset.univ.filter (fun u : U => G.Adj u v ∧ ord u < ord v)
      let S' := Finset.univ.filter (fun u : U' => G'.Adj u v' ∧ ord' u < ord' v')
      have hSeq : S = S'.image Subtype.val := by
        ext u
        simp only [S, S', mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro ⟨hadj, hlt⟩
          have huv0 : u ≠ v₀ := by
            intro h
            rcases h with rfl
            have h1 : (ord u).1 < (ord v'.1).1 := hlt
            rw [hord_v0, hord_ne v'] at h1
            have := (ord' v').2
            omega
          refine ⟨⟨u, huv0⟩, ⟨hadj, ?_⟩, rfl⟩
          change (ord' ⟨u, huv0⟩).1 < (ord' v').1
          rw [← hord_ne ⟨u, huv0⟩, ← hord_ne v']
          exact hlt
        · rintro ⟨u', ⟨hadj, hlt⟩, rfl⟩
          refine ⟨hadj, ?_⟩
          change (ord u'.1).1 < (ord v'.1).1
          rw [hord_ne u', hord_ne v']
          exact hlt
      change S.card ≤ w - 1
      rw [hSeq, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hord' v'

/-- Any graph admitting a linear ordering with in-degree `≤ w - 1` (`w ≥ 1`) is `w`-colorable. -/
theorem colorable_of_acyclic_orient {H : SimpleGraph W} [DecidableRel H.Adj] {w : ℕ}
    (hw : 1 ≤ w) (ord : W ≃ Fin (Fintype.card W))
    (hin : ∀ v : W, (Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v)).card ≤ w - 1) :
    H.Colorable w := by
  classical
  -- Construct a proper `Fin w`-coloring by induction on the prefix length `m ≤ Fintype.card W`.
  have hprefix : ∀ m : ℕ, m ≤ Fintype.card W →
      ∃ c : W → Fin w, ∀ u v : W, (ord u).1 < m → (ord v).1 < m → H.Adj u v → c u ≠ c v := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ => ⟨0, hw⟩, fun _ _ hu => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨c, hc⟩ := ih (by omega)
      let v : W := ord.symm ⟨k, hk⟩
      have hordv : (ord v).1 = k := by simp [v]
      let inNbrs := Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v)
      let used : Finset (Fin w) := inNbrs.image c
      have hused_lt : used.card < (Finset.univ : Finset (Fin w)).card := by
        have h1 : used.card ≤ inNbrs.card := Finset.card_image_le
        have h2 : inNbrs.card ≤ w - 1 := hin v
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      have havail : ((Finset.univ : Finset (Fin w)) \ used).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin w)) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨col, hcol⟩ := havail
      have hcol_not_used : col ∉ used := (Finset.mem_sdiff.mp hcol).2
      refine ⟨Function.update c v col, fun x y hx hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ v := (H.ne_of_adj hxy).symm
        have hordy : ord y < ord v := by
          change (ord y).1 < (ord v).1
          rw [hordv]
          have hne : (ord y).1 ≠ k := fun h =>
            hyv (ord.injective (Fin.ext (by rw [h, hordv])))
          omega
        simp only [Function.update_self, Function.update_of_ne hyv]
        intro heq
        apply hcol_not_used
        exact Finset.mem_image.mpr ⟨y, by simp [inNbrs, hxy.symm, hordy], heq.symm⟩
      · by_cases hyv : y = v
        · subst hyv
          have hordx : ord x < ord v := by
            change (ord x).1 < (ord v).1
            rw [hordv]
            have hne : (ord x).1 ≠ k := fun h =>
              hxv (ord.injective (Fin.ext (by rw [h, hordv])))
            omega
          simp only [Function.update_self, Function.update_of_ne hxv]
          intro heq
          apply hcol_not_used
          exact Finset.mem_image.mpr ⟨x, by simp [inNbrs, hxy, hordx], heq⟩
        · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
          have hx' : (ord x).1 < k := by
            have hne : (ord x).1 ≠ k := fun h =>
              hxv (ord.injective (Fin.ext (by rw [h, hordv])))
            omega
          have hy' : (ord y).1 < k := by
            have hne : (ord y).1 ≠ k := fun h =>
              hyv (ord.injective (Fin.ext (by rw [h, hordv])))
            omega
          exact hc x y hx' hy' hxy
  obtain ⟨c, hc⟩ := hprefix (Fintype.card W) le_rfl
  exact ⟨SimpleGraph.Coloring.mk c (fun {u v} huv => hc u v (ord u).2 (ord v).2 huv)⟩

omit [Fintype W] [DecidableEq W] in
/-- Every nonempty subset `X` of a `w`-colorable graph contains a nonempty independent set `I ⊆ X`
with `|X| ≤ w * |I|`. -/
theorem exists_indep_subset_of_colorable {H : SimpleGraph W} {w : ℕ}
    (hcol : H.Colorable w) {X : Finset W} (hX : X.Nonempty) :
    ∃ I : Finset W, I ⊆ X ∧ I.Nonempty ∧ H.IsIndepSet (I : Set W) ∧ X.card ≤ w * I.card := by
  obtain ⟨c⟩ := hcol
  have hw_ne : (Finset.univ : Finset (Fin w)).Nonempty := by
    obtain ⟨x, _⟩ := hX
    exact ⟨c x, mem_univ _⟩
  let cls : Fin w → Finset W := fun k => X.filter (fun x => c x = k)
  obtain ⟨k₀, _, hk₀max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin w)) (fun k => (cls k).card) hw_ne
  refine ⟨cls k₀, Finset.filter_subset _ X, ?_, ?_, ?_⟩
  · have hsum : X.card = ∑ k : Fin w, (cls k).card := by
      simpa [cls] using
        (Finset.card_eq_sum_card_fiberwise (f := fun x => c x) (s := X)
          (t := (Finset.univ : Finset (Fin w))) (fun _ _ => mem_univ _))
    have hle : X.card ≤ w * (cls k₀).card := by
      calc X.card = ∑ k : Fin w, (cls k).card := hsum
        _ ≤ ∑ _k : Fin w, (cls k₀).card := Finset.sum_le_sum (fun k _ => hk₀max k (mem_univ k))
        _ = w * (cls k₀).card := by simp
    have hpos : 0 < (cls k₀).card := by
      have hXpos : 0 < X.card := Finset.card_pos.mpr hX
      by_contra h0
      have h0' : (cls k₀).card = 0 := by omega
      rw [h0', mul_zero] at hle
      omega
    exact Finset.card_pos.mp hpos
  · intro u hu v hv huv hadj
    have hcu : c u = k₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hcv : c v = k₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact c.valid hadj (hcu.trans hcv.symm)
  · have hsum : X.card = ∑ k : Fin w, (cls k).card := by
      simpa [cls] using
        (Finset.card_eq_sum_card_fiberwise (f := fun x => c x) (s := X)
          (t := (Finset.univ : Finset (Fin w))) (fun _ _ => mem_univ _))
    calc X.card = ∑ k : Fin w, (cls k).card := hsum
      _ ≤ ∑ _k : Fin w, (cls k₀).card := Finset.sum_le_sum (fun k _ => hk₀max k (mem_univ k))
      _ = w * (cls k₀).card := by simp

/-- A graph with tree decomposition bags of size `< w` (`w ≥ 1`) admits an acyclic ordering
with in-degree `≤ w - 1`, is `w`-colorable, and satisfies `|X| ≤ w * α(H[X])` on nonempty `X`. -/
theorem hasTreewidthLt_exists_acyclic_orient {H : SimpleGraph W} [DecidableRel H.Adj] {w : ℕ}
    (htw : HasTreewidthLt H w) (hw : 1 ≤ w) :
    ∃ ord : W ≃ Fin (Fintype.card W),
      (∀ v : W, (Finset.univ.filter (fun u : W => H.Adj u v ∧ ord u < ord v)).card ≤ w - 1) ∧
      H.Colorable w ∧
      (∀ X : Finset W, X.Nonempty →
        ∃ I : Finset W, I ⊆ X ∧ I.Nonempty ∧ H.IsIndepSet (I : Set W) ∧ X.card ≤ w * I.card) := by
  obtain ⟨ord, hin⟩ := hasTreewidthLt_exists_ordering htw
  have hcol : H.Colorable w := colorable_of_acyclic_orient hw ord hin
  exact ⟨ord, hin, hcol, fun X hX => exists_indep_subset_of_colorable hcol hX⟩

end BoundedTreewidth

section CorePacking

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- If `X` has independence number `≤ k` (`k ≥ 1`) and contains no `m`-connected induced
subgraph, then `|X| + m ≤ 2km`. -/
private lemma card_add_le_of_no_kConnected_subset {G : SimpleGraph V} {X : Finset V} {k m : ℕ}
    (hk : 1 ≤ k)
    (hind : IndepNumLe (G.induce (X : Set V)) k)
    (hno : ∀ U : Finset V, U ⊆ X → ¬ IsKConnected (G.induce (U : Set V)) m) :
    X.card + m ≤ 2 * k * m := by
  classical
  suffices ∀ n : ℕ, ∀ X : Finset V, X.card = n → ∀ k : ℕ, 1 ≤ k →
      IndepNumLe (G.induce (X : Set V)) k →
      (∀ U : Finset V, U ⊆ X → ¬ IsKConnected (G.induce (U : Set V)) m) →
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
      have hcardX : m < Fintype.card (X : Set V) := by
        simpa [Fintype.card_coe] using hXm
      push Not at hnotk
      obtain ⟨S', hS'card, hnotconn⟩ := hnotk hcardX
      let S : Finset V := S'.image Subtype.val
      let R : Finset V := X \ S
      have hSX : S ⊆ X := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        exact x.2
      have hScard : S.card < m := by
        rwa [Finset.card_image_of_injective _ Subtype.val_injective]
      have hRne : R.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSX]
        omega
      -- `G.induce R` is isomorphic to `deleteVerts (G.induce X) S'`, hence disconnected.
      let eR : {v : V // v ∈ R} ≃ {x : {v : V // v ∈ X} // x ∉ S'} :=
        { toFun := fun y =>
            ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩, fun hyS' =>
              (Finset.mem_sdiff.mp y.2).2 (Finset.mem_image_of_mem Subtype.val hyS')⟩
          invFun := fun z =>
            ⟨z.1.1, Finset.mem_sdiff.mpr ⟨z.1.2, fun hzS => by
              rcases Finset.mem_image.mp hzS with ⟨w, hwS', hwval⟩
              exact z.2 (Subtype.ext hwval ▸ hwS')⟩⟩
          left_inv := fun y => by ext; rfl
          right_inv := fun z => by ext; rfl }
      let isoR : G.induce (R : Set V) ≃g deleteVerts (G.induce (X : Set V)) S' :=
        { toEquiv := eR
          map_rel_iff' := fun {_ _} => Iff.rfl }
      have hRnotconn : ¬ (G.induce (R : Set V)).Connected := fun hc =>
        hnotconn (isoR.connected_iff.mp hc)
      have : Nonempty (R : Set V) := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
      have hnotpre : ¬ (G.induce (R : Set V)).Preconnected := fun hp =>
        hRnotconn ⟨hp⟩
      unfold Preconnected at hnotpre
      push Not at hnotpre
      obtain ⟨u, v, huv⟩ := hnotpre
      -- Split `R` into the component `A` of `u` and its complement `B = R \ A`.
      let A : Finset V := R.filter (fun x => ∃ hx : x ∈ R, (G.induce (R : Set V)).Reachable u ⟨x, hx⟩)
      let B : Finset V := R \ A
      have huA : u.1 ∈ A := by
        simp only [A, mem_filter]
        exact ⟨u.2, u.2, Reachable.refl u⟩
      have hvB : v.1 ∈ B := by
        simp only [B, A, mem_sdiff, mem_filter, not_and]
        exact ⟨v.2, fun _ ⟨_, hr⟩ => huv hr⟩
      have hAR : A ⊆ R := Finset.filter_subset _ R
      have hBR : B ⊆ R := Finset.sdiff_subset
      have hAX : A ⊆ X := hAR.trans Finset.sdiff_subset
      have hBX : B ⊆ X := hBR.trans Finset.sdiff_subset
      have hABdisj : Disjoint A B := disjoint_sdiff_self_right
      have hABunion : A ∪ B = R := Finset.union_sdiff_of_subset hAR
      have hXcard : X.card = A.card + B.card + S.card := by
        have hRcard : R.card = A.card + B.card := by
          rw [← hABunion, Finset.card_union_of_disjoint hABdisj]
        have hSR : R.card + S.card = X.card := by
          rw [Finset.card_sdiff_of_subset hSX]
          have := Finset.card_le_card hSX
          omega
        omega
      have hAltn : A.card < n := by
        have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨v.1, hvB⟩
        omega
      have hBltn : B.card < n := by
        have hApos : 0 < A.card := Finset.card_pos.mpr ⟨u.1, huA⟩
        omega
      -- `A` and `B` are anticomplete in `G`.
      have hanti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
        intro a ha b hb hadj
        have haR : a ∈ R := hAR ha
        have hbR : b ∈ R := hBR hb
        obtain ⟨_, hra⟩ := (Finset.mem_filter.mp ha).2
        have hab : (G.induce (R : Set V)).Adj ⟨a, haR⟩ ⟨b, hbR⟩ := hadj
        have hrb : (G.induce (R : Set V)).Reachable u ⟨b, hbR⟩ := hra.trans hab.reachable
        have hbA : b ∈ A := Finset.mem_filter.mpr ⟨hbR, hbR, hrb⟩
        exact (Finset.mem_sdiff.mp hb).2 hbA
      -- Pick maximum independent sets `IA ⊆ A` and `IB ⊆ B`.
      let FA : Finset (Finset V) := A.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))
      have hFAne : FA.Nonempty := ⟨∅, by simp [FA, SimpleGraph.IsIndepSet]⟩
      obtain ⟨IA, hIAmem, hIAmax⟩ := Finset.exists_max_image FA Finset.card hFAne
      have hIAsub : IA ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hIAmem).1
      have hIAind : G.IsIndepSet (IA : Set V) := (Finset.mem_filter.mp hIAmem).2
      let FB : Finset (Finset V) := B.powerset.filter (fun s : Finset V => G.IsIndepSet (s : Set V))
      have hFBne : FB.Nonempty := ⟨∅, by simp [FB, SimpleGraph.IsIndepSet]⟩
      obtain ⟨IB, hIBmem, hIBmax⟩ := Finset.exists_max_image FB Finset.card hFBne
      have hIBsub : IB ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hIBmem).1
      have hIBind : G.IsIndepSet (IB : Set V) := (Finset.mem_filter.mp hIBmem).2
      have hkA_pos : 1 ≤ IA.card := by
        have hsing : ({u.1} : Finset V) ∈ FA := by
          simp only [FA, mem_filter, mem_powerset, singleton_subset_iff]
          exact ⟨huA, by simp [SimpleGraph.IsIndepSet]⟩
        simpa using hIAmax {u.1} hsing
      have hkB_pos : 1 ≤ IB.card := by
        have hsing : ({v.1} : Finset V) ∈ FB := by
          simp only [FB, mem_filter, mem_powerset, singleton_subset_iff]
          exact ⟨hvB, by simp [SimpleGraph.IsIndepSet]⟩
        simpa using hIBmax {v.1} hsing
      have hindA : IndepNumLe (G.induce (A : Set V)) IA.card := by
        intro s hs
        let s' := s.image Subtype.val
        have hs'mem : s' ∈ FA := by
          simp only [FA, mem_filter, mem_powerset]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
            exact y.2
          · intro x hx y hy hxy
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
            exact hs (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') (fun h => hxy (congrArg Subtype.val h))
        have := hIAmax s' hs'mem
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have hindB : IndepNumLe (G.induce (B : Set V)) IB.card := by
        intro s hs
        let s' := s.image Subtype.val
        have hs'mem : s' ∈ FB := by
          simp only [FB, mem_filter, mem_powerset]
          refine ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
            exact y.2
          · intro x hx y hy hxy
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x', hx', rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨y', hy', rfl⟩
            exact hs (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy') (fun h => hxy (congrArg Subtype.val h))
        have := hIBmax s' hs'mem
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have hkAB : IA.card + IB.card ≤ k := by
        let IAB : Finset (X : Set V) :=
          Finset.univ.filter (fun x : (X : Set V) => x.1 ∈ IA ∪ IB)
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
        have hIAB_ind : (G.induce (X : Set V)).IsIndepSet (IAB : Set (X : Set V)) := by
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
      have hAbound := ih A.card hAltn A rfl IA.card hkA_pos hindA
        (fun U hU => hno U (hU.trans hAX))
      have hBbound := ih B.card hBltn B rfl IB.card hkB_pos hindB
        (fun U hU => hno U (hU.trans hBX))
      nlinarith

/-- Maximal core packing: given `HasTreeAlphaLe G b` (`b ≥ 1`) and `m ≥ 1`, there exists a
family of pairwise disjoint `m`-connected cores `P : Fin N → Finset V` each with independence
number `≤ b` such that the exterior `E = V \ ⋃ P` has treewidth `< 2bm`. -/
theorem exists_core_packing {G : SimpleGraph V} {b m : ℕ}
    (hb : 1 ≤ b) (hm : 1 ≤ m) (ht : HasTreeAlphaLe G b) :
    ∃ (N : ℕ) (P : Fin N → Finset V),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b) ∧
      (∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) m) ∧
      HasTreewidthLt (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V))
        (2 * b * m) := by
  classical
  obtain ⟨D, hD⟩ := ht
  let valid : Finset (Finset V) → Prop := fun ℱ =>
    Set.PairwiseDisjoint (ℱ : Set (Finset V)) id ∧
    (∀ C ∈ ℱ, ∃ t : D.I, C ⊆ D.bag t) ∧
    (∀ C ∈ ℱ, IsKConnected (G.induce (C : Set V)) m)
  let packings : Finset (Finset (Finset V)) :=
    ((Finset.univ : Finset V).powerset.powerset).filter valid
  have hne : packings.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    exact ⟨by simp, by simp, by simp⟩
  obtain ⟨ℱ, hℱmem, hℱmax⟩ := Finset.exists_max_image packings Finset.card hne
  have hℱval : valid ℱ := (Finset.mem_filter.mp hℱmem).2
  obtain ⟨hℱdisj, hℱbag, hℱconn⟩ := hℱval
  let e : {C : Finset V // C ∈ ℱ} ≃ Fin ℱ.card := ℱ.equivFin
  let N : ℕ := ℱ.card
  let P : Fin N → Finset V := fun i => (e.symm i).1
  have hbiUnion : Finset.univ.biUnion P = ℱ.biUnion id := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨(e.symm i).1, (e.symm i).2, hi⟩
    · rintro ⟨C, hC, hv⟩
      exact ⟨e ⟨C, hC⟩, by simpa [P] using hv⟩
  refine ⟨N, P, ?_, ?_, ?_, ?_⟩
  · -- Pairwise disjointness of `P`.
    intro i j hij
    have hne' : P i ≠ P j := fun heq => hij (e.symm.injective (Subtype.ext heq))
    exact hℱdisj (Finset.mem_coe.mpr (e.symm i).2) (Finset.mem_coe.mpr (e.symm j).2) hne'
  · -- Each core lies in a bag of `D`, hence has independence number `≤ b`.
    intro i s hs
    obtain ⟨t, htP⟩ := hℱbag (P i) (e.symm i).2
    let s' := s.image Subtype.val
    have hs'sub : s' ⊆ D.bag t := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact htP x.2
    have hs'ind : G.IsIndepSet (s' : Set V) := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
      exact hs (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (fun h => huv (congrArg Subtype.val h))
    rw [← Finset.card_image_of_injective s Subtype.val_injective]
    exact hD t s' hs'sub hs'ind
  · -- Each core is `m`-connected.
    intro i
    exact hℱconn (P i) (e.symm i).2
  · -- Exterior `E` has restricted tree decomposition with all bags `< 2bm`.
    let E : Finset V := Finset.univ \ Finset.univ.biUnion P
    refine ⟨{
      I := D.I
      instFintype := D.instFintype
      instDecidableEq := D.instDecidableEq
      T := D.T
      isTree := D.isTree
      bag := fun t => Finset.univ.filter (fun x : (E : Set V) => x.1 ∈ D.bag t)
      cover := fun x => by
        obtain ⟨t, ht⟩ := D.cover x.1
        exact ⟨t, by simp [ht]⟩
      edge_mem := fun u v huv => by
        obtain ⟨t, hu, hv⟩ := D.edge_mem huv
        exact ⟨t, by simpa using hu, by simpa using hv⟩
      running_intersection := fun x => by
        have heq : {t : D.I | x ∈ Finset.univ.filter (fun y : (E : Set V) => y.1 ∈ D.bag t)} =
            {t : D.I | x.1 ∈ D.bag t} := by
          ext t; simp
        rw [heq]
        exact D.running_intersection x.1
    }, ?_⟩
    intro t
    let X : Finset V := D.bag t ∩ E
    have hcardX : (Finset.univ.filter (fun x : (E : Set V) => x.1 ∈ D.bag t)).card = X.card := by
      have himg : (Finset.univ.filter (fun x : (E : Set V) => x.1 ∈ D.bag t)).image Subtype.val = X := by
        ext v
        simp only [X, mem_image, mem_filter, mem_univ, true_and, mem_inter]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
        · rintro ⟨hvbag, hvE⟩; exact ⟨⟨v, hvE⟩, hvbag, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rw [hcardX]
    have hindX : IndepNumLe (G.induce (X : Set V)) b := by
      intro s hs
      let s' := s.image Subtype.val
      have hs'sub : s' ⊆ D.bag t := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        exact (Finset.mem_inter.mp x.2).1
      have hs'ind : G.IsIndepSet (s' : Set V) := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
        exact hs (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
          (fun h => huv (congrArg Subtype.val h))
      rw [← Finset.card_image_of_injective s Subtype.val_injective]
      exact hD t s' hs'sub hs'ind
    have hnoX : ∀ U : Finset V, U ⊆ X → ¬ IsKConnected (G.induce (U : Set V)) m := by
      intro U hUX hUconn
      have hUbag : U ⊆ D.bag t := hUX.trans Finset.inter_subset_left
      have hUE : U ⊆ E := hUX.trans Finset.inter_subset_right
      have hUdisj : ∀ C ∈ ℱ, Disjoint U C := by
        intro C hC
        rw [Finset.disjoint_left]
        intro v hvU hvC
        have hvE : v ∈ E := hUE hvU
        have hvU' : v ∈ Finset.univ.biUnion P := by
          rw [hbiUnion]
          exact Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩
        exact (Finset.mem_sdiff.mp hvE).2 hvU'
      have hUnotmem : U ∉ ℱ := by
        intro hUmem
        have hself := hUdisj U hUmem
        have hUempty : U = ∅ := disjoint_self.mp hself
        have hcardpos : m < Fintype.card (U : Set V) := hUconn.1
        have hcardU : Fintype.card (U : Set V) = U.card := by simp
        rw [hcardU, hUempty, Finset.card_empty] at hcardpos
        omega
      have hins : insert U ℱ ∈ packings := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
        · intro C hC
          exact Finset.mem_powerset.mpr (Finset.subset_univ C)
        · rw [Finset.coe_insert]
          exact Set.pairwiseDisjoint_insert.mpr ⟨hℱdisj, fun C hC _ => hUdisj C hC⟩
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact ⟨t, hUbag⟩
          · exact hℱbag C hC'
        · intro C hC
          rcases Finset.mem_insert.mp hC with rfl | hC'
          · exact hUconn
          · exact hℱconn C hC'
      have hle := hℱmax (insert U ℱ) hins
      rw [Finset.card_insert_of_notMem hUnotmem] at hle
      omega
    have hbound := card_add_le_of_no_kConnected_subset hb hindX hnoX
    omega

/-- In a noncomplete `τ`-tough graph with `2τ ≥ w`, any core packing leaving exterior
treewidth `< w` must contain at least one core (`N ≥ 1`). -/
theorem core_packing_pos_of_tough {G : SimpleGraph V} {τ : ℝ} {w N : ℕ}
    {P : Fin N → Finset V}
    (hτ : IsTough G τ) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hτw : (w : ℝ) ≤ 2 * τ)
    (htw : HasTreewidthLt
      (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)) w) :
    1 ≤ N := by
  classical
  by_contra hN
  have hN0 : N = 0 := by omega
  subst hN0
  let E : Finset V := Finset.univ \ Finset.univ.biUnion P
  have hEuniv : E = Finset.univ := by
    ext v; simp [E]
  -- Transfer `HasTreewidthLt` from `G.induce E` to `G`.
  obtain ⟨D, hD⟩ := htw
  have htwG : HasTreewidthLt G w := by
    refine ⟨{
      I := D.I
      instFintype := D.instFintype
      instDecidableEq := D.instDecidableEq
      T := D.T
      isTree := D.isTree
      bag := fun i => (D.bag i).image Subtype.val
      cover := fun v => by
        have hv : v ∈ E := by rw [hEuniv]; exact mem_univ v
        obtain ⟨i, hi⟩ := D.cover ⟨v, hv⟩
        exact ⟨i, Finset.mem_image_of_mem Subtype.val hi⟩
      edge_mem := fun u v huv => by
        have hu : u ∈ E := by rw [hEuniv]; exact mem_univ u
        have hv : v ∈ E := by rw [hEuniv]; exact mem_univ v
        obtain ⟨i, hui, hvi⟩ := D.edge_mem (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv
        exact ⟨i, Finset.mem_image_of_mem Subtype.val hui,
          Finset.mem_image_of_mem Subtype.val hvi⟩
      running_intersection := fun v => by
        have hv : v ∈ E := by rw [hEuniv]; exact mem_univ v
        have heq : {i : D.I | v ∈ (D.bag i).image Subtype.val} =
            {i : D.I | (⟨v, hv⟩ : (E : Set V)) ∈ D.bag i} := by
          ext i
          simp only [Set.mem_ofPred_eq, mem_image]
          constructor
          · rintro ⟨x, hx, hxv⟩
            have : x = ⟨v, hv⟩ := Subtype.ext hxv
            exact this ▸ hx
          · intro h; exact ⟨⟨v, hv⟩, h, rfl⟩
        rw [heq]
        exact D.running_intersection ⟨v, hv⟩
    }, fun i => by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hD i⟩
  have hne : Nonempty V := by
    obtain ⟨u, _, _, _⟩ := hnc
    exact ⟨u⟩
  obtain ⟨v, hvdeg⟩ := hasTreewidthLt_exists_low_degree htwG hne
  have hmin := hτ.minDegree_ge hnc v
  have hvlt : (G.degree v : ℝ) < (w : ℝ) := by exact_mod_cast hvdeg
  linarith

/-- Combined non-empty core packing for noncomplete `τ`-tough graphs with `2τ ≥ 2bm`. -/
theorem exists_core_packing_of_tough {G : SimpleGraph V} {τ : ℝ} {b m : ℕ}
    (hb : 1 ≤ b) (hm : 1 ≤ m)
    (ht : HasTreeAlphaLe G b) (hτ : IsTough G τ)
    (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hτbm : ((2 * b * m : ℕ) : ℝ) ≤ 2 * τ) :
    ∃ (N : ℕ) (P : Fin N → Finset V),
      1 ≤ N ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b) ∧
      (∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) m) ∧
      HasTreewidthLt (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V))
        (2 * b * m) := by
  obtain ⟨N, P, hdisj, hind, hconn, htw⟩ := exists_core_packing hb hm ht
  have hN : 1 ≤ N := core_packing_pos_of_tough hτ hnc hτbm htw
  exact ⟨N, P, hN, hdisj, hind, hconn, htw⟩

end CorePacking

end BoundedTreeAlphaToughness

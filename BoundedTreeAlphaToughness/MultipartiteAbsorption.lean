import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.FlexibleAbsorption
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Rotate
import Mathlib.Tactic

/-!
# Complete Multipartite and Dense Core Absorption

Formalization of Sections 2 and 3:
1. Cyclic Hamilton cycle and path-preservation interface (`IsHamiltonCycleList`,
   `CyclicContainsPath`, `addEdge`, `hamiltonPath_of_cycle_with_edge`).
2. Lemma 2.1 (`heterogeneous_perfect_matching`): heterogeneous perfect matching on `2q`
   colored objects iff every color class has size `≤ q`.
3. Abstract single-core absorption unit interface (`OrientedUnit`) and Theorem 2.2
   (`exact_multipartite_absorption`, both directions) together with Corollary 2.5
   (`uniform_multipartite_absorption`, `uniform_multipartite_absorption_of_twoTough`).
4. Unified sequential core absorption engine (`sequential_core_absorption`), yielding
   Theorem 2.6 (`sequential_multipartite_absorption`), Corollary 2.7
   (`twoTough_multipartite_cores_absorption`), and Corollary 2.8
   (`clique_cores_absorption`, `clique_cores_absorption_hamiltonPath`).
5. Section 3 density absorption: Lemma 3.1 (`closure_preserving_matching`), Lemma 3.2
   (`density_single_core_absorption`), Theorem 3.3 (`sequential_dense_core_absorption`),
   and Corollary 3.4 (`threeQuarters_dense_cores_absorption`).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

/-! ## Section 1: Hamilton Cycle Lists, Cyclic Path Containment, and Edge-Deletion Path Extraction -/

section CyclicInterface

variable {V : Type*}

/-- A simple cyclic vertex list `L` of length `≥ 3` certifying a Hamilton cycle of `G`. -/
def IsHamiltonCycleList [Fintype V] (G : SimpleGraph V) (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧ L.IsChain G.Adj ∧
  (∃ hne : L ≠ [], G.Adj (L.getLast hne) (L.head hne)) ∧
  ∀ v : V, v ∈ L

/-- A path `p` appears intact as a contiguous cyclic segment of cyclic list `L`
(in either forward or reverse orientation). -/
def CyclicContainsPath (L p : List V) : Prop :=
  ∃ k : ℕ, p <+: L.rotate k ∨ p.reverse <+: L.rotate k

/-- Add the single edge `{u, v}` (if `u ≠ v`) to a simple graph `G`. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Multigraph port degree of core `i` induced by a list of paths `𝒲`. -/
def corePathDeg [DecidableEq V] {N : ℕ} (P : Fin N → Finset V) (𝒲 : List (List V)) (i : Fin N) : ℕ :=
  (𝒲.map (fun p =>
    if hne : p ≠ [] then
      (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
    else 0)).sum

lemma addEdge_adj {G : SimpleGraph V} {u v a b : V} :
    (addEdge G u v).Adj a b ↔ G.Adj a b ∨ (s(a, b) = s(u, v) ∧ a ≠ b) := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma le_addEdge (G : SimpleGraph V) (u v : V) : G ≤ addEdge G u v :=
  le_sup_left

lemma isHamiltonian_of_isHamiltonCycleList [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V}
    (hL : IsHamiltonCycleList G L) : G.IsHamiltonian := by
  rcases hL with ⟨hlen, hnd, hch, ⟨_, hcl⟩, hcov⟩
  exact isHamiltonian_of_cycle_list L hlen hnd hch hcl hcov

lemma cyclicContainsPath_reverse {L p : List V} :
    CyclicContainsPath L p.reverse ↔ CyclicContainsPath L p := by
  simp only [CyclicContainsPath, List.reverse_reverse, or_comm]

lemma cyclicContainsPath_rotate {L p : List V} (m : ℕ) :
    CyclicContainsPath (L.rotate m) p ↔ CyclicContainsPath L p := by
  constructor
  · rintro ⟨k, h⟩
    refine ⟨m + k, ?_⟩
    rwa [← List.rotate_rotate]
  · rintro ⟨k, h⟩
    by_cases hlen : L.length = 0
    · have hL : L = [] := List.eq_nil_of_length_eq_zero hlen
      subst hL
      exact ⟨0, by simpa using h⟩
    · have hpos : 0 < L.length := Nat.pos_of_ne_zero hlen
      let r := (L.length - m % L.length) + k
      refine ⟨r, ?_⟩
      rw [List.rotate_rotate]
      have hmod : (m + r) % L.length = k % L.length := by
        have hm := Nat.mod_lt m hpos
        dsimp [r]
        have h1 : m + (L.length - m % L.length + k) =
            (m / L.length + 1) * L.length + k := by
          have hdiv := Nat.div_add_mod m L.length
          have hmul : (m / L.length + 1) * L.length = L.length * (m / L.length) + L.length := by
            ring
          omega
        rw [h1, Nat.mul_add_mod_self_right]
      rw [← List.rotate_mod, hmod, List.rotate_mod]
      exact h

lemma cyclicContainsPath_of_infix_list {L p : List V} (h : p <:+: L) :
    CyclicContainsPath L p := by
  rcases h with ⟨pre, suf, rfl⟩
  refine ⟨pre.length, Or.inl ?_⟩
  have hrot : (pre ++ p ++ suf).rotate pre.length = (p ++ suf) ++ pre := by
    rw [List.append_assoc, List.rotate_append_length_eq]
  rw [hrot, List.append_assoc]
  exact List.prefix_append p (suf ++ pre)

lemma cyclicContainsPath_of_infix {L p q : List V}
    (hp : CyclicContainsPath L p) (hq : q <:+: p) : CyclicContainsPath L q := by
  rcases hp with ⟨k, hpref | hpref⟩
  · rcases hpref with ⟨suf, hsuf⟩
    rcases hq with ⟨a, b, rfl⟩
    have hinf : q <:+: L.rotate k := ⟨a, b ++ suf, by simpa [List.append_assoc] using hsuf⟩
    exact (cyclicContainsPath_rotate k).mp (cyclicContainsPath_of_infix_list hinf)
  · rcases hpref with ⟨suf, hsuf⟩
    rcases hq with ⟨a, b, rfl⟩
    have hrev : (a ++ q ++ b).reverse = b.reverse ++ q.reverse ++ a.reverse := by
      simp [List.append_assoc]
    have hinf : q.reverse <:+: L.rotate k := by
      refine ⟨b.reverse, a.reverse ++ suf, ?_⟩
      rw [← hsuf, hrev]
      simp [List.append_assoc]
    exact cyclicContainsPath_reverse.mp
      ((cyclicContainsPath_rotate k).mp (cyclicContainsPath_of_infix_list hinf))

lemma isHamiltonCycleList_rotate [Fintype V] {G : SimpleGraph V} {L : List V}
    (hL : IsHamiltonCycleList G L) (k : ℕ) :
    IsHamiltonCycleList G (L.rotate k) := by
  rcases hL with ⟨hlen, hnd, hch, ⟨hne, hcl⟩, hcov⟩
  have hcm : IsCyclicMatch G.Adj L := ⟨hne, hch, hcl⟩
  have hrot1 : ∀ M : List V, IsCyclicMatch G.Adj M → IsCyclicMatch G.Adj (M.rotate 1) := by
    intro M hM
    rcases M with _ | ⟨a, rest⟩
    · exact absurd rfl hM.1
    · rcases rest with _ | ⟨b, tail⟩
      · simpa using hM
      · have hne' : (b :: tail) ++ [a] ≠ [] := by simp
        have hrot_eq : (a :: b :: tail).rotate 1 = (b :: tail) ++ [a] := by simp [List.rotate_cons_succ]
        rw [hrot_eq]
        rcases hM with ⟨_, hMch, hMcl⟩
        have hab : G.Adj a b := (List.isChain_cons_cons.mp hMch).1
        have hbt : (b :: tail).IsChain G.Adj := (List.isChain_cons_cons.mp hMch).2
        have hlast_eq : (a :: b :: tail).getLast (by simp) = (b :: tail).getLast (by simp) := by simp
        have hMcl' : G.Adj ((b :: tail).getLast (by simp)) a := by simpa [hlast_eq] using hMcl
        refine ⟨hne', ?_, ?_⟩
        · exact hbt.append (List.isChain_singleton a) (fun x hx y hy => by
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b tail)] at hx
            simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
            subst hx hy
            exact hMcl')
        · rw [List.getLast_append_singleton, List.head_append_of_ne_nil (List.cons_ne_nil b tail)]
          exact hab
  have hrot_k : ∀ n : ℕ, IsCyclicMatch G.Adj (L.rotate n) := by
    intro n
    induction n with
    | zero => simpa using hcm
    | succ n ih =>
      rw [← List.rotate_rotate]
      exact hrot1 _ ih
  rcases hrot_k k with ⟨hne', hch', hcl'⟩
  refine ⟨by simpa using hlen, (List.nodup_rotate).mpr hnd, hch', ⟨hne', hcl'⟩, fun v => ?_⟩
  exact List.mem_rotate.mpr (hcov v)

lemma isHamiltonCycleList_reverse [Fintype V] {G : SimpleGraph V} {L : List V}
    (hL : IsHamiltonCycleList G L) :
    IsHamiltonCycleList G L.reverse := by
  rcases hL with ⟨hlen, hnd, hch, ⟨hne, hcl⟩, hcov⟩
  refine ⟨by simpa using hlen, List.nodup_reverse.mpr hnd,
    List.isChain_reverse.mpr (hch.imp fun _ _ h => h.symm), ?_, fun v => List.mem_reverse.mpr (hcov v)⟩
  refine ⟨List.reverse_ne_nil_iff.mpr hne, ?_⟩
  rw [List.getLast_reverse, List.head_reverse]
  exact hcl.symm

/-- Deleting an edge `u - v` that appears consecutively in a Hamilton cycle of `addEdge G u v`
yields a Hamiltonian `u`-`v` path in `G` using only original edges of `G`. -/
theorem hamiltonPath_of_cycle_with_edge [Fintype V] [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (_huv : u ≠ v) {L : List V}
    (hL : IsHamiltonCycleList (addEdge G u v) L)
    (huv_mem : CyclicContainsPath L [u, v]) :
    ∃ w : G.Walk u v, w.IsHamiltonian := by
  -- Extract a rotation `M` of `L` or `L.reverse` starting with `v :: u :: rest`,
  -- then rotate by 1 to obtain a path `u :: rest ++ [v]` avoiding the edge `{u, v}`.
  have hfrom_vu : ∀ M : List V, IsHamiltonCycleList (addEdge G u v) M →
      [v, u] <+: M → ∃ w : G.Walk u v, w.IsHamiltonian := by
    intro M hM hpref
    rcases hpref with ⟨rest, rfl⟩
    have hM1 := isHamiltonCycleList_rotate hM 1
    have hrot_eq : ([v, u] ++ rest).rotate 1 = (u :: rest) ++ [v] := by
      simp [List.rotate_cons_succ]
    rw [hrot_eq] at hM1
    rcases hM1 with ⟨_, hnd, hch, _, hcov⟩
    let P := (u :: rest) ++ [v]
    have hP_ne : P ≠ [] := by simp [P]
    have hP_head : P.head hP_ne = u := by simp [P]
    have hP_last : P.getLast hP_ne = v := by simp [P]
    have hP_chG : P.IsChain G.Adj := by
      rw [List.isChain_iff_getElem] at hch ⊢
      intro i hi
      have hadj := hch i hi
      rcases addEdge_adj.mp hadj with hG | ⟨hsym, _⟩
      · exact hG
      · exfalso
        have hu_idx : P[0]'(by simp [P]) = u := by simp [P]
        have hv_idx : P[P.length - 1]'(by simp [P]) = v := by
          rw [← List.getLast_eq_getElem]; exact hP_last
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi0 : i = 0 :=
            (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hu_idx.symm)
          have hi1 : i + 1 = P.length - 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (h2.trans hv_idx.symm)
          have hlen3 : 3 ≤ P.length := by
            have := hM.1; simp [P] at this ⊢; omega
          omega
        · have hi0 : i = P.length - 1 :=
            (List.Nodup.getElem_inj_iff hnd).mp (h1.trans hv_idx.symm)
          omega
    let w0 := walkOfChain G P hP_ne hP_chG
    let w : G.Walk u v := w0.copy hP_head hP_last
    refine ⟨w, ?_⟩
    have hsupp : w.support = P := by
      rw [Walk.support_copy, walkOfChain_support]
    have hpath : w.IsPath := (Walk.isPath_def w).mpr (by rw [hsupp]; exact hnd)
    exact hpath.isHamiltonian_of_mem fun x => by rw [hsupp]; exact hcov x
  rcases huv_mem with ⟨k, hpref | hpref⟩
  · have hMk := isHamiltonCycleList_rotate hL k
    rcases hpref with ⟨rest, hrot⟩
    have hrev := isHamiltonCycleList_reverse hMk
    have hrev_eq : (L.rotate k).reverse = rest.reverse ++ [v, u] := by
      rw [← hrot]; simp
    have hrev_rot := isHamiltonCycleList_rotate hrev rest.reverse.length
    have hrot2 : (L.rotate k).reverse.rotate rest.reverse.length = [v, u] ++ rest.reverse := by
      rw [hrev_eq, List.rotate_append_length_eq]
    rw [hrot2] at hrev_rot
    exact hfrom_vu _ hrev_rot (List.prefix_append [v, u] rest.reverse)
  · exact hfrom_vu _ (isHamiltonCycleList_rotate hL k) (by simpa using hpref)

end CyclicInterface

/-! ## Section 2: Lemma 2.1 — Heterogeneous Perfect Matching -/

section HeterogeneousMatching

/-- `M` is a heterogeneous perfect matching on `S` with respect to coloring `color`:
it restricts to a fixed-point-free involution on `S` pairing only differently colored objects. -/
def IsHeterogeneousMatchingOn {α κ : Type*} (S : Finset α) (color : α → κ) (M : α → α) : Prop :=
  (∀ x ∈ S, M x ∈ S) ∧
  (∀ x ∈ S, M (M x) = x) ∧
  (∀ x ∈ S, M x ≠ x) ∧
  (∀ x ∈ S, color (M x) ≠ color x)

/-- Global heterogeneous perfect matching on a finite type `α`. -/
def IsHeterogeneousMatching {α κ : Type*} (color : α → κ) (M : α → α) : Prop :=
  (∀ x, M (M x) = x) ∧ (∀ x, M x ≠ x) ∧ (∀ x, color (M x) ≠ color x)

/-- **Lemma 2.1 (Finset form):** A finite set `S` of `2 * q` colored objects admits a
heterogeneous perfect matching iff every color class in `S` has size at most `q`. -/
theorem heterogeneous_perfect_matching_finset {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (q : ℕ) (S : Finset α) (hcard : S.card = 2 * q) (color : α → κ) :
    (∃ M : α → α, IsHeterogeneousMatchingOn S color M) ↔
    ∀ c : κ, (S.filter (fun x => color x = c)).card ≤ q := by
  constructor
  · rintro ⟨M, hmem, hinv, _, hcol⟩ c
    let Sc := S.filter (fun x => color x = c)
    have hsub : Sc.image M ⊆ S \ Sc := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hxc : color x = c := (Finset.mem_filter.mp hx).2
      refine Finset.mem_sdiff.mpr ⟨hmem x hxS, fun h => ?_⟩
      exact hcol x hxS ((Finset.mem_filter.mp h).2.trans hxc.symm)
    have hinj : Set.InjOn M (Sc : Set α) := by
      intro x hx y hy hxy
      have hxS : x ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hyS : y ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      calc x = M (M x) := (hinv x hxS).symm
        _ = M (M y) := congrArg M hxy
        _ = y := hinv y hyS
    have hle1 : Sc.card ≤ (S \ Sc).card := by
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hSc_sub : Sc ⊆ S := Finset.filter_subset _ S
    have hadd : (S \ Sc).card + Sc.card = S.card := Finset.card_sdiff_add_card_eq_card hSc_sub
    dsimp [Sc] at hle1 hadd
    omega
  · revert S
    induction q with
    | zero =>
      intro S hcard _
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS
      exact ⟨id, by simp [IsHeterogeneousMatchingOn]⟩
    | succ q ih =>
      intro S hcard hbound
      let f : κ → ℕ := fun c => (S.filter (fun x => color x = c)).card
      let cols : Finset κ := S.image color
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hcols_ne : cols.Nonempty := hS_ne.image color
      obtain ⟨c₁, hc₁_mem, hc₁_max⟩ := Finset.exists_max_image cols f hcols_ne
      have hcols2_ne : (cols.erase c₁).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ x ∈ S, color x = c₁ := by
          intro x hx
          have hmem : color x ∈ cols := Finset.mem_image_of_mem color hx
          by_contra hne
          have : color x ∈ cols.erase c₁ := Finset.mem_erase.mpr ⟨hne, hmem⟩
          rw [hempty] at this
          exact Finset.notMem_empty _ this
        have hfc1 : (S.filter (fun x => color x = c₁)).card = S.card := by
          rw [Finset.filter_true_of_mem hall]
        have := hbound c₁
        omega
      obtain ⟨c₂, hc₂_mem, hc₂_max⟩ := Finset.exists_max_image (cols.erase c₁) f hcols2_ne
      have hc21 : c₂ ≠ c₁ := Finset.ne_of_mem_erase hc₂_mem
      have hc₂_cols : c₂ ∈ cols := Finset.mem_of_mem_erase hc₂_mem
      obtain ⟨a, haS, hac₁⟩ := Finset.mem_image.mp hc₁_mem
      obtain ⟨b, hbS, hbc₂⟩ := Finset.mem_image.mp hc₂_cols
      have hab : a ≠ b := fun h => hc21 (hbc₂.symm.trans (h ▸ hac₁))
      let S' : Finset α := (S.erase a).erase b
      have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hS'_card : S'.card = 2 * q := by
        dsimp [S']
        rw [Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem haS]
        omega
      have hbound' : ∀ c : κ, (S'.filter (fun x => color x = c)).card ≤ q := by
        intro c
        by_cases h1 : c = c₁
        · have ha_in : a ∈ S.filter (fun x => color x = c) :=
            Finset.mem_filter.mpr ⟨haS, hac₁.trans h1.symm⟩
          have hsub : S'.filter (fun x => color x = c) ⊆
              (S.filter (fun x => color x = c)).erase a := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxS', hxc⟩
            have hx1 := Finset.mem_of_mem_erase hxS'
            exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx1,
              Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hx1, hxc⟩⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem ha_in] at hle
          have := hbound c
          omega
        · by_cases h2 : c = c₂
          · have hb_in : b ∈ S.filter (fun x => color x = c) :=
              Finset.mem_filter.mpr ⟨hbS, hbc₂.trans h2.symm⟩
            have hsub : S'.filter (fun x => color x = c) ⊆
                (S.filter (fun x => color x = c)).erase b := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxS', hxc⟩
              exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxS',
                Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxS'), hxc⟩⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hb_in] at hle
            have := hbound c
            omega
          · have hsub : S'.filter (fun x => color x = c) ⊆ S.filter (fun x => color x = c) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxS', hxc⟩
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxS'), hxc⟩
            have hle_fc : (S'.filter (fun x => color x = c)).card ≤ f c :=
              Finset.card_le_card hsub
            by_contra hgt
            push Not at hgt
            have hfc_ge : q + 1 ≤ f c := by omega
            have hc_cols : c ∈ cols := by
              have hne : (S.filter (fun x => color x = c)).Nonempty :=
                Finset.card_pos.mp (by dsimp [f] at hfc_ge; omega)
              obtain ⟨x, hx⟩ := hne
              rcases Finset.mem_filter.mp hx with ⟨hxS, hxc⟩
              exact Finset.mem_image.mpr ⟨x, hxS, hxc⟩
            have hfc2_ge : q + 1 ≤ f c₂ :=
              le_trans hfc_ge (hc₂_max c (Finset.mem_erase.mpr ⟨h1, hc_cols⟩))
            have hfc1_ge : q + 1 ≤ f c₁ :=
              le_trans hfc2_ge (hc₁_max c₂ hc₂_cols)
            let A₁ := S.filter (fun x => color x = c₁)
            let A₂ := S.filter (fun x => color x = c₂)
            let A₃ := S.filter (fun x => color x = c)
            have hd12 : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun _ _ h1' h2' =>
              hc21 (h2'.symm.trans h1')
            have hd13 : Disjoint A₁ A₃ := Finset.disjoint_filter.mpr fun _ _ h1' h3' =>
              h1 (h3'.symm.trans h1')
            have hd23 : Disjoint A₂ A₃ := Finset.disjoint_filter.mpr fun _ _ h2' h3' =>
              h2 (h3'.symm.trans h2')
            have hsub3 : A₁ ∪ (A₂ ∪ A₃) ⊆ S :=
              Finset.union_subset (Finset.filter_subset _ S)
                (Finset.union_subset (Finset.filter_subset _ S) (Finset.filter_subset _ S))
            have hcard3 : (A₁ ∪ (A₂ ∪ A₃)).card = f c₁ + f c₂ + f c := by
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
                Finset.card_union_of_disjoint hd23]
              dsimp [f, A₁, A₂, A₃]; omega
            have hleS : f c₁ + f c₂ + f c ≤ S.card := hcard3 ▸ Finset.card_le_card hsub3
            omega
      obtain ⟨M', hM'_mem, hM'_inv, hM'_ne, hM'_col⟩ := ih S' hS'_card hbound'
      let M : α → α := fun x => if x = a then b else if x = b then a else M' x
      refine ⟨M, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · simp [M, hxa, hbS]
        · by_cases hxb : x = b
          · subst hxb; simp [M, hab.symm, haS]
          · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            have hMx := hM'_mem x hxS'
            simp only [M, hxa, hxb, ↓reduceIte]
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hMx)
      · intro x hx
        by_cases hxa : x = a
        · simp [M, hxa, hab.symm]
        · by_cases hxb : x = b
          · subst hxb; simp [M, hab.symm]
          · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            have hMx := hM'_mem x hxS'
            have hMx_b : M' x ≠ b := Finset.ne_of_mem_erase hMx
            have hMx_a : M' x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hMx)
            simp [M, hxa, hxb, hMx_a, hMx_b, hM'_inv x hxS']
      · intro x hx
        by_cases hxa : x = a
        · simp [M, hxa, hab.symm]
        · by_cases hxb : x = b
          · subst hxb; simp [M, hab.symm, hab]
          · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            simp [M, hxa, hxb, hM'_ne x hxS']
      · intro x hx
        by_cases hxa : x = a
        · subst hxa
          simp only [M, ↓reduceIte]
          rw [hac₁, hbc₂]; exact hc21
        · by_cases hxb : x = b
          · subst hxb
            simp only [M, hxa, ↓reduceIte]
            rw [hac₁, hbc₂]; exact hc21.symm
          · have hxS' : x ∈ S' := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
            simp [M, hxa, hxb, hM'_col x hxS']

/-- **Lemma 2.1 (`heterogeneous_perfect_matching`):** Given `2 * q` labelled objects (`q ≥ 1`)
with coloring `color`, there exists a fixed-point-free involution pairing only objects of
different colors if and only if every color class has size at most `q`. -/
theorem heterogeneous_perfect_matching {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]
    (q : ℕ) (_hq : 1 ≤ q) (hcard : Fintype.card α = 2 * q) (color : α → κ) :
    (∃ M : α → α, IsHeterogeneousMatching color M) ↔
    ∀ c : κ, (Finset.univ.filter (fun x : α => color x = c)).card ≤ q := by
  have h := heterogeneous_perfect_matching_finset q (Finset.univ : Finset α)
    (by simpa using hcard) color
  rw [← h]
  constructor
  · rintro ⟨M, hinv, hne, hcol⟩
    exact ⟨M, fun _ _ => Finset.mem_univ _, fun x _ => hinv x, fun x _ => hne x, fun x _ => hcol x⟩
  · rintro ⟨M, _, hinv, hne, hcol⟩
    exact ⟨M, fun x => hinv x (Finset.mem_univ _), fun x => hne x (Finset.mem_univ _),
      fun x => hcol x (Finset.mem_univ _)⟩

end HeterogeneousMatching

/-! ## Section 3: Abstract Core Units, Theorem 2.2, and Corollary 2.5 -/

section MultipartiteSingleCore

variable {V : Type*}

/-- An oriented absorption unit for a single core: either an external unit `(u, v, data)` traversed
from `u` to `v` (`rev = false`) or reversed (`rev = true`, storing the traversed `(u, v)` in order),
or an unused singleton core vertex `x`. -/
inductive OrientedUnit (V α : Type*) where
  | ext (u v : V) (data : α) (rev : Bool)
  | single (x : V)

def OrientedUnit.left {α : Type*} : OrientedUnit V α → V
  | .ext u _ _ _ => u
  | .single x => x

def OrientedUnit.right {α : Type*} : OrientedUnit V α → V
  | .ext _ v _ _ => v
  | .single x => x

/-- Recover the original unoriented `(u, v, data)` triple from an `ext` unit. -/
def OrientedUnit.unorientExt {α : Type*} : OrientedUnit V α → Option (V × V × α)
  | .ext u v data false => some (u, v, data)
  | .ext u v data true => some (v, u, data)
  | .single _ => none

/-- Extract the vertex from a `single` unit. -/
def OrientedUnit.getSingle {α : Type*} : OrientedUnit V α → Option V
  | .ext _ _ _ _ => none
  | .single x => some x

/-- List of all `2 * units.length` physical endpoints of external units. -/
def unitEndpoints {α : Type*} (units : List (V × V × α)) : List V :=
  units.flatMap (fun u => [u.1, u.2.1])

lemma unitEndpoints_length {α : Type*} (units : List (V × V × α)) :
    (unitEndpoints units).length = 2 * units.length := by
  induction units with
  | nil => simp [unitEndpoints]
  | cons u us ih => simp [unitEndpoints] at ih ⊢; omega

/-- Valid endpoint specification for external units attached to a core `P_set`:
all `2 * units.length` endpoints are pairwise distinct and lie in `P_set`. -/
def ValidCoreUnits {α : Type*} (P_set : Finset V) (units : List (V × V × α)) : Prop :=
  (unitEndpoints units).Nodup ∧ ∀ x ∈ unitEndpoints units, x ∈ P_set

/-- `C` is a valid cyclic absorption of `units` across core `P_set` using only edges of `G`
between consecutive units. -/
def ValidCoreAbsorption [DecidableEq V] {α : Type*} (G : SimpleGraph V) (P_set : Finset V)
    (units : List (V × V × α)) (C : List (OrientedUnit V α)) : Prop :=
  2 ≤ C.length ∧
  IsCyclicMatch (fun c₁ c₂ => G.Adj c₁.right c₂.left) C ∧
  (C.filterMap OrientedUnit.unorientExt).Perm units ∧
  (C.filterMap OrientedUnit.getSingle).Nodup ∧
  (C.filterMap OrientedUnit.getSingle).toFinset = P_set \ (unitEndpoints units).toFinset

private lemma getLast_tail_eq {α : Type*} :
    ∀ (p : List α) (h1 : p.tail ≠ []) (h2 : p ≠ []), p.tail.getLast h1 = p.getLast h2
  | [], _, h2 => absurd rfl h2
  | _ :: rest, h1, _ => by
    have hrest : rest ≠ [] := by simpa using h1
    simp [List.getLast_cons hrest]

/-- Flattening a cyclic list of pairwise vertex-disjoint nonempty `G.Adj`-chains whose consecutive
endpoints are adjacent in `G` yields a simple cyclic `G.Adj`-chain. -/
lemma flatten_cyclic_chains [DecidableEq V] {G : SimpleGraph V} {Ls : List (List V)}
    (hLs_props : ∀ s ∈ Ls, ∃ _ : s ≠ [], s.Nodup ∧ s.IsChain G.Adj)
    (hLs_pw : Ls.Pairwise (fun s₁ s₂ => Disjoint s₁.toFinset s₂.toFinset))
    (hLs_cyc : IsCyclicMatch
      (fun s₁ s₂ => ∃ h1 : s₁ ≠ [], ∃ h2 : s₂ ≠ [], G.Adj (s₁.getLast h1) (s₂.head h2)) Ls) :
    Ls.flatten.Nodup ∧
    Ls.flatten.IsChain G.Adj ∧
    (∃ hne : Ls.flatten ≠ [], G.Adj (Ls.flatten.getLast hne) (Ls.flatten.head hne)) ∧
    (∀ s ∈ Ls, s <:+: Ls.flatten) := by
  have hnodup : ∀ (M : List (List V)),
      (∀ s ∈ M, s.Nodup) →
      M.Pairwise (fun s₁ s₂ => Disjoint s₁.toFinset s₂.toFinset) →
      M.flatten.Nodup := by
    intro M
    induction M with
    | nil => intros; simp
    | cons s M ih =>
      intro hnd hpw
      simp only [List.flatten_cons, List.nodup_append]
      rw [List.pairwise_cons] at hpw
      refine ⟨hnd s (by simp), ih (fun t ht => hnd t (by simp [ht])) hpw.2, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rcases List.mem_flatten.mp hy with ⟨t, ht, hxt⟩
      exact Finset.disjoint_left.mp (hpw.1 t ht) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hxt)
  have hchain_and_ends : ∀ (M : List (List V)) (hM : M ≠ [])
      (hprops : ∀ s ∈ M, ∃ _ : s ≠ [], s.IsChain G.Adj),
      M.IsChain (fun s₁ s₂ => ∃ h1 : s₁ ≠ [], ∃ h2 : s₂ ≠ [], G.Adj (s₁.getLast h1) (s₂.head h2)) →
      ∃ hfl : M.flatten ≠ [],
        M.flatten.IsChain G.Adj ∧
        M.flatten.head hfl = (M.head hM).head (hprops (M.head hM) (List.head_mem hM)).1 ∧
        M.flatten.getLast hfl = (M.getLast hM).getLast (hprops (M.getLast hM) (List.getLast_mem hM)).1 := by
    intro M
    induction M with
    | nil => intro h; exact absurd rfl h
    | cons s M ih =>
      intro _ hprops hch
      obtain ⟨hs_ne, hs_ch⟩ := hprops s (by simp)
      cases M with
      | nil =>
        refine ⟨by simpa using hs_ne, by simpa using hs_ch, by simp, by simp⟩
      | cons t rest =>
        have htr_ne : t :: rest ≠ [] := List.cons_ne_nil t rest
        obtain ⟨hfl_tr, hch_tr, hhd_tr, hlt_tr⟩ := ih htr_ne
          (fun x hx => hprops x (List.mem_cons_of_mem s hx))
          (List.isChain_cons_cons.mp hch).2
        obtain ⟨_, ht_ne, hadj_st⟩ := (List.isChain_cons_cons.mp hch).1
        have hfl_ne : (s :: t :: rest).flatten ≠ [] := by
          simp [List.flatten_cons, hs_ne]
        refine ⟨hfl_ne, ?_, ?_, ?_⟩
        · rw [List.flatten_cons]
          refine hs_ch.append hch_tr ?_
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hs_ne] at hx
          rw [List.head?_eq_some_head hfl_tr] at hy
          simp only [Option.mem_def, Option.some.injEq] at hx hy
          subst hx hy
          rw [hhd_tr]
          simpa using hadj_st
        · simp [List.flatten_cons, List.head_append_of_ne_nil hs_ne]
        · change (s ++ (t :: rest).flatten).getLast _ = _
          rw [List.getLast_append_of_ne_nil _ hfl_tr, hlt_tr]
          simp
  have hinf : ∀ s ∈ Ls, s <:+: Ls.flatten := by
    intro s hs
    rcases List.append_of_mem hs with ⟨pre, suf, rfl⟩
    exact ⟨pre.flatten, suf.flatten, by simp [List.flatten_append]⟩
  obtain ⟨hfl_ne, hfl_ch, hfl_hd, hfl_lt⟩ := hchain_and_ends Ls hLs_cyc.1
    (fun s hs => let ⟨h1, _, h3⟩ := hLs_props s hs; ⟨h1, h3⟩) hLs_cyc.2.1
  obtain ⟨h1, h2, hcl⟩ := hLs_cyc.2.2
  refine ⟨hnodup Ls (fun s hs => (hLs_props s hs).2.1) hLs_pw, hfl_ch, ⟨hfl_ne, ?_⟩, hinf⟩
  rw [hfl_lt, hfl_hd]
  exact hcl

/-- Expand a single-core `ValidCoreAbsorption` of a path family `𝒲` into a Hamilton cycle list
containing every path of `𝒲` intact. -/
theorem expand_validCoreAbsorption_single [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P_set : Finset V} (hP_card : 3 ≤ P_set.card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲)
    (toSpec : List V → V × V × List V)
    (htoSpec : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], toSpec p = (p.head hne, p.getLast hne, p))
    (C : List (OrientedUnit V (List V)))
    (hC : ValidCoreAbsorption G P_set (𝒲.map toSpec) C) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  rcases hC with ⟨_, hC_cyc, hC_ext_perm, hC_sing_nd, hC_sing_set⟩
  let expand : OrientedUnit V (List V) → List V
    | .ext _ _ p false => p
    | .ext _ _ p true => p.reverse
    | .single x => [x]
  let Ls : List (List V) := C.map expand
  have hmem_ext : ∀ u v p rev, OrientedUnit.ext u v p rev ∈ C →
      p ∈ 𝒲 ∧ (∃ hne : p ≠ [], (if rev then (p.getLast hne, p.head hne) else (p.head hne, p.getLast hne)) = (u, v)) := by
    intro u v p rev hc
    have hfm : (OrientedUnit.ext u v p rev).unorientExt = some (if rev then (v, u, p) else (u, v, p)) := by
      cases rev <;> rfl
    have hmem_map : (if rev then (v, u, p) else (u, v, p)) ∈ 𝒲.map toSpec :=
      hC_ext_perm.subset (List.mem_filterMap.mpr ⟨_, hc, hfm⟩)
    rcases List.mem_map.mp hmem_map with ⟨q, hqW, hq_eq⟩
    have hq_ne : q ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len q hqW; omega)
    rw [htoSpec q hqW hq_ne] at hq_eq
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hq_eq
      rcases hq_eq with ⟨h1, h2, rfl⟩
      exact ⟨hqW, hq_ne, by simp [h1, h2]⟩
    · simp only [↓reduceIte, Prod.mk.injEq] at hq_eq
      rcases hq_eq with ⟨h1, h2, rfl⟩
      exact ⟨hqW, hq_ne, by simp [h1, h2]⟩
  have hexpand_ends : ∀ c ∈ C, ∃ hne : expand c ≠ [],
      (expand c).head hne = c.left ∧ (expand c).getLast hne = c.right ∧
      (expand c).Nodup ∧ (expand c).IsChain G.Adj := by
    intro c hc
    cases c with
    | single x =>
      exact ⟨by simp [expand], rfl, rfl, List.nodup_singleton x, List.isChain_singleton x⟩
    | ext u v p rev =>
      obtain ⟨hpW, hpne, hends⟩ := hmem_ext u v p rev hc
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hends
        exact ⟨hpne, hends.1, hends.2, h𝒲_nd p hpW, h𝒲_ch p hpW⟩
      · simp only [↓reduceIte, Prod.mk.injEq] at hends
        refine ⟨List.reverse_ne_nil_iff.mpr hpne, ?_, ?_,
          List.nodup_reverse.mpr (h𝒲_nd p hpW),
          List.isChain_reverse.mpr ((h𝒲_ch p hpW).imp fun _ _ h => h.symm)⟩
        · simp [expand, OrientedUnit.left, List.head_reverse, hends.1]
        · simp [expand, OrientedUnit.right, List.getLast_reverse, hends.2]
  have hports_eq : (unitEndpoints (𝒲.map toSpec)).toFinset = P_set ∩ listPathVerts 𝒲 := by
    ext x
    simp only [List.mem_toFinset, unitEndpoints, List.mem_flatMap, List.mem_map,
      Finset.mem_inter, mem_listPathVerts]
    constructor
    · rintro ⟨_, ⟨p, hpW, rfl⟩, hx⟩
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
      rw [htoSpec p hpW hpne] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨(h𝒲_ep p hpW hpne).1, p, hpW, List.head_mem hpne⟩
      · exact ⟨(h𝒲_ep p hpW hpne).2, p, hpW, List.getLast_mem hpne⟩
    · rintro ⟨hxP, p, hpW, hxp⟩
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
      have hlen2 := h𝒲_len p hpW
      have hep_or : x = p.head hpne ∨ x = p.getLast hpne := by
        by_contra hneither
        push Not at hneither
        have hmem_tl : x ∈ p.tail := by
          have hcons := (List.cons_head_tail hpne).symm
          rw [hcons, List.mem_cons] at hxp
          exact hxp.resolve_left hneither.1
        have htl_ne : p.tail ≠ [] := by
          cases hp : p with
          | nil => exact absurd hp hpne
          | cons a rest =>
            cases rest with
            | nil => simp [hp] at hlen2
            | cons b rs => simp
        have hmem_dl : x ∈ p.tail.dropLast := by
          have hsnoc := (List.dropLast_append_getLast htl_ne).symm
          rw [hsnoc, List.mem_append, List.mem_singleton] at hmem_tl
          refine hmem_tl.resolve_right ?_
          intro hlast
          exact hneither.2 (hlast.trans (getLast_tail_eq p htl_ne hpne))
        exact h𝒲_int p hpW x hmem_dl hxP
      refine ⟨toSpec p, ⟨p, hpW, rfl⟩, ?_⟩
      rw [htoSpec p hpW hpne]
      simp [hep_or]
  have hLs_pw : Ls.Pairwise (fun s₁ s₂ => Disjoint s₁.toFinset s₂.toFinset) := by
    rw [List.pairwise_map]
    have hpw_ext : (C.filterMap OrientedUnit.unorientExt).Pairwise
        (fun a b => Disjoint a.2.2.toFinset b.2.2.toFinset) := by
      refine (hC_ext_perm.pairwise_iff (fun h => h.symm)).mpr ?_
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ h𝒲_pw
      intro p q hp hq hdisj
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hp; omega)
      have hqne : q ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len q hq; omega)
      rw [htoSpec p hp hpne, htoSpec q hq hqne]
      exact hdisj
    have hpw_gen : ∀ (M : List (OrientedUnit V (List V))),
        (∀ c ∈ M, c ∈ C) →
        (M.filterMap OrientedUnit.unorientExt).Pairwise
          (fun a b => Disjoint a.2.2.toFinset b.2.2.toFinset) →
        (M.filterMap OrientedUnit.getSingle).Nodup →
        M.Pairwise (fun c₁ c₂ => Disjoint (expand c₁).toFinset (expand c₂).toFinset) := by
      intro M
      induction M with
      | nil => intros; exact List.Pairwise.nil
      | cons c M ih =>
        intro hMC hpe hns
        rw [List.pairwise_cons]
        rcases c with ⟨u, v, p, rev⟩ | x
        · have hns' : (M.filterMap OrientedUnit.getSingle).Nodup := hns
          have hfm_c : (OrientedUnit.ext u v p rev).unorientExt =
              some (if rev then (v, u, p) else (u, v, p)) := by cases rev <;> rfl
          have hpe_cons : (∀ b ∈ M.filterMap OrientedUnit.unorientExt,
              Disjoint p.toFinset b.2.2.toFinset) ∧
              (M.filterMap OrientedUnit.unorientExt).Pairwise
                (fun a b => Disjoint a.2.2.toFinset b.2.2.toFinset) := by
            have h1 : ((OrientedUnit.ext u v p rev :: M).filterMap OrientedUnit.unorientExt) =
                (if rev then (v, u, p) else (u, v, p)) :: M.filterMap OrientedUnit.unorientExt := by
              simp [hfm_c]
            rw [h1, List.pairwise_cons] at hpe
            refine ⟨fun b hb => ?_, hpe.2⟩
            have := hpe.1 b hb
            cases rev <;> simpa using this
          refine ⟨fun c₂ hc₂ => ?_, ih (fun d hd => hMC d (List.mem_cons_of_mem _ hd)) hpe_cons.2 hns'⟩
          obtain ⟨hpW, _, _⟩ := hmem_ext u v p rev (hMC _ (by simp))
          rcases c₂ with ⟨u₂, v₂, p₂, rev₂⟩ | y
          · have hfm2 : (OrientedUnit.ext u₂ v₂ p₂ rev₂).unorientExt =
                some (if rev₂ then (v₂, u₂, p₂) else (u₂, v₂, p₂)) := by cases rev₂ <;> rfl
            have hdisj := hpe_cons.1 _ (List.mem_filterMap.mpr ⟨_, hc₂, hfm2⟩)
            have hdisj' : Disjoint p.toFinset p₂.toFinset := by
              cases rev₂ <;> simpa using hdisj
            cases rev <;> cases rev₂ <;> simpa [expand] using hdisj'
          · have hy_sing : y ∈ P_set \ (unitEndpoints (𝒲.map toSpec)).toFinset := by
              rw [← hC_sing_set, List.mem_toFinset]
              exact List.mem_filterMap.mpr ⟨.single y, hMC _ (List.mem_cons_of_mem _ hc₂), rfl⟩
            rw [hports_eq] at hy_sing
            have hyp : y ∉ p := by
              intro hmem
              have hyP := (Finset.mem_sdiff.mp hy_sing).1
              have hy_not := (Finset.mem_sdiff.mp hy_sing).2
              exact hy_not (Finset.mem_inter.mpr ⟨hyP, mem_listPathVerts.mpr ⟨p, hpW, hmem⟩⟩)
            cases rev <;> simpa [expand] using hyp
        · have hns' : x ∉ M.filterMap OrientedUnit.getSingle ∧
              (M.filterMap OrientedUnit.getSingle).Nodup := by
            simpa [OrientedUnit.getSingle] using hns
          have hpe' : (M.filterMap OrientedUnit.unorientExt).Pairwise
              (fun a b => Disjoint a.2.2.toFinset b.2.2.toFinset) := hpe
          refine ⟨fun c₂ hc₂ => ?_, ih (fun d hd => hMC d (List.mem_cons_of_mem _ hd)) hpe' hns'.2⟩
          have hx_sing : x ∈ P_set \ (unitEndpoints (𝒲.map toSpec)).toFinset := by
            rw [← hC_sing_set, List.mem_toFinset]
            exact List.mem_filterMap.mpr ⟨.single x, hMC _ (by simp), rfl⟩
          rw [hports_eq] at hx_sing
          rcases c₂ with ⟨u, v, p, rev⟩ | y
          · obtain ⟨hpW, _, _⟩ := hmem_ext u v p rev (hMC _ (List.mem_cons_of_mem _ hc₂))
            have hxp : x ∉ p := by
              intro hmem
              have hxP := (Finset.mem_sdiff.mp hx_sing).1
              have hx_not := (Finset.mem_sdiff.mp hx_sing).2
              exact hx_not (Finset.mem_inter.mpr ⟨hxP, mem_listPathVerts.mpr ⟨p, hpW, hmem⟩⟩)
            cases rev <;> simpa [expand] using hxp
          · simp only [expand, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.disjoint_singleton]
            intro hxy
            subst hxy
            exact hns'.1 (List.mem_filterMap.mpr ⟨.single x, hc₂, rfl⟩)
    exact hpw_gen C (fun _ h => h) hpw_ext hC_sing_nd
  have hLs_cyc : IsCyclicMatch
      (fun s₁ s₂ => ∃ h1 : s₁ ≠ [], ∃ h2 : s₂ ≠ [], G.Adj (s₁.getLast h1) (s₂.head h2)) Ls := by
    rcases hC_cyc with ⟨hC_ne, hC_ch, hC_cl⟩
    refine ⟨by simp [Ls, hC_ne], ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hC_ch ⊢
      intro i hi
      simp only [Ls, List.length_map] at hi
      have hadj := hC_ch i hi
      obtain ⟨h1, _, h1r, _, _⟩ := hexpand_ends C[i] (List.getElem_mem _)
      obtain ⟨h2, h2l, _, _, _⟩ := hexpand_ends C[i + 1] (List.getElem_mem _)
      refine ⟨by simpa [Ls] using h1, by simpa [Ls] using h2, ?_⟩
      simpa [Ls, h1r, h2l] using hadj
    · obtain ⟨h1, _, h1r, _, _⟩ := hexpand_ends (C.getLast hC_ne) (List.getLast_mem hC_ne)
      obtain ⟨h2, h2l, _, _, _⟩ := hexpand_ends (C.head hC_ne) (List.head_mem hC_ne)
      have hlt_eq : Ls.getLast (by simp [Ls, hC_ne]) = expand (C.getLast hC_ne) := by
        simp [Ls, List.getLast_map]
      have hhd_eq : Ls.head (by simp [Ls, hC_ne]) = expand (C.head hC_ne) := by
        simp [Ls, List.head_map]
      refine ⟨by rw [hlt_eq]; exact h1, by rw [hhd_eq]; exact h2, ?_⟩
      rw [show (Ls.getLast (by simp [Ls, hC_ne])).getLast _ = (expand (C.getLast hC_ne)).getLast h1 by
            grind,
          show (Ls.head (by simp [Ls, hC_ne])).head _ = (expand (C.head hC_ne)).head h2 by
            grind]
      rw [h1r, h2l]
      exact hC_cl
  obtain ⟨hL_nd, hL_ch, hL_cl, hL_inf⟩ := flatten_cyclic_chains
    (fun s hs => by
      rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
      obtain ⟨hne, _, _, hnd, hch⟩ := hexpand_ends c hc
      exact ⟨hne, hnd, hch⟩)
    hLs_pw hLs_cyc
  let L := Ls.flatten
  have hL_contains : ∀ p ∈ 𝒲, CyclicContainsPath L p := by
    intro p hpW
    have hmem_ext' : toSpec p ∈ C.filterMap OrientedUnit.unorientExt :=
      hC_ext_perm.symm.subset (List.mem_map_of_mem hpW)
    rcases List.mem_filterMap.mp hmem_ext' with ⟨c, hcC, hfm⟩
    have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
    rw [htoSpec p hpW hpne] at hfm
    cases c with
    | single _ => simp [OrientedUnit.unorientExt] at hfm
    | ext u v q rev =>
      cases rev
      · simp only [OrientedUnit.unorientExt, Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, rfl⟩
        exact cyclicContainsPath_of_infix_list (hL_inf _ (List.mem_map_of_mem hcC))
      · simp only [OrientedUnit.unorientExt, Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨_, _, rfl⟩
        exact cyclicContainsPath_reverse.mp
          (cyclicContainsPath_of_infix_list (hL_inf _ (List.mem_map_of_mem hcC)))
  have hL_cov : ∀ v : V, v ∈ L := by
    intro v
    by_cases hvW : v ∈ listPathVerts 𝒲
    · rcases mem_listPathVerts.mp hvW with ⟨p, hpW, hvp⟩
      rcases hL_contains p hpW with ⟨k, ⟨suf, hsuf⟩ | ⟨suf, hsuf⟩⟩
      · have : v ∈ L.rotate k := by rw [← hsuf]; exact List.mem_append_left _ hvp
        exact List.mem_rotate.mp this
      · have : v ∈ L.rotate k := by
          rw [← hsuf]; exact List.mem_append_left _ (List.mem_reverse.mpr hvp)
        exact List.mem_rotate.mp this
    · have hvP : v ∈ P_set := by
        by_contra hvP
        exact hvW (h𝒲_cover v hvP)
      have hv_sing : v ∈ P_set \ (unitEndpoints (𝒲.map toSpec)).toFinset := by
        rw [hports_eq]
        exact Finset.mem_sdiff.mpr ⟨hvP, fun h => hvW (Finset.mem_inter.mp h).2⟩
      rw [← hC_sing_set, List.mem_toFinset] at hv_sing
      rcases List.mem_filterMap.mp hv_sing with ⟨c, hcC, hgs⟩
      cases c with
      | ext _ _ _ _ => simp [OrientedUnit.getSingle] at hgs
      | single x =>
        simp only [OrientedUnit.getSingle, Option.some.injEq] at hgs
        subst hgs
        exact List.mem_flatten.mpr ⟨[x], List.mem_map_of_mem hcC, by simp⟩
  have hL_len : 3 ≤ L.length := by
    have hsub : P_set ⊆ L.toFinset := fun v _ => List.mem_toFinset.mpr (hL_cov v)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hL_nd] at hle
    dsimp [L] at hle ⊢
    omega
  exact ⟨L, ⟨hL_len, hL_nd, hL_ch, hL_cl, hL_cov⟩, hL_contains⟩

/-- Merging a heterogeneous perfect matching `M` on `Fin q × Bool` with the unit-link involution
`F (i, b) = (i, !b)` produces a single cyclic list `cyc` of oriented units covering every
`i : Fin q` exactly once with heterogeneous consecutive transitions. -/
private theorem single_alternating_cycle_of_matching {κ : Type*} [DecidableEq κ]
    (q : ℕ) (hq : 1 ≤ q) (endColor : Fin q × Bool → κ)
    (M : Fin q × Bool → Fin q × Bool) (hM : IsHeterogeneousMatching endColor M) :
    ∃ cyc : List (Fin q × Bool),
      (cyc.map Prod.fst).Perm (List.finRange q) ∧
      IsCyclicMatch (fun u v => endColor (u.1, !u.2) ≠ endColor v) cyc := by
  rcases hM with ⟨hM_inv, hM_ne, hM_col⟩
  let F : Fin q × Bool → Fin q × Bool := fun e => (e.1, !e.2)
  let step : Fin q × Bool → Fin q × Bool := fun e => M (F e)
  let adjM : Fin q × Bool → Fin q × Bool → Prop := fun u v => endColor (F u) ≠ endColor v
  have hF_inv : ∀ e, F (F e) = e := fun ⟨i, b⟩ => by simp [F]
  have hF_ne : ∀ e, F e ≠ e := fun ⟨i, b⟩ => by cases b <;> simp [F]
  have hstep_inj : Function.Injective step := by
    intro x y hxy
    have h1 : F x = F y := by
      calc F x = M (M (F x)) := (hM_inv _).symm
        _ = M (M (F y)) := congrArg M hxy
        _ = F y := hM_inv _
    calc x = F (F x) := (hF_inv x).symm
      _ = F (F y) := congrArg F h1
      _ = y := hF_inv y
  have hconj : ∀ r : ℕ, ∀ x : Fin q × Bool, step^[r] (F (step^[r] x)) = F x := by
    intro r
    induction r with
    | zero => intro x; rfl
    | succ r ih =>
      intro x
      have h1 : ∀ y : Fin q × Bool, step (F (step y)) = F y := fun y => by
        simp only [step]
        rw [hF_inv, hM_inv]
      calc step^[r + 1] (F (step^[r + 1] x))
          = step^[r] (step (F (step (step^[r] x)))) := by
            rw [Function.iterate_succ_apply step r, Function.iterate_succ_apply' step r]
        _ = step^[r] (F (step^[r] x)) := by rw [h1]
        _ = F x := ih x
  have hne_flip : ∀ m : ℕ, ∀ x : Fin q × Bool, step^[m] x ≠ F x := by
    intro m x h
    by_cases hev : Even m
    · rcases hev with ⟨r, rfl⟩
      have h1 : step^[r] (F (step^[r] x)) = step^[r] (step^[r] x) := by
        rw [hconj r x, ← h, ← Function.iterate_add_apply]
      have h2 := hstep_inj.iterate r h1
      exact hF_ne (step^[r] x) h2
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hev
      have h1 : step^[r] (F (step^[r] x)) = step^[r] (step (step^[r] x)) := by
        rw [hconj r x, ← h, hr, show 2 * r + 1 = r + (r + 1) by omega,
          Function.iterate_add_apply, Function.iterate_succ_apply']
      have h2 := hstep_inj.iterate r h1
      exact hM_ne (F (step^[r] x)) h2.symm
  -- Reversing an alternating cycle preserves `IsCyclicMatch adjM`.
  let revCycle : List (Fin q × Bool) → List (Fin q × Bool) := fun C => (C.map F).reverse
  have hrev_fst : ∀ C : List (Fin q × Bool), (revCycle C).map Prod.fst = (C.map Prod.fst).reverse := by
    intro C
    simp [revCycle, List.map_reverse, List.map_map, F]
  have hrev_cyc : ∀ {C : List (Fin q × Bool)}, IsCyclicMatch adjM C → IsCyclicMatch adjM (revCycle C) := by
    intro C ⟨hne, hch, hcl⟩
    have hne' : revCycle C ≠ [] := by simp [revCycle, hne]
    refine ⟨hne', ?_, ?_⟩
    · dsimp [revCycle]
      rw [List.isChain_reverse, List.isChain_map]
      refine hch.imp fun u v huv => ?_
      simp only [adjM, hF_inv]
      exact huv.symm
    · have hlt : (revCycle C).getLast hne' = F (C.head hne) := by
        simp [revCycle, List.getLast_reverse, List.head_map]
      have hhd : (revCycle C).head hne' = F (C.getLast hne) := by
        simp [revCycle, List.head_reverse, List.getLast_map]
      rw [hlt, hhd]
      simp only [adjM, hF_inv]
      exact hcl.symm
  -- Merging two valid alternating cycles into one.
  have hmerge : ∀ C₁ C₂ : List (Fin q × Bool),
      IsCyclicMatch adjM C₁ → IsCyclicMatch adjM C₂ →
      ∃ C : List (Fin q × Bool),
        (C.map Prod.fst).Perm (C₁.map Prod.fst ++ C₂.map Prod.fst) ∧
        IsCyclicMatch adjM C := by
    intro C₁ C₂ hC₁ hC₂
    rcases hC₁ with ⟨hne1, hch1, hcl1⟩
    rcases hC₂ with ⟨hne2, hch2, hcl2⟩
    let a := F (C₁.getLast hne1)
    let b := C₁.head hne1
    let c := F (C₂.getLast hne2)
    let d := C₂.head hne2
    have hab : endColor a ≠ endColor b := hcl1
    have hcd : endColor c ≠ endColor d := hcl2
    by_cases h1 : endColor a ≠ endColor d ∧ endColor c ≠ endColor b
    · refine ⟨C₁ ++ C₂, by simp, List.append_ne_nil_of_left_ne_nil hne1 C₂, ?_, ?_⟩
      · refine hch1.append hch2 ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hne1] at hx
        rw [List.head?_eq_some_head hne2] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact h1.1
      · rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1]
        exact h1.2
    · have h2 : endColor a ≠ endColor c ∧ endColor d ≠ endColor b := by
        by_cases had : endColor a = endColor d
        · exact ⟨by rw [had]; exact hcd.symm, by rw [← had]; exact hab⟩
        · have hcb : endColor c = endColor b := by
            by_contra hne
            exact h1 ⟨had, hne⟩
          exact ⟨by rw [hcb]; exact hab, by rw [← hcb]; exact hcd.symm⟩
      have hC2r := hrev_cyc ⟨hne2, hch2, hcl2⟩
      rcases hC2r with ⟨hne2r, hch2r, _⟩
      have hhd2r : (revCycle C₂).head hne2r = c := by
        simp [revCycle, List.head_reverse, List.getLast_map, c]
      have hlt2r : (revCycle C₂).getLast hne2r = F d := by
        simp [revCycle, List.getLast_reverse, List.head_map, d]
      refine ⟨C₁ ++ revCycle C₂, ?_, List.append_ne_nil_of_left_ne_nil hne1 _, ?_, ?_⟩
      · rw [List.map_append, hrev_fst]
        exact List.Perm.append_left _ (List.reverse_perm _)
      · refine hch1.append hch2r ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hne1] at hx
        rw [List.head?_eq_some_head hne2r] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        rw [hhd2r]
        exact h2.1
      · rw [List.getLast_append_of_ne_nil _ hne2r, List.head_append_of_ne_nil hne1, hlt2r]
        simp only [adjM, hF_inv]
        exact h2.2
  -- Strong induction on the cardinality of an `M`-closed nonempty set `rem ⊆ Fin q`.
  have hbuild : ∀ k : ℕ, ∀ rem : Finset (Fin q),
      rem.card = k → rem.Nonempty →
      (∀ e : Fin q × Bool, e.1 ∈ rem → (M e).1 ∈ rem) →
      ∃ C : List (Fin q × Bool),
        (C.map Prod.fst).Nodup ∧ (C.map Prod.fst).toFinset = rem ∧ IsCyclicMatch adjM C := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro rem hcard hne hclosed
      obtain ⟨i₀, hi₀⟩ := hne
      let x₀ : Fin q × Bool := (i₀, false)
      have hex_per : ∃ m : ℕ, 0 < m ∧ step^[m] x₀ = x₀ := by
        let N := Fintype.card (Fin q × Bool)
        have hnot_inj : ¬ Function.Injective (fun t : Fin (N + 1) => step^[t.1] x₀) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          simp [N] at hle
        rw [Function.not_injective_iff] at hnot_inj
        rcases hnot_inj with ⟨a, b, hab_eq, hab_ne⟩
        have hval_ne : a.1 ≠ b.1 := fun h => hab_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · refine ⟨b.1 - a.1, by omega, ?_⟩
          have h1 : step^[a.1] (step^[b.1 - a.1] x₀) = step^[a.1] x₀ := by
            rw [← Function.iterate_add_apply, show a.1 + (b.1 - a.1) = b.1 by omega, hab_eq]
          exact hstep_inj.iterate a.1 h1
        · refine ⟨a.1 - b.1, by omega, ?_⟩
          have h1 : step^[b.1] (step^[a.1 - b.1] x₀) = step^[b.1] x₀ := by
            rw [← Function.iterate_add_apply, show b.1 + (a.1 - b.1) = a.1 by omega, hab_eq.symm]
          exact hstep_inj.iterate b.1 h1
      classical
      let per := Nat.find hex_per
      have hper_pos : 0 < per := (Nat.find_spec hex_per).1
      have hper_eq : step^[per] x₀ = x₀ := (Nat.find_spec hex_per).2
      have hper_min : ∀ m, 0 < m → m < per → step^[m] x₀ ≠ x₀ := fun m h1 h2 =>
        fun heq => Nat.find_min hex_per h2 ⟨h1, heq⟩
      let orb : List (Fin q × Bool) := (List.range per).map (fun m => step^[m] x₀)
      have horb_ne : orb ≠ [] := by
        simp [orb, Nat.ne_of_gt hper_pos]
      have horb_cyc : IsCyclicMatch adjM orb := by
        refine ⟨horb_ne, ?_, ?_⟩
        · rw [List.isChain_iff_getElem]
          intro m hm
          simp only [orb, List.length_map, List.length_range] at hm
          simp only [orb, List.getElem_map, List.getElem_range]
          rw [Function.iterate_succ_apply']
          exact (hM_col (F (step^[m] x₀))).symm
        · have hlt_eq : orb.getLast horb_ne = step^[per - 1] x₀ := by
            rw [List.getLast_eq_getElem]
            simp [orb]
          have hhd_eq : orb.head horb_ne = x₀ := by
            rw [List.head_eq_getElem]
            simp [orb]
          rw [hlt_eq, hhd_eq]
          have hstep_last : step (step^[per - 1] x₀) = x₀ := by
            rw [← Function.iterate_succ_apply' step (per - 1) x₀,
              show (per - 1).succ = per by omega, hper_eq]
          change endColor (F (step^[per - 1] x₀)) ≠ endColor x₀
          conv_rhs => rw [← hstep_last]
          exact (hM_col (F (step^[per - 1] x₀))).symm
      have horb_nd : (orb.map Prod.fst).Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        have ha : a.1 < per := by simpa [orb] using a.2
        have hb : b.1 < per := by simpa [orb] using b.2
        have hab' : (step^[a.1] x₀).1 = (step^[b.1] x₀).1 := by
          simpa [orb] using hab
        by_contra hne_ab
        have hval_ne : a.1 ≠ b.1 := fun h => hne_ab (Fin.ext h)
        have hcheck : ∀ m₁ m₂, m₁ < m₂ → m₂ < per →
            (step^[m₁] x₀).1 ≠ (step^[m₂] x₀).1 := by
          intro m₁ m₂ h12 h2p heq_fst
          have hdiff : 0 < m₂ - m₁ ∧ m₂ - m₁ < per := ⟨by omega, by omega⟩
          have hcases : step^[m₂] x₀ = step^[m₁] x₀ ∨ step^[m₂] x₀ = F (step^[m₁] x₀) := by
            cases h1 : (step^[m₁] x₀).2 <;> cases h2 : (step^[m₂] x₀).2
            · left; exact Prod.ext heq_fst.symm (h2.trans h1.symm)
            · right; exact Prod.ext heq_fst.symm (by simp [F, h1, h2])
            · right; exact Prod.ext heq_fst.symm (by simp [F, h1, h2])
            · left; exact Prod.ext heq_fst.symm (h2.trans h1.symm)
          rcases hcases with heq | hfl
          · have h1 : step^[m₁] (step^[m₂ - m₁] x₀) = step^[m₁] x₀ := by
              rw [← Function.iterate_add_apply, show m₁ + (m₂ - m₁) = m₂ by omega, heq]
            exact hper_min (m₂ - m₁) hdiff.1 hdiff.2 (hstep_inj.iterate m₁ h1)
          · have h1 : step^[m₂ - m₁] (step^[m₁] x₀) = F (step^[m₁] x₀) := by
              rw [← Function.iterate_add_apply, show m₂ - m₁ + m₁ = m₂ by omega, hfl]
            exact hne_flip (m₂ - m₁) (step^[m₁] x₀) h1
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hcheck a.1 b.1 hlt hb hab'
        · exact hcheck b.1 a.1 hgt ha hab'.symm
      let orbU : Finset (Fin q) := (orb.map Prod.fst).toFinset
      have hi₀_in_orbU : i₀ ∈ orbU := by
        simp only [orbU, List.mem_toFinset, List.mem_map, orb, List.mem_range]
        exact ⟨x₀, ⟨0, hper_pos, rfl⟩, rfl⟩
      have horbU_sub : orbU ⊆ rem := by
        intro i hi
        simp only [orbU, List.mem_toFinset, List.mem_map, orb, List.mem_range] at hi
        rcases hi with ⟨_, ⟨m, _, rfl⟩, rfl⟩
        have hall_m : ∀ n : ℕ, (step^[n] x₀).1 ∈ rem := by
          intro n
          induction n with
          | zero => exact hi₀
          | succ n ihn =>
            rw [Function.iterate_succ_apply']
            exact hclosed (F (step^[n] x₀)) ihn
        exact hall_m m
      have horbU_closed : ∀ e : Fin q × Bool, e.1 ∈ orbU → (M e).1 ∈ orbU := by
        intro e he
        simp only [orbU, List.mem_toFinset, List.mem_map, orb, List.mem_range] at he ⊢
        rcases he with ⟨y, ⟨m, hm, rfl⟩, hy⟩
        have hcases : e = step^[m] x₀ ∨ e = F (step^[m] x₀) := by
          cases h1 : e.2 <;> cases h2 : (step^[m] x₀).2
          · left; exact Prod.ext hy.symm (h1.trans h2.symm)
          · right; exact Prod.ext hy.symm (by simp [F, h1, h2])
          · right; exact Prod.ext hy.symm (by simp [F, h1, h2])
          · left; exact Prod.ext hy.symm (h1.trans h2.symm)
        rcases hcases with rfl | rfl
        · let m' := if m = 0 then per - 1 else m - 1
          have hm'_lt : m' < per := by dsimp [m']; split_ifs <;> omega
          have hstep_m' : step (step^[m'] x₀) = step^[m] x₀ := by
            dsimp [m']
            split_ifs with hm0
            · subst hm0
              rw [← Function.iterate_succ_apply' step (per - 1) x₀,
                show (per - 1).succ = per by omega, hper_eq]; rfl
            · rw [← Function.iterate_succ_apply' step (m - 1) x₀,
                show (m - 1).succ = m by omega]
          have hMe : M (step^[m] x₀) = F (step^[m'] x₀) := by
            rw [← hstep_m']; exact hM_inv _
          exact ⟨step^[m'] x₀, ⟨m', hm'_lt, rfl⟩, by rw [hMe]⟩
        · let m' := if m + 1 < per then m + 1 else 0
          have hm'_lt : m' < per := by dsimp [m']; split_ifs <;> omega
          have hstep_m' : step^[m'] x₀ = M (F (step^[m] x₀)) := by
            dsimp [m']
            split_ifs with hlt
            · rw [Function.iterate_succ_apply']
            · have hm_eq : m.succ = per := by omega
              change x₀ = step (step^[m] x₀)
              rw [← Function.iterate_succ_apply' step m x₀, hm_eq, hper_eq]
          exact ⟨step^[m'] x₀, ⟨m', hm'_lt, rfl⟩, by rw [hstep_m']⟩
      let rem' := rem \ orbU
      by_cases hrem'_empty : rem' = ∅
      · have hrem_eq : orbU = rem := by
          refine Finset.Subset.antisymm horbU_sub ?_
          intro x hx
          by_contra hx'
          have : x ∈ rem' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
          rw [hrem'_empty] at this
          exact Finset.notMem_empty _ this
        exact ⟨orb, horb_nd, hrem_eq, horb_cyc⟩
      · have hrem'_ne : rem'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem'_empty
        have hrem'_card : rem'.card < k := by
          have hcard_add := Finset.card_sdiff_add_card_eq_card horbU_sub
          have horbU_pos : 0 < orbU.card := Finset.card_pos.mpr ⟨i₀, hi₀_in_orbU⟩
          dsimp [rem']; omega
        have hrem'_closed : ∀ e : Fin q × Bool, e.1 ∈ rem' → (M e).1 ∈ rem' := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨he_rem, he_not⟩
          refine Finset.mem_sdiff.mpr ⟨hclosed e he_rem, fun hMe => ?_⟩
          have := horbU_closed (M e) hMe
          rw [hM_inv] at this
          exact he_not this
        obtain ⟨C_rest, hCr_nd, hCr_set, hCr_cyc⟩ :=
          ih rem'.card hrem'_card rem' rfl hrem'_ne hrem'_closed
        obtain ⟨C_all, hCa_perm, hCa_cyc⟩ := hmerge orb C_rest horb_cyc hCr_cyc
        have hdisj : Disjoint orbU (C_rest.map Prod.fst).toFinset := by
          rw [hCr_set]
          exact Finset.disjoint_sdiff
        have hnd_app : (orb.map Prod.fst ++ C_rest.map Prod.fst).Nodup := by
          rw [List.nodup_append]
          refine ⟨horb_nd, hCr_nd, fun a ha b hb hab => ?_⟩
          subst hab
          exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
        refine ⟨C_all, hCa_perm.nodup_iff.mpr hnd_app, ?_, hCa_cyc⟩
        have hperm_tf : (C_all.map Prod.fst).toFinset = (orb.map Prod.fst ++ C_rest.map Prod.fst).toFinset :=
          Finset.ext fun x => by simp [hCa_perm.mem_iff]
        rw [hperm_tf, List.toFinset_append]
        change orbU ∪ (C_rest.map Prod.fst).toFinset = rem
        rw [hCr_set]
        exact Finset.union_sdiff_of_subset horbU_sub
  obtain ⟨cyc, hcyc_nd, hcyc_set, hcyc_cyc⟩ := hbuild q Finset.univ (by simp)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun _ _ => Finset.mem_univ _)
  refine ⟨cyc, ?_, hcyc_cyc⟩
  refine (List.perm_ext_iff_of_nodup hcyc_nd (List.nodup_finRange q)).mpr fun i => ?_
  rw [← List.mem_toFinset, hcyc_set]
  simp

/-- Abstract single-core multipartite absorption producing a `ValidCoreAbsorption` for arbitrary
unit payload type `α`. -/
theorem multipartite_core_absorption_abstract [DecidableEq V] {κ α : Type*} [DecidableEq κ]
    {G : SimpleGraph V} {P_set : Finset V} (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_adj : ∀ u ∈ P_set, ∀ v ∈ P_set, color u ≠ color v → G.Adj u v)
    (units : List (V × V × α)) (hunits : ValidCoreUnits P_set units)
    (hbound : ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        ((unitEndpoints units).toFinset.filter (fun v => color v = j)).card ≤
      P_set.card - units.length) :
    ∃ C : List (OrientedUnit V α), ValidCoreAbsorption G P_set units C := by
  classical
  rcases hunits with ⟨hEp_nd, hEp_sub⟩
  let ports : Finset V := (unitEndpoints units).toFinset
  let unused : Finset V := P_set \ ports
  let unusedList : List V := unused.toList
  let p := units.length
  let u_len := unusedList.length
  let q := p + u_len
  have hports_sub : ports ⊆ P_set := fun x hx => hEp_sub x (List.mem_toFinset.mp hx)
  have hports_card : ports.card = 2 * p := by
    dsimp [ports, p]
    rw [List.toFinset_card_of_nodup hEp_nd, unitEndpoints_length]
  have h2p_le : 2 * p ≤ P_set.card := hports_card ▸ Finset.card_le_card hports_sub
  have hu_card : u_len = P_set.card - 2 * p := by
    have hadd := Finset.card_sdiff_add_card_eq_card hports_sub
    dsimp [u_len, unusedList, unused]
    rw [Finset.length_toList]
    omega
  have hq_eq : q = P_set.card - p := by dsimp [q]; omega
  have hq_ge2 : 2 ≤ q := by omega
  let endV : Fin q × Bool → V := fun ⟨i, b⟩ =>
    if h : i.1 < p then
      if b then (units[i.1]'h).2.1 else (units[i.1]'h).1
    else
      unusedList[i.1 - p]'(by dsimp [q] at i; omega)
  have hendV_mem : ∀ e : Fin q × Bool, endV e ∈ P_set := by
    rintro ⟨i, b⟩
    dsimp [endV]
    split_ifs with h hb
    · exact hEp_sub _ (List.mem_flatMap.mpr ⟨units[i.1]'h, List.getElem_mem _, by simp⟩)
    · exact hEp_sub _ (List.mem_flatMap.mpr ⟨units[i.1]'h, List.getElem_mem _, by simp⟩)
    · have hm : unusedList[i.1 - p]'(by dsimp [q] at i; omega) ∈ unused :=
        Finset.mem_toList.mp (List.getElem_mem _)
      exact (Finset.mem_sdiff.mp hm).1
  let endColor : Fin q × Bool → κ := fun e => color (endV e)
  -- Count labelled ends of each color `j : κ`.
  have hend_count : ∀ j : κ,
      (Finset.univ.filter (fun e : Fin q × Bool => endColor e = j)).card ≤ q := by
    intro j
    let E_ext := Finset.univ.filter (fun e : Fin q × Bool => e.1.1 < p ∧ endColor e = j)
    let E_s0 := Finset.univ.filter (fun e : Fin q × Bool => ¬ e.1.1 < p ∧ e.2 = false ∧ endColor e = j)
    let E_s1 := Finset.univ.filter (fun e : Fin q × Bool => ¬ e.1.1 < p ∧ e.2 = true ∧ endColor e = j)
    have hsplit : Finset.univ.filter (fun e : Fin q × Bool => endColor e = j) =
        E_ext ∪ (E_s0 ∪ E_s1) := by
      ext ⟨i, b⟩
      cases b <;> by_cases hlt : i.1 < p <;> simp [E_ext, E_s0, E_s1, hlt, Nat.le_of_not_lt]
    have hd1 : Disjoint E_ext (E_s0 ∪ E_s1) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_filter.mp he1 with ⟨_, hlt, _⟩
      rcases Finset.mem_union.mp he2 with hs | hs
      · exact (Finset.mem_filter.mp hs).2.1 hlt
      · exact (Finset.mem_filter.mp hs).2.1 hlt
    have hd2 : Disjoint E_s0 E_s1 := by
      rw [Finset.disjoint_left]
      intro e h0 h1
      have := (Finset.mem_filter.mp h0).2.2.1
      have := (Finset.mem_filter.mp h1).2.2.1
      simp_all
    -- Map `E_ext` injectively into `ports.filter (color · = j)`
    have hEext_le : E_ext.card ≤ (ports.filter (fun v => color v = j)).card := by
      have hinj : Set.InjOn endV (E_ext : Set (Fin q × Bool)) := by
        intro e₁ he₁ e₂ he₂ heq
        have hlt1 : e₁.1.1 < p := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.1
        have hlt2 : e₂.1.1 < p := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.1
        have hidx : ∀ (i : Fin q) (b : Bool) (hlt : i.1 < p),
            (unitEndpoints units)[2 * i.1 + if b then 1 else 0]'(by
              rw [unitEndpoints_length]; dsimp [p] at hlt; cases b <;> simp <;> omega) =
            endV (i, b) := by
          intro i b hlt
          have hgen : ∀ (L : List (V × V × α)) (k : ℕ) (hk : k < L.length) (b : Bool),
              (unitEndpoints L)[2 * k + if b then 1 else 0]'(by
                rw [unitEndpoints_length]; cases b <;> simp <;> omega) =
              if b then L[k].2.1 else L[k].1 := by
            intro L
            induction L with
            | nil => intro k hk; simp at hk
            | cons x xs ih =>
              intro k hk b
              cases k with
              | zero => cases b <;> simp [unitEndpoints]
              | succ k =>
                have hk' : k < xs.length := by simpa using hk
                have := ih k hk' b
                simpa [unitEndpoints, show 2 * (k + 1) + (if b then 1 else 0) =
                  (2 * k + if b then 1 else 0) + 2 by omega] using this
          simpa [endV, hlt] using hgen units i.1 hlt b
        have heq' : (unitEndpoints units)[2 * e₁.1.1 + if e₁.2 then 1 else 0]'(by
              rw [unitEndpoints_length]; dsimp [p] at hlt1; cases e₁.2 <;> simp <;> omega) =
            (unitEndpoints units)[2 * e₂.1.1 + if e₂.2 then 1 else 0]'(by
              rw [unitEndpoints_length]; dsimp [p] at hlt2; cases e₂.2 <;> simp <;> omega) := by
          rw [hidx e₁.1 e₁.2 hlt1, hidx e₂.1 e₂.2 hlt2]
          exact heq
        have hval := (List.Nodup.getElem_inj_iff hEp_nd).mp heq'
        cases hb1 : e₁.2 <;> cases hb2 : e₂.2 <;> simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hval
        · exact Prod.ext (Fin.ext (by omega)) (hb1.trans hb2.symm)
        · omega
        · omega
        · exact Prod.ext (Fin.ext (by omega)) (hb1.trans hb2.symm)
      have hsub : E_ext.image endV ⊆ ports.filter (fun v => color v = j) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨⟨i, b⟩, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨_, hlt, hcol⟩
        refine Finset.mem_filter.mpr ⟨?_, hcol⟩
        simp only [ports, List.mem_toFinset, unitEndpoints, List.mem_flatMap]
        refine ⟨units[i.1]'hlt, List.getElem_mem _, ?_⟩
        cases b <;> simp [endV, hlt]
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    -- Map `E_s0` and `E_s1` injectively into `unused.filter (color · = j)`
    have hEs_le : ∀ b₀ : Bool,
        (Finset.univ.filter (fun e : Fin q × Bool => ¬ e.1.1 < p ∧ e.2 = b₀ ∧ endColor e = j)).card ≤
        (unused.filter (fun v => color v = j)).card := by
      intro b₀
      let Es := Finset.univ.filter (fun e : Fin q × Bool => ¬ e.1.1 < p ∧ e.2 = b₀ ∧ endColor e = j)
      have hinj : Set.InjOn endV (Es : Set (Fin q × Bool)) := by
        intro e₁ he₁ e₂ he₂ heq
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₁) with ⟨_, hge1, hb1, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₂) with ⟨_, hge2, hb2, _⟩
        have hnd_u : unusedList.Nodup := Finset.nodup_toList unused
        simp only [endV, hge1, hge2, ↓reduceDIte] at heq
        have hval := (List.Nodup.getElem_inj_iff hnd_u).mp heq
        exact Prod.ext (Fin.ext (by omega)) (hb1.trans hb2.symm)
      have hsub : Es.image endV ⊆ unused.filter (fun v => color v = j) := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨⟨i, b⟩, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨_, hge, _, hcol⟩
        refine Finset.mem_filter.mpr ⟨?_, hcol⟩
        simp only [endV, hge, ↓reduceDIte]
        exact Finset.mem_toList.mp (List.getElem_mem _)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hunused_eq : (unused.filter (fun v => color v = j)).card +
        (ports.filter (fun v => color v = j)).card =
        (P_set.filter (fun v => color v = j)).card := by
      have hsub : ports.filter (fun v => color v = j) ⊆ P_set.filter (fun v => color v = j) :=
        Finset.filter_subset_filter _ hports_sub
      have hsdiff : unused.filter (fun v => color v = j) =
          (P_set.filter (fun v => color v = j)) \ (ports.filter (fun v => color v = j)) := by
        ext v; simp [unused]; tauto
      rw [hsdiff]
      exact Finset.card_sdiff_add_card_eq_card hsub
    rw [hsplit, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
    have h0 : E_s0.card ≤ (unused.filter (fun v => color v = j)).card := hEs_le false
    have h1 : E_s1.card ≤ (unused.filter (fun v => color v = j)).card := hEs_le true
    have hb := hbound j
    dsimp [ports, p] at hEext_le hunused_eq hq_eq
    omega
  obtain ⟨M, hM⟩ :=
    (heterogeneous_perfect_matching q (by omega) (by simp [mul_comm]) endColor).mpr hend_count
  obtain ⟨cyc, hcyc_perm, hcyc_match⟩ := single_alternating_cycle_of_matching q (by omega) endColor M hM
  let toUnit : Fin q × Bool → OrientedUnit V α := fun ⟨i, b⟩ =>
    if h : i.1 < p then
      let u := units[i.1]'h
      if b then .ext u.2.1 u.1 u.2.2 true else .ext u.1 u.2.1 u.2.2 false
    else
      .single (unusedList[i.1 - p]'(by dsimp [q] at i; omega))
  have htoUnit_left : ∀ e, (toUnit e).left = endV e := by
    rintro ⟨i, b⟩
    cases b <;> dsimp [toUnit, endV, OrientedUnit.left] <;> split_ifs <;> rfl
  have htoUnit_right : ∀ e, (toUnit e).right = endV (e.1, !e.2) := by
    rintro ⟨i, b⟩
    cases b <;> dsimp [toUnit, endV, OrientedUnit.right] <;> split_ifs <;> rfl
  let C := cyc.map toUnit
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen : C.length = q := by
      dsimp [C]
      rw [List.length_map, ← List.length_map Prod.fst, hcyc_perm.length_eq, List.length_finRange]
    omega
  · rcases hcyc_match with ⟨hne, hch, hcl⟩
    refine ⟨by simp [C, hne], ?_, ?_⟩
    · rw [List.isChain_map]
      refine hch.imp fun e₁ e₂ hcol => ?_
      rw [htoUnit_right, htoUnit_left]
      exact hP_adj (endV (e₁.1, !e₁.2)) (hendV_mem (e₁.1, !e₁.2)) (endV e₂) (hendV_mem e₂) hcol
    · have hlt : C.getLast (by simp [C, hne]) = toUnit (cyc.getLast hne) := by
        simp [C, List.getLast_map]
      have hhd : C.head (by simp [C, hne]) = toUnit (cyc.head hne) := by
        simp [C, List.head_map]
      change G.Adj (C.getLast (by simp [C, hne])).right (C.head (by simp [C, hne])).left
      rw [hlt, hhd, htoUnit_right, htoUnit_left]
      exact hP_adj (endV ((cyc.getLast hne).1, !(cyc.getLast hne).2))
        (hendV_mem ((cyc.getLast hne).1, !(cyc.getLast hne).2))
        (endV (cyc.head hne)) (hendV_mem (cyc.head hne)) hcl
  · let fExt : Fin q → Option (V × V × α) := fun i =>
      if h : i.1 < p then some (units[i.1]'h) else none
    have hfm_eq : C.filterMap OrientedUnit.unorientExt = (cyc.map Prod.fst).filterMap fExt := by
      dsimp [C]
      rw [List.filterMap_map, List.filterMap_map]
      congr 1
      funext ⟨i, b⟩
      dsimp [toUnit, fExt]
      split_ifs with h hb <;> simp [OrientedUnit.unorientExt]
    rw [hfm_eq]
    have hperm_fm := hcyc_perm.filterMap fExt
    refine hperm_fm.trans ?_
    have hfin : (List.finRange q).filterMap fExt = units := by
      have hsplit : List.finRange q =
          (List.finRange p).map (fun i => ⟨i.1, by dsimp [q]; omega⟩) ++
          (List.finRange u_len).map (fun i => ⟨p + i.1, by dsimp [q]; omega⟩) := by
        apply List.ext_getElem
        · simp [q]
        · intro k hk1 hk2
          simp only [List.getElem_finRange]
          by_cases hkp : k < p
          · rw [List.getElem_append_left (by simp [hkp])]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            ext; dsimp; omega
      rw [hsplit, List.filterMap_append, List.filterMap_map, List.filterMap_map]
      have h1 : (List.finRange p).filterMap (fExt ∘ fun i => ⟨i.1, by dsimp [q]; omega⟩) = units := by
        have heq : (List.finRange p).filterMap (fExt ∘ fun i => ⟨i.1, by dsimp [q]; omega⟩) =
            (List.finRange p).map (fun i : Fin p => units[i.1]'i.2) := by
          rw [← List.filterMap_eq_map]
          congr 1; funext i; simp [fExt, i.2]
        rw [heq]
        apply List.ext_getElem <;> simp [p]
      have h2 : (List.finRange u_len).filterMap (fExt ∘ fun i => ⟨p + i.1, by dsimp [q]; omega⟩) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro i _
        simp [fExt]
      rw [h1, h2, List.append_nil]
    rw [hfin]
  · let fSing : Fin q → Option V := fun i =>
      if h : i.1 < p then none else some (unusedList[i.1 - p]'(by dsimp [q] at i; omega))
    have hfm_eq : C.filterMap OrientedUnit.getSingle = (cyc.map Prod.fst).filterMap fSing := by
      dsimp [C]
      rw [List.filterMap_map, List.filterMap_map]
      congr 1
      funext ⟨i, b⟩
      dsimp [toUnit, fSing]
      split_ifs with h hb <;> simp [OrientedUnit.getSingle]
    rw [hfm_eq]
    have hperm_fm := hcyc_perm.filterMap fSing
    have hfin : (List.finRange q).filterMap fSing = unusedList := by
      have hsplit : List.finRange q =
          (List.finRange p).map (fun i => ⟨i.1, by dsimp [q]; omega⟩) ++
          (List.finRange u_len).map (fun i => ⟨p + i.1, by dsimp [q]; omega⟩) := by
        apply List.ext_getElem
        · simp [q]
        · intro k hk1 hk2
          simp only [List.getElem_finRange]
          by_cases hkp : k < p
          · rw [List.getElem_append_left (by simp [hkp])]
            simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            ext; dsimp; omega
      rw [hsplit, List.filterMap_append, List.filterMap_map, List.filterMap_map]
      have h1 : (List.finRange p).filterMap (fSing ∘ fun i => ⟨i.1, by dsimp [q]; omega⟩) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro i _
        simp [fSing, i.2]
      have h2 : (List.finRange u_len).filterMap (fSing ∘ fun i => ⟨p + i.1, by dsimp [q]; omega⟩) =
          unusedList := by
        have heq : (List.finRange u_len).filterMap (fSing ∘ fun i => ⟨p + i.1, by dsimp [q]; omega⟩) =
            (List.finRange u_len).map (fun i : Fin u_len => unusedList[i.1]'i.2) := by
          rw [← List.filterMap_eq_map]
          congr 1; funext i
          simp [fSing]
        rw [heq]
        apply List.ext_getElem <;> simp [u_len]
      rw [h1, h2, List.nil_append]
    rw [hfin] at hperm_fm
    exact hperm_fm.nodup_iff.mpr (Finset.nodup_toList unused)
  · let fSing : Fin q → Option V := fun i =>
      if h : i.1 < p then none else some (unusedList[i.1 - p]'(by dsimp [q] at i; omega))
    have hfm_eq : C.filterMap OrientedUnit.getSingle = (cyc.map Prod.fst).filterMap fSing := by
      dsimp [C]
      rw [List.filterMap_map, List.filterMap_map]
      congr 1
      funext ⟨i, b⟩
      dsimp [toUnit, fSing]
      split_ifs with h hb <;> simp [OrientedUnit.getSingle]
    have hperm_tf : ((cyc.map Prod.fst).filterMap fSing).toFinset =
        ((List.finRange q).filterMap fSing).toFinset :=
      Finset.ext fun v => by
        rw [List.mem_toFinset, List.mem_toFinset]
        exact (hcyc_perm.filterMap fSing).mem_iff
    rw [hfm_eq, hperm_tf]
    ext v
    simp only [List.mem_toFinset, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [fSing] at hi
      by_cases h : i.1 < p
      · simp [h] at hi
      · simp only [h, ↓reduceDIte, Option.some.injEq] at hi
        rw [← hi]
        exact Finset.mem_toList.mp (List.getElem_mem _)
    · intro hv
      have hmem : v ∈ unusedList := Finset.mem_toList.mpr hv
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, rfl⟩
      refine ⟨⟨p + k, by dsimp [q]; omega⟩, ?_⟩
      simp [fSing]

/-- Helper: building `ValidCoreUnits` from a valid path family `𝒲` on a single core `P_set`. -/
private lemma validCoreUnits_of_single_paths [DecidableEq V]
    {P_set : Finset V} (hP_ne : P_set.Nonempty) (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset)) :
    ∃ toSpec : List V → V × V × List V,
      (∀ p ∈ 𝒲, ∀ hne : p ≠ [], toSpec p = (p.head hne, p.getLast hne, p)) ∧
      ValidCoreUnits P_set (𝒲.map toSpec) ∧
      (unitEndpoints (𝒲.map toSpec)).toFinset = P_set ∩ listPathVerts 𝒲 := by
  obtain ⟨v₀, _⟩ := hP_ne
  let toSpec : List V → V × V × List V := fun p =>
    if hne : p ≠ [] then (p.head hne, p.getLast hne, p) else (v₀, v₀, p)
  have htoSpec : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], toSpec p = (p.head hne, p.getLast hne, p) := by
    intro p _ hne; simp [toSpec, hne]
  have hEp_nd : (unitEndpoints (𝒲.map toSpec)).Nodup := by
    have hgen : ∀ L : List (List V),
        (∀ p ∈ L, 2 ≤ p.length ∧ p.Nodup) →
        L.Pairwise (fun p q => Disjoint p.toFinset q.toFinset) →
        (unitEndpoints (L.map toSpec)).Nodup := by
      intro L
      induction L with
      | nil => intros; simp [unitEndpoints]
      | cons p L ih =>
        intro hprops hpw
        rw [List.pairwise_cons] at hpw
        obtain ⟨hlen, hnd⟩ := hprops p (by simp)
        have hpne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hhd_ne_lt : p.head hpne ≠ p.getLast hpne := by
          intro heq
          have heq' : p[0]'(by omega) = p[p.length - 1]'(by omega) := by
            rw [← List.head_eq_getElem hpne, ← List.getLast_eq_getElem hpne]; exact heq
          have h0 := (List.Nodup.getElem_inj_iff hnd).mp heq'
          omega
        have hih := ih (fun q hq => hprops q (by simp [hq])) hpw.2
        have hspec : toSpec p = (p.head hpne, p.getLast hpne, p) := by simp [toSpec, hpne]
        simp only [List.map_cons, unitEndpoints, List.flatMap_cons, hspec, List.cons_append,
          List.nil_append, List.nodup_cons]
        have hnot_in : ∀ x ∈ p, x ∉ unitEndpoints (L.map toSpec) := by
          intro x hxp hxmem
          rcases List.mem_flatMap.mp hxmem with ⟨u, hu, hxu⟩
          rcases List.mem_map.mp hu with ⟨q, hqL, rfl⟩
          have hqne : q ≠ [] := List.ne_nil_of_length_pos (by have := (hprops q (by simp [hqL])).1; omega)
          have hqspec : toSpec q = (q.head hqne, q.getLast hqne, q) := by simp [toSpec, hqne]
          rw [hqspec] at hxu
          have hxq : x ∈ q := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
            rcases hxu with rfl | rfl
            · exact List.head_mem hqne
            · exact List.getLast_mem hqne
          exact Finset.disjoint_left.mp (hpw.1 q hqL)
            (List.mem_toFinset.mpr hxp) (List.mem_toFinset.mpr hxq)
        refine ⟨?_, ?_, hih⟩
        · simp only [List.mem_cons, not_or]
          exact ⟨hhd_ne_lt, hnot_in _ (List.head_mem hpne)⟩
        · exact hnot_in _ (List.getLast_mem hpne)
    exact hgen 𝒲 (fun p hp => ⟨h𝒲_len p hp, h𝒲_nd p hp⟩) h𝒲_pw
  have hEp_sub : ∀ x ∈ unitEndpoints (𝒲.map toSpec), x ∈ P_set := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨u, hu, hxu⟩
    rcases List.mem_map.mp hu with ⟨p, hpW, rfl⟩
    have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
    rw [htoSpec p hpW hpne] at hxu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
    rcases hxu with rfl | rfl
    · exact (h𝒲_ep p hpW hpne).1
    · exact (h𝒲_ep p hpW hpne).2
  have hports_eq : (unitEndpoints (𝒲.map toSpec)).toFinset = P_set ∩ listPathVerts 𝒲 := by
    ext x
    simp only [List.mem_toFinset, unitEndpoints, List.mem_flatMap, List.mem_map,
      Finset.mem_inter, mem_listPathVerts]
    constructor
    · rintro ⟨_, ⟨p, hpW, rfl⟩, hx⟩
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
      rw [htoSpec p hpW hpne] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨(h𝒲_ep p hpW hpne).1, p, hpW, List.head_mem hpne⟩
      · exact ⟨(h𝒲_ep p hpW hpne).2, p, hpW, List.getLast_mem hpne⟩
    · rintro ⟨hxP, p, hpW, hxp⟩
      have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
      have hlen2 := h𝒲_len p hpW
      have hep_or : x = p.head hpne ∨ x = p.getLast hpne := by
        by_contra hneither
        push Not at hneither
        have hmem_tl : x ∈ p.tail := by
          have hcons := (List.cons_head_tail hpne).symm
          rw [hcons, List.mem_cons] at hxp
          exact hxp.resolve_left hneither.1
        have htl_ne : p.tail ≠ [] := by
          cases hp : p with
          | nil => exact absurd hp hpne
          | cons a rest =>
            cases rest with
            | nil => simp [hp] at hlen2
            | cons b rs => simp
        have hmem_dl : x ∈ p.tail.dropLast := by
          have hsnoc := (List.dropLast_append_getLast htl_ne).symm
          rw [hsnoc, List.mem_append, List.mem_singleton] at hmem_tl
          refine hmem_tl.resolve_right ?_
          intro hlast
          exact hneither.2 (hlast.trans (getLast_tail_eq p htl_ne hpne))
        exact h𝒲_int p hpW x hmem_dl hxP
      refine ⟨toSpec p, ⟨p, hpW, rfl⟩, ?_⟩
      rw [htoSpec p hpW hpne]
      simp [hep_or]
  exact ⟨toSpec, htoSpec, ⟨hEp_nd, hEp_sub⟩, hports_eq⟩

/-- **Theorem 2.2 (sufficiency direction):** If `P_set` (`|P_set| ≥ 3`) contains all edges
between distinct `color`-classes and `2 * |A_j| - e_j ≤ |P_set| - |𝒲|` for every color `j`,
then `G` has a Hamilton cycle preserving every path of `𝒲` intact. -/
theorem multipartite_absorption_of_bound [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_adj : ∀ u ∈ P_set, ∀ v ∈ P_set, color u ≠ color v → G.Adj u v)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲)
    (hbound : ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        ((P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j)).card ≤
      P_set.card - 𝒲.length) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  have hP_ne : P_set.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨toSpec, htoSpec, hunits, hports_eq⟩ :=
    validCoreUnits_of_single_paths hP_ne 𝒲 h𝒲_len h𝒲_nd h𝒲_ep h𝒲_int h𝒲_pw
  have hbound' : ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        ((unitEndpoints (𝒲.map toSpec)).toFinset.filter (fun v => color v = j)).card ≤
      P_set.card - (𝒲.map toSpec).length := by
    intro j
    rw [hports_eq, List.length_map]
    exact hbound j
  obtain ⟨C, hC⟩ :=
    multipartite_core_absorption_abstract color hP_card hP_adj (𝒲.map toSpec) hunits hbound'
  exact expand_validCoreAbsorption_single hP_card 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int
    h𝒲_pw h𝒲_cover toSpec htoSpec C hC

/-- Helper: unordered consecutive edges of a path `p : List V`. -/
private def pathEdgeFinset [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert s(a, b) (pathEdgeFinset (b :: rest))

private lemma mem_pathEdgeFinset_iff [DecidableEq V] {p : List V} {e : Sym2 V} :
    e ∈ pathEdgeFinset p ↔
    ∃ r : ℕ, ∃ h : r + 1 < p.length, e = s(p[r]'(by omega), p[r + 1]'h) := by
  induction p with
  | nil => simp [pathEdgeFinset]
  | cons a rest ih =>
    cases rest with
    | nil => simp [pathEdgeFinset]
    | cons b rs =>
      simp only [pathEdgeFinset, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨r, hr, rfl⟩)
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨r + 1, by simpa using hr, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        cases r with
        | zero => left; rfl
        | succ r => right; exact ⟨r, by simpa using hr, rfl⟩

private lemma mem_of_mem_pathEdgeFinset [DecidableEq V] {p : List V} {e : Sym2 V} {x : V}
    (he : e ∈ pathEdgeFinset p) (hx : x ∈ e) : x ∈ p := by
  rcases mem_pathEdgeFinset_iff.mp he with ⟨r, hr, rfl⟩
  rw [Sym2.mem_iff] at hx
  rcases hx with rfl | rfl <;> exact List.getElem_mem _

private lemma card_pathEdgeFinset_incident [DecidableEq V] {p : List V} (hlen : 2 ≤ p.length)
    (hnd : p.Nodup) {x : V} (hx : x ∈ p) :
    ((pathEdgeFinset p).filter (fun e => x ∈ e)).card =
      if x = p.head (List.ne_nil_of_length_pos (by omega)) ∨
         x = p.getLast (List.ne_nil_of_length_pos (by omega)) then 1 else 2 := by
  have hpne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
  have hinc : ∀ e : Sym2 V, e ∈ (pathEdgeFinset p).filter (fun e => p[idx]'hidx ∈ e) ↔
      (∃ h : idx + 1 < p.length, e = s(p[idx]'hidx, p[idx + 1]'h)) ∨
      (∃ h : 0 < idx, e = s(p[idx - 1]'(by omega), p[idx]'hidx)) := by
    intro e
    simp only [Finset.mem_filter, mem_pathEdgeFinset_iff]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, hmem⟩
      rw [Sym2.mem_iff] at hmem
      rcases hmem with h1 | h2
      · left
        have hr_eq : idx = r := (List.Nodup.getElem_inj_iff hnd).mp h1
        subst hr_eq
        exact ⟨hr, rfl⟩
      · right
        have hr_eq : idx = r + 1 := (List.Nodup.getElem_inj_iff hnd).mp h2
        refine ⟨by omega, ?_⟩
        rw [h2]; congr 1; simp [hr_eq]
    · rintro (⟨hlt, rfl⟩ | ⟨hpos, rfl⟩)
      · exact ⟨⟨idx, hlt, rfl⟩, Sym2.mem_mk_left _ _⟩
      · refine ⟨⟨idx - 1, by omega, ?_⟩, Sym2.mem_mk_right _ _⟩
        congr 1; simp [show idx - 1 + 1 = idx by omega]
  by_cases h0 : idx = 0
  · subst h0
    have hhd : p[0]'hidx = p.head hpne := (List.head_eq_getElem hpne).symm
    have hset : (pathEdgeFinset p).filter (fun e => p[0]'hidx ∈ e) =
        {s(p[0]'hidx, p[1]'(by omega))} := by
      ext e; rw [hinc]; simp [show 1 < p.length by omega]
    rw [hset, Finset.card_singleton, if_pos (Or.inl hhd)]
  · by_cases hlt : idx = p.length - 1
    · have hgl : p[idx]'hidx = p.getLast hpne := by
        rw [List.getLast_eq_getElem hpne]; congr 1
      have hset : (pathEdgeFinset p).filter (fun e => p[idx]'hidx ∈ e) =
          {s(p[idx - 1]'(by omega), p[idx]'hidx)} := by
        ext e; rw [hinc]; simp [show ¬ idx + 1 < p.length by omega, show 0 < idx by omega]
      rw [hset, Finset.card_singleton, if_pos (Or.inr hgl)]
    · have hlt1 : idx + 1 < p.length := by omega
      have hpos : 0 < idx := by omega
      have hne_hd : p[idx]'hidx ≠ p.head hpne := by
        rw [List.head_eq_getElem hpne]
        intro h; exact h0 ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hne_lt : p[idx]'hidx ≠ p.getLast hpne := by
        rw [List.getLast_eq_getElem hpne]
        intro h; exact hlt ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hne_e : s(p[idx]'hidx, p[idx + 1]'hlt1) ≠ s(p[idx - 1]'(by omega), p[idx]'hidx) := by
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := (List.Nodup.getElem_inj_iff hnd).mp h1; omega
        · have := (List.Nodup.getElem_inj_iff hnd).mp h2; omega
      have hset : (pathEdgeFinset p).filter (fun e => p[idx]'hidx ∈ e) =
          {s(p[idx]'hidx, p[idx + 1]'hlt1), s(p[idx - 1]'(by omega), p[idx]'hidx)} := by
        ext e; rw [hinc]; simp [hlt1, hpos]
      rw [hset, Finset.card_pair hne_e, if_neg (by tauto)]

/-- Necessity direction of Theorem 2.2, factored into its own helper for fast elaboration. -/
private lemma multipartite_necessity [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲)
    (hP_no_extra : ∀ u ∈ P_set, ∀ v ∈ P_set, G.Adj u v → color u = color v →
      [u, v] ∈ 𝒲 ∨ [v, u] ∈ 𝒲)
    (L : List V) (hL : IsHamiltonCycleList G L) (hL_cont : ∀ p ∈ 𝒲, CyclicContainsPath L p) :
    ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        ((P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j)).card ≤
      P_set.card - 𝒲.length := by
  classical
  rcases hL with ⟨hL_len, hL_nd, hL_ch, ⟨hL_ne, hL_cl⟩, hL_cov⟩
  let nL := L.length
  have hnL_pos : 0 < nL := by omega
  have hL_edge_adj : ∀ t : Fin nL,
      G.Adj L[t.1] (L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos)) :=
    fun t => isCyclicMatch_getElem ⟨hL_ne, hL_ch, hL_cl⟩ t
  let cycEdge : Fin nL → Sym2 V := fun t => s(L[t.1], L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos))
  have hcycEdge_inj : Function.Injective cycEdge := by
    intro t₁ t₂ heq
    dsimp [cycEdge] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1)
    · exfalso
      have e1 : t₁.1 = (t₂.1 + 1) % nL := (List.Nodup.getElem_inj_iff hL_nd).mp h1
      have e2 : (t₁.1 + 1) % nL = t₂.1 := (List.Nodup.getElem_inj_iff hL_nd).mp h2
      have ht1 := t₁.2; have ht2 := t₂.2
      by_cases hlt1 : t₁.1 + 1 < nL
      · rw [Nat.mod_eq_of_lt hlt1] at e2
        by_cases hlt2 : t₂.1 + 1 < nL
        · rw [Nat.mod_eq_of_lt hlt2] at e1; omega
        · have : t₂.1 + 1 = nL := by omega
          rw [this, Nat.mod_self] at e1; omega
      · have : t₁.1 + 1 = nL := by omega
        rw [this, Nat.mod_self] at e2
        have hlt2 : t₂.1 + 1 < nL := by omega
        rw [Nat.mod_eq_of_lt hlt2] at e1; omega
  let allWEdges : Finset (Sym2 V) := 𝒲.foldr (fun p acc => pathEdgeFinset p ∪ acc) ∅
  have hmem_allW : ∀ e : Sym2 V, e ∈ allWEdges ↔ ∃ p ∈ 𝒲, e ∈ pathEdgeFinset p := by
    intro e
    have hgen : ∀ M : List (List V),
        e ∈ M.foldr (fun p acc => pathEdgeFinset p ∪ acc) ∅ ↔ ∃ p ∈ M, e ∈ pathEdgeFinset p := by
      intro M; induction M with | nil => simp | cons p M ih => simp [ih]
    exact hgen 𝒲
  have hallW_in_cyc : ∀ p ∈ 𝒲, ∀ e ∈ pathEdgeFinset p, ∃ t : Fin nL, cycEdge t = e := by
    intro p hpW e he
    rcases mem_pathEdgeFinset_iff.mp he with ⟨r, hlt, rfl⟩
    have hrot_get : ∀ k i (hi : i < nL), (L.rotate k)[i]'(by simpa [nL] using hi) =
        L[(i + k) % nL]'(Nat.mod_lt _ hnL_pos) := fun k i hi => by
      simp [nL, List.getElem_rotate]
    rcases hL_cont p hpW with ⟨k, ⟨suf, hsuf⟩ | ⟨suf, hsuf⟩⟩
    · have hr_lt_rot : r + 1 < (L.rotate k).length := by
        rw [← hsuf, List.length_append]; omega
      have h1 : (L.rotate k)[r]'(by omega) = p[r]'(by omega) := by
        simp only [← hsuf, List.getElem_append_left (by omega : r < p.length)]
      have h2 : (L.rotate k)[r + 1]'hr_lt_rot = p[r + 1]'hlt := by
        simp only [← hsuf, List.getElem_append_left hlt]
      refine ⟨⟨(r + k) % nL, Nat.mod_lt _ hnL_pos⟩, ?_⟩
      dsimp [cycEdge]
      have ht1 : L[(r + k) % nL]'(Nat.mod_lt _ hnL_pos) = p[r]'(by omega) := by
        rw [← hrot_get k r (by simpa [nL] using Nat.lt_of_succ_lt hr_lt_rot), h1]
      have ht2 : L[((r + k) % nL + 1) % nL]'(Nat.mod_lt _ hnL_pos) = p[r + 1]'hlt := by
        have hmod : ((r + k) % nL + 1) % nL = (r + 1 + k) % nL := by
          rw [Nat.mod_add_mod]; congr 1; omega
        simp only [hmod]
        rw [← hrot_get k (r + 1) (by simpa [nL] using hr_lt_rot), h2]
      rw [ht1, ht2]
    · let r' := p.length - 2 - r
      have hr'_lt : r' + 1 < p.reverse.length := by simp; omega
      have hr'_rot : r' + 1 < (L.rotate k).length := by
        rw [← hsuf, List.length_append]; omega
      have h1 : (L.rotate k)[r']'(by omega) = p[r + 1]'hlt := by
        simp only [← hsuf, List.getElem_append_left (by omega : r' < p.reverse.length),
          List.getElem_reverse]
        congr 1; omega
      have h2 : (L.rotate k)[r' + 1]'hr'_rot = p[r]'(by omega) := by
        simp only [← hsuf, List.getElem_append_left hr'_lt, List.getElem_reverse]
        congr 1; omega
      refine ⟨⟨(r' + k) % nL, Nat.mod_lt _ hnL_pos⟩, ?_⟩
      dsimp [cycEdge]
      have ht1 : L[(r' + k) % nL]'(Nat.mod_lt _ hnL_pos) = p[r + 1]'hlt := by
        rw [← hrot_get k r' (by simpa [nL] using Nat.lt_of_succ_lt hr'_rot), h1]
      have ht2 : L[((r' + k) % nL + 1) % nL]'(Nat.mod_lt _ hnL_pos) = p[r]'(by omega) := by
        have hmod : ((r' + k) % nL + 1) % nL = (r' + 1 + k) % nL := by
          rw [Nat.mod_add_mod]; congr 1; omega
        simp only [hmod]
        rw [← hrot_get k (r' + 1) (by simpa [nL] using hr'_rot), h2]
      rw [ht1, ht2, Sym2.eq_swap]
  let E_rem : Finset (Fin nL) := Finset.univ.filter (fun t => cycEdge t ∉ allWEdges)
  let degRem (x : V) : ℕ := (E_rem.filter (fun t => x ∈ cycEdge t)).card
  have hdegL_two : ∀ x : V, (Finset.univ.filter (fun t : Fin nL => x ∈ cycEdge t)).card = 2 := by
    intro x
    rcases List.mem_iff_getElem.mp (hL_cov x) with ⟨i, hi, rfl⟩
    let t_out : Fin nL := ⟨i, hi⟩
    let t_in : Fin nL := ⟨(i + nL - 1) % nL, Nat.mod_lt _ hnL_pos⟩
    have hne_ti : t_out ≠ t_in := by
      intro h; have hval := congrArg Fin.val h; dsimp [t_out, t_in] at hval
      by_cases hi0 : i = 0
      · subst hi0; simp [Nat.mod_eq_of_lt (by omega : nL - 1 < nL)] at hval; omega
      · rw [show i + nL - 1 = nL + (i - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : i - 1 < nL)] at hval
        omega
    have hset : Finset.univ.filter (fun t : Fin nL => L[i]'hi ∈ cycEdge t) = {t_out, t_in} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, cycEdge, Sym2.mem_iff]
      constructor
      · rintro (h1 | h2)
        · left; exact (Fin.ext ((List.Nodup.getElem_inj_iff hL_nd).mp h1)).symm
        · right
          have hmod : i = (t.1 + 1) % nL := (List.Nodup.getElem_inj_iff hL_nd).mp h2
          ext; dsimp [t_in]
          have ht := t.2
          by_cases hlt : t.1 + 1 < nL
          · rw [Nat.mod_eq_of_lt hlt] at hmod
            rw [hmod, show t.1 + 1 + nL - 1 = t.1 + nL by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt ht]
          · have : t.1 + 1 = nL := by omega
            rw [this, Nat.mod_self] at hmod
            rw [hmod, Nat.zero_add, Nat.mod_eq_of_lt (by omega : nL - 1 < nL)]
            omega
      · rintro (rfl | rfl)
        · left; rfl
        · right; dsimp [t_in]; congr 1
          by_cases hi0 : i = 0
          · subst hi0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : nL - 1 < nL),
              show nL - 1 + 1 = nL by omega, Nat.mod_self]
          · rw [show i + nL - 1 = nL + (i - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : i - 1 < nL), show i - 1 + 1 = i by omega,
              Nat.mod_eq_of_lt hi]
    rw [hset, Finset.card_pair hne_ti]
  have hdegRem : ∀ x : V,
      degRem x = if x ∉ P_set then 0 else if x ∈ listPathVerts 𝒲 then 1 else 2 := by
    intro x
    let S_t := Finset.univ.filter (fun t : Fin nL => cycEdge t ∈ allWEdges ∧ x ∈ cycEdge t)
    let S_e := allWEdges.filter (fun e => x ∈ e)
    have hpart : degRem x + S_t.card = 2 := by
      rw [← hdegL_two x, ← Finset.card_union_of_disjoint]
      · congr 1; ext t; simp [E_rem, S_t]; tauto
      · rw [Finset.disjoint_left]
        intro t h1 h2
        simp only [E_rem, S_t, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.1 h2.1
    have hbij : S_t.card = S_e.card := by
      have himg : S_t.image cycEdge = S_e := by
        ext e
        simp only [Finset.mem_image, S_t, S_e, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ⟨heW, hxe⟩, rfl⟩; exact ⟨heW, hxe⟩
        · rintro ⟨heW, hxe⟩
          rcases (hmem_allW e).mp heW with ⟨p, hpW, hep⟩
          obtain ⟨t, rfl⟩ := hallW_in_cyc p hpW e hep
          exact ⟨t, ⟨heW, hxe⟩, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hcycEdge_inj]
    have hSe_val : S_e.card = if x ∉ P_set then 2 else if x ∈ listPathVerts 𝒲 then 1 else 0 := by
      by_cases hxW : x ∈ listPathVerts 𝒲
      · rcases mem_listPathVerts.mp hxW with ⟨p, hpW, hxp⟩
        have hSe_eq : S_e = (pathEdgeFinset p).filter (fun e => x ∈ e) := by
          ext e
          simp only [S_e, Finset.mem_filter, hmem_allW]
          constructor
          · rintro ⟨⟨q, hqW, heq⟩, hxe⟩
            have hxq : x ∈ q := mem_of_mem_pathEdgeFinset heq hxe
            have hqp : q = p := by
              by_contra hne
              have hpw_symm : ∀ L : List (List V),
                  L.Pairwise (fun a b => Disjoint a.toFinset b.toFinset) →
                  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint a.toFinset b.toFinset := by
                intro M hM
                induction M with
                | nil => intro a ha; cases ha
                | cons c M ih =>
                  rw [List.pairwise_cons] at hM
                  intro a ha b hb hab
                  rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                  · exact absurd rfl hab
                  · exact hM.1 b hb'
                  · exact (hM.1 a ha').symm
                  · exact ih hM.2 a ha' b hb' hab
              have hdisj := hpw_symm 𝒲 h𝒲_pw p hpW q hqW (Ne.symm hne)
              exact Finset.disjoint_left.mp hdisj
                (List.mem_toFinset.mpr hxp) (List.mem_toFinset.mpr hxq)
            exact ⟨hqp ▸ heq, hxe⟩
          · rintro ⟨hep, hxe⟩; exact ⟨⟨p, hpW, hep⟩, hxe⟩
        rw [hSe_eq, card_pathEdgeFinset_incident (h𝒲_len p hpW) (h𝒲_nd p hpW) hxp]
        have hpne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
        have hend_iff : (x = p.head hpne ∨ x = p.getLast hpne) ↔ x ∈ P_set := by
          constructor
          · rintro (rfl | rfl)
            · exact (h𝒲_ep p hpW hpne).1
            · exact (h𝒲_ep p hpW hpne).2
          · intro hxP
            by_contra hneither; push Not at hneither
            have hmem_tl : x ∈ p.tail := by
              have hcons := (List.cons_head_tail hpne).symm
              rw [hcons, List.mem_cons] at hxp
              exact hxp.resolve_left hneither.1
            have htl_ne : p.tail ≠ [] := by
              have hlen2 := h𝒲_len p hpW
              cases hp : p with
              | nil => exact absurd hp hpne
              | cons a rest =>
                cases rest with
                | nil => simp [hp] at hlen2
                | cons b rs => simp
            have hmem_dl : x ∈ p.tail.dropLast := by
              have hsnoc := (List.dropLast_append_getLast htl_ne).symm
              rw [hsnoc, List.mem_append, List.mem_singleton] at hmem_tl
              exact hmem_tl.resolve_right fun hlast =>
                hneither.2 (hlast.trans (getLast_tail_eq p htl_ne hpne))
            exact h𝒲_int p hpW x hmem_dl hxP
        by_cases hxP : x ∈ P_set
        · simp [hxP, hxW, hend_iff.mpr hxP]
        · have hnotend : ¬(x = p.head hpne ∨ x = p.getLast hpne) := fun h => hxP (hend_iff.mp h)
          simp [hxP, hnotend]
      · have hxP : x ∈ P_set := by
          by_contra hxP; exact hxW (h𝒲_cover x hxP)
        have hSe_empty : S_e = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heW, hxe⟩
          rcases (hmem_allW e).mp heW with ⟨p, hpW, hep⟩
          exact hxW (mem_listPathVerts.mpr ⟨p, hpW, mem_of_mem_pathEdgeFinset hep hxe⟩)
        simp [hxP, hxW, hSe_empty]
    rw [hbij, hSe_val] at hpart
    split_ifs at hpart ⊢ <;> omega
  have hErem_props : ∀ t ∈ E_rem,
      L[t.1] ∈ P_set ∧ L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ P_set ∧
      color L[t.1] ≠ color (L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos)) := by
    intro t ht
    have hpos1 : 0 < degRem L[t.1] := Finset.card_pos.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, Sym2.mem_mk_left _ _⟩⟩
    have hpos2 : 0 < degRem (L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos)) := Finset.card_pos.mpr
      ⟨t, Finset.mem_filter.mpr ⟨ht, Sym2.mem_mk_right _ _⟩⟩
    have h1P : L[t.1] ∈ P_set := by
      by_contra hnot; rw [hdegRem, if_pos hnot] at hpos1; omega
    have h2P : L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ P_set := by
      by_contra hnot; rw [hdegRem, if_pos hnot] at hpos2; omega
    refine ⟨h1P, h2P, fun hcol => ?_⟩
    have hadj := hL_edge_adj t
    have hor := hP_no_extra _ h1P _ h2P hadj hcol
    have hmemW : cycEdge t ∈ allWEdges := by
      rw [hmem_allW]
      rcases hor with hmem | hmem
      · exact ⟨_, hmem, by simp [pathEdgeFinset, cycEdge]⟩
      · exact ⟨_, hmem, by simp [pathEdgeFinset, cycEdge, Sym2.eq_swap]⟩
    exact (Finset.mem_filter.mp ht).2 hmemW
  have hsum_deg : ∀ S : Finset V,
      ∑ x ∈ S, degRem x =
      ∑ t ∈ E_rem, ((if L[t.1] ∈ S then 1 else 0) +
        (if L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ S then 1 else 0)) := by
    intro S
    have hne_ends : ∀ t : Fin nL, L[t.1] ≠ L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) :=
      fun t => (hL_edge_adj t).ne
    calc ∑ x ∈ S, degRem x
        = ∑ x ∈ S, ∑ t ∈ E_rem, if x ∈ cycEdge t then 1 else 0 :=
          Finset.sum_congr rfl fun x _ => by simp [degRem]
      _ = ∑ t ∈ E_rem, ∑ x ∈ S, if x ∈ cycEdge t then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ E_rem, ((if L[t.1] ∈ S then 1 else 0) +
            (if L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ S then 1 else 0)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hfilt : S.filter (fun x => x ∈ cycEdge t) =
              (if L[t.1] ∈ S then {L[t.1]} else ∅) ∪
              (if L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ S then
                {L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos)} else ∅) := by
            ext x
            simp only [Finset.mem_filter, cycEdge, Sym2.mem_iff, Finset.mem_union]
            by_cases h1 : L[t.1] ∈ S <;> by_cases h2 : L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ S
            · simp only [h1, h2, ↓reduceIte, Finset.mem_singleton]
              exact ⟨fun ⟨_, hor⟩ => hor, fun hor => ⟨by rcases hor with rfl | rfl <;> assumption, hor⟩⟩
            · simp only [h1, h2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, or_false]
              exact ⟨fun ⟨hx, hor⟩ => hor.resolve_right (fun heq => h2 (heq ▸ hx)),
                fun heq => ⟨heq ▸ h1, Or.inl heq⟩⟩
            · simp only [h1, h2, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, false_or]
              exact ⟨fun ⟨hx, hor⟩ => hor.resolve_left (fun heq => h1 (heq ▸ hx)),
                fun heq => ⟨heq ▸ h2, Or.inr heq⟩⟩
            · simp only [h1, h2, ↓reduceIte, Finset.notMem_empty, or_self, iff_false]
              rintro ⟨hx, rfl | rfl⟩ <;> contradiction
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt,
            Finset.card_union_of_disjoint]
          · split_ifs <;> simp
          · split_ifs <;> simp [hne_ends t]
  have hports_card : (P_set ∩ listPathVerts 𝒲).card = 2 * 𝒲.length := by
    have hP_ne : P_set.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨toSpec, _, hunits, hports_eq⟩ :=
      validCoreUnits_of_single_paths hP_ne 𝒲 h𝒲_len h𝒲_nd h𝒲_ep h𝒲_int h𝒲_pw
    rw [← hports_eq, List.toFinset_card_of_nodup hunits.1, unitEndpoints_length, List.length_map]
  have hdeg_subset : ∀ S : Finset V, S ⊆ P_set →
      ∑ x ∈ S, degRem x = 2 * S.card - (S ∩ listPathVerts 𝒲).card := by
    intro S hS
    let S1 := S ∩ listPathVerts 𝒲
    let S2 := S \ listPathVerts 𝒲
    have hsplit : S = S1 ∪ S2 := by ext x; simp [S1, S2]; tauto
    have hd : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hcard_add : S1.card + S2.card = S.card := by
      rw [← Finset.card_union_of_disjoint hd, ← hsplit]
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd]
    have hs1 : ∑ x ∈ S1, degRem x = S1.card := by
      calc _ = ∑ _x ∈ S1, 1 := Finset.sum_congr rfl fun x hx => by
            rw [hdegRem]; simp [hS (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2]
        _ = _ := by simp
    have hs2 : ∑ x ∈ S2, degRem x = 2 * S2.card := by
      calc _ = ∑ _x ∈ S2, 2 := Finset.sum_congr rfl fun x hx => by
            rw [hdegRem]; simp [hS (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2]
        _ = _ := by simp [mul_comm]
    rw [hs1, hs2]
    dsimp [S1, S2] at hcard_add ⊢
    omega
  have hErem_card : E_rem.card = P_set.card - 𝒲.length := by
    have h1 := hsum_deg P_set
    have hLHS := hdeg_subset P_set Finset.Subset.rfl
    have hRHS : ∑ t ∈ E_rem, ((if L[t.1] ∈ P_set then 1 else 0) +
          (if L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ P_set then 1 else 0)) =
        2 * E_rem.card := by
      calc _ = ∑ _t ∈ E_rem, 2 := Finset.sum_congr rfl fun t ht => by
              have hp := hErem_props t ht; simp [hp.1, hp.2.1]
        _ = 2 * E_rem.card := by simp [mul_comm]
    rw [hLHS, hRHS, hports_card] at h1
    have h2p : 2 * 𝒲.length ≤ P_set.card :=
      hports_card ▸ Finset.card_le_card Finset.inter_subset_left
    omega
  intro j
  let Aj := P_set.filter (fun v => color v = j)
  have hAj_inter : Aj ∩ listPathVerts 𝒲 = (P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j) := by
    ext x; simp [Aj]; tauto
  have hAj_sum : ∑ x ∈ Aj, degRem x =
      2 * Aj.card - ((P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j)).card := by
    rw [← hAj_inter]
    exact hdeg_subset Aj (Finset.filter_subset _ P_set)
  have hRHS_le : ∑ t ∈ E_rem, ((if L[t.1] ∈ Aj then 1 else 0) +
        (if L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∈ Aj then 1 else 0)) ≤ E_rem.card := by
    calc _ ≤ ∑ _t ∈ E_rem, 1 := Finset.sum_le_sum fun t ht => by
            have hcol := (hErem_props t ht).2.2
            by_cases h1 : L[t.1] ∈ Aj
            · have h2 : L[(t.1 + 1) % nL]'(Nat.mod_lt _ hnL_pos) ∉ Aj := fun h2 =>
                hcol ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
              simp [h1, h2]
            · split_ifs <;> omega
      _ = E_rem.card := by simp
  have hfinal := hsum_deg Aj
  rw [hAj_sum] at hfinal
  change 2 * Aj.card - ((P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j)).card ≤
      P_set.card - 𝒲.length
  rw [← hErem_card, hfinal]
  exact hRHS_le

/-- **Theorem 2.2 (Exact multipartite absorption — both directions):**
Let `P_set` (`|P_set| ≥ 3`) be a complete multipartite core with part coloring `color`, and let
`𝒲` be a family of `p` pairwise vertex-disjoint positive-length simple paths in `G` with distinct
endpoints in `P_set` and interiors covering `V \ P_set` (length-1 paths and `𝒲 = []` permitted).
Assuming no extra intra-part edges inside `P_set` beyond length-1 paths of `𝒲` (in particular,
whenever `P_set` induces a complete multipartite graph in `G`, or `G` is the union of `P` and `𝒲`),
`G` has a Hamilton cycle preserving every path of `𝒲` intact **if and only if**
`2 * |A_j| - e_j ≤ |P_set| - |𝒲|` for every color `j`. -/
theorem exact_multipartite_absorption [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_adj : ∀ u ∈ P_set, ∀ v ∈ P_set, color u ≠ color v → G.Adj u v)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲)
    (hP_no_extra : ∀ u ∈ P_set, ∀ v ∈ P_set, G.Adj u v → color u = color v →
      [u, v] ∈ 𝒲 ∨ [v, u] ∈ 𝒲) :
    (∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p) ↔
    ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        ((P_set ∩ listPathVerts 𝒲).filter (fun v => color v = j)).card ≤
      P_set.card - 𝒲.length :=
  ⟨fun ⟨L, hL, hL_cont⟩ => multipartite_necessity G P_set color hP_card 𝒲 h𝒲_len h𝒲_nd
      h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover hP_no_extra L hL hL_cont,
   multipartite_absorption_of_bound G P_set color hP_card hP_adj 𝒲 h𝒲_len h𝒲_nd h𝒲_ch
      h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover⟩

/-- Arithmetic core of **Corollary 2.5**: if `3 * |A_j| ≤ |P_set|`, then for any port set
`ports ⊆ P_set` of even size `2 * p`, `2 * |A_j| - |A_j ∩ ports| ≤ |P_set| - p`. -/
lemma multipartite_bound_of_part_le_third [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (P_set ports : Finset V) (color : V → κ) (p : ℕ)
    (hports_sub : ports ⊆ P_set) (hports_card : ports.card = 2 * p)
    (hpart : ∀ j : κ, 3 * (P_set.filter (fun v => color v = j)).card ≤ P_set.card) :
    ∀ j : κ,
      2 * (P_set.filter (fun v => color v = j)).card -
        (ports.filter (fun v => color v = j)).card ≤
      P_set.card - p := by
  intro j
  let Aj := P_set.filter (fun v => color v = j)
  let Ej := ports.filter (fun v => color v = j)
  have hEj_sub : Ej ⊆ ports := Finset.filter_subset _ ports
  have hout_sub : ports \ Ej ⊆ P_set \ Aj := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvp, hvnotE⟩
    refine Finset.mem_sdiff.mpr ⟨hports_sub hvp, fun hvA => ?_⟩
    exact hvnotE (Finset.mem_filter.mpr ⟨hvp, (Finset.mem_filter.mp hvA).2⟩)
  have h1 : (ports \ Ej).card + Ej.card = ports.card := Finset.card_sdiff_add_card_eq_card hEj_sub
  have h2 : (P_set \ Aj).card + Aj.card = P_set.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P_set)
  have hle : (ports \ Ej).card ≤ (P_set \ Aj).card := Finset.card_le_card hout_sub
  have h3 := hpart j
  change 3 * Aj.card ≤ P_set.card at h3
  have h2p : 2 * p ≤ P_set.card := hports_card ▸ Finset.card_le_card hports_sub
  change 2 * Aj.card - Ej.card ≤ P_set.card - p
  omega

/-- A `2`-tough complete multipartite induced subgraph of order `n ≥ 3` has every part of
size at most `n / 3`. -/
lemma multipartite_part_le_third_of_twoTough [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_indep : ∀ u ∈ P_set, ∀ v ∈ P_set, color u = color v → ¬ G.Adj u v)
    (htough : IsTough (G.induce (P_set : Set V)) 2) :
    ∀ j : κ, 3 * (P_set.filter (fun v => color v = j)).card ≤ P_set.card := by
  classical
  intro j
  let Aj := P_set.filter (fun v => color v = j)
  change 3 * Aj.card ≤ P_set.card
  by_cases h1 : Aj.card ≤ 1
  · omega
  · have hAj_ge2 : 2 ≤ Aj.card := by omega
    let W := {v : V // v ∈ (P_set : Set V)}
    let S : Finset W := Finset.univ.filter (fun x : W => color x.1 ≠ j)
    let H := deleteVerts (G.induce (P_set : Set V)) S
    let eVert : {x : W // x ∉ S} ≃ {v : V // v ∈ Aj} :=
      { toFun := fun y => ⟨y.1.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp y.1.2, by
          have := y.2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
          exact this⟩⟩
        invFun := fun z => ⟨⟨z.1, Finset.mem_coe.mpr (Finset.mem_filter.mp z.2).1⟩, by
          simp [S, (Finset.mem_filter.mp z.2).2]⟩
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl }
    have hH_edgeless : ∀ a b : {x : W // x ∉ S}, ¬ H.Adj a b := by
      intro a b hab
      have haP : a.1.1 ∈ P_set := Finset.mem_coe.mp a.1.2
      have hbP : b.1.1 ∈ P_set := Finset.mem_coe.mp b.1.2
      have hac : color a.1.1 = j := by
        have := a.2; simpa [S] using this
      have hbc : color b.1.1 = j := by
        have := b.2; simpa [S] using this
      exact hP_indep _ haP _ hbP (hac.trans hbc.symm) hab
    have hmk_bij : Function.Bijective (H.connectedComponentMk) := by
      refine ⟨fun a b hab => ?_, fun c => ⟨c.out, Quot.out_eq c⟩⟩
      have hreach : H.Reachable a b := SimpleGraph.ConnectedComponent.exact hab
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hH_edgeless _ _)
    have hcomp_card : numComponents H = Aj.card := by
      unfold numComponents
      rw [← Nat.card_congr (Equiv.ofBijective _ hmk_bij), Nat.card_congr eVert,
        Nat.card_eq_fintype_card, Fintype.card_coe]
    have hS_card : S.card + Aj.card = P_set.card := by
      let AjW : Finset W := Finset.univ.filter (fun x : W => color x.1 = j)
      have hdisj : Disjoint S AjW := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : S ∪ AjW = Finset.univ := by
        ext x; simp [S, AjW, em']
      have hAjW_card : AjW.card = Aj.card := by
        have himg : AjW.image Subtype.val = Aj := by
          ext v
          simp only [Finset.mem_image, AjW, Aj, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨x, hxP⟩, hxc, rfl⟩; exact ⟨Finset.mem_coe.mp hxP, hxc⟩
          · rintro ⟨hvP, hvc⟩; exact ⟨⟨v, Finset.mem_coe.mpr hvP⟩, hvc, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      have hW_card : Fintype.card W = P_set.card := by
        dsimp [W]
        simp
      rw [← hAjW_card, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hW_card]
    have ht := htough S (by rw [hcomp_card]; exact hAj_ge2)
    rw [hcomp_card] at ht
    have ht_nat : 2 * Aj.card ≤ S.card := by
      have : ((2 * Aj.card : ℕ) : ℝ) ≤ (S.card : ℝ) := by push_cast; linarith
      exact Nat.cast_le.mp this
    omega

/-- **Corollary 2.5 (Uniform multipartite absorption):** If every part of a complete multipartite
core `P_set` of order `n ≥ 3` has size at most `n / 3`, then every valid prescribed path family `𝒲`
can be absorbed into a Hamilton cycle preserving every path of `𝒲` intact (no reserves needed!). -/
theorem uniform_multipartite_absorption [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_adj : ∀ u ∈ P_set, ∀ v ∈ P_set, color u ≠ color v → G.Adj u v)
    (hpart : ∀ j : κ, 3 * (P_set.filter (fun v => color v = j)).card ≤ P_set.card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  have hP_ne : P_set.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨toSpec, _, hunits, hports_eq⟩ :=
    validCoreUnits_of_single_paths hP_ne 𝒲 h𝒲_len h𝒲_nd h𝒲_ep h𝒲_int h𝒲_pw
  have hports_card : (P_set ∩ listPathVerts 𝒲).card = 2 * 𝒲.length := by
    rw [← hports_eq, List.toFinset_card_of_nodup hunits.1, unitEndpoints_length, List.length_map]
  have hbound := multipartite_bound_of_part_le_third P_set (P_set ∩ listPathVerts 𝒲) color
    𝒲.length Finset.inter_subset_left hports_card hpart
  exact multipartite_absorption_of_bound G P_set color hP_card hP_adj 𝒲 h𝒲_len h𝒲_nd h𝒲_ch
    h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover hbound

/-- **Corollary 2.5 (2-tough form):** Every `2`-tough complete multipartite core `P_set` of order
`≥ 3` absorbs every valid prescribed path family `𝒲` into a Hamilton cycle preserving every path
of `𝒲` intact. -/
theorem uniform_multipartite_absorption_of_twoTough [Fintype V] [DecidableEq V]
    {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (P_set : Finset V) (color : V → κ)
    (hP_card : 3 ≤ P_set.card)
    (hP_mp : ∀ u ∈ P_set, ∀ v ∈ P_set, G.Adj u v ↔ color u ≠ color v)
    (htough : IsTough (G.induce (P_set : Set V)) 2)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  have hpart := multipartite_part_le_third_of_twoTough G P_set color hP_card
    (fun u hu v hv hcol hadj => ((hP_mp u hu v hv).mp hadj) hcol) htough
  exact uniform_multipartite_absorption G P_set color hP_card
    (fun u hu v hv hne => (hP_mp u hu v hv).mpr hne) hpart 𝒲 h𝒲_len h𝒲_nd h𝒲_ch
    h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover

end MultipartiteSingleCore

/-! ## Section 4: Unified Sequential Core Absorption Engine, Theorem 2.6, Corollaries 2.7 & 2.8 -/

section SequentialAbsorption

variable {V : Type*}

private lemma mem_tail_dropLast_iff {α : Type*} (p : List α) (v : α) :
    v ∈ p.tail.dropLast ↔ ∃ i : ℕ, 0 < i ∧ ∃ h : i + 1 < p.length, p[i]'(by omega) = v := by
  constructor
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
    simp only [List.length_dropLast, List.length_tail] at hk
    refine ⟨k + 1, by omega, by omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
  · rintro ⟨i, hi0, hilt, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i - 1, by simp; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    congr 1; omega

private lemma mem_tail_dropLast_reverse {α : Type*} (p : List α) (v : α) :
    v ∈ p.reverse.tail.dropLast ↔ v ∈ p.tail.dropLast := by
  simp only [mem_tail_dropLast_iff, List.length_reverse]
  constructor
  · rintro ⟨i, hi0, hilt, rfl⟩
    refine ⟨p.length - 1 - i, by omega, by omega, ?_⟩
    rw [List.getElem_reverse]
  · rintro ⟨i, hi0, hilt, rfl⟩
    refine ⟨p.length - 1 - i, by omega, by omega, ?_⟩
    rw [List.getElem_reverse]
    congr 1; omega

private lemma mem_tail_dropLast_append {α : Type*} {p₁ p₂ : List α} (h1 : p₁ ≠ []) (h2 : p₂ ≠ [])
    {v : α} (hv : v ∈ (p₁ ++ p₂).tail.dropLast) :
    v ∈ p₁.tail.dropLast ∨ v = p₁.getLast h1 ∨ v = p₂.head h2 ∨ v ∈ p₂.tail.dropLast := by
  have hl1 : 0 < p₁.length := List.length_pos_of_ne_nil h1
  have hl2 : 0 < p₂.length := List.length_pos_of_ne_nil h2
  rcases (mem_tail_dropLast_iff (p₁ ++ p₂) v).mp hv with ⟨i, hi0, hilt, rfl⟩
  rw [List.length_append] at hilt
  by_cases hlt1 : i < p₁.length
  · rw [List.getElem_append_left hlt1]
    by_cases hlt1' : i + 1 < p₁.length
    · left
      exact (mem_tail_dropLast_iff p₁ _).mpr ⟨i, hi0, hlt1', rfl⟩
    · right; left
      rw [List.getLast_eq_getElem h1]
      congr 1; omega
  · rw [List.getElem_append_right (by omega)]
    by_cases heq1 : i = p₁.length
    · right; right; left
      rw [List.head_eq_getElem h2]
      congr 1; omega
    · right; right; right
      exact (mem_tail_dropLast_iff p₂ _).mpr ⟨i - p₁.length, by omega, by omega, rfl⟩

/-! ### Self-contained `splitAtPred` structural lemmas -/

private lemma sp_ne_nil {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α), L ≠ [] → splitAtPred cut L ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [splitAtPred]
  | a :: b :: rest, _ => by
    unfold splitAtPred
    cases splitAtPred cut (b :: rest) with
    | nil => simp
    | cons blk blks => split_ifs <;> simp

private lemma sp_mem_ne_nil {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (B : List α), B ∈ splitAtPred cut L → B ≠ []
  | [], _, h => by simp [splitAtPred] at h
  | [_], B, h => by simp [splitAtPred] at h; subst h; simp
  | a :: b :: rest, B, h => by
    unfold splitAtPred at h
    have hrec_ne := sp_ne_nil cut (b :: rest) (by simp)
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      rw [hsp] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hB
        · simp
        · exact sp_mem_ne_nil cut (b :: rest) B (hsp ▸ hB)
      · rcases List.mem_cons.mp h with rfl | hB
        · simp
        · exact sp_mem_ne_nil cut (b :: rest) B (hsp ▸ List.mem_cons_of_mem _ hB)

private lemma sp_flatten {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α), (splitAtPred cut L).flatten = L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := sp_flatten cut (b :: rest)
    have hrec_ne := sp_ne_nil cut (b :: rest) (by simp)
    unfold splitAtPred
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      rw [hsp] at ih
      split_ifs <;> simp [← ih]

private lemma sp_struct {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (hL : L ≠ []),
      let sp := splitAtPred cut L
      have hsp : sp ≠ [] := sp_ne_nil cut L hL
      (∀ B ∈ sp, B.IsChain (fun x y => cut x y = false)) ∧
      (∀ hne : (sp.head hsp) ≠ [], (sp.head hsp).head hne = L.head hL) ∧
      (∀ B ∈ sp.tail, ∀ hne : B ≠ [], ∃ prev ∈ L, cut prev (B.head hne) = true) ∧
      (∀ hne : (sp.getLast hsp) ≠ [], (sp.getLast hsp).getLast hne = L.getLast hL) ∧
      (∀ B ∈ sp.dropLast, ∀ hne : B ≠ [], ∃ next ∈ L, cut (B.getLast hne) next = true)
  | [], hL => absurd rfl hL
  | [a], _ => by
    refine ⟨fun B hB => ?_, fun _ => rfl, fun B hB => by simp [splitAtPred] at hB,
      fun _ => rfl, fun B hB => by simp [splitAtPred] at hB⟩
    simp only [splitAtPred, List.mem_singleton] at hB
    subst hB; exact List.isChain_singleton a
  | a :: b :: rest, _ => by
    obtain ⟨ih_ch, ih_hd, ih_tl, ih_lt, ih_dl⟩ := sp_struct cut (b :: rest) (by simp)
    have hrec_ne := sp_ne_nil cut (b :: rest) (by simp)
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      have hblk_ne : blk ≠ [] := sp_mem_ne_nil cut (b :: rest) blk (hsp ▸ by simp)
      have hblk_hd : blk.head hblk_ne = b := by
        have h := ih_hd (by simpa [hsp] using hblk_ne)
        simpa [hsp] using h
      by_cases hcut : cut a b = true
      · have hsp_eq : splitAtPred cut (a :: b :: rest) = [a] :: blk :: blks := by
          simp [splitAtPred, hsp, hcut]
        refine ⟨fun B hB => ?_, fun _ => ?_, fun B hB hne => ?_, fun hne => ?_, fun B hB hne => ?_⟩
        · rw [hsp_eq] at hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact List.isChain_singleton a
          · exact ih_ch B (hsp ▸ hB)
        · simp [hsp_eq]
        · rw [hsp_eq, List.tail_cons] at hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact ⟨a, by simp, by rw [hblk_hd]; exact hcut⟩
          · obtain ⟨prev, hp, hcp⟩ := ih_tl B (by simp [hsp, hB]) hne
            exact ⟨prev, by simp [hp], hcp⟩
        · have hlt_eq : (splitAtPred cut (a :: b :: rest)).getLast (sp_ne_nil cut _ (by simp)) =
              (blk :: blks).getLast (by simp) := by simp [hsp_eq]
          have h := ih_lt (by simpa [hsp, ← hlt_eq] using hne)
          simp only [hsp] at h
          grind
        · rw [hsp_eq, List.dropLast_cons_of_ne_nil (by simp)] at hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact ⟨b, by simp, hcut⟩
          · obtain ⟨next, hn, hcn⟩ := ih_dl B (by simp [hsp, hB]) hne
            exact ⟨next, by simp [hn], hcn⟩
      · have hcut_f : cut a b = false := Bool.eq_false_iff.mpr hcut
        have hsp_eq : splitAtPred cut (a :: b :: rest) = (a :: blk) :: blks := by
          simp [splitAtPred, hsp, hcut_f]
        refine ⟨fun B hB => ?_, fun _ => ?_, fun B hB hne => ?_, fun hne => ?_, fun B hB hne => ?_⟩
        · rw [hsp_eq] at hB
          rcases List.mem_cons.mp hB with rfl | hB
          · exact (ih_ch blk (hsp ▸ by simp)).cons_of_ne_nil hblk_ne (by rw [hblk_hd]; exact hcut_f)
          · exact ih_ch B (hsp ▸ List.mem_cons_of_mem _ hB)
        · simp [hsp_eq]
        · rw [hsp_eq, List.tail_cons] at hB
          obtain ⟨prev, hp, hcp⟩ := ih_tl B (by simp [hsp, hB]) hne
          exact ⟨prev, by simp [hp], hcp⟩
        · cases blks with
          | nil =>
            have h := ih_lt (by simpa [hsp] using hblk_ne)
            simp only [hsp, List.getLast_singleton] at h
            grind [List.getLast_cons]
          | cons b2 bs2 =>
            have hlt1 : (splitAtPred cut (a :: b :: rest)).getLast (sp_ne_nil cut _ (by simp)) =
                (b2 :: bs2).getLast (by simp) := by simp [hsp_eq]
            have h := ih_lt (by simpa [hsp, ← hlt1] using hne)
            simp only [hsp, List.getLast_cons (List.cons_ne_nil b2 bs2)] at h
            grind
        · cases blks with
          | nil => simp [hsp_eq] at hB
          | cons b2 bs2 =>
            rw [hsp_eq, List.dropLast_cons_of_ne_nil (by simp)] at hB
            rcases List.mem_cons.mp hB with rfl | hB
            · obtain ⟨next, hn, hcn⟩ := ih_dl blk (by simp [hsp]) hblk_ne
              exact ⟨next, by simp [hn], by simpa [List.getLast_cons hblk_ne] using hcn⟩
            · obtain ⟨next, hn, hcn⟩ := ih_dl B (by simp [hsp, hB]) hne
              exact ⟨next, by simp [hn], hcn⟩

private lemma sp_chain_false {α : Type*} (cut : α → α → Bool)
    (L : List α) (hL : L ≠ []) (B : List α) (hB : B ∈ splitAtPred cut L) :
    B.IsChain (fun x y => cut x y = false) ∧
    (∀ hne : B ≠ [], B.head hne = L.head hL ∨ ∃ prev ∈ L, cut prev (B.head hne) = true) ∧
    (∀ hne : B ≠ [], B.getLast hne = L.getLast hL ∨ ∃ next ∈ L, cut (B.getLast hne) next = true) := by
  obtain ⟨hch, hhd, htl, hlt, hdl⟩ := sp_struct cut L hL
  have hsp_ne : splitAtPred cut L ≠ [] := sp_ne_nil cut L hL
  refine ⟨hch B hB, fun hne => ?_, fun hne => ?_⟩
  · have hcons := (List.cons_head_tail hsp_ne).symm
    rw [hcons, List.mem_cons] at hB
    rcases hB with rfl | hBtl
    · exact Or.inl (hhd hne)
    · exact Or.inr (htl B hBtl hne)
  · have hsnoc := (List.dropLast_append_getLast hsp_ne).symm
    rw [hsnoc, List.mem_append, List.mem_singleton] at hB
    rcases hB with hBdl | rfl
    · exact Or.inr (hdl B hBdl hne)
    · exact Or.inl (hlt hne)

private lemma sp_preserves_false_pair {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (x y : α), [x, y] <:+: L → cut x y = false →
      ∃ B ∈ splitAtPred cut L, [x, y] <:+: B
  | [], _, _, ⟨_, _, h⟩, _ => by simp at h
  | [_], _, _, ⟨_, _, h⟩, _ => by have := congrArg List.length h; simp at this; omega
  | a :: b :: rest, x, y, ⟨pre, suf, heq⟩, hcut_xy => by
    have hrec_ne := sp_ne_nil cut (b :: rest) (by simp)
    unfold splitAtPred
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      have hblk_ne : blk ≠ [] := sp_mem_ne_nil cut (b :: rest) blk (hsp ▸ by simp)
      have hblk_hd : blk.head hblk_ne = b := by
        have hfl := sp_flatten cut (b :: rest)
        rw [hsp] at hfl
        have h1 : (blk :: blks).flatten.head (by simp [hblk_ne]) = blk.head hblk_ne := by
          simp [List.head_append_of_ne_nil hblk_ne]
        rw [← h1]; grind
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl, _⟩
        rw [hcut_xy]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨x :: blk, by simp, [], blk.tail, ?_⟩
        conv_rhs => rw [← List.cons_head_tail hblk_ne, hblk_hd]
        simp
      | cons p ps =>
        have hinf_rec : [x, y] <:+: b :: rest := ⟨ps, suf, by
          simp only [List.cons_append, List.cons.injEq] at heq; exact heq.2⟩
        obtain ⟨B, hB, hinfB⟩ := sp_preserves_false_pair cut (b :: rest) x y hinf_rec hcut_xy
        rw [hsp] at hB
        split_ifs
        · exact ⟨B, List.mem_cons_of_mem _ hB, hinfB⟩
        · rcases List.mem_cons.mp hB with rfl | hB'
          · rcases hinfB with ⟨p1, s1, h1⟩
            exact ⟨a :: B, by simp, a :: p1, s1, by rw [← h1]; simp⟩
          · exact ⟨B, List.mem_cons_of_mem _ hB', hinfB⟩

/-! ### Euler tour preserving every prescribed path intact -/

private noncomputable def coreIdxOf [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Finset V) (v : V) : Fin N :=
  if h : ∃ i : Fin N, v ∈ P i then Classical.choose h else ⟨0, by omega⟩

private lemma coreIdxOf_eq [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {i : Fin N} {v : V} (hv : v ∈ P i) : coreIdxOf hN P v = i := by
  have hex : ∃ j : Fin N, v ∈ P j := ⟨i, hv⟩
  simp only [coreIdxOf, dif_pos hex]
  by_contra hne
  exact Finset.disjoint_left.mp (hP _ _ hne) (Classical.choose_spec hex) hv

private lemma mem_coreIdxOf [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} {v : V} (hv : v ∈ Finset.univ.biUnion P) :
    v ∈ P (coreIdxOf hN P v) := by
  have hex : ∃ j : Fin N, v ∈ P j := by simpa [Finset.mem_biUnion] using hv
  simp only [coreIdxOf, dif_pos hex]
  exact Classical.choose_spec hex

/-- Strengthened Euler tour ordering that explicitly records that every `p ∈ 𝒲` appears intact
(either as `p` or `p.reverse`) in `Q` and preserves the exterior-interior invariant. -/
private lemma exists_euler_cycle_order_intact [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (𝒲 : List (List V)) (h𝒲_ne : 𝒲 ≠ [])
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    ∃ Q : List (List V),
      IsCyclicMatch (SameCorePair P Finset.univ) Q ∧
      (∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) ∧
      (∀ q ∈ Q, ∀ v ∈ q.tail.dropLast, v ∉ Finset.univ.biUnion P) ∧
      Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
      listPathVerts Q = listPathVerts 𝒲 ∧
      (∀ p ∈ 𝒲, ∃ q ∈ Q, p <:+: q ∨ p.reverse <:+: q) ∧
      (∀ i : Fin N, ∃ j : Fin Q.length,
        SameCorePair P {i} Q[j.1]
          (Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)))) := by
  classical
  let toEdge : List V → Fin N × Fin N × List V := fun p =>
    if hne : p ≠ [] then
      (coreIdxOf hN P (p.head hne), coreIdxOf hN P (p.getLast hne), p)
    else (⟨0, by omega⟩, ⟨0, by omega⟩, p)
  let E : List (Fin N × Fin N × List V) := 𝒲.map toEdge
  have hE_ne : E ≠ [] := by simp [E, h𝒲_ne]
  have hE_deg : ∀ i : Fin N, mgDeg E i = corePathDeg P 𝒲 i := by
    intro i
    simp only [mgDeg, corePathDeg, E, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hp; omega)
    simp only [Function.comp_apply, toEdge, dif_pos hne]
    have hep := h𝒲_ep p hp hne
    have h1 : coreIdxOf hN P (p.head hne) = i ↔ p.head hne ∈ P i :=
      ⟨fun h => h ▸ mem_coreIdxOf hN hep.1, fun h => coreIdxOf_eq hN hP_disj h⟩
    have h2 : coreIdxOf hN P (p.getLast hne) = i ↔ p.getLast hne ∈ P i :=
      ⟨fun h => h ▸ mem_coreIdxOf hN hep.2, fun h => coreIdxOf_eq hN hP_disj h⟩
    simp [h1, h2]
  have hE_even : ∀ i : Fin N, Even (mgDeg E i) := fun i => by rw [hE_deg i]; exact h𝒲_even i
  have hE_conn : ∀ u v : Fin N, (∃ e ∈ E, e.1 = u ∨ e.2.1 = u) →
      (∃ e ∈ E, e.1 = v ∨ e.2.1 = v) → (mgSimpleGraph E).Reachable u v := by
    intro u v _ _
    refine (h𝒲_conn.mono ?_) u v
    rintro a b ⟨hab, p, hp, hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · refine ⟨hab, toEdge p, List.mem_map_of_mem hp, Or.inl ?_⟩
      simp only [toEdge, dif_pos hne]
      exact ⟨coreIdxOf_eq hN hP_disj ha, coreIdxOf_eq hN hP_disj hb⟩
    · refine ⟨hab, toEdge p, List.mem_map_of_mem hp, Or.inr ?_⟩
      simp only [toEdge, dif_pos hne]
      exact ⟨coreIdxOf_eq hN hP_disj ha, coreIdxOf_eq hN hP_disj hb⟩
  obtain ⟨C, hC_tour, hC_perm⟩ := exists_euler_cycle_abstract E hE_ne hE_even hE_conn
  let orientPath : OriEdge (Fin N) (List V) → List V := fun e =>
    if e.rev then e.data.reverse else e.data
  let Q : List (List V) := C.map orientPath
  have hC_data_perm : (C.map OriEdge.data).Perm 𝒲 := by
    have h1 : (C.map (fun e => e.unorient.2.2)).Perm (E.map (fun x => x.2.2)) := by
      have hm := hC_perm.map (fun x : Fin N × Fin N × List V => x.2.2)
      rw [List.map_map] at hm; exact hm
    have h2 : C.map (fun e => e.unorient.2.2) = C.map OriEdge.data :=
      List.map_congr_left fun e _ => by cases hrev : e.rev <;> simp [OriEdge.unorient, hrev]
    have h3 : E.map (fun x => x.2.2) = 𝒲 := by
      simp only [E, List.map_map]
      conv_rhs => rw [← List.map_id 𝒲]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, toEdge, id_eq]; split_ifs <;> rfl
    rwa [h2, h3] at h1
  have hC_edge_in : ∀ c ∈ C, ∃ hne : orientPath c ≠ [],
      (orientPath c).head hne ∈ P c.src ∧ (orientPath c).getLast hne ∈ P c.dst := by
    intro c hc
    have hc_in_E : c.unorient ∈ E := hC_perm.subset (List.mem_map_of_mem hc)
    rcases List.mem_map.mp hc_in_E with ⟨p, hpW, hp_eq⟩
    have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hpW; omega)
    have hdata_eq : c.data = p := by
      have := congrArg (fun x => x.2.2) hp_eq
      cases hrev : c.rev <;> simp [toEdge, hne, OriEdge.unorient, hrev] at this <;> exact this.symm
    have hep := h𝒲_ep p hpW hne
    have hne_c : c.data ≠ [] := hdata_eq ▸ hne
    cases hrev : c.rev
    · have hne_o : orientPath c ≠ [] := by simp [orientPath, hrev, hne_c]
      have hsrc : coreIdxOf hN P (p.head hne) = c.src := by
        have := congrArg Prod.fst hp_eq; simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      have hdst : coreIdxOf hN P (p.getLast hne) = c.dst := by
        have := congrArg (fun x => x.2.1) hp_eq; simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      refine ⟨hne_o, ?_, ?_⟩
      · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte]
        have hhd_eq : c.data.head hne_c = p.head hne := by subst hdata_eq; rfl
        rw [hhd_eq, ← hsrc]; exact mem_coreIdxOf hN hep.1
      · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte]
        have hlt_eq : c.data.getLast hne_c = p.getLast hne := by subst hdata_eq; rfl
        rw [hlt_eq, ← hdst]; exact mem_coreIdxOf hN hep.2
    · have hne_o : orientPath c ≠ [] := by simp [orientPath, hrev, hne_c]
      have hsrc : coreIdxOf hN P (p.getLast hne) = c.src := by
        have := congrArg (fun x => x.2.1) hp_eq; simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      have hdst : coreIdxOf hN P (p.head hne) = c.dst := by
        have := congrArg Prod.fst hp_eq; simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      refine ⟨hne_o, ?_, ?_⟩
      · simp only [orientPath, hrev, ↓reduceIte, List.head_reverse]
        have hlt_eq : c.data.getLast hne_c = p.getLast hne := by subst hdata_eq; rfl
        rw [hlt_eq, ← hsrc]; exact mem_coreIdxOf hN hep.2
      · simp only [orientPath, hrev, ↓reduceIte, List.getLast_reverse]
        have hhd_eq : c.data.head hne_c = p.head hne := by subst hdata_eq; rfl
        rw [hhd_eq, ← hdst]; exact mem_coreIdxOf hN hep.1
  have hQ_props : ∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨c, hcC, rfl⟩
    have hpW : c.data ∈ 𝒲 := hC_data_perm.subset (List.mem_map_of_mem hcC)
    cases hrev : c.rev
    · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h𝒲_len _ hpW, h𝒲_nd _ hpW, h𝒲_ch _ hpW⟩
    · simp only [orientPath, hrev, ↓reduceIte]
      exact ⟨by simpa using h𝒲_len _ hpW, List.nodup_reverse.mpr (h𝒲_nd _ hpW),
        List.isChain_reverse.mpr ((h𝒲_ch _ hpW).imp fun _ _ h => h.symm)⟩
  have hQ_int : ∀ q ∈ Q, ∀ v ∈ q.tail.dropLast, v ∉ Finset.univ.biUnion P := by
    intro q hq v hv
    rcases List.mem_map.mp hq with ⟨c, hcC, rfl⟩
    have hpW : c.data ∈ 𝒲 := hC_data_perm.subset (List.mem_map_of_mem hcC)
    cases hrev : c.rev
    · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte] at hv
      exact h𝒲_int _ hpW v hv
    · simp only [orientPath, hrev, ↓reduceIte] at hv
      exact h𝒲_int _ hpW v ((mem_tail_dropLast_reverse c.data v).mp hv)
  have hQ_pw : Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
    have hpw_data := (hC_data_perm.pairwise_iff (fun h => h.symm)).mpr h𝒲_pw
    have hpw_C := (List.pairwise_map (R := fun p q : List V => Disjoint p.toFinset q.toFinset)).mp hpw_data
    rw [List.pairwise_map]
    refine hpw_C.imp fun {c₁ c₂} hdisj => ?_
    have h1 : (orientPath c₁).toFinset = c₁.data.toFinset := by
      cases hrev : c₁.rev <;> simp [orientPath, hrev]
    have h2 : (orientPath c₂).toFinset = c₂.data.toFinset := by
      cases hrev : c₂.rev <;> simp [orientPath, hrev]
    rw [h1, h2]; exact hdisj
  have hQ_verts : listPathVerts Q = listPathVerts 𝒲 := by
    ext v
    simp only [mem_listPathVerts]
    constructor
    · rintro ⟨q, hq, hv⟩
      rcases List.mem_map.mp hq with ⟨c, hcC, rfl⟩
      refine ⟨c.data, hC_data_perm.subset (List.mem_map_of_mem hcC), ?_⟩
      cases hrev : c.rev <;> simpa [orientPath, hrev] using hv
    · rintro ⟨p, hpW, hv⟩
      rcases List.mem_map.mp (hC_data_perm.symm.subset hpW) with ⟨c, hcC, rfl⟩
      refine ⟨orientPath c, List.mem_map_of_mem hcC, ?_⟩
      cases hrev : c.rev <;> simpa [orientPath, hrev] using hv
  have hQ_pres : ∀ p ∈ 𝒲, ∃ q ∈ Q, p <:+: q ∨ p.reverse <:+: q := by
    intro p hpW
    rcases List.mem_map.mp (hC_data_perm.symm.subset hpW) with ⟨c, hcC, rfl⟩
    refine ⟨orientPath c, List.mem_map_of_mem hcC, ?_⟩
    cases hrev : c.rev
    · left; simp [orientPath, hrev]
    · right; simp [orientPath, hrev]
  rcases hC_tour with ⟨hC_ne, hC_ch, hC_cl⟩
  have hQ_ne : Q ≠ [] := by simp [Q, hC_ne]
  have hQ_match : IsCyclicMatch (SameCorePair P Finset.univ) Q := by
    refine ⟨hQ_ne, ?_, ?_⟩
    · rw [List.isChain_iff_getElem] at hC_ch ⊢
      intro k hk
      simp only [Q, List.length_map] at hk
      have hdst := hC_ch k hk
      obtain ⟨h1, _, hm1⟩ := hC_edge_in C[k] (List.getElem_mem _)
      obtain ⟨h2, hm2, _⟩ := hC_edge_in C[k + 1] (List.getElem_mem _)
      refine ⟨C[k].dst, Finset.mem_univ _, by simpa [Q] using h1, by simpa [Q] using h2, ?_, ?_⟩
      · simpa [Q] using hm1
      · rw [hdst]; simpa [Q] using hm2
    · obtain ⟨h1, _, hm1⟩ := hC_edge_in (C.getLast hC_ne) (List.getLast_mem hC_ne)
      obtain ⟨h2, hm2, _⟩ := hC_edge_in (C.head hC_ne) (List.head_mem hC_ne)
      have hlt_eq : Q.getLast hQ_ne = orientPath (C.getLast hC_ne) := by simp [Q, List.getLast_map]
      have hhd_eq : Q.head hQ_ne = orientPath (C.head hC_ne) := by simp [Q, List.head_map]
      refine ⟨(C.getLast hC_ne).dst, Finset.mem_univ _, by rw [hlt_eq]; exact h1,
        by rw [hhd_eq]; exact h2, ?_, ?_⟩
      · rw [show (Q.getLast hQ_ne).getLast _ = (orientPath (C.getLast hC_ne)).getLast h1 by grind]
        exact hm1
      · rw [show (Q.head hQ_ne).head _ = (orientPath (C.head hC_ne)).head h2 by grind, hC_cl]
        exact hm2
  have hQ_touch : ∀ i : Fin N, ∃ j : Fin Q.length,
      SameCorePair P {i} Q[j.1]
        (Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2))) := by
    intro i
    -- Find some `c ∈ C` with `c.dst = i` (if `N = 1`, `C.head` works; if `N ≥ 2`, `h𝒲_conn` gives an incident edge)
    have hex_c : ∃ k : Fin C.length, C[k.1].dst = i := by
      have hex_touch : ∃ c ∈ C, c.src = i ∨ c.dst = i := by
        by_cases hN1 : N = 1
        · refine ⟨C.head hC_ne, List.head_mem hC_ne, Or.inl ?_⟩
          ext; have := (C.head hC_ne).src.2; have := i.2; omega
        · have hother : ∃ j : Fin N, j ≠ i := by
            by_cases hi0 : i.1 = 0
            · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          obtain ⟨j, hji⟩ := hother
          obtain ⟨w⟩ := h𝒲_conn i j
          have hw_ne : ¬ w.Nil := Walk.not_nil_of_ne hji.symm
          rcases w.adj_snd hw_ne with ⟨_, p, hpW, hne, ⟨ha, _⟩ | ⟨_, hb⟩⟩
          · rcases List.mem_map.mp (hC_data_perm.symm.subset hpW) with ⟨c, hcC, hcd⟩
            obtain ⟨hne_o, h1, h2⟩ := hC_edge_in c hcC
            refine ⟨c, hcC, ?_⟩
            cases hrev : c.rev
            · left
              have : p.head hne ∈ P c.src := by
                have h1' : (orientPath c).head hne_o = p.head hne := by
                  simp [orientPath, hrev, hcd]
                exact h1' ▸ h1
              by_contra hne_s
              exact Finset.disjoint_left.mp (hP_disj _ _ hne_s) this ha
            · right
              have : p.head hne ∈ P c.dst := by
                have h2' : (orientPath c).getLast hne_o = p.head hne := by
                  simp [orientPath, hrev, List.getLast_reverse, hcd]
                exact h2' ▸ h2
              by_contra hne_d
              exact Finset.disjoint_left.mp (hP_disj _ _ hne_d) this ha
          · rcases List.mem_map.mp (hC_data_perm.symm.subset hpW) with ⟨c, hcC, hcd⟩
            obtain ⟨hne_o, h1, h2⟩ := hC_edge_in c hcC
            refine ⟨c, hcC, ?_⟩
            cases hrev : c.rev
            · right
              have : p.getLast hne ∈ P c.dst := by
                have h2' : (orientPath c).getLast hne_o = p.getLast hne := by
                  simp [orientPath, hrev, hcd]
                exact h2' ▸ h2
              by_contra hne_d
              exact Finset.disjoint_left.mp (hP_disj _ _ hne_d) this hb
            · left
              have : p.getLast hne ∈ P c.src := by
                have h1' : (orientPath c).head hne_o = p.getLast hne := by
                  simp [orientPath, hrev, List.head_reverse, hcd]
                exact h1' ▸ h1
              by_contra hne_s
              exact Finset.disjoint_left.mp (hP_disj _ _ hne_s) this hb
      rcases hex_touch with ⟨c, hcC, hsrc | hdst⟩
      · rcases List.mem_iff_getElem.mp hcC with ⟨m, hm, rfl⟩
        have hpos : 0 < C.length := Nat.zero_lt_of_lt hm
        let k : Fin C.length := ⟨(m + C.length - 1) % C.length, Nat.mod_lt _ hpos⟩
        refine ⟨k, ?_⟩
        have hstep := isCyclicMatch_getElem ⟨hC_ne, hC_ch, hC_cl⟩ k
        have hmod : (k.1 + 1) % C.length = m := by
          dsimp [k]
          by_cases hm0 : m = 0
          · subst hm0
            rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.length - 1 < C.length),
              show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
          · rw [show m + C.length - 1 = C.length + (m - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : m - 1 < C.length), show m - 1 + 1 = m by omega,
              Nat.mod_eq_of_lt hm]
        rw [hstep]
        simpa [hmod] using hsrc
      · rcases List.mem_iff_getElem.mp hcC with ⟨m, hm, rfl⟩
        exact ⟨⟨m, hm⟩, hdst⟩
    obtain ⟨k, hk_dst⟩ := hex_c
    have hQlen : Q.length = C.length := List.length_map _
    refine ⟨⟨k.1, hQlen.symm ▸ k.2⟩, ?_⟩
    have hstep := isCyclicMatch_getElem ⟨hC_ne, hC_ch, hC_cl⟩ k
    obtain ⟨h1, _, hm1⟩ := hC_edge_in C[k.1] (List.getElem_mem _)
    obtain ⟨h2, hm2, _⟩ := hC_edge_in
      (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.2))) (List.getElem_mem _)
    refine ⟨i, Finset.mem_singleton_self i, by simpa [Q] using h1, by simpa [Q, hQlen] using h2, ?_, ?_⟩
    · rw [← hk_dst]; simpa [Q] using hm1
    · rw [← hk_dst, hstep]; simpa [Q, hQlen] using hm2
  exact ⟨Q, hQ_match, hQ_props, hQ_int, hQ_pw, hQ_verts, hQ_pres, hQ_touch⟩

/-! ### Block gluing across real core edges -/

/-- A valid chain of vertex-disjoint simple paths whose internal transitions lie in `U_rem` and
whose path interiors avoid `U_rem.biUnion P`. -/
private def IsChainBlock [DecidableEq V] {N : ℕ} (G : SimpleGraph V) (P : Fin N → Finset V)
    (U_rem : Finset (Fin N)) (X : List (List V)) : Prop :=
  ∃ _ : X ≠ [],
    (∀ q ∈ X, ∃ _ : q ≠ [], q.Nodup ∧ q.IsChain G.Adj) ∧
    (∀ q ∈ X, ∀ v ∈ q.tail.dropLast, v ∉ U_rem.biUnion P) ∧
    X.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
    X.IsChain (SameCorePair P U_rem)

/-- Glue two nonempty blocks `X` and `Y` across the real edge joining `X.getLast.getLast` to
`Y.head.head`. -/
private def glueTwo (X Y : List (List V)) : List (List V) :=
  match X, Y with
  | [], _ => Y
  | _, [] => X
  | x :: xs, y :: ys => (x :: xs).dropLast ++ [(x :: xs).getLast (by simp) ++ y] ++ ys

/-- Glue a nonempty list of blocks sequentially from left to right. -/
private def glueBlocks : List (List (List V)) → List (List V)
  | [] => []
  | [X] => X
  | X :: Y :: rest => glueTwo X (glueBlocks (Y :: rest))

private lemma glueTwo_props [DecidableEq V] {N : ℕ} {G : SimpleGraph V}
    {P : Fin N → Finset V} {U_rem : Finset (Fin N)} :
    ∀ {X Y : List (List V)}
      (hX : IsChainBlock G P U_rem X) (hY : IsChainBlock G P U_rem Y)
      (_hdisj : Disjoint (listPathVerts X) (listPathVerts Y))
      (hX_last_ne : X.getLast hX.1 ≠ []) (hY_head_ne : Y.head hY.1 ≠ [])
      (_hadj : G.Adj ((X.getLast hX.1).getLast hX_last_ne) ((Y.head hY.1).head hY_head_ne))
      (_hmid1 : (X.getLast hX.1).getLast hX_last_ne ∉ U_rem.biUnion P)
      (_hmid2 : (Y.head hY.1).head hY_head_ne ∉ U_rem.biUnion P)
      (_hlenX : ∀ q ∈ X.dropLast, 2 ≤ q.length)
      (_hlenY : ∀ q ∈ Y.tail, 2 ≤ q.length),
    ∃ hZ : IsChainBlock G P U_rem (glueTwo X Y),
      listPathVerts (glueTwo X Y) = listPathVerts X ∪ listPathVerts Y ∧
      (∀ q ∈ glueTwo X Y, 2 ≤ q.length) ∧
      (∀ h1 : (X.head hX.1) ≠ [], ∃ h2 : ((glueTwo X Y).head hZ.1) ≠ [],
        ((glueTwo X Y).head hZ.1).head h2 = (X.head hX.1).head h1) ∧
      (∀ h1 : (Y.getLast hY.1) ≠ [], ∃ h2 : ((glueTwo X Y).getLast hZ.1) ≠ [],
        ((glueTwo X Y).getLast hZ.1).getLast h2 = (Y.getLast hY.1).getLast h1) ∧
      (∀ p ∈ X, ∃ q ∈ glueTwo X Y, p <:+: q) ∧
      (∀ p ∈ Y, ∃ q ∈ glueTwo X Y, p <:+: q) ∧
      (∀ j ∈ U_rem, BlockHasAuxIn (P j) X ∨ BlockHasAuxIn (P j) Y →
        BlockHasAuxIn (P j) (glueTwo X Y))
  | [], _, hX, _, _, _, _, _, _, _, _, _ => absurd rfl hX.1
  | _ :: _, [], _, hY, _, _, _, _, _, _, _, _ => absurd rfl hY.1
  | x :: xs, y :: ys, hX, hY, hdisj, hX_last_ne, hY_head_ne, hadj, hmid1, hmid2, hlenX, hlenY => by
      rcases hX with ⟨_, hX_paths, hX_int, hX_pw, hX_ch⟩
      rcases hY with ⟨_, hY_paths, hY_int, hY_pw, hY_ch⟩
      let xL := (x :: xs).getLast (by simp)
      let m := xL ++ y
      have hZ_eq : glueTwo (x :: xs) (y :: ys) = (x :: xs).dropLast ++ [m] ++ ys := rfl
      have hxL_mem : xL ∈ x :: xs := List.getLast_mem (by simp)
      have hy_mem : y ∈ y :: ys := by simp
      have hX_split : x :: xs = (x :: xs).dropLast ++ [xL] := (List.dropLast_append_getLast (by simp)).symm
      obtain ⟨hxL_ne, hxL_nd, hxL_ch⟩ := hX_paths xL hxL_mem
      obtain ⟨hy_ne, hy_nd, hy_ch⟩ := hY_paths y hy_mem
      have hdisj_xy : Disjoint xL.toFinset y.toFinset := by
        refine hdisj.mono ?_ ?_
        · intro v hv; exact mem_listPathVerts.mpr ⟨xL, hxL_mem, List.mem_toFinset.mp hv⟩
        · intro v hv; exact mem_listPathVerts.mpr ⟨y, hy_mem, List.mem_toFinset.mp hv⟩
      have hm_ne : m ≠ [] := List.append_ne_nil_of_left_ne_nil hxL_ne y
      have hm_nd : m.Nodup := by
        rw [List.nodup_append]
        exact ⟨hxL_nd, hy_nd, fun a ha b hb hab => by
          subst hab
          exact Finset.disjoint_left.mp hdisj_xy (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)⟩
      have hm_ch : m.IsChain G.Adj := by
        refine hxL_ch.append hy_ch ?_
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hxL_ne] at ha
        rw [List.head?_eq_some_head hy_ne] at hb
        simp only [Option.mem_def, Option.some.injEq] at ha hb
        subst ha hb
        exact hadj
      have hm_len : 2 ≤ m.length := by
        have h1 : 1 ≤ xL.length := List.length_pos_of_ne_nil hxL_ne
        have h2 : 1 ≤ y.length := List.length_pos_of_ne_nil hy_ne
        simp [m]; omega
      have hm_int : ∀ v ∈ m.tail.dropLast, v ∉ U_rem.biUnion P := by
        intro v hv
        rcases mem_tail_dropLast_append hxL_ne hy_ne hv with h1 | h2 | h3 | h4
        · exact hX_int xL hxL_mem v h1
        · rw [h2]; exact hmid1
        · rw [h3]; exact hmid2
        · exact hY_int y hy_mem v h4
      have hZ_ne : glueTwo (x :: xs) (y :: ys) ≠ [] := by rw [hZ_eq]; simp
      have hZ_paths : ∀ q ∈ glueTwo (x :: xs) (y :: ys), ∃ _ : q ≠ [], q.Nodup ∧ q.IsChain G.Adj := by
        intro q hq
        rw [hZ_eq] at hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq1 | rfl) | hq2
        · exact hX_paths q (List.dropLast_subset _ hq1)
        · exact ⟨hm_ne, hm_nd, hm_ch⟩
        · exact hY_paths q (List.mem_cons_of_mem y hq2)
      have hZ_int : ∀ q ∈ glueTwo (x :: xs) (y :: ys), ∀ v ∈ q.tail.dropLast, v ∉ U_rem.biUnion P := by
        intro q hq v hv
        rw [hZ_eq] at hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq1 | rfl) | hq2
        · exact hX_int q (List.dropLast_subset _ hq1) v hv
        · exact hm_int v hv
        · exact hY_int q (List.mem_cons_of_mem y hq2) v hv
      have hZ_pw : (glueTwo (x :: xs) (y :: ys)).Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
        rw [hX_split, List.pairwise_append] at hX_pw
        rw [List.pairwise_cons] at hY_pw
        rw [hZ_eq, List.pairwise_append, List.pairwise_append]
        refine ⟨⟨hX_pw.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, hY_pw.2, fun a ha b hb => ?_⟩
        · simp only [List.mem_singleton] at hb; subst hb
          simp only [m, List.toFinset_append, Finset.disjoint_union_right]
          refine ⟨hX_pw.2.2 a ha xL (by simp), ?_⟩
          refine hdisj.mono ?_ ?_
          · intro v hv; exact mem_listPathVerts.mpr ⟨a, List.dropLast_subset _ ha,
              List.mem_toFinset.mp hv⟩
          · intro v hv; exact mem_listPathVerts.mpr ⟨y, hy_mem, List.mem_toFinset.mp hv⟩
        · simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha1 | rfl
          · refine hdisj.mono ?_ ?_
            · intro v hv; exact mem_listPathVerts.mpr ⟨a, List.dropLast_subset _ ha1,
                List.mem_toFinset.mp hv⟩
            · intro v hv; exact mem_listPathVerts.mpr ⟨b, List.mem_cons_of_mem y hb,
                List.mem_toFinset.mp hv⟩
          · simp only [m, List.toFinset_append, Finset.disjoint_union_left]
            refine ⟨?_, hY_pw.1 b hb⟩
            refine hdisj.mono ?_ ?_
            · intro v hv; exact mem_listPathVerts.mpr ⟨xL, hxL_mem, List.mem_toFinset.mp hv⟩
            · intro v hv; exact mem_listPathVerts.mpr ⟨b, List.mem_cons_of_mem y hb,
                List.mem_toFinset.mp hv⟩
      have hZ_ch : (glueTwo (x :: xs) (y :: ys)).IsChain (SameCorePair P U_rem) := by
        rw [hZ_eq]
        have hch_dl : (x :: xs).dropLast.IsChain (SameCorePair P U_rem) :=
          hX_ch.prefix ⟨[xL], hX_split.symm⟩
        have hch_ys : ys.IsChain (SameCorePair P U_rem) :=
          hY_ch.tail
        have h1 : ((x :: xs).dropLast ++ [m]).IsChain (SameCorePair P U_rem) := by
          refine hch_dl.append (List.isChain_singleton m) ?_
          intro a ha b hb
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have hdl_ne : (x :: xs).dropLast ≠ [] := by
            intro h; rw [h] at ha; simp at ha
          rw [List.getLast?_eq_some_getLast hdl_ne, Option.mem_def, Option.some.injEq] at ha
          subst ha
          have hinf : [(x :: xs).dropLast.getLast hdl_ne, xL] <:+: x :: xs := by
            refine ⟨(x :: xs).dropLast.dropLast, [], ?_⟩
            conv_rhs => rw [hX_split, ← List.dropLast_append_getLast hdl_ne]
            simp [List.append_assoc]
          have hpair := (List.isChain_cons_cons.mp (hX_ch.infix hinf)).1
          rcases hpair with ⟨j, hj, h1', h2', hm1', hm2'⟩
          refine ⟨j, hj, h1', hm_ne, hm1', ?_⟩
          simpa [m, List.head_append_of_ne_nil hxL_ne] using hm2'
        refine h1.append hch_ys ?_
        intro a ha b hb
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m [])] at ha
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at ha
        subst ha
        have hys_ne : ys ≠ [] := by intro h; rw [h] at hb; simp at hb
        rw [List.head?_eq_some_head hys_ne, Option.mem_def, Option.some.injEq] at hb
        subst hb
        have hpair := (List.isChain_cons_cons.mp (by rw [← List.cons_head_tail hys_ne] at hY_ch; exact hY_ch)).1
        rcases hpair with ⟨j, hj, h1', h2', hm1', hm2'⟩
        refine ⟨j, hj, hm_ne, h2', ?_, hm2'⟩
        simpa [m, List.getLast_append_of_ne_nil _ hy_ne] using hm1'
      have hZ_valid : IsChainBlock G P U_rem (glueTwo (x :: xs) (y :: ys)) :=
        ⟨hZ_ne, hZ_paths, hZ_int, hZ_pw, hZ_ch⟩
      refine ⟨hZ_valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext v
        simp only [mem_listPathVerts, Finset.mem_union, hZ_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨q, ((hq | rfl) | hq), hvq⟩
          · left; exact ⟨q, List.dropLast_subset _ hq, hvq⟩
          · rcases List.mem_append.mp hvq with h1 | h2
            · left; exact ⟨xL, hxL_mem, h1⟩
            · right; exact ⟨y, hy_mem, h2⟩
          · right; exact ⟨q, List.mem_cons_of_mem y hq, hvq⟩
        · rintro (⟨q, hq, hvq⟩ | ⟨q, hq, hvq⟩)
          · rw [hX_split, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq1 | rfl
            · exact ⟨q, Or.inl (Or.inl hq1), hvq⟩
            · exact ⟨m, Or.inl (Or.inr rfl), List.mem_append_left _ hvq⟩
          · rcases List.mem_cons.mp hq with rfl | hq2
            · exact ⟨m, Or.inl (Or.inr rfl), List.mem_append_right _ hvq⟩
            · exact ⟨q, Or.inr hq2, hvq⟩
      · intro q hq
        rw [hZ_eq] at hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with (hq1 | rfl) | hq2
        · exact hlenX q hq1
        · exact hm_len
        · exact hlenY q hq2
      · intro h1
        have h1' : x ≠ [] := by simpa using h1
        by_cases hxs : xs = []
        · have hdl : (x :: xs).dropLast = [] := by simp [hxs]
          have hxL_eq : xL = x := by simp [xL, hxs]
          have hZ_hd : (glueTwo (x :: xs) (y :: ys)).head hZ_ne = m := by simp [hZ_eq, hdl]
          refine ⟨by rw [hZ_hd]; exact hm_ne, ?_⟩
          have hhd_m : m.head hm_ne = x.head h1' := by
            simp [m, hxL_eq, List.head_append_of_ne_nil h1']
          grind
        · have hdl_ne : (x :: xs).dropLast ≠ [] := by
            cases xs with | nil => exact absurd rfl hxs | cons _ _ => simp
          have hdl_hd : (x :: xs).dropLast.head hdl_ne = x := by
            cases xs with | nil => exact absurd rfl hxs | cons _ _ => simp
          have hZ_hd : (glueTwo (x :: xs) (y :: ys)).head hZ_ne = x := by
            simp only [hZ_eq, List.append_assoc, List.head_append_of_ne_nil hdl_ne, hdl_hd]
          refine ⟨by rw [hZ_hd]; exact h1', ?_⟩
          grind
      · intro h1
        by_cases hys : ys = []
        · have hZ_lt : (glueTwo (x :: xs) (y :: ys)).getLast hZ_ne = m := by
            simp only [hZ_eq]; simp [hys]
          refine ⟨by rw [hZ_lt]; exact hm_ne, ?_⟩
          have hlt_m : m.getLast hm_ne = y.getLast hy_ne := by
            simp [m, List.getLast_append_of_ne_nil _ hy_ne]
          have hY_lt : (y :: ys).getLast (by simp) = y := by simp [hys]
          grind
        · have hZ_lt : (glueTwo (x :: xs) (y :: ys)).getLast hZ_ne = ys.getLast hys := by
            simp [hZ_eq, List.getLast_cons hys]
          have hY_lt : (y :: ys).getLast (by simp) = ys.getLast hys := by
            simp [List.getLast_cons hys]
          refine ⟨by rw [hZ_lt, ← hY_lt]; exact h1, ?_⟩
          grind
      · intro p hp
        rw [hX_split, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp1 | rfl
        · exact ⟨p, by rw [hZ_eq]; simp [hp1], List.infix_refl p⟩
        · exact ⟨m, by rw [hZ_eq]; simp, ⟨[], y, by simp [m]⟩⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp2
        · exact ⟨m, by rw [hZ_eq]; simp, ⟨xL, [], by simp [m]⟩⟩
        · exact ⟨p, by rw [hZ_eq]; simp [hp2], List.infix_refl p⟩
      · intro j _ haux
        rcases haux with ⟨a, b, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩ |
            ⟨a, b, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩
        · cases hsuf : suf with
          | nil =>
            have heq' : pre ++ [a] ++ [b] = x :: xs := by simpa [hsuf, List.append_assoc] using heq
            have hbx : b = xL := by
              have hlt := congrArg List.getLast? heq'
              rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []),
                List.getLast?_singleton, List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)] at hlt
              exact Option.some.inj hlt
            have hdl_eq : (x :: xs).dropLast = pre ++ [a] := by
              have := congrArg List.dropLast heq'
              simpa [List.dropLast_concat] using this.symm
            refine ⟨a, m, ⟨pre, ys, ?_⟩, h1, hm_ne, hm1, ?_⟩
            · rw [hZ_eq, hdl_eq]; simp [List.append_assoc]
            · rw [show m.head hm_ne = xL.head hxL_ne by simp [m, List.head_append_of_ne_nil hxL_ne]]
              grind
          | cons s ss =>
            have hdl_eq : (x :: xs).dropLast = pre ++ [a, b] ++ (s :: ss).dropLast := by
              have h1' : x :: xs = (pre ++ [a, b]) ++ (s :: ss) := by
                rw [← heq, hsuf]
              rw [h1', List.dropLast_append_of_ne_nil (List.cons_ne_nil s ss)]
            refine ⟨a, b, ⟨pre, (s :: ss).dropLast ++ [m] ++ ys, ?_⟩, h1, h2, hm1, hm2⟩
            rw [hZ_eq, hdl_eq]; simp [List.append_assoc]
        · cases hpre : pre with
          | nil =>
            have heq' : a :: b :: suf = y :: ys := by simpa [hpre] using heq
            simp only [List.cons.injEq] at heq'
            rcases heq' with ⟨rfl, hys_eq⟩
            refine ⟨m, b, ⟨(x :: xs).dropLast, suf, ?_⟩, hm_ne, h2, ?_, hm2⟩
            · rw [hZ_eq, ← hys_eq]; simp [List.append_assoc]
            · rw [show m.getLast hm_ne = a.getLast hy_ne by simp [m, List.getLast_append_of_ne_nil _ hy_ne]]
              exact hm1
          | cons p ps =>
            have hys_eq : ys = ps ++ [a, b] ++ suf := by
              have heq' : p :: (ps ++ [a, b] ++ suf) = y :: ys := by
                rw [← heq, hpre]; simp [List.append_assoc]
              exact (List.cons.inj heq').2.symm
            refine ⟨a, b, ⟨(x :: xs).dropLast ++ [m] ++ ps, suf, ?_⟩, h1, h2, hm1, hm2⟩
            rw [hZ_eq, hys_eq]; simp [List.append_assoc]

/-- Gluing a list of `≥ 2` valid blocks across real edges produces a single valid block where
every path has length `≥ 2`, vertices are the union, endpoints match first/last, all paths are
preserved as infixes, and all internal auxiliary pairs survive. -/
private lemma glueBlocks_props [DecidableEq V] {N : ℕ} {G : SimpleGraph V}
    {P : Fin N → Finset V} {U_rem : Finset (Fin N)} :
    ∀ (Bs : List (List (List V))) (hBs_len : 2 ≤ Bs.length)
      (hBs_val : ∀ B ∈ Bs, IsChainBlock G P U_rem B)
      (_hBs_pw : Bs.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)))
      (_hBs_adj : Bs.IsChain (fun B₁ B₂ =>
        ∃ h1 : B₁ ≠ [], ∃ h2 : B₂ ≠ [],
        ∃ h1' : (B₁.getLast h1) ≠ [], ∃ h2' : (B₂.head h2) ≠ [],
          G.Adj ((B₁.getLast h1).getLast h1') ((B₂.head h2).head h2') ∧
          (B₁.getLast h1).getLast h1' ∉ U_rem.biUnion P ∧
          (B₂.head h2).head h2' ∉ U_rem.biUnion P))
      (_hBs_drop : ∀ B ∈ Bs, ∀ q ∈ B.dropLast, 2 ≤ q.length)
      (_hBs_tail : ∀ B ∈ Bs, ∀ q ∈ B.tail, 2 ≤ q.length),
      let Z := glueBlocks Bs
      have hBs_ne : Bs ≠ [] := List.ne_nil_of_length_pos (by omega)
      ∃ hZ : IsChainBlock G P U_rem Z,
        listPathVerts Z = Bs.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∧
        (∀ q ∈ Z, 2 ≤ q.length) ∧
        (∀ h1 : ((Bs.head hBs_ne).head (hBs_val _ (List.head_mem hBs_ne)).1) ≠ [],
          ∃ h2 : (Z.head hZ.1) ≠ [],
            (Z.head hZ.1).head h2 =
              ((Bs.head hBs_ne).head (hBs_val _ (List.head_mem hBs_ne)).1).head h1) ∧
        (∀ h1 : ((Bs.getLast hBs_ne).getLast (hBs_val _ (List.getLast_mem hBs_ne)).1) ≠ [],
          ∃ h2 : (Z.getLast hZ.1) ≠ [],
            (Z.getLast hZ.1).getLast h2 =
              ((Bs.getLast hBs_ne).getLast (hBs_val _ (List.getLast_mem hBs_ne)).1).getLast h1) ∧
        (∀ B ∈ Bs, ∀ p ∈ B, ∃ q ∈ Z, p <:+: q) ∧
        (∀ j ∈ U_rem, (∃ B ∈ Bs, BlockHasAuxIn (P j) B) → BlockHasAuxIn (P j) Z)
  | [], hlen, _, _, _, _, _ => by simp at hlen
  | [_], hlen, _, _, _, _, _ => by simp at hlen
  | [X, Y], _, hval, hpw, hadj, hdrop, htail => by
    have hX := hval X (by simp)
    have hY := hval Y (by simp)
    have hdisj : Disjoint (listPathVerts X) (listPathVerts Y) := (List.pairwise_cons.mp hpw).1 Y (by simp)
    rcases (List.isChain_cons_cons.mp hadj).1 with ⟨_, _, h1', h2', hga, hm1, hm2⟩
    obtain ⟨hZ, hverts, hlen2, hhd, hlt, hinfX, hinfY, haux⟩ :=
      glueTwo_props hX hY hdisj h1' h2' hga hm1 hm2 (hdrop X (by simp)) (htail Y (by simp))
    refine ⟨hZ, by simpa [glueBlocks] using hverts, hlen2, hhd, hlt, ?_, ?_⟩
    · intro B hB p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact hinfX p hp
      · exact hinfY p hp
    · intro j hj ⟨B, hB, hBaux⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact haux j hj (Or.inl hBaux)
      · exact haux j hj (Or.inr hBaux)
  | X :: Y :: W :: rest, _, hval, hpw, hadj, hdrop, htail => by
    have hX := hval X (by simp)
    have hY := hval Y (by simp)
    have hrec_len : 2 ≤ (Y :: W :: rest).length := by simp
    have hpw_cons := List.pairwise_cons.mp hpw
    have hadj_cons := List.isChain_cons_cons.mp hadj
    obtain ⟨hR, hR_verts, hR_len2, hR_hd, hR_lt, hR_inf, hR_aux⟩ :=
      glueBlocks_props (Y :: W :: rest) hrec_len
        (fun B hB => hval B (List.mem_cons_of_mem X hB))
        hpw_cons.2 hadj_cons.2
        (fun B hB => hdrop B (List.mem_cons_of_mem X hB))
        (fun B hB => htail B (List.mem_cons_of_mem X hB))
    let R := glueBlocks (Y :: W :: rest)
    have hdisj_XR : Disjoint (listPathVerts X) (listPathVerts R) := by
      rw [hR_verts]
      have hgen : ∀ L : List (List (List V)),
          (∀ B ∈ L, Disjoint (listPathVerts X) (listPathVerts B)) →
          Disjoint (listPathVerts X) (L.foldr (fun B acc => listPathVerts B ∪ acc) ∅) := by
        intro L
        induction L with
        | nil => intros; simp
        | cons B Bs ih =>
          intro h
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨h B (by simp), ih (fun B' hB' => h B' (List.mem_cons_of_mem B hB'))⟩
      exact hgen (Y :: W :: rest) hpw_cons.1
    rcases hadj_cons.1 with ⟨_, _, h1', h2', hga, hm1, hm2⟩
    obtain ⟨hR_hd_ne, hR_hd_eq⟩ := hR_hd h2'
    have hga' : G.Adj ((X.getLast hX.1).getLast h1') ((R.head hR.1).head hR_hd_ne) := by
      rw [hR_hd_eq]; exact hga
    have hm2' : (R.head hR.1).head hR_hd_ne ∉ U_rem.biUnion P := by
      rw [hR_hd_eq]; exact hm2
    have hR_tail_len2 : ∀ q ∈ R.tail, 2 ≤ q.length :=
      fun q hq => hR_len2 q (List.mem_of_mem_tail hq)
    obtain ⟨hZ, hZ_verts, hZ_len2, hZ_hd, hZ_lt, hZ_infX, hZ_infR, hZ_aux⟩ :=
      glueTwo_props hX hR hdisj_XR h1' hR_hd_ne hga' hm1 hm2' (hdrop X (by simp)) hR_tail_len2
    refine ⟨hZ, ?_, hZ_len2, hZ_hd, ?_, ?_, ?_⟩
    · change listPathVerts (glueTwo X R) = _
      rw [hZ_verts, hR_verts]; rfl
    · intro h1
      obtain ⟨hR_lt_ne, hR_lt_eq⟩ := hR_lt h1
      obtain ⟨hZ_lt_ne, hZ_lt_eq⟩ := hZ_lt hR_lt_ne
      exact ⟨hZ_lt_ne, hZ_lt_eq.trans hR_lt_eq⟩
    · intro B hB p hp
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hZ_infX p hp
      · obtain ⟨q, hqR, hpq⟩ := hR_inf B hB' p hp
        obtain ⟨q', hq'Z, hqq'⟩ := hZ_infR q hqR
        exact ⟨q', hq'Z, hpq.trans hqq'⟩
    · intro j hj ⟨B, hB, hBaux⟩
      rcases List.mem_cons.mp hB with rfl | hB'
      · exact hZ_aux j hj (Or.inl hBaux)
      · exact hZ_aux j hj (Or.inr (hR_aux j hj ⟨B, hB', hBaux⟩))

/-- The number of physical ports of `𝒲` in core `P i` equals its multigraph degree `corePathDeg P 𝒲 i`. -/
lemma corePorts_card_eq_coreDeg [DecidableEq V] {N : ℕ}
    (P : Fin N → Finset V) (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (i : Fin N) :
    (P i ∩ listPathVerts 𝒲).card = corePathDeg P 𝒲 i := by
  induction 𝒲 with
  | nil => simp [listPathVerts, corePathDeg]
  | cons p 𝒲 ih =>
    rw [List.pairwise_cons] at h𝒲_pw
    have hp_len := h𝒲_len p (by simp)
    have hp_nd := h𝒲_nd p (by simp)
    have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hhd_ne_lt : p.head hp_ne ≠ p.getLast hp_ne := by
      intro heq
      have heq' : p[0]'(by omega) = p[p.length - 1]'(by omega) := by
        rw [← List.head_eq_getElem hp_ne, ← List.getLast_eq_getElem hp_ne]; exact heq
      have := (List.Nodup.getElem_inj_iff hp_nd).mp heq'
      omega
    have hsplit : P i ∩ listPathVerts (p :: 𝒲) =
        (P i ∩ p.toFinset) ∪ (P i ∩ listPathVerts 𝒲) := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_union, mem_listPathVerts, List.mem_cons,
        List.mem_toFinset]
      constructor
      · rintro ⟨hvP, q, rfl | hq, hvq⟩
        · exact Or.inl ⟨hvP, hvq⟩
        · exact Or.inr ⟨hvP, q, hq, hvq⟩
      · rintro (⟨hvP, hvp⟩ | ⟨hvP, q, hq, hvq⟩)
        · exact ⟨hvP, p, Or.inl rfl, hvp⟩
        · exact ⟨hvP, q, Or.inr hq, hvq⟩
    have hdisj : Disjoint (P i ∩ p.toFinset) (P i ∩ listPathVerts 𝒲) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvp : v ∈ p.toFinset := (Finset.mem_inter.mp hv1).2
      rcases mem_listPathVerts.mp (Finset.mem_inter.mp hv2).2 with ⟨q, hq, hvq⟩
      exact Finset.disjoint_left.mp (h𝒲_pw.1 q hq) hvp (List.mem_toFinset.mpr hvq)
    have hp_inter : P i ∩ p.toFinset =
        (if p.head hp_ne ∈ P i then {p.head hp_ne} else ∅) ∪
        (if p.getLast hp_ne ∈ P i then {p.getLast hp_ne} else ∅) := by
      ext v
      simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union]
      constructor
      · rintro ⟨hvP, hvp⟩
        have hEnd : v = p.head hp_ne ∨ v = p.getLast hp_ne := by
          by_contra hmid; push Not at hmid
          rcases List.mem_iff_getElem.mp hvp with ⟨k, hk, rfl⟩
          have hk0 : 0 < k := by
            by_contra h0
            have : k = 0 := by omega
            subst this
            exact hmid.1 (List.head_eq_getElem hp_ne).symm
          have hklt : k + 1 < p.length := by
            by_contra hge
            have : k = p.length - 1 := by omega
            exact hmid.2 (by rw [List.getLast_eq_getElem hp_ne]; congr 1)
          have hmem_dl : p[k]'hk ∈ p.tail.dropLast :=
            (mem_tail_dropLast_iff p _).mpr ⟨k, hk0, hklt, rfl⟩
          exact h𝒲_int p (by simp) _ hmem_dl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hvP⟩)
        rcases hEnd with rfl | rfl
        · left; simp [hvP]
        · right; simp [hvP]
      · intro h
        rcases h with h1 | h2
        · split_ifs at h1 with hhd
          · simp only [Finset.mem_singleton] at h1; subst h1
            exact ⟨hhd, List.head_mem hp_ne⟩
          · exact absurd h1 (Finset.notMem_empty v)
        · split_ifs at h2 with hlt
          · simp only [Finset.mem_singleton] at h2; subst h2
            exact ⟨hlt, List.getLast_mem hp_ne⟩
          · exact absurd h2 (Finset.notMem_empty v)
    have hp_card : (P i ∩ p.toFinset).card =
        (if p.head hp_ne ∈ P i then 1 else 0) + (if p.getLast hp_ne ∈ P i then 1 else 0) := by
      rw [hp_inter, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs <;> simp [hhd_ne_lt]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hp_card,
      ih (fun q hq => h𝒲_len q (by simp [hq])) (fun q hq => h𝒲_nd q (by simp [hq]))
         (fun q hq => h𝒲_int q (by simp [hq])) h𝒲_pw.2]
    simp [corePathDeg, hp_ne]

private lemma block_first_ne_last [DecidableEq V] :
    ∀ (B : List (List V)) (hB_ne : B ≠ []) (h1 : B.head hB_ne ≠ []) (h2 : B.getLast hB_ne ≠ []),
      (∀ q ∈ B, 2 ≤ q.length ∧ q.Nodup) →
      B.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) →
      (B.head hB_ne).head h1 ≠ (B.getLast hB_ne).getLast h2
  | [], hne, _, _, _, _ => absurd rfl hne
  | [q], _, h1, h2, hprops, _ => by
    obtain ⟨hq_len, hq_nd⟩ := hprops q (by simp)
    intro heq
    have h1' : q ≠ [] := by simpa using h1
    have h2' : q ≠ [] := by simpa using h2
    have heq0 : q.head h1' = q.getLast h2' := by simpa using heq
    have heq' : q[0]'(by omega) = q[q.length - 1]'(by omega) := by
      rw [← List.head_eq_getElem h1', ← List.getLast_eq_getElem h2']; exact heq0
    have := (List.Nodup.getElem_inj_iff hq_nd).mp heq'
    omega
  | q :: q2 :: qs2, _, h1, h2, _, hpw => by
    have hlast_in : (q :: q2 :: qs2).getLast (by simp) ∈ q2 :: qs2 := by
      rw [List.getLast_cons (List.cons_ne_nil q2 qs2)]
      exact List.getLast_mem (List.cons_ne_nil q2 qs2)
    have hdisj := (List.pairwise_cons.mp hpw).1 _ hlast_in
    intro heq
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr (List.head_mem h1))
      (List.mem_toFinset.mpr (heq ▸ List.getLast_mem h2))

/-- Factored continuation step for `sequential_core_absorption` when remaining cores `U_rem` are
nonempty: rotate the absorbed cycle `C` to a multi-path block and glue all real core edges via
`glueBlocks`. -/
private lemma glue_cycle_blocks_continue [DecidableEq V] {N : ℕ}
    {G : SimpleGraph V} {P : Fin N → Finset V} {U_rem : Finset (Fin N)} {i : Fin N}
    (hP_disj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hi_not_Urem : i ∉ U_rem) (hUrem_ne : U_rem.Nonempty)
    (𝒲 : List (List V))
    (C : List (OrientedUnit V (List (List V)))) (hC_len2 : 2 ≤ C.length)
    (hC_cyc : IsCyclicMatch (fun c₁ c₂ => G.Adj c₁.right c₂.left) C)
    (toBlock : OrientedUnit V (List (List V)) → List (List V))
    (htoBlock_props : ∀ c ∈ C,
      ∃ hB : IsChainBlock G P U_rem (toBlock c),
        (∃ h1 : ((toBlock c).head hB.1) ≠ [], ((toBlock c).head hB.1).head h1 = c.left) ∧
        (∃ h2 : ((toBlock c).getLast hB.1) ≠ [], ((toBlock c).getLast hB.1).getLast h2 = c.right) ∧
        c.left ∈ P i ∧ c.right ∈ P i ∧
        (∀ q ∈ (toBlock c).dropLast, 2 ≤ q.length) ∧
        (∀ q ∈ (toBlock c).tail, 2 ≤ q.length))
    (hBs_pw : (C.map toBlock).Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)))
    (hBs_pres : ∀ p ∈ 𝒲, ∃ X ∈ C.map toBlock, ∃ q ∈ X, p <:+: q ∨ p.reverse <:+: q)
    (hUrem_touch_C : ∀ j ∈ U_rem, ∃ c ∈ C, BlockHasAuxIn (P j) (toBlock c)) :
    ∃ Q_new : List (List V),
      IsCyclicMatch (SameCorePair P U_rem) Q_new ∧
      (∀ q ∈ Q_new, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) ∧
      (∀ q ∈ Q_new, ∀ v ∈ q.tail.dropLast, v ∉ U_rem.biUnion P) ∧
      Q_new.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
      listPathVerts Q_new = (C.map toBlock).foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∧
      (∀ p ∈ 𝒲, ∃ q ∈ Q_new, p <:+: q ∨ p.reverse <:+: q) ∧
      (∀ j ∈ U_rem, ∃ idx : Fin Q_new.length,
        SameCorePair P {j} Q_new[idx.1]
          (Q_new[(idx.1 + 1) % Q_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)))) := by
  let Bs := C.map toBlock
  obtain ⟨j₀, hj₀⟩ := hUrem_ne
  obtain ⟨c₀, hc₀C, hc₀_aux⟩ := hUrem_touch_C j₀ hj₀
  obtain ⟨C_rot, hCr_perm, hCr_cyc, hCr_ne, hCr_hd⟩ := rotate_isCyclicMatch hC_cyc hc₀C
  cases hCr_eq : C_rot with
  | nil => exact absurd hCr_eq hCr_ne
  | cons c₀' C_tail =>
    have hc0_eq : c₀' = c₀ := by simpa [hCr_eq] using hCr_hd
    subst c₀'
    have hCtail_ne : C_tail ≠ [] := by
      intro hnil
      have hlen := hCr_perm.length_eq
      rw [hCr_eq, hnil] at hlen; simp at hlen; omega
    let X₀ := toBlock c₀
    have hX0_len2 : 2 ≤ X₀.length := by
      rcases hc₀_aux with ⟨a, b, ⟨pre, suf, heq⟩, _⟩
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      dsimp [X₀]; omega
    cases hX0_eq : X₀ with
    | nil => simp [hX0_eq] at hX0_len2
    | cons r₀ X₀_tail =>
      have hX0t_ne : X₀_tail ≠ [] := by
        intro hnil; rw [hnil] at hX0_eq; simp [hX0_eq] at hX0_len2
      let Bs_tail := C_tail.map toBlock
      let blocksToGlue : List (List (List V)) := X₀_tail :: Bs_tail ++ [[r₀]]
      have hbtg_len2 : 2 ≤ blocksToGlue.length := by simp [blocksToGlue]
      obtain ⟨hX0_cb, ⟨hX0_hd_ne, hX0_hd_eq⟩, ⟨hX0_lt_ne, hX0_lt_eq⟩, hc0_l, hc0_r,
        _, hX0_tail_len⟩ := htoBlock_props c₀ hc₀C
      have hX0_cb' : IsChainBlock G P U_rem (r₀ :: X₀_tail) := hX0_eq ▸ hX0_cb
      rcases hX0_cb' with ⟨_, hX0_p, hX0_int, hX0_pw, hX0_ch⟩
      have hr0_cb : IsChainBlock G P U_rem [r₀] :=
        ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hX0_p r₀ (by simp),
         fun q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact hX0_int r₀ (by simp),
         List.pairwise_singleton _ _, List.isChain_singleton _⟩
      have hX0t_cb : IsChainBlock G P U_rem X₀_tail :=
        ⟨hX0t_ne, fun q hq => hX0_p q (List.mem_cons_of_mem r₀ hq),
         fun q hq => hX0_int q (List.mem_cons_of_mem r₀ hq),
         (List.pairwise_cons.mp hX0_pw).2, hX0_ch.tail⟩
      have hbtg_val : ∀ B ∈ blocksToGlue, IsChainBlock G P U_rem B := by
        intro B hB
        simp only [blocksToGlue, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_nil_iff, or_false] at hB
        rcases hB with rfl | hB_tail | rfl
        · exact hX0t_cb
        · rcases List.mem_map.mp hB_tail with ⟨c, hc, rfl⟩
          exact (htoBlock_props c (hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ hc))).1
        · exact hr0_cb
      have hperm_Bs : (X₀ :: Bs_tail).Perm Bs := by
        have h1 : C_rot.map toBlock = X₀ :: Bs_tail := by simp [hCr_eq, X₀, Bs_tail]
        rw [← h1]; exact hCr_perm.map toBlock
      have hBs_rot_pw : (X₀ :: Bs_tail).Pairwise
          (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) :=
        (hperm_Bs.pairwise_iff (fun h => h.symm)).mpr hBs_pw
      have hdisj_r0_X0t : Disjoint (listPathVerts [r₀]) (listPathVerts X₀_tail) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases mem_listPathVerts.mp hv1 with ⟨q₁, hq1, hvq1⟩
        simp only [List.mem_singleton] at hq1; subst hq1
        rcases mem_listPathVerts.mp hv2 with ⟨q₂, hq2, hvq2⟩
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hX0_pw).1 q₂ hq2)
          (List.mem_toFinset.mpr hvq1) (List.mem_toFinset.mpr hvq2)
      have hX0_verts_split : listPathVerts X₀ = listPathVerts [r₀] ∪ listPathVerts X₀_tail := by
        rw [hX0_eq]; simp [listPathVerts]
      have hbtg_pw : blocksToGlue.Pairwise
          (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) := by
        rw [List.pairwise_cons] at hBs_rot_pw
        change (X₀_tail :: (Bs_tail ++ [[r₀]])).Pairwise _
        rw [List.pairwise_cons, List.pairwise_append]
        refine ⟨fun B hB => ?_, hBs_rot_pw.2, List.pairwise_singleton _ _, fun B hB B' hB' => ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hB
          rcases hB with hB_tail | rfl
          · exact (hBs_rot_pw.1 B hB_tail).mono_left (by rw [hX0_verts_split]; exact Finset.subset_union_right)
          · exact hdisj_r0_X0t.symm
        · simp only [List.mem_singleton] at hB'; subst hB'
          exact (hBs_rot_pw.1 B hB).symm.mono_right (by rw [hX0_verts_split]; exact Finset.subset_union_left)
      have hPi_disj_Urem : ∀ v ∈ P i, v ∉ U_rem.biUnion P := by
        intro v hvi hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨j, hjrem, hvj⟩
        have hji : j ≠ i := fun h => hi_not_Urem (h ▸ hjrem)
        exact Finset.disjoint_left.mp (hP_disj j i hji) hvj hvi
      have hbtg_adj : blocksToGlue.IsChain (fun B₁ B₂ =>
          ∃ h1 : B₁ ≠ [], ∃ h2 : B₂ ≠ [],
          ∃ h1' : (B₁.getLast h1) ≠ [], ∃ h2' : (B₂.head h2) ≠ [],
            G.Adj ((B₁.getLast h1).getLast h1') ((B₂.head h2).head h2') ∧
            (B₁.getLast h1).getLast h1' ∉ U_rem.biUnion P ∧
            (B₂.head h2).head h2' ∉ U_rem.biUnion P) := by
        rcases hCr_cyc with ⟨_, hCr_ch, hCr_cl⟩
        rw [hCr_eq] at hCr_ch
        have hBs_tail_ne : Bs_tail ≠ [] := by simp [Bs_tail, hCtail_ne]
        have hch_tail : Bs_tail.IsChain (fun B₁ B₂ =>
            ∃ h1 : B₁ ≠ [], ∃ h2 : B₂ ≠ [],
            ∃ h1' : (B₁.getLast h1) ≠ [], ∃ h2' : (B₂.head h2) ≠ [],
              G.Adj ((B₁.getLast h1).getLast h1') ((B₂.head h2).head h2') ∧
              (B₁.getLast h1).getLast h1' ∉ U_rem.biUnion P ∧
              (B₂.head h2).head h2' ∉ U_rem.biUnion P) := by
          have hch_ct : C_tail.IsChain (fun c₁ c₂ => G.Adj c₁.right c₂.left) := hCr_ch.tail
          rw [List.isChain_iff_getElem] at hch_ct ⊢
          intro t ht
          simp only [Bs_tail, List.length_map] at ht
          have hc1_mem : C_tail[t] ∈ C :=
            hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _))
          have hc2_mem : C_tail[t + 1] ∈ C :=
            hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ (List.getElem_mem _))
          obtain ⟨hB1, _, ⟨h1', h1r⟩, _, hc1r, _⟩ := htoBlock_props C_tail[t] hc1_mem
          obtain ⟨hB2, ⟨h2', h2l⟩, _, hc2l, _⟩ := htoBlock_props C_tail[t + 1] hc2_mem
          refine ⟨by simpa [Bs_tail] using hB1.1, by simpa [Bs_tail] using hB2.1,
            by simpa [Bs_tail] using h1', by simpa [Bs_tail] using h2', ?_, ?_, ?_⟩
          · simpa [Bs_tail, h1r, h2l] using hch_ct t ht
          · simpa [Bs_tail, h1r] using hPi_disj_Urem _ hc1r
          · simpa [Bs_tail, h2l] using hPi_disj_Urem _ hc2l
        have htail_app : (Bs_tail ++ [[r₀]]).IsChain (fun B₁ B₂ =>
            ∃ h1 : B₁ ≠ [], ∃ h2 : B₂ ≠ [],
            ∃ h1' : (B₁.getLast h1) ≠ [], ∃ h2' : (B₂.head h2) ≠ [],
              G.Adj ((B₁.getLast h1).getLast h1') ((B₂.head h2).head h2') ∧
              (B₁.getLast h1).getLast h1' ∉ U_rem.biUnion P ∧
              (B₂.head h2).head h2' ∉ U_rem.biUnion P) := by
          refine hch_tail.append (List.isChain_singleton [r₀]) ?_
          intro B₁ hB1 B₂ hB2
          rw [List.getLast?_eq_some_getLast hBs_tail_ne, Option.mem_def, Option.some.injEq] at hB1
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hB2
          subst hB1 hB2
          have hlast_C : C_rot.getLast hCr_ne = C_tail.getLast hCtail_ne := by
            simp [hCr_eq, List.getLast_cons hCtail_ne]
          have hlast_Bs : Bs_tail.getLast hBs_tail_ne = toBlock (C_tail.getLast hCtail_ne) := by
            simp [Bs_tail, List.getLast_map]
          have hclast_mem : C_tail.getLast hCtail_ne ∈ C :=
            hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ (List.getLast_mem hCtail_ne))
          obtain ⟨hBl, _, ⟨hl', hlr⟩, _, hclr, _⟩ := htoBlock_props _ hclast_mem
          have hr0_ne : r₀ ≠ [] := by
            have : X₀.head hX0_cb.1 = r₀ := by simp [hX0_eq]
            exact this ▸ hX0_hd_ne
          have hr0_hd : r₀.head hr0_ne = c₀.left := by
            have : X₀.head hX0_cb.1 = r₀ := by simp [hX0_eq]
            grind
          have hcl' : G.Adj (C_tail.getLast hCtail_ne).right c₀.left := by
            rw [← hlast_C, ← hCr_hd]; exact hCr_cl
          have hBl_ne : Bs_tail.getLast hBs_tail_ne ≠ [] := by rw [hlast_Bs]; exact hBl.1
          have hBl_lt_eq : (Bs_tail.getLast hBs_tail_ne).getLast hBl_ne =
              (toBlock (C_tail.getLast hCtail_ne)).getLast hBl.1 := by grind
          refine ⟨hBl_ne, by simp, by rw [hBl_lt_eq]; exact hl', by simpa using hr0_ne, ?_, ?_, ?_⟩
          · have e1 : ((Bs_tail.getLast hBs_tail_ne).getLast hBl_ne).getLast (by rw [hBl_lt_eq]; exact hl') =
                (C_tail.getLast hCtail_ne).right := by grind
            have e2 : ([r₀].head (by simp)).head (by simpa using hr0_ne) = c₀.left := by simpa using hr0_hd
            rw [e1, e2]; exact hcl'
          · have e1 : ((Bs_tail.getLast hBs_tail_ne).getLast hBl_ne).getLast (by rw [hBl_lt_eq]; exact hl') =
                (C_tail.getLast hCtail_ne).right := by grind
            rw [e1]; exact hPi_disj_Urem _ hclr
          · have e2 : ([r₀].head (by simp)).head (by simpa using hr0_ne) = c₀.left := by simpa using hr0_hd
            rw [e2]; exact hPi_disj_Urem _ hc0_l
        change (X₀_tail :: (Bs_tail ++ [[r₀]])).IsChain _
        refine htail_app.cons_of_ne_nil (by simp [hBs_tail_ne]) ?_
        have hhd_app : (Bs_tail ++ [[r₀]]).head (by simp [hBs_tail_ne]) = toBlock (C_tail.head hCtail_ne) := by
          rw [List.head_append_of_ne_nil hBs_tail_ne]; simp [Bs_tail, List.head_map]
        have hc1_mem : C_tail.head hCtail_ne ∈ C :=
          hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ (List.head_mem hCtail_ne))
        obtain ⟨hB1, ⟨h1', h1l⟩, _, hc1l, _⟩ := htoBlock_props _ hc1_mem
        have hadj01 : G.Adj c₀.right (C_tail.head hCtail_ne).left := by
          have hpair := List.isChain_cons_cons.mp (by rw [← List.cons_head_tail hCtail_ne] at hCr_ch; exact hCr_ch)
          exact hpair.1
        have hX0t_lt_eq : X₀_tail.getLast hX0t_ne = X₀.getLast hX0_cb.1 := by
          simp [hX0_eq, List.getLast_cons hX0t_ne]
        have hB1_ne : (Bs_tail ++ [[r₀]]).head (by simp [hBs_tail_ne]) ≠ [] := by rw [hhd_app]; exact hB1.1
        have hB1_hd_eq : ((Bs_tail ++ [[r₀]]).head (by simp [hBs_tail_ne])).head hB1_ne =
            (toBlock (C_tail.head hCtail_ne)).head hB1.1 := by grind
        refine ⟨hX0t_ne, hB1_ne, by rw [hX0t_lt_eq]; exact hX0_lt_ne, by rw [hB1_hd_eq]; exact h1',
          ?_, ?_, ?_⟩
        · have e1 : (X₀_tail.getLast hX0t_ne).getLast (by rw [hX0t_lt_eq]; exact hX0_lt_ne) = c₀.right := by grind
          have e2 : (((Bs_tail ++ [[r₀]]).head (by simp [hBs_tail_ne])).head hB1_ne).head
              (by rw [hB1_hd_eq]; exact h1') = (C_tail.head hCtail_ne).left := by grind
          rw [e1, e2]; exact hadj01
        · have e1 : (X₀_tail.getLast hX0t_ne).getLast (by rw [hX0t_lt_eq]; exact hX0_lt_ne) = c₀.right := by grind
          rw [e1]; exact hPi_disj_Urem _ hc0_r
        · have e2 : (((Bs_tail ++ [[r₀]]).head (by simp [hBs_tail_ne])).head hB1_ne).head
              (by rw [hB1_hd_eq]; exact h1') = (C_tail.head hCtail_ne).left := by grind
          rw [e2]; exact hPi_disj_Urem _ hc1l
      have hbtg_drop : ∀ B ∈ blocksToGlue, ∀ q ∈ B.dropLast, 2 ≤ q.length := by
        intro B hB q hq
        simp only [blocksToGlue, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_nil_iff, or_false] at hB
        rcases hB with rfl | hB_tail | rfl
        · exact hX0_tail_len q (show q ∈ X₀.tail by rw [hX0_eq]; exact List.dropLast_subset _ hq)
        · rcases List.mem_map.mp hB_tail with ⟨c, hc, rfl⟩
          exact (htoBlock_props c (hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ hc))).2.2.2.2.2.1 q hq
        · simp at hq
      have hbtg_tail : ∀ B ∈ blocksToGlue, ∀ q ∈ B.tail, 2 ≤ q.length := by
        intro B hB q hq
        simp only [blocksToGlue, List.cons_append, List.mem_cons, List.mem_append,
          List.mem_nil_iff, or_false] at hB
        rcases hB with rfl | hB_tail | rfl
        · exact hX0_tail_len q (show q ∈ X₀.tail by rw [hX0_eq]; exact List.mem_of_mem_tail hq)
        · rcases List.mem_map.mp hB_tail with ⟨c, hc, rfl⟩
          exact (htoBlock_props c (hCr_perm.subset (by rw [hCr_eq]; exact List.mem_cons_of_mem _ hc))).2.2.2.2.2.2 q hq
        · simp at hq
      let Q_new := glueBlocks blocksToGlue
      obtain ⟨hQn_cb, hQn_verts_fold, hQn_len2, hQn_hd, hQn_lt, hQn_inf, hQn_aux⟩ :=
        glueBlocks_props blocksToGlue hbtg_len2 hbtg_val hbtg_pw hbtg_adj hbtg_drop hbtg_tail
      have hbtg_ne : blocksToGlue ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hbtg_head_eq : blocksToGlue.head hbtg_ne = X₀_tail := rfl
      have hbtg_last_eq : blocksToGlue.getLast hbtg_ne = [r₀] := by simp [blocksToGlue]
      have hQn_hd' : ∀ h1 : X₀_tail.head hX0t_ne ≠ [], ∃ h2 : Q_new.head hQn_cb.1 ≠ [],
          (Q_new.head hQn_cb.1).head h2 = (X₀_tail.head hX0t_ne).head h1 := by
        intro h1
        have h1' : (blocksToGlue.head hbtg_ne).head (hbtg_val _ (List.head_mem hbtg_ne)).1 ≠ [] := by
          simpa [hbtg_head_eq] using h1
        obtain ⟨h2, heq⟩ := hQn_hd h1'
        exact ⟨h2, by simpa [hbtg_head_eq] using heq⟩
      have hQn_lt' : ∀ h1 : r₀ ≠ [], ∃ h2 : Q_new.getLast hQn_cb.1 ≠ [],
          (Q_new.getLast hQn_cb.1).getLast h2 = r₀.getLast h1 := by
        intro h1
        have h1' : (blocksToGlue.getLast hbtg_ne).getLast (hbtg_val _ (List.getLast_mem hbtg_ne)).1 ≠ [] := by
          have : (blocksToGlue.getLast hbtg_ne).getLast (hbtg_val _ (List.getLast_mem hbtg_ne)).1 = r₀ := by
            simp [blocksToGlue]
          rw [this]; exact h1
        obtain ⟨h2, heq⟩ := hQn_lt h1'
        refine ⟨h2, heq.trans ?_⟩
        have : (blocksToGlue.getLast hbtg_ne).getLast (hbtg_val _ (List.getLast_mem hbtg_ne)).1 = r₀ := by
          simp [blocksToGlue]
        grind
      have hpair0 : SameCorePair P U_rem r₀ (X₀_tail.head hX0t_ne) := by
        have := List.isChain_cons_cons.mp (by rw [← List.cons_head_tail hX0t_ne] at hX0_ch; exact hX0_ch)
        exact this.1
      have hQn_wrap : SameCorePair P U_rem (Q_new.getLast hQn_cb.1) (Q_new.head hQn_cb.1) := by
        rcases hpair0 with ⟨j, hj, hr0ne, hxtne, hm1, hm2⟩
        obtain ⟨hQn_h_ne, hQn_h_eq⟩ := hQn_hd' hxtne
        obtain ⟨hQn_l_ne, hQn_l_eq⟩ := hQn_lt' hr0ne
        exact ⟨j, hj, hQn_l_ne, hQn_h_ne, hQn_l_eq ▸ hm1, hQn_h_eq ▸ hm2⟩
      have hQn_verts : listPathVerts Q_new = Bs.foldr (fun B acc => listPathVerts B ∪ acc) ∅ := by
        rw [hQn_verts_fold]
        have hmem_fold : ∀ (L : List (List (List V))) (v : V),
            v ∈ L.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ↔ ∃ B ∈ L, v ∈ listPathVerts B := by
          intro L v; induction L with | nil => simp | cons B Ls ihL => simp [ihL]
        ext v
        rw [hmem_fold, hmem_fold]
        constructor
        · rintro ⟨B, hB, hvB⟩
          simp only [blocksToGlue, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_nil_iff, or_false] at hB
          rcases hB with rfl | hBt | rfl
          · exact ⟨X₀, hperm_Bs.subset (by simp), by rw [hX0_verts_split]; exact Finset.mem_union_right _ hvB⟩
          · exact ⟨B, hperm_Bs.subset (List.mem_cons_of_mem _ hBt), hvB⟩
          · exact ⟨X₀, hperm_Bs.subset (by simp), by rw [hX0_verts_split]; exact Finset.mem_union_left _ hvB⟩
        · rintro ⟨B, hB, hvB⟩
          have hB' := hperm_Bs.symm.subset hB
          rcases List.mem_cons.mp hB' with rfl | hBt
          · rw [hX0_verts_split, Finset.mem_union] at hvB
            rcases hvB with h1 | h2
            · exact ⟨[r₀], by simp [blocksToGlue], h1⟩
            · exact ⟨X₀_tail, by simp [blocksToGlue], h2⟩
          · exact ⟨B, by simp [blocksToGlue, hBt], hvB⟩
      have hQn_pres : ∀ p ∈ 𝒲, ∃ q ∈ Q_new, p <:+: q ∨ p.reverse <:+: q := by
        intro p hpW
        obtain ⟨X, hX, r, hrX, hpr⟩ := hBs_pres p hpW
        have hX' := hperm_Bs.symm.subset hX
        rcases List.mem_cons.mp hX' with rfl | hBt
        · rw [hX0_eq] at hrX
          rcases List.mem_cons.mp hrX with rfl | hr_tail
          · obtain ⟨q, hqQn, hrq⟩ := hQn_inf [r] (by simp [blocksToGlue]) r (by simp)
            exact ⟨q, hqQn, hpr.imp (fun h => h.trans hrq) (fun h => h.trans hrq)⟩
          · obtain ⟨q, hqQn, hrq⟩ := hQn_inf X₀_tail (by simp [blocksToGlue]) r hr_tail
            exact ⟨q, hqQn, hpr.imp (fun h => h.trans hrq) (fun h => h.trans hrq)⟩
        · obtain ⟨q, hqQn, hrq⟩ := hQn_inf X (by simp [blocksToGlue, hBt]) r hrX
          exact ⟨q, hqQn, hpr.imp (fun h => h.trans hrq) (fun h => h.trans hrq)⟩
      have hQn_touch : ∀ j ∈ U_rem, ∃ idx : Fin Q_new.length,
          SameCorePair P {j} Q_new[idx.1]
            (Q_new[(idx.1 + 1) % Q_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2))) := by
        intro j hj
        obtain ⟨c, hcC, hc_aux⟩ := hUrem_touch_C j hj
        have hc_rot : c ∈ C_rot := hCr_perm.symm.subset hcC
        rw [hCr_eq] at hc_rot
        have hor : BlockHasAuxIn (P j) Q_new ∨
            SameCorePair P {j} (Q_new.getLast hQn_cb.1) (Q_new.head hQn_cb.1) := by
          rcases List.mem_cons.mp hc_rot with rfl | hc_tail
          · rcases hc_aux with ⟨a, b, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩
            cases pre with
            | nil =>
              right
              have heq' : a :: b :: suf = r₀ :: X₀_tail := by simpa [X₀, hX0_eq] using heq
              simp only [List.cons.injEq] at heq'
              rcases heq' with ⟨rfl, htail_eq⟩
              have hxt_hd : X₀_tail.head hX0t_ne = b := by simp [← htail_eq]
              obtain ⟨hQn_h_ne, hQn_h_eq⟩ := hQn_hd' (by rw [hxt_hd]; exact h2)
              obtain ⟨hQn_l_ne, hQn_l_eq⟩ := hQn_lt' h1
              exact ⟨j, Finset.mem_singleton_self j, hQn_l_ne, hQn_h_ne,
                hQn_l_eq ▸ hm1, by rw [hQn_h_eq]; grind⟩
            | cons p ps =>
              left
              have hinf_t : [a, b] <:+: X₀_tail := ⟨ps, suf, by
                have heq' : p :: (ps ++ [a, b] ++ suf) = r₀ :: X₀_tail := by
                  simpa [X₀, hX0_eq, List.append_assoc] using heq
                exact (List.cons.inj heq').2⟩
              exact hQn_aux j hj ⟨X₀_tail, by simp [blocksToGlue], a, b, hinf_t, h1, h2, hm1, hm2⟩
          · left
            exact hQn_aux j hj ⟨toBlock c, by simp [blocksToGlue, Bs_tail, List.mem_map_of_mem hc_tail], hc_aux⟩
        rcases hor with ⟨a, b, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩ | hwrap
        · have hidx_lt : pre.length + 1 < Q_new.length := by rw [← heq]; simp
          refine ⟨⟨pre.length, by omega⟩, ?_⟩
          have hmod : (pre.length + 1) % Q_new.length = pre.length + 1 := Nat.mod_eq_of_lt hidx_lt
          have hget1 : Q_new[pre.length]'(by omega) = a := by simp [← heq]
          have hget2 : Q_new[pre.length + 1]'hidx_lt = b := by simp [← heq]
          refine ⟨j, Finset.mem_singleton_self j, by rw [hget1]; exact h1,
            by simp only [hmod]; rw [hget2]; exact h2, ?_, ?_⟩
          · grind
          · simp only [hmod]; grind
        · have hpos : 0 < Q_new.length := List.length_pos_of_ne_nil hQn_cb.1
          refine ⟨⟨Q_new.length - 1, by omega⟩, ?_⟩
          have hmod : (Q_new.length - 1 + 1) % Q_new.length = 0 := by
            rw [show Q_new.length - 1 + 1 = Q_new.length by omega, Nat.mod_self]
          have hget1 : Q_new[Q_new.length - 1]'(by omega) = Q_new.getLast hQn_cb.1 :=
            (List.getLast_eq_getElem hQn_cb.1).symm
          have hget2 : Q_new[0]'hpos = Q_new.head hQn_cb.1 :=
            (List.head_eq_getElem hQn_cb.1).symm
          simp only [hmod, hget1, hget2]
          exact hwrap
      exact ⟨Q_new, ⟨hQn_cb.1, hQn_cb.2.2.2.2, hQn_wrap⟩,
        fun q hq => ⟨hQn_len2 q hq, (hQn_cb.2.1 q hq).2.1, (hQn_cb.2.1 q hq).2.2⟩,
        hQn_cb.2.2.1, hQn_cb.2.2.2.1, hQn_verts, hQn_pres, hQn_touch⟩

/-- **Unified Sequential Core Absorption Engine:**
Given `N ≥ 1` pairwise disjoint cores `P : Fin N → Finset V` of order `≥ 3`, a valid prescribed
path family `𝒲` whose contracted core multigraph is connected and even (permitting `N = 1, 𝒲 = []`),
and an abstract single-core absorber `hAbsorb` for each core `P i` at its exact physical port set
`P i ∩ listPathVerts 𝒲`, produces a Hamilton cycle list `L` preserving every path of `𝒲` intact. -/
theorem sequential_core_absorption [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i))
    (hAbsorb : ∀ (i : Fin N) (units : List (V × V × List (List V))),
      ValidCoreUnits (P i) units →
      (unitEndpoints units).toFinset = P i ∩ listPathVerts 𝒲 →
      ∃ C : List (OrientedUnit V (List (List V))), ValidCoreAbsorption G (P i) units C) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  classical
  by_cases h𝒲_empty : 𝒲 = []
  · -- Empty prescribed family: connectedness forces `N = 1`, coverage forces `P 0 = univ`.
    subst h𝒲_empty
    have hC_univ : Finset.univ.biUnion P = Finset.univ := by
      ext v; simp only [Finset.mem_univ, iff_true]
      by_contra hv; have := h𝒲_cover v hv; simp [listPathVerts] at this
    have hN1 : N = 1 := by
      by_contra hne1
      obtain ⟨w⟩ := h𝒲_conn ⟨0, by omega⟩ ⟨1, by omega⟩
      have hw_ne : ¬ w.Nil := Walk.not_nil_of_ne (by intro h; have := congrArg Fin.val h; simp at this)
      rcases w.adj_snd hw_ne with ⟨_, p, hp, _⟩; cases hp
    let i0 : Fin N := ⟨0, by omega⟩
    have hP0_univ : P i0 = Finset.univ := by
      rw [← hC_univ]; ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨i0, h⟩, fun ⟨i, hi⟩ => by
        have : i = i0 := by ext; have := i.2; dsimp [i0]; omega
        exact this ▸ hi⟩
    obtain ⟨C, _, hC_cyc, hC_ext, hC_sing_nd, hC_sing_set⟩ :=
      hAbsorb i0 [] ⟨by simp [unitEndpoints], by simp [unitEndpoints]⟩ (by simp [unitEndpoints, listPathVerts])
    have hC_ext_nil : C.filterMap OrientedUnit.unorientExt = [] := (List.Perm.nil_eq hC_ext.symm).symm
    let L := C.filterMap OrientedUnit.getSingle
    have hC_all_sing : ∀ c ∈ C, ∃ x : V, c = .single x := by
      intro c hc
      cases c with
      | single x => exact ⟨x, rfl⟩
      | ext u v d rev =>
        exfalso
        have hmem : (if rev then (v, u, d) else (u, v, d)) ∈ C.filterMap OrientedUnit.unorientExt :=
          List.mem_filterMap.mpr ⟨_, hc, by cases rev <;> rfl⟩
        rw [hC_ext_nil] at hmem; cases hmem
    have hC_map_eq : C.map OrientedUnit.left = L ∧ C.map OrientedUnit.right = L := by
      have hgen : ∀ M : List (OrientedUnit V (List (List V))),
          (∀ c ∈ M, ∃ x, c = .single x) →
          M.map OrientedUnit.left = M.filterMap OrientedUnit.getSingle ∧
          M.map OrientedUnit.right = M.filterMap OrientedUnit.getSingle := by
        intro M
        induction M with
        | nil => intros; simp
        | cons c M ih =>
          intro hM
          obtain ⟨x, rfl⟩ := hM c (by simp)
          obtain ⟨ih1, ih2⟩ := ih (fun d hd => hM d (by simp [hd]))
          simp [OrientedUnit.left, OrientedUnit.right, OrientedUnit.getSingle, ih1, ih2]
      exact hgen C hC_all_sing
    have hL_cov : ∀ v : V, v ∈ L := by
      intro v
      rw [← List.mem_toFinset, hC_sing_set, hP0_univ]
      simp [unitEndpoints]
    have hL_len : 3 ≤ L.length := by
      have h1 := hP_card i0
      have h2 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hC_sing_nd
      rw [hC_sing_set] at h2
      simp only [unitEndpoints, List.flatMap_nil, List.toFinset_nil, Finset.sdiff_empty] at h2
      omega
    rcases hC_cyc with ⟨hC_ne, hC_ch, hC_cl⟩
    have hL_ne : L ≠ [] := by
      rw [← hC_map_eq.1]; simp [hC_ne]
    have hL_ch : L.IsChain G.Adj := by
      rw [List.isChain_iff_getElem] at hC_ch ⊢
      intro k hk
      have hkC : k + 1 < C.length := by rw [← hC_map_eq.1, List.length_map] at hk; exact hk
      have h1 : L[k]'(by omega) = C[k].right := by
        have hget := congrArg (fun M => M[k]?) hC_map_eq.2
        simp only [List.getElem?_eq_getElem (by omega : k < L.length),
          List.getElem?_map, List.getElem?_eq_getElem (by omega : k < C.length),
          Option.map_some, Option.some.injEq] at hget
        exact hget.symm
      have h2 : L[k + 1]'hk = C[k + 1].left := by
        have hget := congrArg (fun M => M[k + 1]?) hC_map_eq.1
        simp only [List.getElem?_eq_getElem hk, List.getElem?_map,
          List.getElem?_eq_getElem hkC, Option.map_some, Option.some.injEq] at hget
        exact hget.symm
      rw [h1, h2]
      exact hC_ch k hkC
    have hL_cl : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
      have h1 : L.getLast hL_ne = (C.getLast hC_ne).right := by
        have := congrArg List.getLast? hC_map_eq.2
        simp only [List.getLast?_map, List.getLast?_eq_some_getLast hC_ne,
          List.getLast?_eq_some_getLast hL_ne, Option.map_some, Option.some.injEq] at this
        exact this.symm
      have h2 : L.head hL_ne = (C.head hC_ne).left := by
        have := congrArg List.head? hC_map_eq.1
        simp only [List.head?_map, List.head?_eq_some_head hC_ne,
          List.head?_eq_some_head hL_ne, Option.map_some, Option.some.injEq] at this
        exact this.symm
      rw [h1, h2]; exact hC_cl
    exact ⟨L, ⟨hL_len, hC_sing_nd, hL_ch, ⟨hL_ne, hL_cl⟩, hL_cov⟩, fun p hp => by cases hp⟩
  · -- Nonempty prescribed family `𝒲`: build Euler tour `Q₀` and absorb cores one by one!
    obtain ⟨Q₀, hQ₀_match, hQ₀_props, hQ₀_int, hQ₀_pw, hQ₀_verts, hQ₀_pres, hQ₀_touch⟩ :=
      exists_euler_cycle_order_intact G N hN P hP_disj 𝒲 h𝒲_empty h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep
        h𝒲_int h𝒲_pw h𝒲_conn h𝒲_even
    have hloop : ∀ k : ℕ, ∀ (U_cores : Finset (Fin N)) (Q : List (List V)),
        U_cores.card = k → 1 ≤ k →
        IsCyclicMatch (SameCorePair P U_cores) Q →
        (∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) →
        (∀ q ∈ Q, ∀ v ∈ q.tail.dropLast, v ∉ U_cores.biUnion P) →
        Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) →
        (∀ v : V, v ∉ U_cores.biUnion P → v ∈ listPathVerts Q) →
        (∀ j ∈ U_cores, P j ∩ listPathVerts Q = P j ∩ listPathVerts 𝒲) →
        (∀ p ∈ 𝒲, ∃ q ∈ Q, p <:+: q ∨ p.reverse <:+: q) →
        (∀ j ∈ U_cores, ∃ idx : Fin Q.length,
          SameCorePair P {j} Q[idx.1]
            (Q[(idx.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)))) →
        ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
      intro k
      induction k with
      | zero => intro _ _ _ h1; omega
      | succ m ih =>
        intro U_cores Q hcard _ hQ_match hQ_props hQ_int hQ_pw hQ_cov hQ_ports hQ_pres hQ_touch
        obtain ⟨i, hiU⟩ := Finset.card_pos.mp (by omega : 0 < U_cores.card)
        obtain ⟨j_i, hj_i⟩ := hQ_touch i hiU
        obtain ⟨Q_rot, hQr_perm, hQr_match, ⟨hQr_ne, hQr_last_eq, hQr_head_eq⟩, hQr_pairs⟩ :=
          rotate_isCyclicMatch_to_pair hQ_match (j := j_i)
        have hQr_props : ∀ q ∈ Q_rot, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj :=
          fun q hq => hQ_props q (hQr_perm.subset hq)
        have hQr_int : ∀ q ∈ Q_rot, ∀ v ∈ q.tail.dropLast, v ∉ U_cores.biUnion P :=
          fun q hq => hQ_int q (hQr_perm.subset hq)
        have hQr_pw : Q_rot.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) :=
          (hQr_perm.pairwise_iff (fun h => h.symm)).mpr hQ_pw
        have hQr_verts : listPathVerts Q_rot = listPathVerts Q := listPathVerts_perm hQr_perm
        have hQr_wrap_i : SameCorePair P {i} (Q_rot.getLast hQr_ne) (Q_rot.head hQr_ne) := by
          rw [hQr_last_eq, hQr_head_eq]; exact hj_i
        let cut_i : List V → List V → Bool := fun q₁ q₂ => decide (SameCorePair P {i} q₁ q₂)
        let extBlocks := splitAtPred cut_i Q_rot
        let U_rem := U_cores.erase i
        have hext_ne : extBlocks ≠ [] := sp_ne_nil cut_i Q_rot hQr_ne
        have hext_flat : extBlocks.flatten = Q_rot := sp_flatten cut_i Q_rot
        have hfold_ext : extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ = listPathVerts Q_rot := by
          rw [← hext_flat]
          clear * -
          induction extBlocks with
          | nil => simp [listPathVerts]
          | cons B Bs ihB => simp [listPathVerts_append, ihB]
        have hext_pw_all : extBlocks.Pairwise
            (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) ∧
            ∀ B ∈ extBlocks, B.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
          have hgen : ∀ (L : List (List (List V))),
              L.flatten.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) →
              L.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) ∧
              ∀ B ∈ L, B.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
            intro L
            induction L with
            | nil => intro _; exact ⟨List.Pairwise.nil, by simp⟩
            | cons B Bs ihB =>
              intro hpw_flat
              simp only [List.flatten_cons, List.pairwise_append] at hpw_flat
              obtain ⟨ih1, ih2⟩ := ihB hpw_flat.2.1
              refine ⟨List.pairwise_cons.mpr ⟨fun B' hB' => ?_, ih1⟩, fun X hX => ?_⟩
              · rw [Finset.disjoint_left]
                intro v hv1 hv2
                rcases mem_listPathVerts.mp hv1 with ⟨q₁, hq₁, hvq1⟩
                rcases mem_listPathVerts.mp hv2 with ⟨q₂, hq₂, hvq2⟩
                exact Finset.disjoint_left.mp
                  (hpw_flat.2.2 q₁ hq₁ q₂ (List.mem_flatten.mpr ⟨B', hB', hq₂⟩))
                  (List.mem_toFinset.mpr hvq1) (List.mem_toFinset.mpr hvq2)
              · rcases List.mem_cons.mp hX with rfl | hX
                · exact hpw_flat.1
                · exact ih2 X hX
          exact hgen extBlocks (hext_flat ▸ hQr_pw)
        -- Every block `B ∈ extBlocks` is an `IsChainBlock G P U_rem B` with both outer ports in `P i`
        -- and NO internal vertices in `P i`!
        have hext_block : ∀ B ∈ extBlocks,
            IsChainBlock G P U_rem B ∧
            (∀ q ∈ B, 2 ≤ q.length) ∧
            (∃ hB : B ≠ [], ∃ h1 : B.head hB ≠ [], ∃ h2 : B.getLast hB ≠ [],
              (B.head hB).head h1 ∈ P i ∧ (B.getLast hB).getLast h2 ∈ P i ∧
              ∀ v ∈ listPathVerts B, v ∈ P i → v = (B.head hB).head h1 ∨ v = (B.getLast hB).getLast h2) := by
          intro B hB
          have hB_ne : B ≠ [] := sp_mem_ne_nil cut_i Q_rot B hB
          obtain ⟨hch_f, hhd_or, hlt_or⟩ := sp_chain_false cut_i Q_rot hQr_ne B hB
          have hB_sub_Qr : ∀ q ∈ B, q ∈ Q_rot := fun q hq =>
            hext_flat ▸ List.mem_flatten.mpr ⟨B, hB, hq⟩
          have hB_len2 : ∀ q ∈ B, 2 ≤ q.length := fun q hq => (hQr_props q (hB_sub_Qr q hq)).1
          have hB_paths : ∀ q ∈ B, ∃ _ : q ≠ [], q.Nodup ∧ q.IsChain G.Adj := fun q hq =>
            let ⟨hl, hnd, hch⟩ := hQr_props q (hB_sub_Qr q hq)
            ⟨List.ne_nil_of_length_pos (by omega), hnd, hch⟩
          have hB_int_Urem : ∀ q ∈ B, ∀ v ∈ q.tail.dropLast, v ∉ U_rem.biUnion P := fun q hq v hv hmem => by
            rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hvj⟩
            exact hQr_int q (hB_sub_Qr q hq) v hv
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, hvj⟩)
          have hB_ch_U : B.IsChain (SameCorePair P U_cores) := by
            have hinf : B <:+: Q_rot := by
              rcases List.append_of_mem hB with ⟨pre, suf, heq⟩
              exact ⟨pre.flatten, suf.flatten, by rw [← hext_flat, heq]; simp [List.flatten_append]⟩
            exact hQr_match.2.1.infix hinf
          have hB_ch_rem : B.IsChain (SameCorePair P U_rem) := by
            rw [List.isChain_iff_getElem] at hB_ch_U hch_f ⊢
            intro t ht
            rcases hB_ch_U t ht with ⟨j, hjU, ha, hb, hma, hmb⟩
            have hji : j ≠ i := by
              rintro rfl
              have htr : cut_i B[t] B[t + 1] = true := by
                simp only [cut_i, decide_eq_true_eq]
                exact ⟨_, Finset.mem_singleton_self _, ha, hb, hma, hmb⟩
              have hfl := hch_f t ht
              rw [htr] at hfl; exact Bool.noConfusion hfl
            exact ⟨j, Finset.mem_erase.mpr ⟨hji, hjU⟩, ha, hb, hma, hmb⟩
          have hhd_in : ∃ h1 : B.head hB_ne ≠ [], (B.head hB_ne).head h1 ∈ P i := by
            rcases hhd_or hB_ne with hhd_eq | ⟨prev, _, hcut_t⟩
            · rcases hQr_wrap_i with ⟨i', hi', _, h2, _, hm2⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨by rw [hhd_eq]; exact h2, by grind⟩
            · have hscp : SameCorePair P {i} prev (B.head hB_ne) := by simpa [cut_i] using hcut_t
              rcases hscp with ⟨i', hi', _, h2, _, hm2⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨h2, hm2⟩
          have hlt_in : ∃ h2 : B.getLast hB_ne ≠ [], (B.getLast hB_ne).getLast h2 ∈ P i := by
            rcases hlt_or hB_ne with hlt_eq | ⟨next, _, hcut_t⟩
            · rcases hQr_wrap_i with ⟨i', hi', h1, _, hm1, _⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨by rw [hlt_eq]; exact h1, by grind⟩
            · have hscp : SameCorePair P {i} (B.getLast hB_ne) next := by simpa [cut_i] using hcut_t
              rcases hscp with ⟨i', hi', h1, _, hm1, _⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨h1, hm1⟩
          rcases hhd_in with ⟨h1, hm1⟩
          rcases hlt_in with ⟨h2, hm2⟩
          refine ⟨⟨hB_ne, hB_paths, hB_int_Urem, hext_pw_all.2 B hB, hB_ch_rem⟩, hB_len2,
            hB_ne, h1, h2, hm1, hm2, ?_⟩
          intro v hvB hvi
          rcases mem_listPathVerts.mp hvB with ⟨q, hqB, hvq⟩
          rcases List.mem_iff_getElem.mp hqB with ⟨t, ht, rfl⟩
          have hqt_ne : B[t]'ht ≠ [] := List.ne_nil_of_length_pos (by have := hB_len2 _ hqB; omega)
          -- `v` must be either `B[t].head` or `B[t].getLast` (interiors avoid `U_cores.biUnion P ⊇ P i`).
          have hv_end : v = B[t].head hqt_ne ∨ v = B[t].getLast hqt_ne := by
            by_contra hmid; push Not at hmid
            rcases List.mem_iff_getElem.mp hvq with ⟨r, hr, rfl⟩
            have hr0 : 0 < r := by
              by_contra h0
              have hr_eq : r = 0 := by omega
              subst hr_eq
              exact hmid.1 (List.head_eq_getElem hqt_ne).symm
            have hrlt : r + 1 < B[t].length := by
              by_contra hge
              have hr_eq : r = B[t].length - 1 := by omega
              exact hmid.2 (by rw [List.getLast_eq_getElem hqt_ne]; congr 1)
            exact hQr_int _ (hB_sub_Qr _ hqB) _ ((mem_tail_dropLast_iff _ _).mpr ⟨r, hr0, hrlt, rfl⟩)
              (Finset.mem_biUnion.mpr ⟨i, hiU, hvi⟩)
          rcases hv_end with rfl | rfl
          · by_cases ht0 : t = 0
            · left; subst ht0; grind
            · exfalso
              have hpair := List.isChain_iff_getElem.mp hB_ch_rem (t - 1) (by omega)
              rcases hpair with ⟨j, hjrem, _, hne2, _, hmj⟩
              have hji : j ≠ i := Finset.ne_of_mem_erase hjrem
              have heq_idx : B[t - 1 + 1]'(by omega) = B[t]'ht := by congr 1; omega
              exact Finset.disjoint_left.mp (hP_disj j i hji) (by grind) hvi
          · by_cases htlast : t = B.length - 1
            · right; grind
            · exfalso
              have hpair := List.isChain_iff_getElem.mp hB_ch_rem t (by omega)
              rcases hpair with ⟨j, hjrem, hne1, _, hmj, _⟩
              have hji : j ≠ i := Finset.ne_of_mem_erase hjrem
              exact Finset.disjoint_left.mp (hP_disj j i hji) (by grind) hvi
        -- Build unit specifications for `extBlocks` and call `hAbsorb i`!
        obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by have := hP_card i; omega : 0 < (P i).card)
        let toBlockSpec : List (List V) → V × V × List (List V) := fun B =>
          if hB : B ≠ [] then
            if h1 : B.head hB ≠ [] then
              if h2 : B.getLast hB ≠ [] then ((B.head hB).head h1, (B.getLast hB).getLast h2, B)
              else (v₀, v₀, B)
            else (v₀, v₀, B)
          else (v₀, v₀, B)
        have htoBlockSpec : ∀ B ∈ extBlocks, ∀ (hB : B ≠ []) (h1 : B.head hB ≠ []) (h2 : B.getLast hB ≠ []),
            toBlockSpec B = ((B.head hB).head h1, (B.getLast hB).getLast h2, B) := by
          intro B _ hB h1 h2; simp [toBlockSpec, hB, h1, h2]
        let units := extBlocks.map toBlockSpec
        have hunits_valid : ValidCoreUnits (P i) units := by
          refine ⟨?_, ?_⟩
          · have hgen : ∀ L : List (List (List V)),
                (∀ B ∈ L, B ∈ extBlocks) →
                L.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) →
                (unitEndpoints (L.map toBlockSpec)).Nodup := by
              intro L
              induction L with
              | nil => intros; simp [unitEndpoints]
              | cons B Bs ihB =>
                intro hsub hpw
                rw [List.pairwise_cons] at hpw
                have hB_in := hsub B (by simp)
                obtain ⟨⟨hB_ne, hB_paths, _, hB_pw, _⟩, hB_len2, _, h1, h2, _, _, _⟩ :=
                  hext_block B hB_in
                have hspec := htoBlockSpec B hB_in hB_ne h1 h2
                have hfirst_ne_last : (B.head hB_ne).head h1 ≠ (B.getLast hB_ne).getLast h2 :=
                  block_first_ne_last B hB_ne h1 h2
                    (fun q hq => ⟨hB_len2 q hq, (hB_paths q hq).2.1⟩) hB_pw
                have hnot_in : ∀ x ∈ listPathVerts B, x ∉ unitEndpoints (Bs.map toBlockSpec) := by
                  intro x hxB hxmem
                  rcases List.mem_flatMap.mp hxmem with ⟨u, hu, hxu⟩
                  rcases List.mem_map.mp hu with ⟨B', hB', rfl⟩
                  have hB'_in := hsub B' (List.mem_cons_of_mem B hB')
                  obtain ⟨_, _, hB'_ne, h1', h2', _, _, _⟩ := hext_block B' hB'_in
                  rw [htoBlockSpec B' hB'_in hB'_ne h1' h2'] at hxu
                  have hxB' : x ∈ listPathVerts B' := by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
                    rcases hxu with rfl | rfl
                    · exact mem_listPathVerts.mpr ⟨B'.head hB'_ne, List.head_mem hB'_ne, List.head_mem h1'⟩
                    · exact mem_listPathVerts.mpr ⟨B'.getLast hB'_ne, List.getLast_mem hB'_ne, List.getLast_mem h2'⟩
                  exact Finset.disjoint_left.mp (hpw.1 B' hB') hxB hxB'
                simp only [List.map_cons, unitEndpoints, List.flatMap_cons, hspec,
                  List.cons_append, List.nil_append, List.nodup_cons]
                refine ⟨?_, ?_, ihB (fun X hX => hsub X (List.mem_cons_of_mem B hX)) hpw.2⟩
                · simp only [List.mem_cons, not_or]
                  exact ⟨hfirst_ne_last, hnot_in _ (mem_listPathVerts.mpr ⟨B.head hB_ne, List.head_mem hB_ne, List.head_mem h1⟩)⟩
                · exact hnot_in _ (mem_listPathVerts.mpr ⟨B.getLast hB_ne, List.getLast_mem hB_ne, List.getLast_mem h2⟩)
            exact hgen extBlocks (fun _ h => h) hext_pw_all.1
          · intro x hx
            rcases List.mem_flatMap.mp hx with ⟨u, hu, hxu⟩
            rcases List.mem_map.mp hu with ⟨B, hB, rfl⟩
            obtain ⟨_, _, hB_ne, h1, h2, hm1, hm2, _⟩ := hext_block B hB
            rw [htoBlockSpec B hB hB_ne h1 h2] at hxu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxu
            rcases hxu with rfl | rfl <;> assumption
        have hunits_ports : (unitEndpoints units).toFinset = P i ∩ listPathVerts 𝒲 := by
          rw [← hQ_ports i hiU, ← hQr_verts]
          ext x
          simp only [units, List.mem_toFinset, unitEndpoints, List.mem_flatMap, List.mem_map,
            Finset.mem_inter]
          constructor
          · rintro ⟨_, ⟨B, hB, rfl⟩, hx⟩
            obtain ⟨_, _, hB_ne, h1, h2, hm1, hm2, _⟩ := hext_block B hB
            rw [htoBlockSpec B hB hB_ne h1 h2] at hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨hm1, mem_listPathVerts.mpr ⟨B.head hB_ne,
                hext_flat ▸ List.mem_flatten.mpr ⟨B, hB, List.head_mem hB_ne⟩, List.head_mem h1⟩⟩
            · exact ⟨hm2, mem_listPathVerts.mpr ⟨B.getLast hB_ne,
                hext_flat ▸ List.mem_flatten.mpr ⟨B, hB, List.getLast_mem hB_ne⟩, List.getLast_mem h2⟩⟩
          · rintro ⟨hxi, hxQr⟩
            rcases mem_listPathVerts.mp hxQr with ⟨q, hqQr, hxq⟩
            rw [← hext_flat] at hqQr
            rcases List.mem_flatten.mp hqQr with ⟨B, hB, hqB⟩
            obtain ⟨_, _, hB_ne, h1, h2, _, _, hall_pi⟩ := hext_block B hB
            have hor := hall_pi x (mem_listPathVerts.mpr ⟨q, hqB, hxq⟩) hxi
            refine ⟨toBlockSpec B, ⟨B, hB, rfl⟩, ?_⟩
            rw [htoBlockSpec B hB hB_ne h1 h2]
            simp [hor]
        obtain ⟨C, hC_len2, hC_cyc, hC_ext_perm, hC_sing_nd, hC_sing_set⟩ :=
          hAbsorb i units hunits_valid hunits_ports
        -- Expand each `c ∈ C` to its oriented block `List (List V)`!
        let toBlock : OrientedUnit V (List (List V)) → List (List V)
          | .ext _ _ B false => B
          | .ext _ _ B true => reverseBlock B
          | .single x => [[x]]
        have hC_ext_mem : ∀ u v B rev, OrientedUnit.ext u v B rev ∈ C →
            B ∈ extBlocks ∧
            ∃ hB : B ≠ [], ∃ h1 : B.head hB ≠ [], ∃ h2 : B.getLast hB ≠ [],
              (if rev then ((B.getLast hB).getLast h2, (B.head hB).head h1)
               else ((B.head hB).head h1, (B.getLast hB).getLast h2)) = (u, v) := by
          intro u v B rev hc
          have hfm : (OrientedUnit.ext u v B rev).unorientExt =
              some (if rev then (v, u, B) else (u, v, B)) := by cases rev <;> rfl
          have hmem := hC_ext_perm.subset (List.mem_filterMap.mpr ⟨_, hc, hfm⟩)
          rcases List.mem_map.mp hmem with ⟨B', hB', hB'_eq⟩
          obtain ⟨_, _, hB'_ne, h1', h2', _, _, _⟩ := hext_block B' hB'
          rw [htoBlockSpec B' hB' hB'_ne h1' h2'] at hB'_eq
          cases rev
          · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hB'_eq
            rcases hB'_eq with ⟨e1, e2, rfl⟩
            exact ⟨hB', hB'_ne, h1', h2', by simp [e1, e2]⟩
          · simp only [↓reduceIte, Prod.mk.injEq] at hB'_eq
            rcases hB'_eq with ⟨e1, e2, rfl⟩
            exact ⟨hB', hB'_ne, h1', h2', by simp [e1, e2]⟩
        -- Properties of every expanded block `toBlock c` (`c ∈ C`)!
        have htoBlock_props : ∀ c ∈ C,
            ∃ hB : IsChainBlock G P U_rem (toBlock c),
              (∃ h1 : ((toBlock c).head hB.1) ≠ [], ((toBlock c).head hB.1).head h1 = c.left) ∧
              (∃ h2 : ((toBlock c).getLast hB.1) ≠ [], ((toBlock c).getLast hB.1).getLast h2 = c.right) ∧
              c.left ∈ P i ∧ c.right ∈ P i ∧
              (∀ q ∈ (toBlock c).dropLast, 2 ≤ q.length) ∧
              (∀ q ∈ (toBlock c).tail, 2 ≤ q.length) := by
          intro c hc
          cases c with
          | single x =>
            have hx_sing : x ∈ P i \ (unitEndpoints units).toFinset := by
              rw [← hC_sing_set, List.mem_toFinset]
              exact List.mem_filterMap.mpr ⟨.single x, hc, rfl⟩
            have hxi : x ∈ P i := (Finset.mem_sdiff.mp hx_sing).1
            have hB : IsChainBlock G P U_rem [[x]] :=
              ⟨by simp, fun q hq => by
                  simp only [List.mem_singleton] at hq; subst hq
                  exact ⟨by simp, List.nodup_singleton x, List.isChain_singleton x⟩,
                fun q hq v hv => by simp only [List.mem_singleton] at hq; subst hq; simp at hv,
                List.pairwise_singleton _ _, List.isChain_singleton _⟩
            exact ⟨hB, ⟨by simp [toBlock], rfl⟩, ⟨by simp [toBlock], rfl⟩, hxi, hxi,
              by simp [toBlock], by simp [toBlock]⟩
          | ext u v B rev =>
            obtain ⟨hB_ext, hB_ne, h1, h2, hends⟩ := hC_ext_mem u v B rev hc
            obtain ⟨hB_cb, hB_len2, _, _, _, hm1, hm2, _⟩ := hext_block B hB_ext
            cases rev
            · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hends
              refine ⟨hB_cb, ⟨h1, hends.1⟩, ⟨h2, hends.2⟩, hends.1 ▸ hm1, hends.2 ▸ hm2,
                fun q hq => hB_len2 q (List.dropLast_subset B hq),
                fun q hq => hB_len2 q (List.mem_of_mem_tail hq)⟩
            · simp only [↓reduceIte, Prod.mk.injEq] at hends
              rcases hB_cb with ⟨_, hBp, hBint, hBpw, hBch⟩
              have hrb_ne : reverseBlock B ≠ [] := by simp [reverseBlock, hB_ne]
              have hrb_cb : IsChainBlock G P U_rem (reverseBlock B) := by
                refine ⟨hrb_ne, ?_, ?_, ?_, ?_⟩
                · intro q hq
                  simp only [reverseBlock, List.mem_reverse, List.mem_map] at hq
                  rcases hq with ⟨p, hp, rfl⟩
                  obtain ⟨hpne, hpnd, hpch⟩ := hBp p hp
                  exact ⟨List.reverse_ne_nil_iff.mpr hpne, List.nodup_reverse.mpr hpnd,
                    List.isChain_reverse.mpr (hpch.imp fun _ _ h => h.symm)⟩
                · intro q hq v hv
                  simp only [reverseBlock, List.mem_reverse, List.mem_map] at hq
                  rcases hq with ⟨p, hp, rfl⟩
                  exact hBint p hp v ((mem_tail_dropLast_reverse p v).mp hv)
                · rw [reverseBlock, List.pairwise_reverse, List.pairwise_map]
                  exact hBpw.imp fun h => by simpa using h.symm
                · rw [reverseBlock, List.isChain_reverse, List.isChain_map]
                  refine hBch.imp fun q₁ q₂ ⟨j, hj, hq1, hq2, hq1m, hq2m⟩ => ?_
                  refine ⟨j, hj, List.reverse_ne_nil_iff.mpr hq2, List.reverse_ne_nil_iff.mpr hq1,
                    by rwa [List.getLast_reverse], by rwa [List.head_reverse]⟩
              have hhd_rb : (reverseBlock B).head hrb_ne = (B.getLast hB_ne).reverse := by
                simp [reverseBlock, List.head_reverse, List.getLast_map]
              have hlt_rb : (reverseBlock B).getLast hrb_ne = (B.head hB_ne).reverse := by
                simp [reverseBlock, List.getLast_reverse, List.head_map]
              refine ⟨hrb_cb,
                ⟨by rw [hhd_rb]; exact List.reverse_ne_nil_iff.mpr h2, by
                  simp only [toBlock, OrientedUnit.left]; grind⟩,
                ⟨by rw [hlt_rb]; exact List.reverse_ne_nil_iff.mpr h1, by
                  simp only [toBlock, OrientedUnit.right]; grind⟩,
                hends.1 ▸ hm2, hends.2 ▸ hm1, ?_, ?_⟩
              · intro q hq
                have hq' := List.dropLast_subset _ hq
                simp only [toBlock, reverseBlock, List.mem_reverse, List.mem_map] at hq'
                rcases hq' with ⟨p, hp, rfl⟩; simpa using hB_len2 p hp
              · intro q hq
                have hq' := List.mem_of_mem_tail hq
                simp only [toBlock, reverseBlock, List.mem_reverse, List.mem_map] at hq'
                rcases hq' with ⟨p, hp, rfl⟩; simpa using hB_len2 p hp
        -- Pairwise disjointness and vertex union of `C.map toBlock`!
        let Bs := C.map toBlock
        have hBs_pw : Bs.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) := by
          rw [List.pairwise_map]
          have hpw_ext : (C.filterMap OrientedUnit.unorientExt).Pairwise
              (fun a b => Disjoint (listPathVerts a.2.2) (listPathVerts b.2.2)) := by
            refine (hC_ext_perm.pairwise_iff (fun h => h.symm)).mpr ?_
            rw [List.pairwise_map]
            refine List.Pairwise.imp_of_mem ?_ hext_pw_all.1
            intro B₁ B₂ hB₁ hB₂ hdisj
            obtain ⟨_, _, h1, ha1, ha2, _, _, _⟩ := hext_block B₁ hB₁
            obtain ⟨_, _, h2, hb1, hb2, _, _, _⟩ := hext_block B₂ hB₂
            rw [htoBlockSpec B₁ hB₁ h1 ha1 ha2, htoBlockSpec B₂ hB₂ h2 hb1 hb2]
            exact hdisj
          have hverts_toBlock_ext : ∀ u v B rev, listPathVerts (toBlock (.ext u v B rev)) = listPathVerts B := by
            intro u v B rev; cases rev <;> simp [toBlock, reverseBlock_verts]
          have hgen : ∀ M : List (OrientedUnit V (List (List V))),
              (∀ c ∈ M, c ∈ C) →
              (M.filterMap OrientedUnit.unorientExt).Pairwise
                (fun a b => Disjoint (listPathVerts a.2.2) (listPathVerts b.2.2)) →
              (M.filterMap OrientedUnit.getSingle).Nodup →
              M.Pairwise (fun c₁ c₂ => Disjoint (listPathVerts (toBlock c₁)) (listPathVerts (toBlock c₂))) := by
            intro M
            induction M with
            | nil => intros; exact List.Pairwise.nil
            | cons c M ihM =>
              intro hMC hpe hns
              rw [List.pairwise_cons]
              rcases c with ⟨u, v, B, rev⟩ | x
              · have hns' : (M.filterMap OrientedUnit.getSingle).Nodup := hns
                have hfm_c : (OrientedUnit.ext u v B rev).unorientExt =
                    some (if rev then (v, u, B) else (u, v, B)) := by cases rev <;> rfl
                have hpe_cons : (∀ b ∈ M.filterMap OrientedUnit.unorientExt,
                    Disjoint (listPathVerts B) (listPathVerts b.2.2)) ∧
                    (M.filterMap OrientedUnit.unorientExt).Pairwise
                      (fun a b => Disjoint (listPathVerts a.2.2) (listPathVerts b.2.2)) := by
                  have h1 : (OrientedUnit.ext u v B rev :: M).filterMap OrientedUnit.unorientExt =
                      (if rev then (v, u, B) else (u, v, B)) :: M.filterMap OrientedUnit.unorientExt := by
                    simp [hfm_c]
                  rw [h1, List.pairwise_cons] at hpe
                  refine ⟨fun b hb => ?_, hpe.2⟩
                  have := hpe.1 b hb
                  cases rev <;> simpa using this
                refine ⟨fun c₂ hc₂ => ?_, ihM (fun d hd => hMC d (List.mem_cons_of_mem _ hd)) hpe_cons.2 hns'⟩
                obtain ⟨hB_ext, _, _, _, _⟩ := hC_ext_mem u v B rev (hMC _ (by simp))
                rcases c₂ with ⟨u₂, v₂, B₂, rev₂⟩ | y
                · have hfm2 : (OrientedUnit.ext u₂ v₂ B₂ rev₂).unorientExt =
                      some (if rev₂ then (v₂, u₂, B₂) else (u₂, v₂, B₂)) := by cases rev₂ <;> rfl
                  have hdisj := hpe_cons.1 _ (List.mem_filterMap.mpr ⟨_, hc₂, hfm2⟩)
                  have hdisj' : Disjoint (listPathVerts B) (listPathVerts B₂) := by
                    cases rev₂ <;> simpa using hdisj
                  rw [hverts_toBlock_ext, hverts_toBlock_ext]; exact hdisj'
                · have hy_sing : y ∈ P i \ (unitEndpoints units).toFinset := by
                    rw [← hC_sing_set, List.mem_toFinset]
                    exact List.mem_filterMap.mpr ⟨.single y, hMC _ (List.mem_cons_of_mem _ hc₂), rfl⟩
                  rw [hunits_ports, ← hQ_ports i hiU, ← hQr_verts] at hy_sing
                  rw [hverts_toBlock_ext]
                  simp only [toBlock, listPathVerts, List.foldr_cons, List.foldr_nil,
                    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_empty,
                    Finset.disjoint_singleton_right]
                  intro hyB
                  have hyi := (Finset.mem_sdiff.mp hy_sing).1
                  have hynot := (Finset.mem_sdiff.mp hy_sing).2
                  have hyQr : y ∈ listPathVerts Q_rot := by
                    rcases mem_listPathVerts.mp hyB with ⟨q, hqB, hyq⟩
                    exact mem_listPathVerts.mpr ⟨q, hext_flat ▸ List.mem_flatten.mpr ⟨B, hB_ext, hqB⟩, hyq⟩
                  exact hynot (Finset.mem_inter.mpr ⟨hyi, hyQr⟩)
              · have hns' : x ∉ M.filterMap OrientedUnit.getSingle ∧
                    (M.filterMap OrientedUnit.getSingle).Nodup := by
                  simpa [OrientedUnit.getSingle] using hns
                have hpe' : (M.filterMap OrientedUnit.unorientExt).Pairwise
                    (fun a b => Disjoint (listPathVerts a.2.2) (listPathVerts b.2.2)) := hpe
                refine ⟨fun c₂ hc₂ => ?_, ihM (fun d hd => hMC d (List.mem_cons_of_mem _ hd)) hpe' hns'.2⟩
                have hx_sing : x ∈ P i \ (unitEndpoints units).toFinset := by
                  rw [← hC_sing_set, List.mem_toFinset]
                  exact List.mem_filterMap.mpr ⟨.single x, hMC _ (by simp), rfl⟩
                rw [hunits_ports, ← hQ_ports i hiU, ← hQr_verts] at hx_sing
                rcases c₂ with ⟨u, v, B, rev⟩ | y
                · obtain ⟨hB_ext, _, _, _, _⟩ := hC_ext_mem u v B rev (hMC _ (List.mem_cons_of_mem _ hc₂))
                  rw [hverts_toBlock_ext]
                  simp only [toBlock, listPathVerts, List.foldr_cons, List.foldr_nil,
                    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_empty,
                    Finset.disjoint_singleton_left]
                  intro hxB
                  have hxi := (Finset.mem_sdiff.mp hx_sing).1
                  have hxnot := (Finset.mem_sdiff.mp hx_sing).2
                  have hxQr : x ∈ listPathVerts Q_rot := by
                    rcases mem_listPathVerts.mp hxB with ⟨q, hqB, hxq⟩
                    exact mem_listPathVerts.mpr ⟨q, hext_flat ▸ List.mem_flatten.mpr ⟨B, hB_ext, hqB⟩, hxq⟩
                  exact hxnot (Finset.mem_inter.mpr ⟨hxi, hxQr⟩)
                · simp only [toBlock, listPathVerts, List.foldr_cons, List.foldr_nil,
                    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_empty,
                    Finset.disjoint_singleton]
                  intro hxy; subst hxy
                  exact hns'.1 (List.mem_filterMap.mpr ⟨.single x, hc₂, rfl⟩)
          exact hgen C (fun _ h => h) hpw_ext hC_sing_nd
        have hBs_verts : Bs.foldr (fun B acc => listPathVerts B ∪ acc) ∅ = listPathVerts Q ∪ P i := by
          have hmem_fold : ∀ (L : List (List (List V))) (v : V),
              v ∈ L.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ↔ ∃ B ∈ L, v ∈ listPathVerts B := by
            intro L v; induction L with | nil => simp | cons B Bs ih => simp [ih]
          ext v
          rw [hmem_fold, Finset.mem_union]
          constructor
          · rintro ⟨X, hX, hvX⟩
            rcases List.mem_map.mp hX with ⟨c, hcC, rfl⟩
            cases c with
            | single x =>
              have hvx : v = x := by
                rcases mem_listPathVerts.mp hvX with ⟨q, hq, hvq⟩
                simp only [toBlock, List.mem_singleton] at hq; subst hq; simpa using hvq
              subst hvx
              have hx_sing : v ∈ P i \ (unitEndpoints units).toFinset := by
                rw [← hC_sing_set, List.mem_toFinset]
                exact List.mem_filterMap.mpr ⟨.single v, hcC, rfl⟩
              exact Or.inr (Finset.mem_sdiff.mp hx_sing).1
            | ext u v' B rev =>
              obtain ⟨hB_ext, _, _, _, _⟩ := hC_ext_mem u v' B rev hcC
              have hvB : v ∈ listPathVerts B := by cases rev <;> simpa [toBlock, reverseBlock_verts] using hvX
              left; rw [← hQr_verts]
              rcases mem_listPathVerts.mp hvB with ⟨q, hqB, hvq⟩
              exact mem_listPathVerts.mpr ⟨q, hext_flat ▸ List.mem_flatten.mpr ⟨B, hB_ext, hqB⟩, hvq⟩
          · rintro (hvQ | hvi)
            · rw [← hQr_verts] at hvQ
              rcases mem_listPathVerts.mp hvQ with ⟨q, hqQr, hvq⟩
              rw [← hext_flat] at hqQr
              rcases List.mem_flatten.mp hqQr with ⟨B, hB, hqB⟩
              have hmem_ext : toBlockSpec B ∈ C.filterMap OrientedUnit.unorientExt :=
                hC_ext_perm.symm.subset (List.mem_map_of_mem hB)
              rcases List.mem_filterMap.mp hmem_ext with ⟨c, hcC, hfm⟩
              obtain ⟨_, _, hB_ne, h1, h2, _, _, _⟩ := hext_block B hB
              rw [htoBlockSpec B hB hB_ne h1 h2] at hfm
              cases c with
              | single _ => simp [OrientedUnit.unorientExt] at hfm
              | ext u v' B' rev =>
                have hBB' : B' = B := by
                  cases rev <;> simp only [OrientedUnit.unorientExt, Option.some.injEq,
                    Prod.mk.injEq] at hfm <;> exact hfm.2.2
                subst hBB'
                refine ⟨toBlock (.ext u v' B' rev), List.mem_map_of_mem hcC, ?_⟩
                cases rev
                · exact mem_listPathVerts.mpr ⟨q, hqB, hvq⟩
                · simp only [toBlock, reverseBlock_verts]
                  exact mem_listPathVerts.mpr ⟨q, hqB, hvq⟩
            · by_cases hvQ : v ∈ listPathVerts Q
              · rw [← hQr_verts] at hvQ
                rcases mem_listPathVerts.mp hvQ with ⟨q, hqQr, hvq⟩
                rw [← hext_flat] at hqQr
                rcases List.mem_flatten.mp hqQr with ⟨B, hB, hqB⟩
                have hmem_ext : toBlockSpec B ∈ C.filterMap OrientedUnit.unorientExt :=
                  hC_ext_perm.symm.subset (List.mem_map_of_mem hB)
                rcases List.mem_filterMap.mp hmem_ext with ⟨c, hcC, hfm⟩
                obtain ⟨_, _, hB_ne, h1, h2, _, _, _⟩ := hext_block B hB
                rw [htoBlockSpec B hB hB_ne h1 h2] at hfm
                cases c with
                | single _ => simp [OrientedUnit.unorientExt] at hfm
                | ext u v' B' rev =>
                  have hBB' : B' = B := by
                    cases rev <;> simp only [OrientedUnit.unorientExt, Option.some.injEq,
                      Prod.mk.injEq] at hfm <;> exact hfm.2.2
                  subst hBB'
                  refine ⟨toBlock (.ext u v' B' rev), List.mem_map_of_mem hcC, ?_⟩
                  cases rev
                  · exact mem_listPathVerts.mpr ⟨q, hqB, hvq⟩
                  · simp only [toBlock, reverseBlock_verts]
                    exact mem_listPathVerts.mpr ⟨q, hqB, hvq⟩
              · have hv_sing : v ∈ P i \ (unitEndpoints units).toFinset := by
                  rw [hunits_ports, ← hQ_ports i hiU]
                  exact Finset.mem_sdiff.mpr ⟨hvi, fun h => hvQ (Finset.mem_inter.mp h).2⟩
                rw [← hC_sing_set, List.mem_toFinset] at hv_sing
                rcases List.mem_filterMap.mp hv_sing with ⟨c, hcC, hgs⟩
                cases c with
                | ext _ _ _ _ => simp [OrientedUnit.getSingle] at hgs
                | single x =>
                  simp only [OrientedUnit.getSingle, Option.some.injEq] at hgs; subst hgs
                  exact ⟨toBlock (.single x), List.mem_map_of_mem hcC, by simp [toBlock, listPathVerts]⟩
        -- Every `p ∈ 𝒲` is preserved intact (as an infix or reversed infix) inside some path of some `X ∈ Bs`!
        have hBs_pres : ∀ p ∈ 𝒲, ∃ X ∈ Bs, ∃ q ∈ X, p <:+: q ∨ p.reverse <:+: q := by
          intro p hpW
          obtain ⟨q, hqQ, hpq⟩ := hQ_pres p hpW
          have hqQr : q ∈ Q_rot := hQr_perm.symm.subset hqQ
          rw [← hext_flat] at hqQr
          rcases List.mem_flatten.mp hqQr with ⟨B, hB, hqB⟩
          have hmem_ext : toBlockSpec B ∈ C.filterMap OrientedUnit.unorientExt :=
            hC_ext_perm.symm.subset (List.mem_map_of_mem hB)
          rcases List.mem_filterMap.mp hmem_ext with ⟨c, hcC, hfm⟩
          obtain ⟨_, _, hB_ne, h1, h2, _, _, _⟩ := hext_block B hB
          rw [htoBlockSpec B hB hB_ne h1 h2] at hfm
          cases c with
          | single _ => simp [OrientedUnit.unorientExt] at hfm
          | ext u v' B' rev =>
            have hBB' : B' = B := by
              cases rev <;> simp only [OrientedUnit.unorientExt, Option.some.injEq,
                Prod.mk.injEq] at hfm <;> exact hfm.2.2
            subst hBB'
            refine ⟨toBlock (.ext u v' B' rev), List.mem_map_of_mem hcC, ?_⟩
            cases rev
            · exact ⟨q, hqB, hpq⟩
            · refine ⟨q.reverse, List.mem_reverse.mpr (List.mem_map_of_mem hqB), ?_⟩
              rcases hpq with h1' | h2'
              · right; exact List.reverse_infix.mpr h1'
              · left; simpa using List.reverse_infix.mpr h2'
        -- Split on whether `m = 0` (last core!) or `m ≥ 1` (more cores remain!).
        by_cases hm0 : m = 0
        · subst hm0
          have hU_sing : U_cores = {i} := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
            have : i = x := Finset.mem_singleton.mp (hx ▸ hiU)
            exact this ▸ hx
          have hUrem_empty : U_rem = ∅ := by simp [U_rem, hU_sing]
          have hall1 : ∀ X ∈ Bs, X.length = 1 := by
            intro X hX
            rcases List.mem_map.mp hX with ⟨c, hcC, rfl⟩
            obtain ⟨⟨hXne, _, _, _, hXch⟩, _⟩ := htoBlock_props c hcC
            cases hXeq : toBlock c with
            | nil => exact absurd hXeq hXne
            | cons q qs =>
              cases qs with
              | nil => rfl
              | cons q2 qs2 =>
                exfalso
                rw [hXeq, List.isChain_cons_cons] at hXch
                rcases hXch.1 with ⟨j, hj, _⟩
                rw [hUrem_empty] at hj; exact Finset.notMem_empty j hj
          let Ls : List (List V) := Bs.map List.flatten
          have hflat_eq : ∀ X ∈ Bs, ∃ q : List V, X = [q] ∧ X.flatten = q ∧ listPathVerts X = q.toFinset := by
            intro X hX
            have hl1 := hall1 X hX
            cases hXeq : X with
            | nil => simp [hXeq] at hl1
            | cons q qs =>
              cases qs with
              | nil => exact ⟨q, rfl, by simp, by simp [listPathVerts]⟩
              | cons _ _ => simp [hXeq] at hl1
          have hLs_props : ∀ s ∈ Ls, ∃ _ : s ≠ [], s.Nodup ∧ s.IsChain G.Adj := by
            intro s hs
            rcases List.mem_map.mp hs with ⟨X, hX, rfl⟩
            obtain ⟨q, hXq, hXfl, _⟩ := hflat_eq X hX
            rcases List.mem_map.mp hX with ⟨c, hcC, rfl⟩
            obtain ⟨⟨_, hXp, _, _, _⟩, _⟩ := htoBlock_props c hcC
            rw [hXfl]
            exact hXp q (by rw [hXq]; simp)
          have hLs_pw : Ls.Pairwise (fun s₁ s₂ => Disjoint s₁.toFinset s₂.toFinset) := by
            rw [List.pairwise_map]
            refine List.Pairwise.imp_of_mem ?_ hBs_pw
            intro X₁ X₂ hX₁ hX₂ hdisj
            obtain ⟨q₁, _, hfl1, hv1⟩ := hflat_eq X₁ hX₁
            obtain ⟨q₂, _, hfl2, hv2⟩ := hflat_eq X₂ hX₂
            rw [hfl1, hfl2, ← hv1, ← hv2]; exact hdisj
          have hLs_ends : ∀ c ∈ C, ∃ hne : (toBlock c).flatten ≠ [],
              ((toBlock c).flatten).head hne = c.left ∧
              ((toBlock c).flatten).getLast hne = c.right := by
            intro c hcC
            obtain ⟨hB, ⟨h1, hhd⟩, ⟨h2, hlt⟩, _⟩ := htoBlock_props c hcC
            obtain ⟨q, hq_eq, hq_fl, _⟩ := hflat_eq (toBlock c) (List.mem_map_of_mem hcC)
            have hq_ne : q ≠ [] := by
              have : (toBlock c).head hB.1 = q := by simp [hq_eq]
              exact this ▸ h1
            refine ⟨by rw [hq_fl]; exact hq_ne, ?_, ?_⟩
            · have : (toBlock c).head hB.1 = q := by simp [hq_eq]
              grind
            · have : (toBlock c).getLast hB.1 = q := by simp [hq_eq]
              grind
          have hLs_cyc : IsCyclicMatch
              (fun s₁ s₂ => ∃ h1 : s₁ ≠ [], ∃ h2 : s₂ ≠ [], G.Adj (s₁.getLast h1) (s₂.head h2)) Ls := by
            rcases hC_cyc with ⟨hC_ne, hC_ch, hC_cl⟩
            have hLs_eq_map : Ls = C.map (fun c => (toBlock c).flatten) := by
              simp [Ls, Bs, List.map_map]
            rw [hLs_eq_map]
            refine ⟨by simp [hC_ne], ?_, ?_⟩
            · rw [List.isChain_iff_getElem] at hC_ch ⊢
              intro t ht
              simp only [List.length_map] at ht
              have hadj := hC_ch t ht
              obtain ⟨h1, _, h1r⟩ := hLs_ends C[t] (List.getElem_mem _)
              obtain ⟨h2, h2l, _⟩ := hLs_ends C[t + 1] (List.getElem_mem _)
              refine ⟨by simpa using h1, by simpa using h2, ?_⟩
              simpa [h1r, h2l] using hadj
            · obtain ⟨h1, _, h1r⟩ := hLs_ends (C.getLast hC_ne) (List.getLast_mem hC_ne)
              obtain ⟨h2, h2l, _⟩ := hLs_ends (C.head hC_ne) (List.head_mem hC_ne)
              have hlt_m : (C.map (fun c => (toBlock c).flatten)).getLast (by simp [hC_ne]) =
                  (toBlock (C.getLast hC_ne)).flatten := by simp [List.getLast_map]
              have hhd_m : (C.map (fun c => (toBlock c).flatten)).head (by simp [hC_ne]) =
                  (toBlock (C.head hC_ne)).flatten := by simp [List.head_map]
              refine ⟨by rw [hlt_m]; exact h1, by rw [hhd_m]; exact h2, ?_⟩
              grind
          obtain ⟨hL_nd, hL_ch, hL_cl, hL_inf⟩ := flatten_cyclic_chains hLs_props hLs_pw hLs_cyc
          let L := Ls.flatten
          have hL_cov : ∀ v : V, v ∈ L := by
            intro v
            have hv_in : v ∈ listPathVerts Q ∪ P i := by
              by_cases hvi : v ∈ P i
              · exact Finset.mem_union_right _ hvi
              · exact Finset.mem_union_left _ (hQ_cov v (by simp [hU_sing, hvi]))
            rw [← hBs_verts] at hv_in
            have hmem_fold : ∀ (M : List (List (List V))),
                v ∈ M.foldr (fun B acc => listPathVerts B ∪ acc) ∅ → ∃ B ∈ M, v ∈ listPathVerts B := by
              intro M; induction M with | nil => simp | cons B Ms ihM =>
                intro h; simp only [List.foldr_cons, Finset.mem_union] at h
                rcases h with h1 | h2
                · exact ⟨B, by simp, h1⟩
                · obtain ⟨B', hB', hv'⟩ := ihM h2; exact ⟨B', List.mem_cons_of_mem _ hB', hv'⟩
            obtain ⟨X, hX, hvX⟩ := hmem_fold Bs hv_in
            obtain ⟨q, _, hXfl, hXv⟩ := hflat_eq X hX
            rw [hXv, List.mem_toFinset] at hvX
            exact List.mem_flatten.mpr ⟨X.flatten, List.mem_map_of_mem hX, hXfl ▸ hvX⟩
          have hL_len : 3 ≤ L.length := by
            have hsub : P i ⊆ L.toFinset := fun v _ => List.mem_toFinset.mpr (hL_cov v)
            have hle := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hL_nd] at hle
            have := hP_card i
            dsimp [L] at hle ⊢; omega
          have hL_pres : ∀ p ∈ 𝒲, CyclicContainsPath L p := by
            intro p hpW
            obtain ⟨X, hX, q, hqX, hpq⟩ := hBs_pres p hpW
            obtain ⟨q', hXq', hXfl, _⟩ := hflat_eq X hX
            have hqq' : q = q' := by rw [hXq'] at hqX; simpa using hqX
            subst hqq'
            have hq_inf : q <:+: L := hXfl ▸ hL_inf X.flatten (List.mem_map_of_mem hX)
            rcases hpq with h1 | h2
            · exact cyclicContainsPath_of_infix_list (h1.trans hq_inf)
            · exact cyclicContainsPath_reverse.mp (cyclicContainsPath_of_infix_list (h2.trans hq_inf))
          exact ⟨L, ⟨hL_len, hL_nd, hL_ch, hL_cl, hL_cov⟩, hL_pres⟩
        · -- `m ≥ 1`: `U_rem` is nonempty! Rotate `C` to a block of length `≥ 2` and glue with `glueBlocks`!
          have hUrem_card : U_rem.card = m := by rw [Finset.card_erase_of_mem hiU]; omega
          have hUrem_touch_ext : ∀ j ∈ U_rem, ∃ B ∈ extBlocks, BlockHasAuxIn (P j) B := by
            intro j hj
            have hjU : j ∈ U_cores := Finset.mem_of_mem_erase hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            obtain ⟨idx, hidx⟩ := hQ_touch j hjU
            obtain ⟨idx', hidx'⟩ := hQr_pairs (SameCorePair P {j}) ⟨idx, hidx⟩
            have hidx'_lt : idx'.1 + 1 < Q_rot.length := by
              by_contra hge
              have hlast_idx : idx'.1 = Q_rot.length - 1 := by omega
              have hmod0 : (idx'.1 + 1) % Q_rot.length = 0 := by
                rw [show idx'.1 + 1 = Q_rot.length by omega, Nat.mod_self]
              have h1 : Q_rot[idx'.1] = Q_rot.getLast hQr_ne := by
                rw [List.getLast_eq_getElem]; congr 1
              have h2 : Q_rot[(idx'.1 + 1) % Q_rot.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx'.2)) =
                  Q_rot.head hQr_ne := by
                simp only [hmod0]; exact (List.head_eq_getElem hQr_ne).symm
              rw [h1, h2] at hidx'
              rcases hidx' with ⟨j', hj', _, _, hmj, _⟩
              rcases hQr_wrap_i with ⟨i', hi', _, _, hmi, _⟩
              simp only [Finset.mem_singleton] at hj' hi'
              rw [hj'] at hmj; rw [hi'] at hmi
              exact Finset.disjoint_left.mp (hP_disj j i hji) hmj hmi
            have hmod_eq : (idx'.1 + 1) % Q_rot.length = idx'.1 + 1 := Nat.mod_eq_of_lt hidx'_lt
            let a := Q_rot[idx'.1]
            let b_path := Q_rot[idx'.1 + 1]
            have hab_j : SameCorePair P {j} a b_path := by simpa [a, b_path, hmod_eq] using hidx'
            have hab_inf : [a, b_path] <:+: Q_rot := by
              refine ⟨Q_rot.take idx'.1, Q_rot.drop (idx'.1 + 2), ?_⟩
              have h1 := (List.take_append_drop idx'.1 Q_rot).symm
              have h2 : Q_rot.drop idx'.1 = a :: b_path :: Q_rot.drop (idx'.1 + 2) := by
                apply List.ext_getElem
                · simp; omega
                · intro n hn1 hn2
                  rcases n with _ | _ | n'
                  · simp [a]
                  · simp [b_path]
                  · simp only [List.getElem_drop, List.getElem_cons_succ]; congr 1; omega
              rw [h2] at h1; simpa [List.append_assoc] using h1.symm
            have hcut_f : cut_i a b_path = false := by
              simp only [cut_i, decide_eq_false_iff_not]
              rintro ⟨i', hi', _, _, hmi, _⟩
              rcases hab_j with ⟨j', hj', _, _, hmj, _⟩
              simp only [Finset.mem_singleton] at hi' hj'
              rw [hj'] at hmj; rw [hi'] at hmi
              exact Finset.disjoint_left.mp (hP_disj j i hji) hmj hmi
            obtain ⟨B, hB, hinfB⟩ := sp_preserves_false_pair cut_i Q_rot a b_path hab_inf hcut_f
            rcases hab_j with ⟨j', hj', hne1, hne2, hm1, hm2⟩
            simp only [Finset.mem_singleton] at hj'; subst hj'
            exact ⟨B, hB, a, b_path, hinfB, hne1, hne2, hm1, hm2⟩
          -- Every `j ∈ U_rem` has `BlockHasAuxIn (P j) (toBlock c)` for some `c ∈ C`!
          have hUrem_touch_C : ∀ j ∈ U_rem, ∃ c ∈ C, BlockHasAuxIn (P j) (toBlock c) := by
            intro j hj
            obtain ⟨B, hB, hBaux⟩ := hUrem_touch_ext j hj
            have hmem_ext : toBlockSpec B ∈ C.filterMap OrientedUnit.unorientExt :=
              hC_ext_perm.symm.subset (List.mem_map_of_mem hB)
            rcases List.mem_filterMap.mp hmem_ext with ⟨c, hcC, hfm⟩
            obtain ⟨_, _, hB_ne, h1, h2, _, _, _⟩ := hext_block B hB
            rw [htoBlockSpec B hB hB_ne h1 h2] at hfm
            cases c with
            | single _ => simp [OrientedUnit.unorientExt] at hfm
            | ext u v B' rev =>
              have hBB' : B' = B := by
                cases rev <;> simp only [OrientedUnit.unorientExt, Option.some.injEq,
                  Prod.mk.injEq] at hfm <;> exact hfm.2.2
              subst hBB'
              refine ⟨.ext u v B' rev, hcC, ?_⟩
              cases rev
              · exact hBaux
              · exact reverseBlock_hasAuxIn.mpr hBaux
          have hUrem_ne : U_rem.Nonempty := Finset.card_pos.mp (by omega : 0 < U_rem.card)
          obtain ⟨Q_new, hQn_match, hQn_props, hQn_int, hQn_pw, hQn_verts_fold, hQn_pres, hQn_touch⟩ :=
            glue_cycle_blocks_continue hP_disj (Finset.notMem_erase i U_cores) hUrem_ne 𝒲 C hC_len2
              hC_cyc toBlock htoBlock_props hBs_pw hBs_pres hUrem_touch_C
          have hQn_verts : listPathVerts Q_new = listPathVerts Q ∪ P i :=
            hQn_verts_fold.trans hBs_verts
          exact ih U_rem Q_new hUrem_card (by omega) hQn_match hQn_props hQn_int hQn_pw
            (fun v hv => by
              rw [hQn_verts]
              by_cases hvi : v ∈ P i
              · exact Finset.mem_union_right _ hvi
              · refine Finset.mem_union_left _ (hQ_cov v ?_)
                intro hbi
                rcases Finset.mem_biUnion.mp hbi with ⟨j, hjU, hvj⟩
                by_cases hji : j = i
                · exact hvi (hji ▸ hvj)
                · exact hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjU⟩, hvj⟩))
            (fun j hj => by
              rw [hQn_verts, Finset.inter_union_distrib_left,
                Finset.disjoint_iff_inter_eq_empty.mp (hP_disj j i (Finset.ne_of_mem_erase hj)),
                Finset.union_empty]
              exact hQ_ports j (Finset.mem_of_mem_erase hj))
            hQn_pres hQn_touch
    exact hloop N Finset.univ Q₀ (by simp) hN hQ₀_match hQ₀_props hQ₀_int hQ₀_pw
      (fun v hv => by rw [hQ₀_verts]; exact h𝒲_cover v hv)
      (fun j _ => by rw [hQ₀_verts])
      hQ₀_pres (fun j _ => hQ₀_touch j)

/-- **Theorem 2.6 (Sequential absorption through complete multipartite cores):**
Let `P_1, ..., P_N` (`N ≥ 1`) be pairwise vertex-disjoint complete multipartite cores of orders
`n_i ≥ 3` with colorings `color i : V → κ`, and let `𝒲` be a family of pairwise vertex-disjoint
positive-length simple paths with endpoints in `⋃ P_i` and interiors covering `V \ ⋃ P_i` whose
contracted core multigraph is connected and even (permitting `N = 1, 𝒲 = []`).
If `2 * |A_{i,j}| - e_{i,j} ≤ n_i - d_i / 2` for every `i, j`, then `G` has a Hamilton cycle
preserving every path of `𝒲` intact. -/
theorem sequential_multipartite_absorption [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (color : Fin N → V → κ)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hP_adj : ∀ i : Fin N, ∀ u ∈ P i, ∀ v ∈ P i, color i u ≠ color i v → G.Adj u v)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i))
    (hbound : ∀ (i : Fin N) (j : κ),
      2 * ((P i).filter (fun v => color i v = j)).card -
        ((P i ∩ listPathVerts 𝒲).filter (fun v => color i v = j)).card ≤
      (P i).card - corePathDeg P 𝒲 i / 2) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  refine sequential_core_absorption G N hN P hP_disj hP_card 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep
    h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even ?_
  intro i units hunits hports
  have hlen_eq : units.length = corePathDeg P 𝒲 i / 2 := by
    have hcard : (unitEndpoints units).toFinset.card = 2 * units.length := by
      rw [List.toFinset_card_of_nodup hunits.1, unitEndpoints_length]
    rw [hports, corePorts_card_eq_coreDeg P 𝒲 h𝒲_len h𝒲_nd h𝒲_int h𝒲_pw i] at hcard
    omega
  refine multipartite_core_absorption_abstract (color i) (hP_card i) (hP_adj i) units hunits ?_
  intro j
  rw [hports, hlen_eq]
  exact hbound i j

/-- **Corollary 2.7 (Absorption through 2-tough complete multipartite cores):**
Under the structural hypotheses of Theorem 2.6, it suffices that every core `P i` be a `2`-tough
complete multipartite induced subgraph of order `≥ 3` (no reserves, no independence bound!). -/
theorem twoTough_multipartite_cores_absorption [Fintype V] [DecidableEq V] {κ : Type*} [DecidableEq κ]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (color : Fin N → V → κ)
    (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hP_mp : ∀ i : Fin N, ∀ u ∈ P i, ∀ v ∈ P i, G.Adj u v ↔ color i u ≠ color i v)
    (hP_tough : ∀ i : Fin N, IsTough (G.induce (P i : Set V)) 2)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  refine sequential_multipartite_absorption G N hN P color hP_disj hP_card
    (fun i u hu v hv hne => (hP_mp i u hu v hv).mpr hne)
    𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even ?_
  intro i j
  have hpart := multipartite_part_le_third_of_twoTough G (P i) (color i) (hP_card i)
    (fun u hu v hv hcol hadj => ((hP_mp i u hu v hv).mp hadj) hcol) (hP_tough i)
  have hdeg := corePorts_card_eq_coreDeg P 𝒲 h𝒲_len h𝒲_nd h𝒲_int h𝒲_pw i
  rcases h𝒲_even i with ⟨k, hk⟩
  have hcard : (P i ∩ listPathVerts 𝒲).card = 2 * (corePathDeg P 𝒲 i / 2) := by omega
  exact multipartite_bound_of_part_le_third (P i) (P i ∩ listPathVerts 𝒲) (color i)
    (corePathDeg P 𝒲 i / 2) Finset.inter_subset_left hcard hpart j

/-- **Corollary 2.8 (Absorption through clique cores — primary API for `PathFree.lean`):**
Pairwise disjoint cliques `P_1, ..., P_N` of order `≥ 3` (with ZERO reserves!) absorb any
prescribed disjoint path family `𝒲` whose contracted core multigraph is connected and even
(permitting `N = 1, 𝒲 = []`) into a Hamilton cycle preserving every path of `𝒲` intact. -/
theorem clique_cores_absorption [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hP_clique : ∀ i : Fin N, G.IsClique (P i : Set V))
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  refine sequential_multipartite_absorption G N hN P (fun _ v => v) hP_disj hP_card
    (fun i u hu v hv hne => hP_clique i (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) hne)
    𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even ?_
  intro i v
  have hpart : ∀ j : V, 3 * ((P i).filter (fun x => x = j)).card ≤ (P i).card := by
    intro j
    have hle1 : ((P i).filter (fun x => x = j)).card ≤ 1 := by
      have hsub : (P i).filter (fun x => x = j) ⊆ {j} := fun x hx =>
        Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hsub).trans (by simp)
    have := hP_card i; omega
  have hdeg := corePorts_card_eq_coreDeg P 𝒲 h𝒲_len h𝒲_nd h𝒲_int h𝒲_pw i
  rcases h𝒲_even i with ⟨k, hk⟩
  have hcard : (P i ∩ listPathVerts 𝒲).card = 2 * (corePathDeg P 𝒲 i / 2) := by omega
  exact multipartite_bound_of_part_le_third (P i) (P i ∩ listPathVerts 𝒲) id
    (corePathDeg P 𝒲 i / 2) Finset.inter_subset_left hcard hpart v

/-- **Corollary 2.8 (`IsHamiltonian` form):** Direct `G.IsHamiltonian` conclusion from clique cores. -/
theorem clique_cores_absorption_hamiltonian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hP_clique : ∀ i : Fin N, G.IsClique (P i : Set V))
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    G.IsHamiltonian := by
  obtain ⟨L, hL, _⟩ := clique_cores_absorption G N hN P hP_disj hP_card hP_clique 𝒲
    h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even
  exact isHamiltonian_of_isHamiltonCycleList hL

/-- **Corollary 2.8 (Hamilton `u`-`v` path extraction via compulsory edge `uv`):**
If a prescribed path family `𝒲` in `addEdge G u v` includes a compulsory path `p₀ ∈ 𝒲` containing
`[u, v]` (or `[v, u]`) as a contiguous segment, and `P_1, ..., P_N` are pairwise disjoint cliques
of order `≥ 3` in `G`, then `G` has a Hamiltonian `u`-`v` path using ONLY original edges of `G`. -/
theorem clique_cores_absorption_hamiltonPath [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hP_clique : ∀ i : Fin N, G.IsClique (P i : Set V))
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain (addEdge G u v).Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ x ∈ p.tail.dropLast, x ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ x : V, x ∉ Finset.univ.biUnion P → x ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i))
    (p₀ : List V) (hp₀_mem : p₀ ∈ 𝒲)
    (hp₀_uv : [u, v] <:+: p₀ ∨ [v, u] <:+: p₀) :
    ∃ w : G.Walk u v, w.IsHamiltonian := by
  have hP_clique' : ∀ i : Fin N, (addEdge G u v).IsClique (P i : Set V) :=
    fun i a ha b hb hab => le_addEdge G u v (hP_clique i ha hb hab)
  obtain ⟨L, hL, hL_pres⟩ := clique_cores_absorption (addEdge G u v) N hN P hP_disj hP_card
    hP_clique' 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even
  have hcp₀ := hL_pres p₀ hp₀_mem
  have huv_in : CyclicContainsPath L [u, v] := by
    rcases hp₀_uv with h1 | h2
    · exact cyclicContainsPath_of_infix hcp₀ h1
    · exact cyclicContainsPath_reverse.mp (cyclicContainsPath_of_infix hcp₀ h2)
  exact hamiltonPath_of_cycle_with_edge huv hL huv_in

end SequentialAbsorption

/-! ## Section 5: Dirac/Ore Density Core Absorption (Section 3 of the Paper) -/

section DensityCoreAbsorption

variable {V : Type*}

/-- The vertex degree of `v ∈ P_set` in the induced subgraph `G.induce P_set` equals
the number of neighbors of `v` inside `P_set`. -/
lemma induce_degree_eq_card_filter [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P_set : Finset V) {v : V} (hv : v ∈ P_set) :
    (G.induce (P_set : Set V)).degree ⟨v, hv⟩ = (P_set.filter (G.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    rw [SimpleGraph.mem_neighborFinset] at hx
    exact Finset.mem_filter.mpr ⟨x.2, hx⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huP, hadj⟩
    exact ⟨⟨u, huP⟩, by rw [SimpleGraph.mem_neighborFinset]; exact hadj, rfl⟩

private lemma pair_infix_of_lt {α : Type*} (l : List α) {j : ℕ} (hj : j + 1 < l.length) :
    [l[j], l[j + 1]] <:+: l := by
  refine ⟨l.take j, l.drop (j + 2), ?_⟩
  have h1 : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  have h2 : l.drop (j + 1) = l[j + 1] :: l.drop (j + 2) := List.drop_eq_getElem_cons hj
  have h3 := List.take_append_drop j l
  rw [h1, h2] at h3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h3 ⊢
  exact h3

/-- **Lemma 3.1 (Bondy–Chvátal closure preserving a prescribed edge set `M`):**
Let `H` be a graph on `n ≥ 3` vertices, let `M` be a set of edges of `H`, and let `x, y` be
distinct non-adjacent vertices with `d_H(x) + d_H(y) ≥ n + |M|`. Then `H + xy` has a Hamilton
cycle containing every edge of `M` if and only if `H` does. -/
theorem closure_preserving_matching {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (_hW : 3 ≤ Fintype.card W)
    (M : Finset (Sym2 W)) (hM : ∀ u v : W, s(u, v) ∈ M → H.Adj u v)
    {x y : W} (hxy : x ≠ y) (hnot : ¬ H.Adj x y)
    (hdeg : Fintype.card W + M.card ≤ H.degree x + H.degree y) :
    (∃ L : List W, IsHamiltonCycleList (addEdge H x y) L ∧
        ∀ u v : W, s(u, v) ∈ M → CyclicContainsPath L [u, v]) ↔
      (∃ L : List W, IsHamiltonCycleList H L ∧
        ∀ u v : W, s(u, v) ∈ M → CyclicContainsPath L [u, v]) := by
  constructor
  · rintro ⟨L, hL, hL_M⟩
    by_cases hxy_in : CyclicContainsPath L [x, y]
    · -- Rotate/reverse `L` into a Hamilton `x`-`y` path `v` in `H` preserving `M`.
      have hv_exists : ∃ v : List W, IsHamiltonCycleList (addEdge H x y) v ∧
          (∀ u w : W, s(u, w) ∈ M → CyclicContainsPath v [u, w]) ∧
          ∃ hne : v ≠ [], v.head hne = x ∧ v.getLast hne = y := by
        rcases hxy_in with ⟨k, hpref | hpref⟩
        · rcases hpref with ⟨rest, hrest⟩
          let L_rot := L.rotate k
          have hLrot_eq : L_rot = x :: y :: rest := hrest.symm
          have hLrot_cyc : IsHamiltonCycleList (addEdge H x y) L_rot :=
            isHamiltonCycleList_rotate hL k
          have hLrot_M : ∀ u w : W, s(u, w) ∈ M → CyclicContainsPath L_rot [u, w] :=
            fun u w h => (cyclicContainsPath_rotate k).mpr (hL_M u w h)
          let v := (L_rot.rotate 1).reverse
          have hv_eq : v = x :: rest.reverse ++ [y] := by
            have h1 : L_rot.rotate 1 = (y :: rest) ++ [x] := by
              have : L_rot = [x] ++ (y :: rest) := by simpa using hLrot_eq
              rw [this]
              exact List.rotate_append_length_eq [x] (y :: rest)
            simp [v, h1, List.reverse_append]
          refine ⟨v, isHamiltonCycleList_reverse (isHamiltonCycleList_rotate hLrot_cyc 1),
            fun u w h => ?_, by simp [hv_eq], by simp [hv_eq], by simp [hv_eq]⟩
          -- `CyclicContainsPath v [u, w]` from `CyclicContainsPath (L_rot.rotate 1) [u, w]`
          have h1 := (cyclicContainsPath_rotate 1).mpr (hLrot_M u w h)
          rcases h1 with ⟨m, hpre | hpre⟩
          · -- `[u, w] <+: (L_rot.rotate 1).rotate m` implies `[w, u] <:+: v.rotate ...`
            -- Even simpler: `[u, w] <+: l` implies `[w, u] <:+: l.reverse`, which gives cyclic containment in `v`!
            have hlen_l : (L_rot.rotate 1).length = v.length := by simp [v]
            have hinf_rev : [w, u] <:+: ((L_rot.rotate 1).rotate m).reverse := by
              have : [u, w] <:+: (L_rot.rotate 1).rotate m := hpre.isInfix
              simpa using List.reverse_infix.mpr this
            have hrot_rev : ((L_rot.rotate 1).rotate m).reverse =
                v.rotate (v.length - m % v.length) := by
              rw [← List.rotate_mod, List.reverse_rotate]
              simp [v]
            rw [hrot_rev] at hinf_rev
            exact cyclicContainsPath_reverse.mp
              ((cyclicContainsPath_rotate (v.length - m % v.length)).mp
                (cyclicContainsPath_of_infix_list hinf_rev))
          · have hinf_rev : [u, w] <:+: ((L_rot.rotate 1).rotate m).reverse := by
              have : [w, u] <:+: (L_rot.rotate 1).rotate m := by simpa using hpre.isInfix
              simpa using List.reverse_infix.mpr this
            have hrot_rev : ((L_rot.rotate 1).rotate m).reverse =
                v.rotate (v.length - m % v.length) := by
              rw [← List.rotate_mod, List.reverse_rotate]
              simp [v]
            rw [hrot_rev] at hinf_rev
            exact (cyclicContainsPath_rotate (v.length - m % v.length)).mp
              (cyclicContainsPath_of_infix_list hinf_rev)
        · rcases hpref with ⟨rest, hrest⟩
          let L_rot := L.rotate k
          have hLrot_eq : L_rot = y :: x :: rest := by simpa using hrest.symm
          have hLrot_cyc : IsHamiltonCycleList (addEdge H x y) L_rot :=
            isHamiltonCycleList_rotate hL k
          have hLrot_M : ∀ u w : W, s(u, w) ∈ M → CyclicContainsPath L_rot [u, w] :=
            fun u w h => (cyclicContainsPath_rotate k).mpr (hL_M u w h)
          let v := L_rot.rotate 1
          have hv_eq : v = (x :: rest) ++ [y] := by
            have : L_rot = [y] ++ (x :: rest) := by simpa using hLrot_eq
            rw [show v = L_rot.rotate 1 from rfl, this]
            exact List.rotate_append_length_eq [y] (x :: rest)
          refine ⟨v, isHamiltonCycleList_rotate hLrot_cyc 1,
            fun u w h => (cyclicContainsPath_rotate 1).mpr (hLrot_M u w h),
            by simp [hv_eq], by simp [hv_eq], by simp [hv_eq]⟩
      obtain ⟨v, ⟨hv_len3, hv_nd, hv_ch_add, _, hv_cov⟩, hv_M, hv_ne, hv_hd, hv_lt⟩ := hv_exists
      have hv_len : v.length = Fintype.card W := by
        have h1 : v.toFinset = Finset.univ := by
          ext w; simp [hv_cov w]
        rw [← List.toFinset_card_of_nodup hv_nd, h1, Finset.card_univ]
      have hv0 : v[0]'(by omega) = x := by rw [← List.head_eq_getElem hv_ne, hv_hd]
      have hvlast : v[v.length - 1]'(by omega) = y := by rw [← List.getLast_eq_getElem hv_ne, hv_lt]
      -- Every non-wrap-around consecutive pair of `v` is an edge of `H` (cannot be `{x, y}`).
      have hv_pair_ne_xy : ∀ (j : ℕ) (hj : j + 1 < v.length), s(v[j], v[j + 1]) ≠ s(x, y) := by
        intro j hj hEq
        rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hj0 : j = 0 := by
            have := (List.Nodup.getElem_inj_iff hv_nd).mp (h1.trans hv0.symm)
            exact this
          have hjlast : j + 1 = v.length - 1 := by
            have := (List.Nodup.getElem_inj_iff hv_nd).mp (h2.trans hvlast.symm)
            exact this
          omega
        · have hj1 : j + 1 = 0 := by
            have := (List.Nodup.getElem_inj_iff hv_nd).mp (h2.trans hv0.symm)
            exact this
          omega
      have hv_ch : v.IsChain H.Adj := by
        rw [List.isChain_iff_getElem] at hv_ch_add ⊢
        intro j hj
        have hadj := hv_ch_add j hj
        rw [addEdge_adj] at hadj
        exact hadj.resolve_right (fun h => hv_pair_ne_xy j hj h.1)
      -- Every edge `s(a, b) ∈ M` appears as a linear consecutive pair `(v[j], v[j+1])` with `j < v.length - 1`.
      have hM_in_v : ∀ u w : W, s(u, w) ∈ M →
          ∃ j : ℕ, ∃ hj : j + 1 < v.length, s(v[j], v[j + 1]) = s(u, w) := by
        intro u w hMuw
        have hne_xy : s(u, w) ≠ s(x, y) := by
          intro heq
          have hadj := hM u w hMuw
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnot hadj
          · exact hnot hadj.symm
        rcases hv_M u w hMuw with ⟨k, hpref | hpref⟩
        · let r := k % v.length
          have hr_lt : r < v.length := Nat.mod_lt k (by omega)
          have hrot_eq : v.rotate k = v.rotate r := (List.rotate_mod v k).symm
          rw [hrot_eq] at hpref
          have hget0 : (v.rotate r)[0]'(by simp; omega) = u := by
            rcases hpref with ⟨suf, hsuf⟩
            have := congrArg (fun l => l[0]?) hsuf
            simpa [List.getElem?_eq_getElem (show 0 < (v.rotate r).length by simp; omega)] using this.symm
          have hget1 : (v.rotate r)[1]'(by simp; omega) = w := by
            rcases hpref with ⟨suf, hsuf⟩
            have := congrArg (fun l => l[1]?) hsuf
            simpa [List.getElem?_eq_getElem (show 1 < (v.rotate r).length by simp; omega)] using this.symm
          have h0' : v[r]'hr_lt = u := by
            simpa [List.getElem_rotate, Nat.mod_eq_of_lt hr_lt] using hget0
          have h1' : v[(r + 1) % v.length]'(Nat.mod_lt _ (by omega)) = w := by
            simpa [List.getElem_rotate, Nat.add_comm] using hget1
          by_cases hr1 : r + 1 < v.length
          · refine ⟨r, hr1, ?_⟩
            simp only [Nat.mod_eq_of_lt hr1] at h1'
            rw [h0', h1']
          · exfalso
            have hr_last : r = v.length - 1 := by omega
            have hmod0 : (r + 1) % v.length = 0 := by
              rw [show r + 1 = v.length by omega, Nat.mod_self]
            have hu_eq : u = y := by rw [← h0']; simpa [hr_last] using hvlast
            have hw_eq : w = x := by rw [← h1']; simpa [hmod0] using hv0
            exact hne_xy (by rw [hu_eq, hw_eq, Sym2.eq_swap])
        · let r := k % v.length
          have hr_lt : r < v.length := Nat.mod_lt k (by omega)
          have hrot_eq : v.rotate k = v.rotate r := (List.rotate_mod v k).symm
          rw [hrot_eq] at hpref
          have hget0 : (v.rotate r)[0]'(by simp; omega) = w := by
            rcases hpref with ⟨suf, hsuf⟩
            have := congrArg (fun l => l[0]?) hsuf
            simpa [List.getElem?_eq_getElem (show 0 < (v.rotate r).length by simp; omega)] using this.symm
          have hget1 : (v.rotate r)[1]'(by simp; omega) = u := by
            rcases hpref with ⟨suf, hsuf⟩
            have := congrArg (fun l => l[1]?) hsuf
            simpa [List.getElem?_eq_getElem (show 1 < (v.rotate r).length by simp; omega)] using this.symm
          have h0' : v[r]'hr_lt = w := by
            simpa [List.getElem_rotate, Nat.mod_eq_of_lt hr_lt] using hget0
          have h1' : v[(r + 1) % v.length]'(Nat.mod_lt _ (by omega)) = u := by
            simpa [List.getElem_rotate, Nat.add_comm] using hget1
          by_cases hr1 : r + 1 < v.length
          · refine ⟨r, hr1, ?_⟩
            simp only [Nat.mod_eq_of_lt hr1] at h1'
            rw [h0', h1', Sym2.eq_swap]
          · exfalso
            have hr_last : r = v.length - 1 := by omega
            have hmod0 : (r + 1) % v.length = 0 := by
              rw [show r + 1 = v.length by omega, Nat.mod_self]
            have hw_eq : w = y := by rw [← h0']; simpa [hr_last] using hvlast
            have hu_eq : u = x := by rw [← h1']; simpa [hmod0] using hv0
            exact hne_xy (by rw [hu_eq, hw_eq])
      -- Pigeonhole on index set `I = Finset.range (v.length - 1)`.
      let I : Finset ℕ := Finset.range (v.length - 1)
      let A : Finset ℕ := I.filter (fun i => if hi : i + 1 < v.length then H.Adj x v[i + 1] else False)
      let B : Finset ℕ := I.filter (fun i => if hi : i < v.length then H.Adj y v[i] else False)
      let Bad : Finset ℕ := I.filter (fun i => if hi : i + 1 < v.length then s(v[i], v[i + 1]) ∈ M else False)
      have hA_card : A.card = H.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun i hi => v[i + 1]'(by have := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1); omega))
          ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).1
          have h2 := (Finset.mem_filter.mp hi).2
          have hlt : i + 1 < v.length := by have := Finset.mem_range.mp h1; omega
          simp only [hlt, ↓reduceDIte] at h2
          rw [SimpleGraph.mem_neighborFinset]; exact h2
        · intro i₁ _ i₂ _ heq
          have := (List.Nodup.getElem_inj_iff hv_nd).mp heq
          omega
        · intro w hw
          have hadj : H.Adj x w := (SimpleGraph.mem_neighborFinset H x w).mp hw
          obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp (hv_cov w)
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_eq : k = 0 := by omega
            subst hk_eq
            rw [hv0] at hvk
            exact H.ne_of_adj hadj hvk
          refine ⟨k - 1, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have hlt : k - 1 + 1 < v.length := by omega
            simp only [hlt, ↓reduceDIte]
            have heq : v[k - 1 + 1]'hlt = w := by simpa [Nat.sub_add_cancel hk_pos] using hvk
            rw [heq]; exact hadj
          · simpa [Nat.sub_add_cancel hk_pos] using hvk
      have hB_card : B.card = H.degree y := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij
          (fun i hi => v[i]'(by have := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1); omega))
          ?_ ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).1
          have h2 := (Finset.mem_filter.mp hi).2
          have hlt : i < v.length := by have := Finset.mem_range.mp h1; omega
          simp only [hlt, ↓reduceDIte] at h2
          rw [SimpleGraph.mem_neighborFinset]; exact h2
        · intro i₁ _ i₂ _ heq
          exact (List.Nodup.getElem_inj_iff hv_nd).mp heq
        · intro w hw
          have hadj : H.Adj y w := (SimpleGraph.mem_neighborFinset H y w).mp hw
          obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp (hv_cov w)
          have hk_lt : k < v.length - 1 := by
            by_contra hkge
            have hk_eq : k = v.length - 1 := by omega
            subst hk_eq
            rw [hvlast] at hvk
            exact H.ne_of_adj hadj hvk
          refine ⟨k, ?_, hvk⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, ?_⟩
          simp only [hk, ↓reduceDIte, hvk]; exact hadj
      have hBad_le : Bad.card ≤ M.card := by
        refine Finset.card_le_card_of_injOn
          (fun i => if hi : i + 1 < v.length then s(v[i], v[i + 1]) else s(x, y))
          ?_ ?_
        · intro i hi
          have h1 := (Finset.mem_filter.mp hi).1
          have h2 := (Finset.mem_filter.mp hi).2
          have hlt : i + 1 < v.length := by have := Finset.mem_range.mp h1; omega
          simp only [hlt, ↓reduceDIte] at h2 ⊢
          exact h2
        · intro i₁ hi₁ i₂ hi₂ heq
          have hlt1 : i₁ + 1 < v.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
          have hlt2 : i₂ + 1 < v.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
          simp only [hlt1, hlt2, ↓reduceDIte, Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact (List.Nodup.getElem_inj_iff hv_nd).mp h1
          · have e1 := (List.Nodup.getElem_inj_iff hv_nd).mp h1
            have e2 := (List.Nodup.getElem_inj_iff hv_nd).mp h2
            omega
      have hAB_sub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hAB_union_le : (A ∪ B).card ≤ v.length - 1 := by
        calc (A ∪ B).card ≤ I.card := Finset.card_le_card hAB_sub
          _ = v.length - 1 := Finset.card_range _
      have hAB_inter : M.card + 1 ≤ (A ∩ B).card := by
        have hinc := Finset.card_union_add_card_inter A B
        omega
      have hsdiff_pos : 0 < ((A ∩ B) \ Bad).card := by
        have hsub : (A ∩ B) \ Bad ⊆ A ∩ B := Finset.sdiff_subset
        have hle := Finset.card_sdiff_add_card_inter (A ∩ B) Bad
        have hinter_le : ((A ∩ B) ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨i, hi_sdiff⟩ := Finset.card_pos.mp hsdiff_pos
      rcases Finset.mem_sdiff.mp hi_sdiff with ⟨hi_AB, hi_nBad⟩
      rcases Finset.mem_inter.mp hi_AB with ⟨hiA, hiB⟩
      have hi_lt : i + 1 < v.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1; omega
      have hAdj_x : H.Adj x v[i + 1] := by
        have h := (Finset.mem_filter.mp hiA).2
        simp only [hi_lt, ↓reduceDIte] at h; exact h
      have hAdj_y : H.Adj y v[i] := by
        have h := (Finset.mem_filter.mp hiB).2
        have hlt' : i < v.length := by omega
        simp only [hlt', ↓reduceDIte] at h; exact h
      have hnot_M_i : s(v[i], v[i + 1]) ∉ M := by
        intro hm
        apply hi_nBad
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simp only [hi_lt, ↓reduceDIte]; exact hm
      -- Re-link `v` into `L_new = v.take (i + 1) ++ (v.drop (i + 1)).reverse`!
      let p₁ := v.take (i + 1)
      let p₂ := v.drop (i + 1)
      let L_new := p₁ ++ p₂.reverse
      have hp1_len : p₁.length = i + 1 := by simp [p₁]; omega
      have hp2_len : p₂.length = v.length - (i + 1) := by simp [p₂]
      have hp1_ne : p₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hp2_ne : p₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hp2r_ne : p₂.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hp2_ne
      have hLnew_perm : L_new.Perm v :=
        (List.Perm.append_left p₁ (List.reverse_perm p₂)).trans (by rw [List.take_append_drop])
      have hp1_hd : p₁.head hp1_ne = x := by
        rw [List.head_eq_getElem, List.getElem_take]; exact hv0
      have hp1_lt : p₁.getLast hp1_ne = v[i] := by
        rw [List.getLast_eq_getElem]
        have heq : p₁.length - 1 = i := by omega
        simp only [p₁, heq, List.getElem_take]
      have hp2_hd : p₂.head hp2_ne = v[i + 1] := by
        rw [List.head_eq_getElem, List.getElem_drop]
      have hp2_lt : p₂.getLast hp2_ne = y := by
        have hsp : p₁ ++ p₂ = v := List.take_append_drop (i + 1) v
        have hgl := List.getLast_append_of_ne_nil (by simp [hp2_ne] : p₁ ++ p₂ ≠ []) hp2_ne
        rw [← hv_lt]; simpa [hsp] using hgl.symm
      have hp1_ch : p₁.IsChain H.Adj := hv_ch.prefix (List.take_prefix (i + 1) v)
      have hp2_ch : p₂.IsChain H.Adj := hv_ch.suffix (List.drop_suffix (i + 1) v)
      have hp2r_ch : p₂.reverse.IsChain H.Adj := List.isChain_reverse.mpr (hp2_ch.imp fun _ _ h => h.symm)
      have hLnew_ne : L_new ≠ [] := by simp [L_new, hp1_ne]
      have hLnew_ch : L_new.IsChain H.Adj := by
        refine hp1_ch.append hp2r_ch ?_
        intro a ha b hb
        rw [List.getLast?_eq_some_getLast hp1_ne, Option.mem_def, Option.some.injEq] at ha
        rw [List.head?_eq_some_head hp2r_ne, Option.mem_def, Option.some.injEq] at hb
        subst ha hb
        rw [hp1_lt, List.head_reverse, hp2_lt]
        exact hAdj_y.symm
      have hLnew_cl : H.Adj (L_new.getLast hLnew_ne) (L_new.head hLnew_ne) := by
        rw [show L_new.getLast hLnew_ne = p₂.reverse.getLast hp2r_ne from
            List.getLast_append_of_ne_nil hLnew_ne hp2r_ne,
          List.getLast_reverse, hp2_hd,
          show L_new.head hLnew_ne = p₁.head hp1_ne from List.head_append_of_ne_nil hp1_ne,
          hp1_hd]
        exact hAdj_x.symm
      refine ⟨L_new, ⟨by rw [hLnew_perm.length_eq]; exact hv_len3,
        hLnew_perm.nodup_iff.mpr hv_nd, hLnew_ch, ⟨hLnew_ne, hLnew_cl⟩,
        fun w => hLnew_perm.mem_iff.mpr (hv_cov w)⟩, ?_⟩
      intro u w hMuw
      obtain ⟨j, hj_lt, hj_eq⟩ := hM_in_v u w hMuw
      have hji : j ≠ i := by
        intro h; subst h; exact hnot_M_i (hj_eq ▸ hMuw)
      have hpair_in_Lnew : CyclicContainsPath L_new [v[j], v[j + 1]] := by
        by_cases hlt : j < i
        · have hinf1 : [v[j], v[j + 1]] <:+: p₁ := by
            have h := pair_infix_of_lt p₁ (j := j) (by omega)
            simpa [p₁, List.getElem_take] using h
          exact cyclicContainsPath_of_infix_list (hinf1.trans (List.prefix_append p₁ p₂.reverse).isInfix)
        · have hge : i + 1 ≤ j := by omega
          let j' := j - (i + 1)
          have hj'_lt : j' + 1 < p₂.length := by omega
          have hinf2 : [v[j], v[j + 1]] <:+: p₂ := by
            have h := pair_infix_of_lt p₂ (j := j') hj'_lt
            have e1 : i + 1 + j' = j := by omega
            have e2 : i + 1 + (j' + 1) = j + 1 := by omega
            simpa [p₂, List.getElem_drop, e1, e2] using h
          have hinf2r : [v[j + 1], v[j]] <:+: p₂.reverse := by
            simpa using List.reverse_infix.mpr hinf2
          exact cyclicContainsPath_reverse.mp
            (cyclicContainsPath_of_infix_list (hinf2r.trans (List.suffix_append p₁ p₂.reverse).isInfix))
      rw [Sym2.eq_iff] at hj_eq
      rcases hj_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [h1, h2] using hpair_in_Lnew
      · exact cyclicContainsPath_reverse.mp (by simpa [h1, h2] using hpair_in_Lnew)
    · -- `L` does not use edge `{x, y}`, so `L` is already a Hamilton cycle of `H`!
      rcases hL with ⟨hlen, hnd, hch, ⟨hne, hcl⟩, hcov⟩
      have hch_H : L.IsChain H.Adj := by
        rw [List.isChain_iff_getElem] at hch ⊢
        intro j hj
        have hadj := hch j hj
        rw [addEdge_adj] at hadj
        refine hadj.resolve_right ?_
        rintro ⟨heq, _⟩
        apply hxy_in
        have hinf := pair_infix_of_lt L hj
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact cyclicContainsPath_of_infix_list (by simpa [h1, h2] using hinf)
        · exact cyclicContainsPath_reverse.mp
            (cyclicContainsPath_of_infix_list (by simpa [h1, h2] using hinf))
      have hcl_H : H.Adj (L.getLast hne) (L.head hne) := by
        rw [addEdge_adj] at hcl
        refine hcl.resolve_right ?_
        rintro ⟨heq, _⟩
        apply hxy_in
        have hrot : L.rotate (L.length - 1) = L.getLast hne :: L.dropLast := by
          have hsp : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
          have hdl_len : L.dropLast.length = L.length - 1 := List.length_dropLast
          rw [← hdl_len]
          conv_lhs => arg 1; rw [hsp]
          simpa using List.rotate_append_length_eq L.dropLast [L.getLast hne]
        have hdl_ne : L.dropLast ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        have hdl_hd : L.dropLast.head hdl_ne = L.head hne := by
          cases L with | nil => exact absurd rfl hne | cons a rest =>
            cases rest with | nil => simp at hlen | cons _ _ => simp
        have hpref : [L.getLast hne, L.head hne] <+: L.rotate (L.length - 1) := by
          refine ⟨L.dropLast.tail, ?_⟩
          rw [hrot, ← hdl_hd]
          simp [List.cons_head_tail hdl_ne]
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨L.length - 1, Or.inl (by simpa [h1, h2] using hpref)⟩
        · exact ⟨L.length - 1, Or.inr (by simpa [h1, h2] using hpref)⟩
      exact ⟨L, ⟨hlen, hnd, hch_H, ⟨hne, hcl_H⟩, hcov⟩, hL_M⟩
  · rintro ⟨L, ⟨hlen, hnd, hch, ⟨hne, hcl⟩, hcov⟩, hL_M⟩
    exact ⟨L, ⟨hlen, hnd, hch.imp (fun _ _ h => le_addEdge H x y h),
      ⟨hne, le_addEdge H x y hcl⟩, hcov⟩, hL_M⟩

private lemma unitEndpoints_nodup_props {α : Type*} {units : List (V × V × α)}
    (hnd : (unitEndpoints units).Nodup) :
    units.Nodup ∧
    (∀ u ∈ units, u.1 ≠ u.2.1) ∧
    (∀ u₁ ∈ units, ∀ u₂ ∈ units,
      (u₁.1 = u₂.1 ∨ u₁.1 = u₂.2.1 ∨ u₁.2.1 = u₂.1 ∨ u₁.2.1 = u₂.2.1) → u₁ = u₂) := by
  induction units with
  | nil => exact ⟨List.nodup_nil, by simp, by simp⟩
  | cons u us ih =>
    have hnd' : (u.1 :: u.2.1 :: unitEndpoints us).Nodup := by simpa [unitEndpoints] using hnd
    rw [List.nodup_cons, List.nodup_cons] at hnd'
    rcases hnd' with ⟨hu1_not, hu2_not, hnd_us⟩
    simp only [List.mem_cons, not_or] at hu1_not
    obtain ⟨hus_nd, hus_ne, hus_uniq⟩ := ih hnd_us
    have hmem_ep : ∀ v ∈ us, v.1 ∈ unitEndpoints us ∧ v.2.1 ∈ unitEndpoints us := fun v hv =>
      ⟨List.mem_flatMap.mpr ⟨v, hv, by simp⟩, List.mem_flatMap.mpr ⟨v, hv, by simp⟩⟩
    refine ⟨List.nodup_cons.mpr ⟨fun hu => hu1_not.2 (hmem_ep u hu).1, hus_nd⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hvs
      · exact hu1_not.1
      · exact hus_ne v hvs
    · intro u₁ hu₁ u₂ hu₂ hor
      rcases List.mem_cons.mp hu₁ with rfl | h1s <;> rcases List.mem_cons.mp hu₂ with rfl | h2s
      · rfl
      · exfalso
        obtain ⟨h2a, h2b⟩ := hmem_ep u₂ h2s
        rcases hor with h | h | h | h
        · exact hu1_not.2 (h ▸ h2a)
        · exact hu1_not.2 (h ▸ h2b)
        · exact hu2_not (h ▸ h2a)
        · exact hu2_not (h ▸ h2b)
      · exfalso
        obtain ⟨h1a, h1b⟩ := hmem_ep u₁ h1s
        rcases hor with h | h | h | h
        · exact hu1_not.2 (h ▸ h1a)
        · exact hu2_not (h ▸ h1a)
        · exact hu1_not.2 (h ▸ h1b)
        · exact hu2_not (h ▸ h1b)
      · exact hus_uniq u₁ h1s u₂ h2s hor

private def findUnitMatch [DecidableEq V] {α : Type*} (units : List (V × V × α)) (a b : V) :
    Option (OrientedUnit V α) :=
  units.findSome? fun u =>
    if a = u.1 ∧ b = u.2.1 then some (.ext u.1 u.2.1 u.2.2 false)
    else if a = u.2.1 ∧ b = u.1 then some (.ext u.2.1 u.1 u.2.2 true)
    else none

private lemma findUnitMatch_some [DecidableEq V] {α : Type*}
    {units : List (V × V × α)} {a b : V} {c : OrientedUnit V α}
    (h : findUnitMatch units a b = some c) :
    ∃ u ∈ units, (a = u.1 ∧ b = u.2.1 ∧ c = .ext u.1 u.2.1 u.2.2 false) ∨
      (a = u.2.1 ∧ b = u.1 ∧ c = .ext u.2.1 u.1 u.2.2 true) := by
  induction units with
  | nil => simp [findUnitMatch] at h
  | cons u us ih =>
    simp only [findUnitMatch, List.findSome?_cons] at h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h
      exact ⟨u, by simp, Or.inl ⟨h1.1, h1.2, h.symm⟩⟩
    · simp only [Option.some.injEq] at h
      exact ⟨u, by simp, Or.inr ⟨h2.1, h2.2, h.symm⟩⟩
    · obtain ⟨u', hu', hres⟩ := ih h
      exact ⟨u', List.mem_cons_of_mem u hu', hres⟩

private lemma findUnitMatch_none [DecidableEq V] {α : Type*}
    {units : List (V × V × α)} {a b : V}
    (h : findUnitMatch units a b = none) :
    ∀ u ∈ units, s(a, b) ≠ s(u.1, u.2.1) := by
  simp only [findUnitMatch, List.findSome?_eq_none_iff] at h
  intro u hu heq
  have h' := h u hu
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos ⟨rfl, rfl⟩] at h'
    exact Option.some_ne_none _ h'
  · by_cases h1 : u.2.1 = u.1 ∧ u.1 = u.2.1
    · rw [if_pos h1] at h'
      exact Option.some_ne_none _ h'
    · rw [if_neg h1, if_pos ⟨rfl, rfl⟩] at h'
      exact Option.some_ne_none _ h'

private def groupUnits [DecidableEq V] {α : Type*} (units : List (V × V × α)) :
    List V → List (OrientedUnit V α)
  | [] => []
  | [x] => [.single x]
  | a :: b :: rest =>
    match findUnitMatch units a b with
    | some c => c :: groupUnits units rest
    | none => .single a :: groupUnits units (b :: rest)

private lemma infix_pair_of_ne_head {a x y : V} {tl : List V}
    (h : [x, y] <:+: a :: tl) (hax : a ≠ x) : [x, y] <:+: tl := by
  rcases h with ⟨pre, suf, heq⟩
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    exact absurd heq.1.symm hax
  | cons p pre' =>
    refine ⟨pre', suf, ?_⟩
    have := List.cons.inj (by simpa [List.cons_append] using heq)
    simpa [List.append_assoc] using this.2

private lemma infix_pair_eq_head {a b x y : V} {rest : List V}
    (hnd : (a :: b :: rest).Nodup) (h : [x, y] <:+: a :: b :: rest)
    (hor : a = x ∨ a = y) : s(a, b) = s(x, y) := by
  rcases h with ⟨pre, suf, heq⟩
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl, _⟩
    rfl
  | cons p pre' =>
    exfalso
    have htl : pre' ++ [x, y] ++ suf = b :: rest := by
      have := List.cons.inj (by simpa [List.cons_append] using heq)
      simpa [List.append_assoc] using this.2
    have hnot : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    rw [← htl] at hnot
    apply hnot
    rcases hor with rfl | rfl <;> simp

private lemma groupUnits_spec [DecidableEq V] {α : Type*} {G : SimpleGraph V}
    (units : List (V × V × α)) (hnd_ep : (unitEndpoints units).Nodup) :
    ∀ (n : ℕ) (xs : List V), xs.length ≤ n →
      xs.Nodup →
      xs.IsChain (fun a b => G.Adj a b ∨ ∃ u ∈ units, s(a, b) = s(u.1, u.2.1)) →
      (∀ u ∈ units, (u.1 ∈ xs ∨ u.2.1 ∈ xs) → [u.1, u.2.1] <:+: xs ∨ [u.2.1, u.1] <:+: xs) →
      let C := groupUnits units xs
      xs.length ≤ 2 * C.length ∧
      C.IsChain (fun c₁ c₂ => G.Adj c₁.right c₂.left) ∧
      (∀ hxs : xs ≠ [], ∃ hC : C ≠ [],
        (C.head hC).left = xs.head hxs ∧ (C.getLast hC).right = xs.getLast hxs) ∧
      (C.filterMap OrientedUnit.unorientExt).Nodup ∧
      (∀ u, u ∈ C.filterMap OrientedUnit.unorientExt ↔ u ∈ units ∧ u.1 ∈ xs) ∧
      (C.filterMap OrientedUnit.getSingle).Nodup ∧
      (∀ x, x ∈ C.filterMap OrientedUnit.getSingle ↔ x ∈ xs ∧ x ∉ unitEndpoints units) := by
  obtain ⟨_, hunits_ne, hunits_uniq⟩ := unitEndpoints_nodup_props hnd_ep
  intro n
  induction n with
  | zero =>
    intro xs hlen _ _ _
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs
    refine ⟨by simp [groupUnits], by simp [groupUnits],
      fun h => absurd rfl h, by simp [groupUnits], by simp [groupUnits],
      by simp [groupUnits], by simp [groupUnits]⟩
  | succ n ih =>
    intro xs hlen hxs_nd hxs_ch hxs_safe
    cases xs with
    | nil =>
      refine ⟨by simp [groupUnits], by simp [groupUnits],
        fun h => absurd rfl h, by simp [groupUnits], by simp [groupUnits],
        by simp [groupUnits], by simp [groupUnits]⟩
    | cons a tl =>
      cases tl with
      | nil =>
        have ha_not_ep : a ∉ unitEndpoints units := by
          intro hm
          rcases List.mem_flatMap.mp hm with ⟨u, hu, hua⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hua
          have hinf := hxs_safe u hu (by rcases hua with rfl | rfl <;> simp)
          rcases hinf with h1 | h2
          · have := h1.length_le; simp at this
          · have := h2.length_le; simp at this
        refine ⟨by simp [groupUnits], by simp [groupUnits],
          fun _ => ⟨by simp [groupUnits], rfl, rfl⟩,
          by simp [groupUnits, List.filterMap_cons, OrientedUnit.unorientExt],
          fun u => by
            simp only [groupUnits, List.filterMap_cons, OrientedUnit.unorientExt,
              List.filterMap_nil, List.not_mem_nil, false_iff, not_and]
            intro hu hmem
            simp only [List.mem_singleton] at hmem
            exact ha_not_ep (hmem ▸ List.mem_flatMap.mpr ⟨u, hu, by simp⟩),
          by simp [groupUnits, OrientedUnit.getSingle],
          fun x => by
            simp only [groupUnits, List.filterMap_cons, OrientedUnit.getSingle,
              List.filterMap_nil, List.mem_singleton]
            exact ⟨fun h => ⟨h, h ▸ ha_not_ep⟩, fun h => h.1⟩⟩
      | cons b rest =>
        cases hfind : findUnitMatch units a b with
        | some c =>
          obtain ⟨u₀, hu₀, hmatch⟩ := findUnitMatch_some hfind
          have hc_props : c.left = a ∧ c.right = b ∧ c.unorientExt = some u₀ ∧
              c.getSingle = none ∧ s(a, b) = s(u₀.1, u₀.2.1) := by
            rcases hmatch with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, Sym2.eq_swap⟩
          rcases hc_props with ⟨hcl, hcr, hc_ext, hc_sing, hab_u0⟩
          have hab_mem_ep : a ∈ unitEndpoints units ∧ b ∈ unitEndpoints units := by
            have h1 : u₀.1 ∈ unitEndpoints units := List.mem_flatMap.mpr ⟨u₀, hu₀, by simp⟩
            have h2 : u₀.2.1 ∈ unitEndpoints units := List.mem_flatMap.mpr ⟨u₀, hu₀, by simp⟩
            rw [Sym2.eq_iff] at hab_u0
            rcases hab_u0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨h1, h2⟩
            · exact ⟨h2, h1⟩
          have hnd_a : a ∉ b :: rest := (List.nodup_cons.mp hxs_nd).1
          have hnd_b : b ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hxs_nd).2).1
          have hnd_rest : rest.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hxs_nd).2).2
          have hu0_not_rest : u₀.1 ∉ rest ∧ u₀.2.1 ∉ rest := by
            have ha_nr : a ∉ rest := fun h => hnd_a (List.mem_cons_of_mem b h)
            rw [Sym2.eq_iff] at hab_u0
            rcases hab_u0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨ha_nr, hnd_b⟩
            · exact ⟨hnd_b, ha_nr⟩
          have hrest_safe : ∀ u ∈ units, (u.1 ∈ rest ∨ u.2.1 ∈ rest) →
              [u.1, u.2.1] <:+: rest ∨ [u.2.1, u.1] <:+: rest := by
            intro u hu hor
            have hne_u0 : u ≠ u₀ := by
              intro h; subst h; rcases hor with h1 | h2
              · exact hu0_not_rest.1 h1
              · exact hu0_not_rest.2 h2
            have ha_ne : a ≠ u.1 ∧ a ≠ u.2.1 := by
              rw [Sym2.eq_iff] at hab_u0
              constructor <;> intro h <;> apply hne_u0 <;>
                refine hunits_uniq u hu u₀ hu₀ ?_ <;>
                rcases hab_u0 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> simp [← h, e1]
            have hb_ne : b ≠ u.1 ∧ b ≠ u.2.1 := by
              rw [Sym2.eq_iff] at hab_u0
              constructor <;> intro h <;> apply hne_u0 <;>
                refine hunits_uniq u hu u₀ hu₀ ?_ <;>
                rcases hab_u0 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> simp [← h, e2]
            have hinf := hxs_safe u hu (hor.imp (fun h => by simp [h]) (fun h => by simp [h]))
            rcases hinf with h1 | h2
            · left; exact infix_pair_of_ne_head (infix_pair_of_ne_head h1 ha_ne.1) hb_ne.1
            · right; exact infix_pair_of_ne_head (infix_pair_of_ne_head h2 ha_ne.2) hb_ne.2
          have hC_eq : groupUnits units (a :: b :: rest) = c :: groupUnits units rest := by
            simp [groupUnits, hfind]
          obtain ⟨ih_len, ih_ch, ih_ends, ih_ext_nd, ih_ext_mem, ih_sing_nd, ih_sing_mem⟩ :=
            ih rest (by simp at hlen; omega) hnd_rest hxs_ch.tail.tail hrest_safe
          dsimp only at ih_len ih_ch ih_ends ih_ext_nd ih_ext_mem ih_sing_nd ih_sing_mem ⊢
          rw [hC_eq]
          refine ⟨by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · cases hrest_eq : rest with
            | nil => simp [groupUnits]
            | cons r rest' =>
              have hr_ne : rest ≠ [] := by simp [hrest_eq]
              obtain ⟨hCr_ne, hCr_hd, _⟩ := ih_ends hr_ne
              have hbr_or : G.Adj b r ∨ ∃ u ∈ units, s(b, r) = s(u.1, u.2.1) := by
                have htl := hxs_ch.tail
                rw [hrest_eq] at htl
                simp only [List.tail_cons, List.isChain_cons_cons] at htl
                exact htl.1
              have hbr_adj : G.Adj b r := by
                refine hbr_or.resolve_right ?_
                rintro ⟨u, hu, heq⟩
                have hu_eq : u = u₀ := by
                  refine hunits_uniq u hu u₀ hu₀ ?_
                  rw [Sym2.eq_iff] at heq hab_u0
                  rcases heq with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
                    rcases hab_u0 with ⟨_, f2⟩ | ⟨_, f2⟩ <;>
                    simp [← e1, f2]
                subst hu_eq
                rw [← hab_u0, Sym2.eq_iff] at heq
                rcases heq with ⟨hba, _⟩ | ⟨_, hra⟩
                · exact hnd_a (hba ▸ List.mem_cons_self)
                · exact hnd_a (hra ▸ List.mem_cons_of_mem b (by simp [hrest_eq]))
              rw [← hrest_eq, ← List.cons_head_tail hCr_ne, List.isChain_cons_cons]
              refine ⟨?_, by rw [List.cons_head_tail hCr_ne]; exact ih_ch⟩
              rw [hcr, hCr_hd]
              simpa [hrest_eq] using hbr_adj
          · intro _
            refine ⟨List.cons_ne_nil c _, by simp [hcl], ?_⟩
            by_cases hrest_nil : rest = []
            · subst hrest_nil; simp [groupUnits, hcr]
            · obtain ⟨hCr_ne, _, hCr_lt⟩ := ih_ends hrest_nil
              rw [List.getLast_cons hCr_ne, hCr_lt]
              simp [List.getLast_cons hrest_nil]
          · rw [List.filterMap_cons, hc_ext]
            refine List.nodup_cons.mpr ⟨?_, ih_ext_nd⟩
            rw [ih_ext_mem]
            exact fun h => hu0_not_rest.1 h.2
          · intro u
            rw [List.filterMap_cons, hc_ext, List.mem_cons, ih_ext_mem]
            constructor
            · rintro (rfl | ⟨hu, hur⟩)
              · refine ⟨hu₀, ?_⟩
                rw [Sym2.eq_iff] at hab_u0
                rcases hab_u0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]
              · exact ⟨hu, by simp [hur]⟩
            · rintro ⟨hu, hmem⟩
              simp only [List.mem_cons] at hmem
              rcases hmem with h1 | h2 | h3
              · left
                refine hunits_uniq u hu u₀ hu₀ ?_
                rw [Sym2.eq_iff] at hab_u0
                rcases hab_u0 with ⟨e1, _⟩ | ⟨e1, _⟩ <;> simp [h1, e1]
              · left
                refine hunits_uniq u hu u₀ hu₀ ?_
                rw [Sym2.eq_iff] at hab_u0
                rcases hab_u0 with ⟨_, e2⟩ | ⟨_, e2⟩ <;> simp [h2, e2]
              · right; exact ⟨hu, h3⟩
          · rw [List.filterMap_cons, hc_sing]; exact ih_sing_nd
          · intro x
            rw [List.filterMap_cons, hc_sing, ih_sing_mem]
            constructor
            · rintro ⟨hxr, hxep⟩; exact ⟨by simp [hxr], hxep⟩
            · rintro ⟨hxm, hxep⟩
              simp only [List.mem_cons] at hxm
              rcases hxm with rfl | rfl | hxr
              · exact absurd hab_mem_ep.1 hxep
              · exact absurd hab_mem_ep.2 hxep
              · exact ⟨hxr, hxep⟩
        | none =>
          have ha_not_ep : a ∉ unitEndpoints units := by
            intro hm
            rcases List.mem_flatMap.mp hm with ⟨u, hu, hua⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hua
            have hinf := hxs_safe u hu (by rcases hua with rfl | rfl <;> simp)
            have heq : s(a, b) = s(u.1, u.2.1) := by
              rcases hinf with h1 | h2
              · exact infix_pair_eq_head hxs_nd h1 hua
              · exact (infix_pair_eq_head hxs_nd h2 hua.symm).trans Sym2.eq_swap
            exact findUnitMatch_none hfind u hu heq
          have hnd_a : a ∉ b :: rest := (List.nodup_cons.mp hxs_nd).1
          have hnd_tl : (b :: rest).Nodup := (List.nodup_cons.mp hxs_nd).2
          have htl_safe : ∀ u ∈ units, (u.1 ∈ b :: rest ∨ u.2.1 ∈ b :: rest) →
              [u.1, u.2.1] <:+: b :: rest ∨ [u.2.1, u.1] <:+: b :: rest := by
            intro u hu hor
            have ha_ne1 : a ≠ u.1 := fun h => ha_not_ep (h ▸ List.mem_flatMap.mpr ⟨u, hu, by simp⟩)
            have ha_ne2 : a ≠ u.2.1 := fun h => ha_not_ep (h ▸ List.mem_flatMap.mpr ⟨u, hu, by simp⟩)
            have hinf := hxs_safe u hu (hor.imp (fun h => by simp [h]) (fun h => by simp [h]))
            rcases hinf with h1 | h2
            · left; exact infix_pair_of_ne_head h1 ha_ne1
            · right; exact infix_pair_of_ne_head h2 ha_ne2
          have hC_eq : groupUnits units (a :: b :: rest) = .single a :: groupUnits units (b :: rest) := by
            simp [groupUnits, hfind]
          obtain ⟨ih_len, ih_ch, ih_ends, ih_ext_nd, ih_ext_mem, ih_sing_nd, ih_sing_mem⟩ :=
            ih (b :: rest) (by simp at hlen ⊢; omega) hnd_tl hxs_ch.tail htl_safe
          dsimp only at ih_len ih_ch ih_ends ih_ext_nd ih_ext_mem ih_sing_nd ih_sing_mem ⊢
          obtain ⟨hCr_ne, hCr_hd, hCr_lt⟩ := ih_ends (List.cons_ne_nil b rest)
          have hab_adj : G.Adj a b :=
            (List.isChain_cons_cons.mp hxs_ch).1.resolve_right fun ⟨u, hu, heq⟩ =>
              findUnitMatch_none hfind u hu heq
          rw [hC_eq]
          refine ⟨by simp at ih_len ⊢; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← List.cons_head_tail hCr_ne, List.isChain_cons_cons]
            refine ⟨?_, by rw [List.cons_head_tail hCr_ne]; exact ih_ch⟩
            rw [OrientedUnit.right, hCr_hd]; exact hab_adj
          · intro _
            refine ⟨List.cons_ne_nil _ _, rfl, ?_⟩
            rw [List.getLast_cons hCr_ne, hCr_lt]
            simp
          · rw [List.filterMap_cons, OrientedUnit.unorientExt]; exact ih_ext_nd
          · intro u
            rw [List.filterMap_cons, OrientedUnit.unorientExt, ih_ext_mem]
            constructor
            · rintro ⟨hu, hmem⟩; exact ⟨hu, List.mem_cons_of_mem a hmem⟩
            · rintro ⟨hu, hmem⟩
              rcases List.mem_cons.mp hmem with rfl | htl
              · exact absurd (List.mem_flatMap.mpr ⟨u, hu, by simp⟩) ha_not_ep
              · exact ⟨hu, htl⟩
          · rw [List.filterMap_cons, OrientedUnit.getSingle]
            refine List.nodup_cons.mpr ⟨?_, ih_sing_nd⟩
            rw [ih_sing_mem]
            exact fun h => hnd_a h.1
          · intro x
            rw [List.filterMap_cons, OrientedUnit.getSingle, List.mem_cons, ih_sing_mem]
            constructor
            · rintro (rfl | ⟨hxtl, hxep⟩)
              · exact ⟨List.mem_cons_self, ha_not_ep⟩
              · exact ⟨List.mem_cons_of_mem a hxtl, hxep⟩
            · rintro ⟨hxm, hxep⟩
              rcases List.mem_cons.mp hxm with rfl | hxtl
              · left; rfl
              · right; exact ⟨hxtl, hxep⟩

/-- **Abstract single-core density absorber:**
If `P_set` (`|P_set| ≥ 3`) satisfies `2 * d_{P_set}(v) ≥ |P_set| + |units|` for every `v ∈ P_set`,
then `G` absorbs `units` across `P_set` via a valid cyclic unit absorption `ValidCoreAbsorption`. -/
theorem density_core_absorption_abstract [Fintype V] [DecidableEq V] {α : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {P_set : Finset V}
    (hP_card : 3 ≤ P_set.card)
    (units : List (V × V × α)) (hunits : ValidCoreUnits P_set units)
    (hdeg : ∀ v ∈ P_set, P_set.card + units.length ≤ 2 * (P_set.filter (G.Adj v)).card) :
    ∃ C : List (OrientedUnit V α), ValidCoreAbsorption G P_set units C := by
  obtain ⟨hunits_nd, hunits_ne_ep, hunits_uniq⟩ := unitEndpoints_nodup_props hunits.1
  let W := {v : V // v ∈ P_set}
  have hW_card : Fintype.card W = P_set.card := Fintype.card_coe P_set
  have hW3 : 3 ≤ Fintype.card W := by omega
  let epW : ∀ u ∈ units, W × W := fun u hu =>
    (⟨u.1, hunits.2 u.1 (List.mem_flatMap.mpr ⟨u, hu, by simp⟩)⟩,
     ⟨u.2.1, hunits.2 u.2.1 (List.mem_flatMap.mpr ⟨u, hu, by simp⟩)⟩)
  let M_list : List (Sym2 W) := units.attach.map (fun ⟨u, hu⟩ => s((epW u hu).1, (epW u hu).2))
  let M : Finset (Sym2 W) := M_list.toFinset
  have hM_card : M.card ≤ units.length :=
    (List.toFinset_card_le M_list).trans (by simp [M_list])
  have hM_mem : ∀ a b : W, s(a, b) ∈ M ↔ ∃ u ∈ units, s(a.1, b.1) = s(u.1, u.2.1) := by
    intro a b
    simp only [M, List.mem_toFinset, M_list, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨u, hu, heq⟩
      refine ⟨u, hu, ?_⟩
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨congrArg Subtype.val h1.symm, congrArg Subtype.val h2.symm⟩
      · right; exact ⟨congrArg Subtype.val h2.symm, congrArg Subtype.val h1.symm⟩
    · rintro ⟨u, hu, heq⟩
      refine ⟨u, hu, ?_⟩
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
      · right; exact ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
  let H₀ : SimpleGraph W := G.induce (P_set : Set V) ⊔ SimpleGraph.fromEdgeSet (M : Set (Sym2 W))
  have hH₀_adj : ∀ a b : W, H₀.Adj a b ↔ G.Adj a.1 b.1 ∨ ∃ u ∈ units, s(a.1, b.1) = s(u.1, u.2.1) := by
    intro a b
    simp only [H₀, SimpleGraph.sup_adj, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj,
      Finset.mem_coe, hM_mem]
    constructor
    · rintro (h | ⟨⟨u, hu, heq⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, heq⟩
    · rintro (h | ⟨u, hu, heq⟩)
      · exact Or.inl h
      · right
        refine ⟨⟨u, hu, heq⟩, ?_⟩
        intro hab
        have hne := hunits_ne_ep u hu
        rw [hab, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)
  have hM_in_H₀ : ∀ a b : W, s(a, b) ∈ M → H₀.Adj a b := fun a b hm =>
    (hH₀_adj a b).mpr (Or.inr ((hM_mem a b).mp hm))
  -- Build a Hamilton cycle `L_W` of `H₀` containing every edge of `M` via Bondy–Chvátal closure.
  have hH0_ham : ∃ L_W : List W, IsHamiltonCycleList H₀ L_W ∧
      ∀ a b : W, s(a, b) ∈ M → CyclicContainsPath L_W [a, b] := by
    classical
    let nonDiag : Finset (Sym2 W) := Finset.univ.filter (fun e => ¬ e.IsDiag)
    have hdeg_H0 : ∀ x : W, Fintype.card W + M.card ≤ 2 * H₀.degree x := by
      intro x
      have hle : (P_set.filter (G.Adj x.1)).card ≤ H₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ P_set then ⟨v, hv⟩ else x) ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvP, hadj⟩
          simp only [hvP, ↓reduceDIte]
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hH₀_adj]
          exact Or.inl hadj
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : v₁ ∈ P_set := (Finset.mem_filter.mp hv₁).1
          have h2 : v₂ ∈ P_set := (Finset.mem_filter.mp hv₂).1
          simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      have hd := hdeg x.1 x.2
      omega
    have hind : ∀ (k : ℕ) (H : SimpleGraph W),
        H₀ ≤ H → (nonDiag \ H.edgeFinset).card ≤ k →
        ∃ L : List W, IsHamiltonCycleList H L ∧
          ∀ a b : W, s(a, b) ∈ M → CyclicContainsPath L [a, b] := by
      intro k
      induction k with
      | zero =>
        intro H hle hk0
        have hcomp : ∀ x y : W, x ≠ y → H.Adj x y := by
          intro x y hxy
          by_contra hnot
          have hmem : s(x, y) ∈ nonDiag \ H.edgeFinset := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simpa [Sym2.mk_isDiag_iff] using hxy
            · simp [SimpleGraph.mem_edgeFinset, hnot]
          have hpos : 0 < (nonDiag \ H.edgeFinset).card := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        let L_ext : List W := units.attach.flatMap (fun ⟨u, hu⟩ => [(epW u hu).1, (epW u hu).2])
        let L_sing : List W := (Finset.univ \ L_ext.toFinset).toList
        let L : List W := L_ext ++ L_sing
        have hLext_map : L_ext.map Subtype.val = unitEndpoints units := by
          have hval : units.attach.map Subtype.val = units := by
            apply List.ext_getElem <;> simp
          simp only [L_ext, List.map_flatMap, List.map_cons, List.map_nil, epW]
          exact (List.flatMap_map (f := Subtype.val) (g := fun u : V × V × α => [u.1, u.2.1])
            (l := units.attach)).symm.trans (by rw [hval]; rfl)
        have hLext_nd : L_ext.Nodup := List.Nodup.of_map Subtype.val (hLext_map ▸ hunits.1)
        have hL_nd : L.Nodup := by
          refine List.nodup_append.mpr ⟨hLext_nd, Finset.nodup_toList _, ?_⟩
          intro x hx y hy hxy
          subst hxy
          rw [Finset.mem_toList, Finset.mem_sdiff] at hy
          exact hy.2 (List.mem_toFinset.mpr hx)
        have hL_cov : ∀ w : W, w ∈ L := by
          intro w
          by_cases hw : w ∈ L_ext
          · exact List.mem_append_left _ hw
          · exact List.mem_append_right _ (Finset.mem_toList.mpr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simpa using hw⟩))
        have hL_len : 3 ≤ L.length := by
          have h1 : L.toFinset = Finset.univ := by ext w; simp [hL_cov w]
          rw [← List.toFinset_card_of_nodup hL_nd, h1, Finset.card_univ]
          exact hW3
        have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hL_ch : L.IsChain H.Adj := by
          rw [List.isChain_iff_getElem]
          intro j hj
          refine hcomp _ _ ?_
          intro heq
          have := (List.Nodup.getElem_inj_iff hL_nd).mp heq
          omega
        have hL_cl : H.Adj (L.getLast hL_ne) (L.head hL_ne) := by
          refine hcomp _ _ ?_
          rw [List.getLast_eq_getElem, List.head_eq_getElem]
          intro heq
          have := (List.Nodup.getElem_inj_iff hL_nd).mp heq
          omega
        refine ⟨L, ⟨hL_len, hL_nd, hL_ch, ⟨hL_ne, hL_cl⟩, hL_cov⟩, ?_⟩
        intro a b hMab
        rcases (hM_mem a b).mp hMab with ⟨u, hu, heq⟩
        have hinf_ext : [(epW u hu).1, (epW u hu).2] <:+: L_ext := by
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem (List.mem_attach units ⟨u, hu⟩)
          refine ⟨pre.flatMap (fun ⟨u', hu'⟩ => [(epW u' hu').1, (epW u' hu').2]),
            suf.flatMap (fun ⟨u', hu'⟩ => [(epW u' hu').1, (epW u' hu').2]), ?_⟩
          have : L_ext = (pre ++ ⟨u, hu⟩ :: suf).flatMap (fun ⟨u', hu'⟩ => [(epW u' hu').1, (epW u' hu').2]) := by
            simp only [L_ext, ← hsp]
          simp [this, List.flatMap_append, List.append_assoc]
        have hinf : [(epW u hu).1, (epW u hu).2] <:+: L :=
          hinf_ext.trans (List.prefix_append L_ext L_sing).isInfix
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ea : a = (epW u hu).1 := Subtype.ext h1
          have eb : b = (epW u hu).2 := Subtype.ext h2
          exact cyclicContainsPath_of_infix_list (by simpa [ea, eb] using hinf)
        · have ea : a = (epW u hu).2 := Subtype.ext h1
          have eb : b = (epW u hu).1 := Subtype.ext h2
          exact cyclicContainsPath_reverse.mp
            (cyclicContainsPath_of_infix_list (by simpa [ea, eb] using hinf))
      | succ k ihk =>
        intro H hle hk
        by_cases hcomp : ∀ x y : W, x ≠ y → H.Adj x y
        · have h0 : (nonDiag \ H.edgeFinset).card ≤ k := by
            have hempty : nonDiag \ H.edgeFinset = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro e he
              rcases Finset.mem_sdiff.mp he with ⟨hnd_e, hnot_e⟩
              refine Sym2.ind (fun x y => ?_) e hnd_e hnot_e
              intro hnd_xy hnot_xy
              have hxy : x ≠ y := by
                have := (Finset.mem_filter.mp hnd_xy).2
                simpa [Sym2.mk_isDiag_iff] using this
              exact hnot_xy (by simp [SimpleGraph.mem_edgeFinset, hcomp x y hxy])
            simp [hempty]
          exact ihk H hle h0
        · push Not at hcomp
          obtain ⟨x, y, hxy, hnot⟩ := hcomp
          let H' := addEdge H x y
          have hle' : H₀ ≤ H' := hle.trans (le_addEdge H x y)
          have hssub : nonDiag \ H'.edgeFinset ⊂ nonDiag \ H.edgeFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨s(x, y), ?_, ?_⟩
              · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simpa [Sym2.mk_isDiag_iff] using hxy
                · simp [SimpleGraph.mem_edgeFinset, hnot]
              · intro hm
                have h2 := (Finset.mem_sdiff.mp hm).2
                apply h2
                rw [SimpleGraph.mem_edgeFinset]
                exact (addEdge_adj (G := H)).mpr (Or.inr ⟨rfl, hxy⟩)
            · intro e he
              rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
              refine Finset.mem_sdiff.mpr ⟨he1, fun h => he2 ?_⟩
              rw [SimpleGraph.mem_edgeFinset] at h ⊢
              exact (SimpleGraph.edgeSet_mono (le_addEdge H x y)) h
          have hk' : (nonDiag \ H'.edgeFinset).card ≤ k := by
            have := Finset.card_lt_card hssub; omega
          have hH'_ham := ihk H' hle' hk'
          have hdeg_le : ∀ z : W, H₀.degree z ≤ H.degree z := by
            intro z
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw => ?_
            rw [SimpleGraph.mem_neighborFinset] at hw ⊢
            exact hle hw
          have hdeg_xy : Fintype.card W + M.card ≤ H.degree x + H.degree y := by
            have h1 := hdeg_H0 x
            have h2 := hdeg_H0 y
            have h3 := hdeg_le x
            have h4 := hdeg_le y
            omega
          exact (closure_preserving_matching H hW3 M (fun a b hm => hle (hM_in_H₀ a b hm))
            hxy hnot hdeg_xy).mp hH'_ham
    exact hind _ H₀ le_rfl le_rfl
  obtain ⟨L_W, hLW_ham, hLW_M⟩ := hH0_ham
  -- Case split on whether `units = []` or `units ≠ []`.
  by_cases hunits_nil : units = []
  · subst hunits_nil
    rcases hLW_ham with ⟨hLW_len, hLW_nd, hLW_ch, ⟨hLW_ne, hLW_cl⟩, hLW_cov⟩
    let L := L_W.map Subtype.val
    let C : List (OrientedUnit V α) := L.map OrientedUnit.single
    have hLW_adj_G : ∀ a b : W, H₀.Adj a b → G.Adj a.1 b.1 := fun a b h =>
      ((hH₀_adj a b).mp h).resolve_right (by simp)
    have hL_nd : L.Nodup := hLW_nd.map Subtype.val_injective
    have hL_ch : L.IsChain G.Adj := by
      rw [List.isChain_iff_getElem] at hLW_ch ⊢
      intro j hj
      simp only [L, List.length_map] at hj
      simpa [L] using hLW_adj_G _ _ (hLW_ch j hj)
    have hL_ne : L ≠ [] := by
      simp only [L, ne_eq, List.map_eq_nil_iff]
      exact hLW_ne
    have hL_cl : G.Adj (L.getLast hL_ne) (L.head hL_ne) := by
      have h1 : L.getLast hL_ne = (L_W.getLast hLW_ne).1 := List.getLast_map hL_ne
      have h2 : L.head hL_ne = (L_W.head hLW_ne).1 := List.head_map hL_ne
      rw [h1, h2]; exact hLW_adj_G _ _ hLW_cl
    refine ⟨C, by simp [C, L]; omega, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [C, hL_ne], ?_, ?_⟩
      · rw [List.isChain_iff_getElem] at hL_ch ⊢
        intro j hj
        simp only [C, List.length_map] at hj
        simpa [C, OrientedUnit.right, OrientedUnit.left] using hL_ch j hj
      · have h1 : C.getLast (by simp [C, hL_ne]) = .single (L.getLast hL_ne) := by
          simp [C, List.getLast_map]
        have h2 : C.head (by simp [C, hL_ne]) = .single (L.head hL_ne) := by
          simp [C, List.head_map]
        rw [h1, h2]; exact hL_cl
    · have : C.filterMap OrientedUnit.unorientExt = [] := by
        simp [C, List.filterMap_map, Function.comp_def, OrientedUnit.unorientExt]
      rw [this]
    · have hgs : C.filterMap OrientedUnit.getSingle = L := by
        simp [C, List.filterMap_map, Function.comp_def, OrientedUnit.getSingle]
      rw [hgs]; exact hL_nd
    · have hgs : C.filterMap OrientedUnit.getSingle = L := by
        simp [C, List.filterMap_map, Function.comp_def, OrientedUnit.getSingle]
      rw [hgs]
      ext x
      simp only [List.mem_toFinset, L, List.mem_map, unitEndpoints, List.flatMap_nil,
        List.toFinset_nil, Finset.sdiff_empty]
      exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hx => ⟨⟨x, hx⟩, hLW_cov ⟨x, hx⟩, rfl⟩⟩
  · -- `units ≠ []`: rotate `L_W` so the first unit's endpoints are at indices 0 and 1.
    let u₀ := units.head hunits_nil
    have hu₀ : u₀ ∈ units := List.head_mem hunits_nil
    have hM_u0 : s((epW u₀ hu₀).1, (epW u₀ hu₀).2) ∈ M :=
      (hM_mem _ _).mpr ⟨u₀, hu₀, rfl⟩
    rcases hLW_M _ _ hM_u0 with ⟨k, hpref_k⟩
    let L_W' := L_W.rotate k
    have hLW'_ham : IsHamiltonCycleList H₀ L_W' := isHamiltonCycleList_rotate hLW_ham k
    have hLW'_M : ∀ a b : W, s(a, b) ∈ M → CyclicContainsPath L_W' [a, b] :=
      fun a b hm => (cyclicContainsPath_rotate k).mpr (hLW_M a b hm)
    rcases hLW'_ham with ⟨hLW'_len, hLW'_nd, hLW'_ch, ⟨hLW'_ne, hLW'_cl⟩, hLW'_cov⟩
    let L' : List V := L_W'.map Subtype.val
    have hL'_len : 3 ≤ L'.length := by simp [L', hLW'_len]
    have hL'_ne : L' ≠ [] := by
      simp only [L', ne_eq, List.map_eq_nil_iff]
      exact hLW'_ne
    have hL'_nd : L'.Nodup := hLW'_nd.map Subtype.val_injective
    have hL'_mem : ∀ x : V, x ∈ L' ↔ x ∈ P_set := fun x => by
      simp only [L', List.mem_map]
      exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hx => ⟨⟨x, hx⟩, hLW'_cov ⟨x, hx⟩, rfl⟩⟩
    have hL'_01 : s(L'[0]'(by omega), L'[1]'(by omega)) = s(u₀.1, u₀.2.1) := by
      rcases hpref_k with ⟨suf, hsuf⟩ | ⟨suf, hsuf⟩
      · have heq : L_W' = (epW u₀ hu₀).1 :: (epW u₀ hu₀).2 :: suf := hsuf.symm
        simp [L', heq, epW]
      · have heq : L_W' = (epW u₀ hu₀).2 :: (epW u₀ hu₀).1 :: suf := by simpa using hsuf.symm
        simp [L', heq, epW, Sym2.eq_swap]
    have hL'_wrap_not_M : ∀ u ∈ units, s(L'.getLast hL'_ne, L'.head hL'_ne) ≠ s(u.1, u.2.1) := by
      intro u hu heq
      have hhd_eq : L'.head hL'_ne = L'[0]'(by omega) := List.head_eq_getElem hL'_ne
      have hlt_eq : L'.getLast hL'_ne = L'[L'.length - 1]'(by omega) := List.getLast_eq_getElem hL'_ne
      rw [hhd_eq, hlt_eq] at heq
      have hu_eq : u = u₀ := by
        refine hunits_uniq u hu u₀ hu₀ ?_
        rw [Sym2.eq_iff] at heq hL'_01
        rcases heq with ⟨_, e2⟩ | ⟨_, e2⟩ <;> rcases hL'_01 with ⟨f1, _⟩ | ⟨f1, _⟩ <;>
          simp [← e2, f1]
      subst hu_eq
      rw [← hL'_01, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := (List.Nodup.getElem_inj_iff hL'_nd).mp h1; omega
      · have := (List.Nodup.getElem_inj_iff hL'_nd).mp h1; omega
    have hL'_wrap_G : G.Adj (L'.getLast hL'_ne) (L'.head hL'_ne) := by
      have h1 : L'.getLast hL'_ne = (L_W'.getLast hLW'_ne).1 := List.getLast_map hL'_ne
      have h2 : L'.head hL'_ne = (L_W'.head hLW'_ne).1 := List.head_map hL'_ne
      rw [h1, h2]
      refine ((hH₀_adj _ _).mp hLW'_cl).resolve_right ?_
      rintro ⟨u, hu, heq⟩
      exact hL'_wrap_not_M u hu (by rw [h1, h2]; exact heq)
    have hL'_ch : L'.IsChain (fun a b => G.Adj a b ∨ ∃ u ∈ units, s(a, b) = s(u.1, u.2.1)) := by
      rw [List.isChain_iff_getElem] at hLW'_ch ⊢
      intro j hj
      simp only [L', List.length_map] at hj
      simpa [L'] using (hH₀_adj _ _).mp (hLW'_ch j hj)
    have hL'_safe : ∀ u ∈ units, (u.1 ∈ L' ∨ u.2.1 ∈ L') →
        [u.1, u.2.1] <:+: L' ∨ [u.2.1, u.1] <:+: L' := by
      intro u hu _
      have hMu : s((epW u hu).1, (epW u hu).2) ∈ M := (hM_mem _ _).mpr ⟨u, hu, rfl⟩
      rcases hLW'_M _ _ hMu with ⟨m, hpref | hpref⟩
      · let r := m % L_W'.length
        have hr_lt : r < L_W'.length := Nat.mod_lt m (by omega)
        have hrot_eq : L_W'.rotate m = L_W'.rotate r := (List.rotate_mod L_W' m).symm
        rw [hrot_eq] at hpref
        have hget0 : (L_W'.rotate r)[0]'(by simp; omega) = (epW u hu).1 := by
          rcases hpref with ⟨suf, hsuf⟩
          have := congrArg (fun l => l[0]?) hsuf
          simpa [List.getElem?_eq_getElem (show 0 < (L_W'.rotate r).length by simp; omega)] using this.symm
        have hget1 : (L_W'.rotate r)[1]'(by simp; omega) = (epW u hu).2 := by
          rcases hpref with ⟨suf, hsuf⟩
          have := congrArg (fun l => l[1]?) hsuf
          simpa [List.getElem?_eq_getElem (show 1 < (L_W'.rotate r).length by simp; omega)] using this.symm
        have h0' : L_W'[r]'hr_lt = (epW u hu).1 := by
          simpa [List.getElem_rotate, Nat.mod_eq_of_lt hr_lt] using hget0
        have h1' : L_W'[(r + 1) % L_W'.length]'(Nat.mod_lt _ (by omega)) = (epW u hu).2 := by
          simpa [List.getElem_rotate, Nat.add_comm] using hget1
        by_cases hr1 : r + 1 < L_W'.length
        · left
          simp only [Nat.mod_eq_of_lt hr1] at h1'
          have hinf := pair_infix_of_lt L' (j := r) (by simp [L']; omega)
          have e0 : L'[r]'(by simp [L']; omega) = u.1 := by
            simp only [L', List.getElem_map, h0', epW]
          have e1 : L'[r + 1]'(by simp [L']; omega) = u.2.1 := by
            simp only [L', List.getElem_map, h1', epW]
          simpa [e0, e1] using hinf
        · exfalso
          have hr_last : r = L_W'.length - 1 := by omega
          have hmod0 : (r + 1) % L_W'.length = 0 := by
            rw [show r + 1 = L_W'.length by omega, Nat.mod_self]
          have e_lt : L'.getLast hL'_ne = u.1 := by
            rw [List.getLast_eq_getElem]; simp only [L', List.length_map, List.getElem_map]
            simpa [hr_last, epW] using congrArg Subtype.val h0'
          have e_hd : L'.head hL'_ne = u.2.1 := by
            rw [List.head_eq_getElem]; simp only [L', List.getElem_map]
            simpa [hmod0, epW] using congrArg Subtype.val h1'
          exact hL'_wrap_not_M u hu (by rw [e_lt, e_hd])
      · let r := m % L_W'.length
        have hr_lt : r < L_W'.length := Nat.mod_lt m (by omega)
        have hrot_eq : L_W'.rotate m = L_W'.rotate r := (List.rotate_mod L_W' m).symm
        rw [hrot_eq] at hpref
        have hget0 : (L_W'.rotate r)[0]'(by simp; omega) = (epW u hu).2 := by
          rcases hpref with ⟨suf, hsuf⟩
          have := congrArg (fun l => l[0]?) hsuf
          simpa [List.getElem?_eq_getElem (show 0 < (L_W'.rotate r).length by simp; omega)] using this.symm
        have hget1 : (L_W'.rotate r)[1]'(by simp; omega) = (epW u hu).1 := by
          rcases hpref with ⟨suf, hsuf⟩
          have := congrArg (fun l => l[1]?) hsuf
          simpa [List.getElem?_eq_getElem (show 1 < (L_W'.rotate r).length by simp; omega)] using this.symm
        have h0' : L_W'[r]'hr_lt = (epW u hu).2 := by
          simpa [List.getElem_rotate, Nat.mod_eq_of_lt hr_lt] using hget0
        have h1' : L_W'[(r + 1) % L_W'.length]'(Nat.mod_lt _ (by omega)) = (epW u hu).1 := by
          simpa [List.getElem_rotate, Nat.add_comm] using hget1
        by_cases hr1 : r + 1 < L_W'.length
        · right
          simp only [Nat.mod_eq_of_lt hr1] at h1'
          have hinf := pair_infix_of_lt L' (j := r) (by simp [L']; omega)
          have e0 : L'[r]'(by simp [L']; omega) = u.2.1 := by
            simp only [L', List.getElem_map, h0', epW]
          have e1 : L'[r + 1]'(by simp [L']; omega) = u.1 := by
            simp only [L', List.getElem_map, h1', epW]
          simpa [e0, e1] using hinf
        · exfalso
          have hr_last : r = L_W'.length - 1 := by omega
          have hmod0 : (r + 1) % L_W'.length = 0 := by
            rw [show r + 1 = L_W'.length by omega, Nat.mod_self]
          have e_lt : L'.getLast hL'_ne = u.2.1 := by
            rw [List.getLast_eq_getElem]; simp only [L', List.length_map, List.getElem_map]
            simpa [hr_last, epW] using congrArg Subtype.val h0'
          have e_hd : L'.head hL'_ne = u.1 := by
            rw [List.head_eq_getElem]; simp only [L', List.getElem_map]
            simpa [hmod0, epW] using congrArg Subtype.val h1'
          exact hL'_wrap_not_M u hu (by rw [e_lt, e_hd, Sym2.eq_swap])
    let C := groupUnits units L'
    obtain ⟨hC_len_rel, hC_ch, hC_ends, hC_ext_nd, hC_ext_mem, hC_sing_nd, hC_sing_mem⟩ :=
      groupUnits_spec (G := G) units hunits.1 L'.length L' le_rfl hL'_nd hL'_ch hL'_safe
    obtain ⟨hC_ne, hC_hd, hC_lt⟩ := hC_ends hL'_ne
    refine ⟨C, by dsimp only [C]; omega,
      ⟨hC_ne, hC_ch, by dsimp only [C]; rw [hC_lt, hC_hd]; exact hL'_wrap_G⟩, ?_, hC_sing_nd, ?_⟩
    · refine (List.perm_ext_iff_of_nodup hC_ext_nd hunits_nd).mpr ?_
      intro u
      rw [hC_ext_mem]
      exact ⟨fun h => h.1, fun hu => ⟨hu, (hL'_mem u.1).mpr
        (hunits.2 u.1 (List.mem_flatMap.mpr ⟨u, hu, by simp⟩))⟩⟩
    · ext x
      rw [List.mem_toFinset, hC_sing_mem, Finset.mem_sdiff, List.mem_toFinset, hL'_mem]

/-- **Lemma 3.2 (Single dense core absorption):**
Let `P_set` be an induced subgraph of `G` on `n ≥ 3` vertices and let `𝒲` be a family of `p`
pairwise vertex-disjoint positive-length simple paths with endpoints in `P_set` and interiors
covering `V \ P_set` (permitting `𝒲 = []`). If `2 * d_{P_set}(v) ≥ n + p` for every `v ∈ P_set`,
then `G` has a Hamilton cycle preserving every path of `𝒲` intact. -/
theorem density_single_core_absorption [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P_set : Finset V) (hP_card : 3 ≤ P_set.card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [], p.head hne ∈ P_set ∧ p.getLast hne ∈ P_set)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ P_set)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ P_set → v ∈ listPathVerts 𝒲)
    (hdeg : ∀ v ∈ P_set, P_set.card + 𝒲.length ≤ 2 * (P_set.filter (G.Adj v)).card) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  have hP_ne : P_set.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨toSpec, htoSpec, hunits, _⟩ :=
    validCoreUnits_of_single_paths hP_ne 𝒲 h𝒲_len h𝒲_nd h𝒲_ep h𝒲_int h𝒲_pw
  obtain ⟨C, hC⟩ := density_core_absorption_abstract hP_card (𝒲.map toSpec) hunits
    (fun v hv => by rw [List.length_map]; exact hdeg v hv)
  exact expand_validCoreAbsorption_single hP_card 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int
    h𝒲_pw h𝒲_cover toSpec htoSpec C hC

/-- **Theorem 3.3 (Sequential absorption through dense cores):**
Let `P_1, ..., P_N` (`N ≥ 1`) be pairwise vertex-disjoint induced subgraphs of orders `n_i ≥ 3`
and let `𝒲` be a family of pairwise vertex-disjoint positive-length simple paths with endpoints
in `⋃ P_i` and interiors covering `V \ ⋃ P_i` whose contracted core multigraph is connected and
even (permitting `N = 1, 𝒲 = []`). If `2 * d_{P_i}(v) ≥ n_i + d_i / 2` for every `i` and
`v ∈ P_i`, then `G` has a Hamilton cycle preserving every path of `𝒲` intact. -/
theorem sequential_dense_core_absorption [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i))
    (hdeg : ∀ i : Fin N, ∀ v ∈ P i,
      (P i).card + corePathDeg P 𝒲 i / 2 ≤ 2 * ((P i).filter (G.Adj v)).card) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  refine sequential_core_absorption G N hN P hP_disj hP_card 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep
    h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even ?_
  intro i units hunits hports
  have hlen_eq : units.length = corePathDeg P 𝒲 i / 2 := by
    have hcard : (unitEndpoints units).toFinset.card = 2 * units.length := by
      rw [List.toFinset_card_of_nodup hunits.1, unitEndpoints_length]
    rw [hports, corePorts_card_eq_coreDeg P 𝒲 h𝒲_len h𝒲_nd h𝒲_int h𝒲_pw i] at hcard
    omega
  refine density_core_absorption_abstract (hP_card i) units hunits ?_
  intro v hv
  rw [hlen_eq]
  exact hdeg i v hv

/-- **Corollary 3.4 (Uniform 3/4-dense core absorption):**
If every core `P_i` (`|P_i| ≥ 3`) satisfies `δ(P_i) ≥ (3 / 4) * |P_i|` (written in `ℕ` as
`3 * |P_i| ≤ 4 * d_{P_i}(v)` for all `v ∈ P_i`), then every valid prescribed path family `𝒲`
with connected even core quotient is absorbed into a Hamilton cycle preserving every path of
`𝒲` intact. -/
theorem threeQuarters_dense_cores_absorption [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hdeg : ∀ i : Fin N, ∀ v ∈ P i, 3 * (P i).card ≤ 4 * ((P i).filter (G.Adj v)).card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    ∃ L : List V, IsHamiltonCycleList G L ∧ ∀ p ∈ 𝒲, CyclicContainsPath L p := by
  refine sequential_dense_core_absorption G N hN P hP_disj hP_card 𝒲 h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep
    h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even ?_
  intro i v hv
  have hdeg_le : corePathDeg P 𝒲 i ≤ (P i).card := by
    rw [← corePorts_card_eq_coreDeg P 𝒲 h𝒲_len h𝒲_nd h𝒲_int h𝒲_pw i]
    exact Finset.card_le_card Finset.inter_subset_left
  rcases h𝒲_even i with ⟨k, hk⟩
  have h34 := hdeg i v hv
  omega

/-- **Corollary 3.4 (`IsHamiltonian` form):** Direct `G.IsHamiltonian` conclusion from
`3/4`-dense cores. -/
theorem threeQuarters_dense_cores_absorption_hamiltonian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, 3 ≤ (P i).card)
    (hdeg : ∀ i : Fin N, ∀ v ∈ P i, 3 * (P i).card ≤ 4 * ((P i).filter (G.Adj v)).card)
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N, Even (corePathDeg P 𝒲 i)) :
    G.IsHamiltonian := by
  obtain ⟨L, hL, _⟩ := threeQuarters_dense_cores_absorption G N hN P hP_disj hP_card hdeg 𝒲
    h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep h𝒲_int h𝒲_pw h𝒲_cover h𝒲_conn h𝒲_even
  exact isHamiltonian_of_isHamiltonCycleList hL

end DensityCoreAbsorption

end BoundedTreeAlphaToughness

import BoundedTreeAlphaToughness.Defs
import Mathlib.Data.List.Chain

/-!
# Chvátal–Erdős Theorem (1972) and Complete-Graph Base Cases

This file proves:
- Complete-graph Hamiltonicity and Hamilton-connectedness (`isHamiltonian_of_complete`,
  `isHamiltonian_top`, `isHamiltonConnected_of_complete`, `isHamiltonConnected_top`).
- Chvátal–Erdős theorem for Hamiltonicity (`chvatal_erdos_hamiltonian`):
  if `|V| ≥ 3`, `G` is `k`-connected, and `α(G) ≤ k`, then `G` is Hamiltonian.
- Chvátal–Erdős theorem for Hamilton-connectedness (`chvatal_erdos_hamiltonConnected`):
  if `|V| ≥ 3`, `G` is `(k + 1)`-connected, and `α(G) ≤ k`, then `G` is Hamilton-connected.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

section Helpers

variable {V : Type*}

/-! ### List-based paths and cycles -/

/-- A simple path in `G` represented as a nonempty duplicate-free vertex list with adjacent
consecutive entries. -/
private structure IsPathList (G : SimpleGraph V) (L : List V) : Prop where
  ne_nil : L ≠ []
  nodup : L.Nodup
  chain : L.IsChain G.Adj

/-- A simple cycle in `G` represented as a duplicate-free list of at least 3 vertices with adjacent
consecutive entries and an edge from the last vertex back to the first. -/
private structure IsCycleList (G : SimpleGraph V) (L : List V) : Prop where
  three_le : 3 ≤ L.length
  nodup : L.Nodup
  chain : L.IsChain G.Adj
  adj_last_head : ∀ h : L ≠ [], G.Adj (L.getLast h) (L.head h)

private lemma IsCycleList.ne_nil {G : SimpleGraph V} {L : List V} (h : IsCycleList G L) :
    L ≠ [] := by
  intro heq
  have := h.three_le
  simp [heq] at this

private lemma nodup_getElem_inj {L : List V} (hnd : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (heq : L[i] = L[j]) : i = j :=
  congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)

/-- Convert a nonempty `G.Adj`-chain into a `G.Walk` from its head to its last vertex. -/
private def walkOfChain (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []), L.IsChain G.Adj → G.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | _ :: y :: t, _, h =>
    have hxy := (List.isChain_cons_cons.mp h).1
    have ht := (List.isChain_cons_cons.mp h).2
    Walk.cons hxy (walkOfChain G (y :: t) (List.cons_ne_nil _ _) ht)

private lemma support_walkOfChain (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []) (h : L.IsChain G.Adj),
      (walkOfChain G L hne h).support = L
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | x :: y :: t, _, h => by
    change x :: (walkOfChain G (y :: t) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp h).2).support = x :: y :: t
    rw [support_walkOfChain G (y :: t)]

private lemma isChain_support_walk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | cons hadj q ih =>
    rw [Walk.support_cons]
    exact ih.cons_of_ne_nil q.support_ne_nil (by simpa [Walk.head_support] using hadj)

private lemma exists_hamiltonian_walk_of_isPathList [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {u v : V}
    (hL : IsPathList G L) (hu : L.head hL.ne_nil = u) (hv : L.getLast hL.ne_nil = v)
    (hcov : ∀ x : V, x ∈ L) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  refine ⟨(walkOfChain G L hL.ne_nil hL.chain).copy hu hv, ?_⟩
  have hsupp : ((walkOfChain G L hL.ne_nil hL.chain).copy hu hv).support = L := by
    rw [Walk.support_copy, support_walkOfChain]
  have hpath : ((walkOfChain G L hL.ne_nil hL.chain).copy hu hv).IsPath := by
    rw [Walk.isPath_def, hsupp]
    exact hL.nodup
  exact hpath.isHamiltonian_of_mem (fun x => by rw [hsupp]; exact hcov x)

private lemma isHamiltonian_of_isCycleList [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {L : List V} (hL : IsCycleList G L) (hcov : ∀ x : V, x ∈ L) :
    G.IsHamiltonian := by
  intro _
  let q := walkOfChain G L hL.ne_nil hL.chain
  let c : G.Walk (L.getLast hL.ne_nil) (L.getLast hL.ne_nil) :=
    Walk.cons (hL.adj_last_head hL.ne_nil) q
  have hqsupp : q.support = L := support_walkOfChain G L hL.ne_nil hL.chain
  have hqpath : q.IsPath := by
    rw [Walk.isPath_def, hqsupp]
    exact hL.nodup
  have hclen : c.length = L.length := by
    change q.length + 1 = L.length
    have hls := q.length_support
    rw [hqsupp] at hls
    omega
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · simpa [c] using hqpath
    · rw [hclen]
      exact hL.three_le
  have hLlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hL.nodup]
    have hto : L.toFinset = Finset.univ := by
      ext x
      simp [hcov x]
    rw [hto, Finset.card_univ]
  refine ⟨L.getLast hL.ne_nil, c, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hclen.trans hLlen⟩

private lemma isChain_of_complete {G : SimpleGraph V}
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) {L : List V} (hnd : L.Nodup) :
    L.IsChain G.Adj := by
  induction L with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton a
    | cons b t' =>
      rw [List.nodup_cons] at hnd
      rw [List.isChain_cons_cons]
      refine ⟨hcomp a b ?_, ih hnd.2⟩
      intro hab
      exact hnd.1 (hab ▸ List.mem_cons_self)

private lemma nodup_length_le_card [Fintype V] [DecidableEq V] {L : List V} (hnd : L.Nodup) :
    L.length ≤ Fintype.card V := by
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_univ L.toFinset

/-- Any nonempty property on lists of bounded length admits a longest witness. -/
private lemma exists_longest_list {P : List V → Prop} {N : ℕ}
    (hne : ∃ L, P L) (hbdd : ∀ L, P L → L.length ≤ N) :
    ∃ L, P L ∧ ∀ L', P L' → L'.length ≤ L.length := by
  classical
  let S : Finset ℕ := (Finset.range (N + 1)).filter (fun n => ∃ L, P L ∧ L.length = n)
  have hSne : S.Nonempty := by
    obtain ⟨L₀, hL₀⟩ := hne
    refine ⟨L₀.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, L₀, hL₀, rfl⟩⟩
    have := hbdd L₀ hL₀
    omega
  let m := S.max' hSne
  have hm : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨L, hL, hLlen⟩ := (Finset.mem_filter.mp hm).2
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have hmem : L'.length ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbdd L' hL'; omega), L', hL', rfl⟩
  rw [hLlen]
  exact Finset.le_max' S L'.length hmem

end Helpers

/-! ### Complete-graph base cases -/

section CompleteGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every complete graph on at least 3 vertices is Hamiltonian. -/
theorem isHamiltonian_of_complete {G : SimpleGraph V}
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  let L : List V := (Finset.univ : Finset V).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have hlen : L.length = Fintype.card V := by
    rw [Finset.length_toList, Finset.card_univ]
  have hlen3 : 3 ≤ L.length := hlen ▸ hcard
  have hcov : ∀ x : V, x ∈ L := fun x => Finset.mem_toList.mpr (Finset.mem_univ x)
  have hcyc : IsCycleList G L := {
    three_le := hlen3
    nodup := hnd
    chain := isChain_of_complete hcomp hnd
    adj_last_head := fun hne => by
      apply hcomp
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      intro heq
      have hinj := nodup_getElem_inj hnd (by omega : L.length - 1 < L.length)
        (by omega : 0 < L.length) heq
      omega
  }
  exact isHamiltonian_of_isCycleList hcyc hcov

/-- The complete graph `⊤` on at least 3 vertices is Hamiltonian. -/
theorem isHamiltonian_top (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsHamiltonian :=
  isHamiltonian_of_complete (fun _ _ h => h) hcard

/-- Every complete graph on at least 3 vertices is Hamilton-connected. -/
theorem isHamiltonConnected_of_complete {G : SimpleGraph V}
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) (hcard : 3 ≤ Fintype.card V) :
    IsHamiltonConnected G := by
  let _ := hcard
  intro u v huv
  let mid : List V := ((Finset.univ.erase u).erase v).toList
  let L : List V := u :: (mid ++ [v])
  have hu_mid : u ∉ mid := by simp [mid]
  have hv_mid : v ∉ mid := by simp [mid]
  have hmid_nd : mid.Nodup := Finset.nodup_toList _
  have hnd : L.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp [hu_mid, huv]
    · rw [List.nodup_append]
      refine ⟨hmid_nd, List.nodup_singleton v, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro hxv
      exact hv_mid (hxv ▸ hx)
  have hpath : IsPathList G L := {
    ne_nil := List.cons_ne_nil _ _
    nodup := hnd
    chain := isChain_of_complete hcomp hnd
  }
  refine exists_hamiltonian_walk_of_isPathList hpath rfl ?_ ?_
  · simp [L]
  · intro x
    by_cases hxu : x = u
    · simp [L, hxu]
    · by_cases hxv : x = v
      · simp [L, hxv]
      · simp [L, mid, hxu, hxv]

/-- The complete graph `⊤` on at least 3 vertices is Hamilton-connected. -/
theorem isHamiltonConnected_top (hcard : 3 ≤ Fintype.card V) :
    IsHamiltonConnected (⊤ : SimpleGraph V) :=
  isHamiltonConnected_of_complete (fun _ _ h => h) hcard

end CompleteGraphs

/-! ### Cycle and path splicing operations -/

section Splicing

variable {V : Type*} {G : SimpleGraph V}

private lemma isChain_reverse_adj {L : List V} (h : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ hadj => hadj.symm)

private lemma isCycleList_rotate {L : List V} (hL : IsCycleList G L) {k : ℕ}
    (hk : k < L.length) :
    IsCycleList G (L.drop k ++ L.take k) := by
  by_cases hk0 : k = 0
  · subst hk0
    simpa using hL
  have hdrop_ne : L.drop k ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]; omega
  have htake_ne : L.take k ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]; omega
  have hperm : (L.drop k ++ L.take k).Perm L :=
    List.perm_append_comm.trans (by rw [List.take_append_drop])
  refine {
    three_le := by rw [hperm.length_eq]; exact hL.three_le
    nodup := hperm.nodup_iff.mpr hL.nodup
    chain := by
      refine (hL.chain.drop k).append (hL.chain.take k) ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hdrop_ne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head htake_ne, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      have hlast : (L.drop k).getLast hdrop_ne = L.getLast hL.ne_nil := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.getElem_drop, List.length_drop]
        congr 1
        omega
      have hhead : (L.take k).head htake_ne = L.head hL.ne_nil := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        simp
      rw [hlast, hhead]
      exact hL.adj_last_head hL.ne_nil
    adj_last_head := fun hne => by
      have hlast : (L.drop k ++ L.take k).getLast hne = L[k - 1]'(by omega) := by
        rw [List.getLast_append_of_ne_nil _ htake_ne, List.getLast_eq_getElem]
        simp only [List.getElem_take, List.length_take]
        congr 1
        omega
      have hhead : (L.drop k ++ L.take k).head hne = L[k] := by
        rw [List.head_append_of_ne_nil hdrop_ne, List.head_eq_getElem_zero]
        simp
      rw [hlast, hhead]
      have hstep := List.isChain_iff_getElem.mp hL.chain (k - 1) (by omega)
      simpa [show k - 1 + 1 = k by omega] using hstep
  }

private lemma getElem_rotate {L : List V} {k i : ℕ} (hk : k < L.length)
    (hi : i < (L.drop k ++ L.take k).length) :
    (L.drop k ++ L.take k)[i] = L[(k + i) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hlen : (L.drop k ++ L.take k).length = L.length := by
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  by_cases hlt : i < (L.drop k).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    simp only [List.length_drop] at hlt
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_take]
    simp only [List.length_drop] at hlt ⊢
    congr 1
    have hki : L.length ≤ k + i := by omega
    have hki2 : k + i - L.length < L.length := by omega
    rw [Nat.mod_eq_sub_mod hki, Nat.mod_eq_of_lt hki2]
    omega

/-- Splicing a vertex-disjoint path `Q` between the last and first vertices of a cycle `L`
yields a strictly longer cycle. -/
private lemma isCycleList_detour {L Q : List V}
    (hL : IsCycleList G L) (hQ : IsPathList G Q) (hdisj : ∀ x ∈ Q, x ∉ L)
    (h1 : G.Adj (L.getLast hL.ne_nil) (Q.head hQ.ne_nil))
    (h2 : G.Adj (Q.getLast hQ.ne_nil) (L.head hL.ne_nil)) :
    IsCycleList G (L ++ Q) ∧ L.length < (L ++ Q).length := by
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  refine ⟨{
    three_le := by simp only [List.length_append]; have := hL.three_le; omega
    nodup := List.nodup_append.mpr ⟨hL.nodup, hQ.nodup, fun x hx y hy heq =>
      hdisj y hy (heq ▸ hx)⟩
    chain := by
      refine hL.chain.append hQ.chain ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hL.ne_nil, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head hQ.ne_nil, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact h1
    adj_last_head := fun hne => by
      rw [List.getLast_append_of_ne_nil _ hQ.ne_nil, List.head_append_of_ne_nil hL.ne_nil]
      exact h2
  }, by simp only [List.length_append]; omega⟩

/-- Chvátal–Erdős cycle chord splice: given a cycle `L` and a disjoint path `Q` connecting
`L.getLast` to `L[j]`, if `L.head` is adjacent to `L[j + 1]`, we obtain a strictly longer cycle. -/
private lemma isCycleList_chordSplice {L Q : List V} {j : ℕ}
    (hL : IsCycleList G L) (hQ : IsPathList G Q) (hdisj : ∀ x ∈ Q, x ∉ L)
    (hj : j + 1 < L.length)
    (hchord : G.Adj (L.head hL.ne_nil) L[j + 1])
    (h1 : G.Adj (L.getLast hL.ne_nil) (Q.head hQ.ne_nil))
    (h2 : G.Adj (Q.getLast hQ.ne_nil) (L[j]'(by omega))) :
    ∃ L', IsCycleList G L' ∧ L.length < L'.length := by
  let P₁ := L.take (j + 1)
  let P₂ := L.drop (j + 1)
  let L' := (P₁.reverse ++ P₂) ++ Q
  have hP₁_ne : P₁ ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]; omega
  have hP₁rev_ne : P₁.reverse ≠ [] := by simp [hP₁_ne]
  have hP₂_ne : P₂ ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]; omega
  have hP₁P₂_ne : P₁.reverse ++ P₂ ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP₂_ne
  have hperm_L : (P₁.reverse ++ P₂).Perm L :=
    ((List.reverse_perm P₁).append_right P₂).trans (by rw [List.take_append_drop])
  have hperm : L'.Perm (L ++ Q) := hperm_L.append_right Q
  have hLQ_nd : (L ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hL.nodup, hQ.nodup, fun x hx y hy heq => hdisj y hy (heq ▸ hx)⟩
  have hP₁rev_head : P₁.reverse.head hP₁rev_ne = L[j]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    simp only [P₁, List.getElem_take, List.length_take]
    congr 1; omega
  have hP₁rev_last : P₁.reverse.getLast hP₁rev_ne = L.head hL.ne_nil := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
    simp [P₁]
  have hP₂_head : P₂.head hP₂_ne = L[j + 1] := by
    rw [List.head_eq_getElem_zero]
    simp [P₂]
  have hP₂_last : P₂.getLast hP₂_ne = L.getLast hL.ne_nil := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [P₂, List.getElem_drop, List.length_drop]
    congr 1; omega
  have hchain₁₂ : (P₁.reverse ++ P₂).IsChain G.Adj := by
    refine (isChain_reverse_adj (hL.chain.take (j + 1))).append (hL.chain.drop (j + 1)) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁rev_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hP₂_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [hP₁rev_last, hP₂_head]
    exact hchord
  have hchain : L'.IsChain G.Adj := by
    refine hchain₁₂.append hQ.chain ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁P₂_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hQ.ne_nil, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [List.getLast_append_of_ne_nil _ hP₂_ne, hP₂_last]
    exact h1
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  refine ⟨L', {
    three_le := by rw [hperm.length_eq, List.length_append]; have := hL.three_le; omega
    nodup := hperm.nodup_iff.mpr hLQ_nd
    chain := hchain
    adj_last_head := fun hne => by
      have hlast : L'.getLast hne = Q.getLast hQ.ne_nil :=
        List.getLast_append_of_ne_nil _ hQ.ne_nil
      have hhead : L'.head hne = L[j]'(by omega) := by
        rw [List.head_append_of_ne_nil hP₁P₂_ne, List.head_append_of_ne_nil hP₁rev_ne, hP₁rev_head]
      rw [hlast, hhead]
      exact h2
  }, by rw [hperm.length_eq, List.length_append]; omega⟩

/-- Splicing a vertex-disjoint path `Q` between consecutive vertices `L[i]` and `L[i + 1]` of a
path `L` yields a strictly longer path with the same endpoints. -/
private lemma isPathList_detour {L Q : List V} {i : ℕ}
    (hL : IsPathList G L) (hQ : IsPathList G Q) (hdisj : ∀ x ∈ Q, x ∉ L)
    (hi : i + 1 < L.length)
    (h1 : G.Adj (L[i]'(by omega)) (Q.head hQ.ne_nil))
    (h2 : G.Adj (Q.getLast hQ.ne_nil) L[i + 1]) :
    ∃ L', ∃ hL' : IsPathList G L',
      L'.head hL'.ne_nil = L.head hL.ne_nil ∧
      L'.getLast hL'.ne_nil = L.getLast hL.ne_nil ∧
      L.length < L'.length := by
  let P₁ := L.take (i + 1)
  let P₂ := L.drop (i + 1)
  let L' := (P₁ ++ Q) ++ P₂
  have hP₁_ne : P₁ ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]; omega
  have hP₂_ne : P₂ ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]; omega
  have hP₁Q_ne : P₁ ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hP₁_ne Q
  have hL'_ne : L' ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP₂_ne
  have hperm : L'.Perm (L ++ Q) := by
    have h1p : ((P₁ ++ Q) ++ P₂).Perm (P₁ ++ (Q ++ P₂)) := by rw [List.append_assoc]
    have h2p : (P₁ ++ (Q ++ P₂)).Perm (P₁ ++ (P₂ ++ Q)) :=
      List.perm_append_comm.append_left P₁
    have h3p : (P₁ ++ (P₂ ++ Q)).Perm (L ++ Q) := by
      rw [← List.append_assoc, List.take_append_drop]
    exact h1p.trans (h2p.trans h3p)
  have hLQ_nd : (L ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hL.nodup, hQ.nodup, fun x hx y hy heq => hdisj y hy (heq ▸ hx)⟩
  have hP₁_head : P₁.head hP₁_ne = L.head hL.ne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [P₁]
  have hP₁_last : P₁.getLast hP₁_ne = L[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [P₁, List.getElem_take, List.length_take]
    congr 1; omega
  have hP₂_head : P₂.head hP₂_ne = L[i + 1] := by
    rw [List.head_eq_getElem_zero]; simp [P₂]
  have hP₂_last : P₂.getLast hP₂_ne = L.getLast hL.ne_nil := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [P₂, List.getElem_drop, List.length_drop]
    congr 1; omega
  have hchain₁ : (P₁ ++ Q).IsChain G.Adj := by
    refine (hL.chain.take (i + 1)).append hQ.chain ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hQ.ne_nil, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [hP₁_last]; exact h1
  have hchain : L'.IsChain G.Adj := by
    refine hchain₁.append (hL.chain.drop (i + 1)) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁Q_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hP₂_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [List.getLast_append_of_ne_nil _ hQ.ne_nil, hP₂_head]; exact h2
  have hL' : IsPathList G L' := ⟨hL'_ne, hperm.nodup_iff.mpr hLQ_nd, hchain⟩
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  refine ⟨L', hL', ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hP₁Q_ne, List.head_append_of_ne_nil hP₁_ne, hP₁_head]
  · rw [List.getLast_append_of_ne_nil _ hP₂_ne, hP₂_last]
  · rw [hperm.length_eq, List.length_append]; omega

/-- Chvátal–Erdős path chord splice: given a path `L` and a disjoint path `Q` connecting
`L[i]` to `L[j]` (`i < j`, `j + 1 < L.length`), if `L[i + 1]` is adjacent to `L[j + 1]`,
we obtain a strictly longer path with the same endpoints. -/
private lemma isPathList_chordSplice {L Q : List V} {i j : ℕ}
    (hL : IsPathList G L) (hQ : IsPathList G Q) (hdisj : ∀ x ∈ Q, x ∉ L)
    (hij : i < j) (hj : j + 1 < L.length)
    (h1 : G.Adj (L[i]'(by omega)) (Q.head hQ.ne_nil))
    (h2 : G.Adj (Q.getLast hQ.ne_nil) (L[j]'(by omega)))
    (hchord : G.Adj (L[i + 1]'(by omega)) L[j + 1]) :
    ∃ L', ∃ hL' : IsPathList G L',
      L'.head hL'.ne_nil = L.head hL.ne_nil ∧
      L'.getLast hL'.ne_nil = L.getLast hL.ne_nil ∧
      L.length < L'.length := by
  let P₁ := L.take (i + 1)
  let P₂ := (L.take (j + 1)).drop (i + 1)
  let P₃ := L.drop (j + 1)
  let L' := ((P₁ ++ Q) ++ P₂.reverse) ++ P₃
  have hP₁P₂ : P₁ ++ P₂ = L.take (j + 1) := by
    have : P₁ = (L.take (j + 1)).take (i + 1) := by
      simp [P₁, List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j + 1)]
    rw [this, List.take_append_drop]
  have hP₁P₂P₃ : (P₁ ++ P₂) ++ P₃ = L := by
    rw [hP₁P₂, List.take_append_drop]
  have hP₁_ne : P₁ ≠ [] := by
    rw [← List.length_pos_iff, List.length_take]; omega
  have hP₂_ne : P₂ ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop, List.length_take]; omega
  have hP₂rev_ne : P₂.reverse ≠ [] := by simp [hP₂_ne]
  have hP₃_ne : P₃ ≠ [] := by
    rw [← List.length_pos_iff, List.length_drop]; omega
  have hP₁Q_ne : P₁ ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hP₁_ne Q
  have hP₁QP₂_ne : (P₁ ++ Q) ++ P₂.reverse ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hP₂rev_ne
  have hL'_ne : L' ≠ [] := List.append_ne_nil_of_right_ne_nil _ hP₃_ne
  have hperm : L'.Perm (L ++ Q) := by
    have ha : ((P₁ ++ Q) ++ P₂.reverse).Perm ((P₁ ++ P₂.reverse) ++ Q) := by
      have ha1 : ((P₁ ++ Q) ++ P₂.reverse).Perm (P₁ ++ (Q ++ P₂.reverse)) := by
        rw [List.append_assoc]
      have ha2 : (P₁ ++ (Q ++ P₂.reverse)).Perm (P₁ ++ (P₂.reverse ++ Q)) :=
        List.perm_append_comm.append_left P₁
      have ha3 : (P₁ ++ (P₂.reverse ++ Q)).Perm ((P₁ ++ P₂.reverse) ++ Q) := by
        rw [← List.append_assoc]
      exact ha1.trans (ha2.trans ha3)
    have h1p : (((P₁ ++ Q) ++ P₂.reverse) ++ P₃).Perm (((P₁ ++ P₂.reverse) ++ P₃) ++ Q) := by
      have hb1 : (((P₁ ++ Q) ++ P₂.reverse) ++ P₃).Perm (((P₁ ++ P₂.reverse) ++ Q) ++ P₃) :=
        ha.append_right P₃
      have hb2 : (((P₁ ++ P₂.reverse) ++ Q) ++ P₃).Perm ((P₁ ++ P₂.reverse) ++ (Q ++ P₃)) := by
        rw [List.append_assoc]
      have hb3 : ((P₁ ++ P₂.reverse) ++ (Q ++ P₃)).Perm ((P₁ ++ P₂.reverse) ++ (P₃ ++ Q)) :=
        List.perm_append_comm.append_left _
      have hb4 : ((P₁ ++ P₂.reverse) ++ (P₃ ++ Q)).Perm (((P₁ ++ P₂.reverse) ++ P₃) ++ Q) := by
        rw [← List.append_assoc]
      exact hb1.trans (hb2.trans (hb3.trans hb4))
    have h2p : ((P₁ ++ P₂.reverse) ++ P₃).Perm L := by
      have hc : ((P₁ ++ P₂.reverse) ++ P₃).Perm ((P₁ ++ P₂) ++ P₃) :=
        ((List.reverse_perm P₂).append_left P₁).append_right P₃
      rwa [hP₁P₂P₃] at hc
    exact h1p.trans (h2p.append_right Q)
  have hLQ_nd : (L ++ Q).Nodup :=
    List.nodup_append.mpr ⟨hL.nodup, hQ.nodup, fun x hx y hy heq => hdisj y hy (heq ▸ hx)⟩
  have hP₁_head : P₁.head hP₁_ne = L.head hL.ne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [P₁]
  have hP₁_last : P₁.getLast hP₁_ne = L[i]'(by omega) := by
    rw [List.getLast_eq_getElem]
    simp only [P₁, List.getElem_take, List.length_take]
    congr 1; omega
  have hP₂rev_head : P₂.reverse.head hP₂rev_ne = L[j]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    simp only [P₂, List.getElem_drop, List.getElem_take, List.length_drop, List.length_take]
    congr 1; omega
  have hP₂rev_last : P₂.reverse.getLast hP₂rev_ne = L[i + 1]'(by omega) := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]
    simp [P₂]
  have hP₃_head : P₃.head hP₃_ne = L[j + 1] := by
    rw [List.head_eq_getElem_zero]; simp [P₃]
  have hP₃_last : P₃.getLast hP₃_ne = L.getLast hL.ne_nil := by
    rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [P₃, List.getElem_drop, List.length_drop]
    congr 1; omega
  have hchain₁ : (P₁ ++ Q).IsChain G.Adj := by
    refine (hL.chain.take (i + 1)).append hQ.chain ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hQ.ne_nil, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [hP₁_last]; exact h1
  have hchain₂ : ((P₁ ++ Q) ++ P₂.reverse).IsChain G.Adj := by
    refine hchain₁.append (isChain_reverse_adj ((hL.chain.take (j + 1)).drop (i + 1))) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁Q_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hP₂rev_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [List.getLast_append_of_ne_nil _ hQ.ne_nil, hP₂rev_head]; exact h2
  have hchain : L'.IsChain G.Adj := by
    refine hchain₂.append (hL.chain.drop (j + 1)) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hP₁QP₂_ne, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hP₃_ne, Option.mem_def, Option.some.injEq] at hy
    subst hx; subst hy
    rw [List.getLast_append_of_ne_nil _ hP₂rev_ne, hP₂rev_last, hP₃_head]; exact hchord
  have hL' : IsPathList G L' := ⟨hL'_ne, hperm.nodup_iff.mpr hLQ_nd, hchain⟩
  have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.ne_nil
  refine ⟨L', hL', ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hP₁QP₂_ne, List.head_append_of_ne_nil hP₁Q_ne,
      List.head_append_of_ne_nil hP₁_ne, hP₁_head]
  · rw [List.getLast_append_of_ne_nil _ hP₃_ne, hP₃_last]
  · rw [hperm.length_eq, List.length_append]; omega

end Splicing

/-! ### Component attachment and separation -/

section Separation

variable {V : Type*} {G : SimpleGraph V}

/-- Vertices in the connected component of `w` in `G - S`. -/
private def Hcomp (G : SimpleGraph V) (S : Finset V) (w : V) (hw : w ∉ S) : Set V :=
  {x : V | ∃ hx : x ∉ S, (deleteVerts G S).Reachable ⟨w, hw⟩ ⟨x, hx⟩}

/-- Vertices in `S` having at least one neighbor in the component of `w` in `G - S`. -/
private noncomputable def attachSet (G : SimpleGraph V) (S : Finset V) (w : V) (hw : w ∉ S) :
    Finset V :=
  @Finset.filter V (fun a => ∃ x ∈ Hcomp G S w hw, G.Adj a x) (Classical.decPred _) S

private lemma mem_Hcomp_self {S : Finset V} {w : V} (hw : w ∉ S) :
    w ∈ Hcomp G S w hw :=
  ⟨hw, Reachable.refl _⟩

private lemma attachSet_subset {S : Finset V} {w : V} (hw : w ∉ S) :
    attachSet G S w hw ⊆ S :=
  @Finset.filter_subset V (fun a => ∃ x ∈ Hcomp G S w hw, G.Adj a x) (Classical.decPred _) S

private lemma mem_attachSet_iff {S : Finset V} {w a : V} {hw : w ∉ S} :
    a ∈ attachSet G S w hw ↔ a ∈ S ∧ ∃ x ∈ Hcomp G S w hw, G.Adj a x := by
  simp [attachSet]

private lemma exists_pathList_in_Hcomp [DecidableEq V] {S : Finset V} {w x y : V} {hw : w ∉ S}
    (hx : x ∈ Hcomp G S w hw) (hy : y ∈ Hcomp G S w hw) :
    ∃ Q : List V, ∃ hQ : IsPathList G Q,
      Q.head hQ.ne_nil = x ∧ Q.getLast hQ.ne_nil = y ∧ ∀ q ∈ Q, q ∉ S := by
  rcases hx with ⟨hxS, hwx⟩
  rcases hy with ⟨hyS, hwy⟩
  have hxy : (deleteVerts G S).Reachable ⟨x, hxS⟩ ⟨y, hyS⟩ := hwx.symm.trans hwy
  obtain ⟨p⟩ := hxy
  let q := p.toPath
  let Q : List V := (q : (deleteVerts G S).Walk ⟨x, hxS⟩ ⟨y, hyS⟩).support.map Subtype.val
  have hne : Q ≠ [] := mt List.map_eq_nil_iff.mp (Walk.support_ne_nil _)
  have hnd : Q.Nodup :=
    q.property.support_nodup.map Subtype.val_injective
  have hchain : Q.IsChain G.Adj := by
    have hc := isChain_support_walk (q : (deleteVerts G S).Walk ⟨x, hxS⟩ ⟨y, hyS⟩)
    exact List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hc
  have hQ : IsPathList G Q := ⟨hne, hnd, hchain⟩
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · change ((q : (deleteVerts G S).Walk ⟨x, hxS⟩ ⟨y, hyS⟩).support.map Subtype.val).head hne = x
    rw [List.head_map, Walk.head_support]
  · change ((q : (deleteVerts G S).Walk ⟨x, hxS⟩ ⟨y, hyS⟩).support.map Subtype.val).getLast hne = y
    rw [List.getLast_map, Walk.getLast_support]
  · intro z hz
    rcases List.mem_map.mp hz with ⟨⟨z, hzS⟩, _, rfl⟩
    exact hzS

/-- If a walk in `G` starts in `Hcomp G S w` and ends in `S`, some vertex in its support lies
in `attachSet G S w`. -/
private lemma walk_hits_attachSet {S : Finset V} {w : V} {hw : w ∉ S} :
    ∀ {u z : V} (p : G.Walk u z), u ∈ Hcomp G S w hw → z ∈ S →
      ∃ a ∈ p.support, a ∈ attachSet G S w hw
  | _, _, Walk.nil, hu, hz => absurd hz hu.1
  | u, z, Walk.cons hadj p, hu, hz => by
    rename_i v
    by_cases hvS : v ∈ S
    · refine ⟨v, ?_, mem_attachSet_iff.mpr ⟨hvS, u, hu, hadj.symm⟩⟩
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ p.start_mem_support
    · have hvH : v ∈ Hcomp G S w hw := by
        refine ⟨hvS, hu.2.trans ?_⟩
        exact Adj.reachable (G := deleteVerts G S) hadj
      obtain ⟨a, ha_supp, ha_att⟩ := walk_hits_attachSet p hvH hz
      refine ⟨a, ?_, ha_att⟩
      rw [Walk.support_cons]
      exact List.mem_cons_of_mem _ ha_supp

/-- If `attachSet G S w` does not equal all of `S`, it separates `w` from `S \ attachSet`,
so `k`-connectivity forces `k ≤ |attachSet|`. -/
private lemma card_attachSet_ge [Fintype V] [DecidableEq V] {S : Finset V} {w : V} {k : ℕ}
    (hw : w ∉ S) (hconn : IsKConnected G k)
    (hne_all : ∃ z ∈ S, z ∉ attachSet G S w hw) :
    k ≤ (attachSet G S w hw).card := by
  by_contra hlt
  have hlt' : (attachSet G S w hw).card < k := Nat.lt_of_not_ge hlt
  have hdel_conn : (deleteVerts G (attachSet G S w hw)).Connected := hconn.2 _ hlt'
  obtain ⟨z, hzS, hz_not⟩ := hne_all
  have hw_not : w ∉ attachSet G S w hw := fun h => hw (attachSet_subset hw h)
  obtain ⟨p⟩ := hdel_conn.preconnected ⟨w, hw_not⟩ ⟨z, hz_not⟩
  let f : deleteVerts G (attachSet G S w hw) →g G := (Embedding.induce _).toHom
  obtain ⟨a, ha_supp, ha_att⟩ := walk_hits_attachSet (p.map f) (mem_Hcomp_self hw) hzS
  rw [Walk.support_map] at ha_supp
  rcases List.mem_map.mp ha_supp with ⟨⟨a', ha'_not⟩, _, rfl⟩
  exact ha'_not ha_att

end Separation

/-! ### Chvátal–Erdős theorem for Hamiltonicity -/

section ChvatalErdosHamiltonian

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every vertex in a `k`-connected graph has at least `k` neighbors. -/
private lemma card_adj_ge_of_isKConnected {k : ℕ} (hconn : IsKConnected G k) (v : V) :
    k ≤ (@Finset.filter V (G.Adj v) (Classical.decPred _) Finset.univ).card := by
  let N : Finset V := @Finset.filter V (G.Adj v) (Classical.decPred _) Finset.univ
  by_contra hlt
  have hlt' : N.card < k := Nat.lt_of_not_ge hlt
  have hcard_lt : (insert v N).card < (Finset.univ : Finset V).card := by
    have h1 : (insert v N).card ≤ N.card + 1 := Finset.card_insert_le v N
    have h2 : k < Fintype.card V := hconn.1
    rw [Finset.card_univ]
    omega
  obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have huv : u ≠ v := fun h => hu_not (h ▸ Finset.mem_insert_self v N)
  have huN : u ∉ N := fun h => hu_not (Finset.mem_insert_of_mem h)
  have hvN : v ∉ N := by simp [N]
  have hdel_conn : (deleteVerts G N).Connected := hconn.2 N hlt'
  obtain ⟨p⟩ := hdel_conn.preconnected ⟨v, hvN⟩ ⟨u, huN⟩
  cases p with
  | nil => exact huv rfl
  | @cons _ w _ hadj _ =>
    exact w.2 ((@Finset.mem_filter V (G.Adj v) (Classical.decPred _) Finset.univ w.1).mpr
      ⟨Finset.mem_univ _, hadj⟩)

/-- Any `k`-connected graph with `k ≥ 2` contains a cycle. -/
private lemma exists_isCycleList_of_isKConnected {k : ℕ} (hconn : IsKConnected G k)
    (hk2 : 2 ≤ k) :
    ∃ L : List V, IsCycleList G L := by
  have hpos : 0 < Fintype.card V := by have := hconn.1; omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
  have hpath_ne : ∃ L : List V, IsPathList G L :=
    ⟨[v₀], List.cons_ne_nil _ _, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  obtain ⟨L, hL, hLmax⟩ := exists_longest_list hpath_ne (fun _ h => nodup_length_le_card h.nodup)
  let u := L.head hL.ne_nil
  have hnbr_mem : ∀ w : V, G.Adj u w → w ∈ L := by
    intro w hadj
    by_contra hwL
    have hpath' : IsPathList G (w :: L) := {
      ne_nil := List.cons_ne_nil _ _
      nodup := List.nodup_cons.mpr ⟨hwL, hL.nodup⟩
      chain := hL.chain.cons_of_ne_nil hL.ne_nil hadj.symm
    }
    have := hLmax (w :: L) hpath'
    simp at this
  let N : Finset V := @Finset.filter V (G.Adj u) (Classical.decPred _) Finset.univ
  have hNcard : 1 < N.card := by
    have hkN : k ≤ N.card := card_adj_ge_of_isKConnected hconn u
    omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp hNcard
  have hadj₁ : G.Adj u w₁ := by simpa [N] using hw₁
  have hadj₂ : G.Adj u w₂ := by simpa [N] using hw₂
  have hmem₁ : w₁ ∈ L := hnbr_mem w₁ hadj₁
  have hmem₂ : w₂ ∈ L := hnbr_mem w₂ hadj₂
  let i₁ := L.idxOf w₁
  let i₂ := L.idxOf w₂
  have hi₁ : i₁ < L.length := List.idxOf_lt_length_of_mem hmem₁
  have hi₂ : i₂ < L.length := List.idxOf_lt_length_of_mem hmem₂
  have hget₁ : L[i₁] = w₁ := List.getElem_idxOf hi₁
  have hget₂ : L[i₂] = w₂ := List.getElem_idxOf hi₂
  have hi_ne : i₁ ≠ i₂ := by
    intro heq
    apply hwne
    rw [← hget₁, ← hget₂]
    congr 1
  have hi₁_pos : 0 < i₁ := by
    by_contra h0
    have hzero : i₁ = 0 := by omega
    have : w₁ = u := by
      rw [← hget₁]
      simp [u, List.head_eq_getElem_zero, hzero]
    exact hadj₁.ne this.symm
  have hi₂_pos : 0 < i₂ := by
    by_contra h0
    have hzero : i₂ = 0 := by omega
    have : w₂ = u := by
      rw [← hget₂]
      simp [u, List.head_eq_getElem_zero, hzero]
    exact hadj₂.ne this.symm
  let m := max i₁ i₂
  have hm_ge : 2 ≤ m := by omega
  have hm_lt : m < L.length := by omega
  have hadj_m : G.Adj u L[m] := by
    rcases max_choice i₁ i₂ with hm1 | hm2
    · simpa [m, hm1, hget₁] using hadj₁
    · simpa [m, hm2, hget₂] using hadj₂
  let C := L.take (m + 1)
  have hClen : C.length = m + 1 := by
    simp [C, List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ L.length)]
  refine ⟨C, {
    three_le := by omega
    nodup := hL.nodup.take
    chain := hL.chain.take (m + 1)
    adj_last_head := fun hne => by
      have hlast : C.getLast hne = L[m] := by
        rw [List.getLast_eq_getElem]
        simp only [C, List.getElem_take, List.length_take]
        congr 1
        omega
      have hhead : C.head hne = u := by
        rw [List.head_eq_getElem_zero]
        simp [C, u, List.head_eq_getElem_zero]
      rw [hlast, hhead]
      exact hadj_m.symm
  }⟩

/-- Chvátal–Erdős theorem (1972): every `k`-connected graph on at least 3 vertices with
independence number at most `k` is Hamiltonian. -/
theorem chvatal_erdos_hamiltonian {k : ℕ}
    (hcard : 3 ≤ Fintype.card V) (hconn : IsKConnected G k) (hind : IndepNumLe G k) :
    G.IsHamiltonian := by
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    have h1 : ({v} : Finset V).card ≤ 0 := hind {v} (by simp [SimpleGraph.IsIndepSet])
    simp at h1
  by_cases hk1 : k = 1
  · subst hk1
    refine isHamiltonian_of_complete ?_ hcard
    intro u v huv
    by_contra hnadj
    have hind2 : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hnadj
      · exact fun h => hnadj h.symm
      · exact absurd rfl hxy
    have hle := hind {u, v} hind2
    rw [Finset.card_pair huv] at hle
    omega
  have hk2 : 2 ≤ k := by omega
  obtain ⟨L, hL, hLmax⟩ := exists_longest_list
    (exists_isCycleList_of_isKConnected hconn hk2)
    (fun _ h => nodup_length_le_card h.nodup)
  by_cases hcov : ∀ x : V, x ∈ L
  · exact isHamiltonian_of_isCycleList hL hcov
  push Not at hcov
  obtain ⟨w, hwL⟩ := hcov
  have hwS : w ∉ L.toFinset := by simpa using hwL
  let A := attachSet G L.toFinset w hwS
  have hLpos : 0 < L.length := by have := hL.three_le; omega
  have hno_consec : ∀ i (hi : i < L.length),
      ¬ (L[i] ∈ A ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) ∈ A) := by
    intro i hi ⟨ha, hb⟩
    let krot := (i + 1) % L.length
    have hkrot : krot < L.length := Nat.mod_lt _ hLpos
    let L' := L.drop krot ++ L.take krot
    have hL' : IsCycleList G L' := isCycleList_rotate hL hkrot
    have hperm : L'.Perm L := List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hL'len : L'.length = L.length := hperm.length_eq
    have hhead : L'.head hL'.ne_nil = L[(i + 1) % L.length]'(Nat.mod_lt _ hLpos) := by
      rw [List.head_eq_getElem_zero, getElem_rotate hkrot]
      congr 1
      simp [krot]
    have hlast : L'.getLast hL'.ne_nil = L[i] := by
      rw [List.getLast_eq_getElem, getElem_rotate hkrot]
      congr 1
      have hmod : (krot + (L'.length - 1)) % L.length = i := by
        rw [hL'len]
        by_cases hi1 : i + 1 < L.length
        · have hkval : krot = i + 1 := Nat.mod_eq_of_lt hi1
          rw [hkval]
          have : i + 1 + (L.length - 1) = L.length + i := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
        · have hi_eq : i + 1 = L.length := by omega
          have hkval : krot = 0 := by simp [krot, hi_eq]
          rw [hkval, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      exact hmod
    obtain ⟨_, x, hxH, hax⟩ := mem_attachSet_iff.mp ha
    obtain ⟨_, y, hyH, hby⟩ := mem_attachSet_iff.mp hb
    obtain ⟨Q, hQ, hQx, hQy, hQdisj⟩ := exists_pathList_in_Hcomp hxH hyH
    have hQdisj' : ∀ q ∈ Q, q ∉ L' := by
      intro q hq hqL'
      exact hQdisj q hq (List.mem_toFinset.mpr (hperm.subset hqL'))
    have ⟨hdet, hlen_lt⟩ := isCycleList_detour hL' hQ hQdisj'
      (by rw [hlast, hQx]; exact hax) (by rw [hQy, hhead]; exact hby.symm)
    have := hLmax (L' ++ Q) hdet
    omega
  have hne_all : ∃ z ∈ L.toFinset, z ∉ A := by
    by_contra hall
    push Not at hall
    have h0 : L[0]'hLpos ∈ A := hall _ (List.mem_toFinset.mpr (List.getElem_mem hLpos))
    have h1 : L[(0 + 1) % L.length]'(Nat.mod_lt _ hLpos) ∈ A :=
      hall _ (List.mem_toFinset.mpr (List.getElem_mem (Nat.mod_lt _ hLpos)))
    exact hno_consec 0 hLpos ⟨h0, h1⟩
  have hAcard : k ≤ A.card := card_attachSet_ge hwS hconn hne_all
  let csucc : V → V := fun x => L[(L.idxOf x + 1) % L.length]'(Nat.mod_lt _ hLpos)
  let Aplus : Finset V := A.image csucc
  have hcsucc_inj : Set.InjOn csucc (A : Set V) := by
    intro a ha b hb heq
    have haL : a ∈ L := List.mem_toFinset.mp (attachSet_subset hwS ha)
    have hbL : b ∈ L := List.mem_toFinset.mp (attachSet_subset hwS hb)
    have hia : L.idxOf a < L.length := List.idxOf_lt_length_of_mem haL
    have hib : L.idxOf b < L.length := List.idxOf_lt_length_of_mem hbL
    have hmod_eq : (L.idxOf a + 1) % L.length = (L.idxOf b + 1) % L.length :=
      nodup_getElem_inj hL.nodup (Nat.mod_lt _ hLpos) (Nat.mod_lt _ hLpos) heq
    have hidx_eq : L.idxOf a = L.idxOf b := by
      by_cases ha1 : L.idxOf a + 1 < L.length <;> by_cases hb1 : L.idxOf b + 1 < L.length
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod_eq; omega
      · have hbe : L.idxOf b + 1 = L.length := by omega
        rw [Nat.mod_eq_of_lt ha1, hbe, Nat.mod_self] at hmod_eq; omega
      · have hae : L.idxOf a + 1 = L.length := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hmod_eq; omega
      · omega
    rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]
    congr 1
  have hAplus_card : Aplus.card = A.card := Finset.card_image_of_injOn hcsucc_inj
  have hw_not_Aplus : w ∉ Aplus := by
    intro hwmem
    rcases Finset.mem_image.mp hwmem with ⟨a, _, rfl⟩
    exact hwL (List.getElem_mem (Nat.mod_lt _ hLpos))
  have hind_set : G.IsIndepSet ((insert w Aplus : Finset V) : Set V) := by
    have hw_nonadj : ∀ v ∈ Aplus, ¬ G.Adj w v := by
      intro v hv hadj
      rcases Finset.mem_image.mp hv with ⟨a, haA, rfl⟩
      have haL : a ∈ L := List.mem_toFinset.mp (attachSet_subset hwS haA)
      have hia : L.idxOf a < L.length := List.idxOf_lt_length_of_mem haL
      have hsuccA : csucc a ∈ A :=
        mem_attachSet_iff.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), w,
          mem_Hcomp_self hwS, hadj.symm⟩
      exact hno_consec (L.idxOf a) hia ⟨by rwa [List.getElem_idxOf hia], hsuccA⟩
    intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    · exact huv rfl
    · exact hw_nonadj v hvA hadj
    · exact hw_nonadj u huA hadj.symm
    · rcases Finset.mem_image.mp huA with ⟨a, haA, rfl⟩
      rcases Finset.mem_image.mp hvA with ⟨b, hbA, rfl⟩
      have hab : a ≠ b := fun h => huv (h ▸ rfl)
      have haL : a ∈ L := List.mem_toFinset.mp (attachSet_subset hwS haA)
      have hbL : b ∈ L := List.mem_toFinset.mp (attachSet_subset hwS hbA)
      have hia : L.idxOf a < L.length := List.idxOf_lt_length_of_mem haL
      have hib : L.idxOf b < L.length := List.idxOf_lt_length_of_mem hbL
      let krot := (L.idxOf a + 1) % L.length
      have hkrot : krot < L.length := Nat.mod_lt _ hLpos
      let L' := L.drop krot ++ L.take krot
      have hL' : IsCycleList G L' := isCycleList_rotate hL hkrot
      have hperm : L'.Perm L := List.perm_append_comm.trans (by rw [List.take_append_drop])
      have hL'len : L'.length = L.length := hperm.length_eq
      have hhead : L'.head hL'.ne_nil = csucc a := by
        rw [List.head_eq_getElem_zero, getElem_rotate hkrot]
        congr 1; simp [krot]
      have hlast : L'.getLast hL'.ne_nil = a := by
        rw [List.getLast_eq_getElem, getElem_rotate hkrot]
        have hmod : (krot + (L'.length - 1)) % L.length = L.idxOf a := by
          rw [hL'len]
          by_cases hi1 : L.idxOf a + 1 < L.length
          · have hkval : krot = L.idxOf a + 1 := Nat.mod_eq_of_lt hi1
            rw [hkval]
            have : L.idxOf a + 1 + (L.length - 1) = L.length + L.idxOf a := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hia]
          · have hi_eq : L.idxOf a + 1 = L.length := by omega
            have hkval : krot = 0 := by simp [krot, hi_eq]
            rw [hkval, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        calc L[(krot + (L'.length - 1)) % L.length]'(Nat.mod_lt _ hLpos)
            = L[L.idxOf a] := by congr 1
          _ = a := List.getElem_idxOf hia
      have hbL' : b ∈ L' := hperm.symm.subset hbL
      let j := L'.idxOf b
      have hj_lt : j < L'.length := List.idxOf_lt_length_of_mem hbL'
      have hj_get : L'[j] = b := List.getElem_idxOf hj_lt
      have hj1 : j + 1 < L'.length := by
        by_contra hge
        have hjeq : j = L'.length - 1 := by omega
        have hba : b = a := by
          rw [← hj_get, ← hlast, List.getLast_eq_getElem]
          congr 1
        exact hab hba.symm
      have hj_succ : L'[j + 1] = csucc b := by
        have hkb : (krot + j) % L.length = L.idxOf b := by
          have hget := getElem_rotate hkrot hj_lt
          rw [hj_get] at hget
          have hget' : L[(krot + j) % L.length]'(Nat.mod_lt _ hLpos) = L[L.idxOf b] := by
            rw [← hget, List.getElem_idxOf hib]
          exact nodup_getElem_inj hL.nodup (Nat.mod_lt _ hLpos) hib hget'
        rw [getElem_rotate hkrot hj1]
        congr 1
        calc (krot + (j + 1)) % L.length
            = ((krot + j) + 1) % L.length := by rw [Nat.add_assoc]
          _ = ((krot + j) % L.length + 1) % L.length := by simp [Nat.add_mod]
          _ = (L.idxOf b + 1) % L.length := by rw [hkb]
      obtain ⟨_, x, hxH, hax⟩ := mem_attachSet_iff.mp haA
      obtain ⟨_, y, hyH, hby⟩ := mem_attachSet_iff.mp hbA
      obtain ⟨Q, hQ, hQx, hQy, hQdisj⟩ := exists_pathList_in_Hcomp hxH hyH
      have hQdisj' : ∀ q ∈ Q, q ∉ L' := by
        intro q hq hqL'
        exact hQdisj q hq (List.mem_toFinset.mpr (hperm.subset hqL'))
      obtain ⟨Lnew, hLnew, hlen_lt⟩ := isCycleList_chordSplice hL' hQ hQdisj' hj1
        (by rw [hhead, hj_succ]; exact hadj)
        (by rw [hlast, hQx]; exact hax)
        (by rw [hQy, hj_get]; exact hby.symm)
      have := hLmax Lnew hLnew
      omega
  have hle := hind (insert w Aplus) hind_set
  rw [Finset.card_insert_of_notMem hw_not_Aplus, hAplus_card] at hle
  omega

end ChvatalErdosHamiltonian

/-! ### Chvátal–Erdős theorem for Hamilton-connectedness -/

section ChvatalErdosHamiltonConnected

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Chvátal–Erdős theorem for Hamilton-connectedness: every `(k + 1)`-connected graph on at
least 3 vertices with independence number at most `k` is Hamilton-connected. -/
theorem chvatal_erdos_hamiltonConnected {k : ℕ}
    (hcard : 3 ≤ Fintype.card V) (hconn : IsKConnected G (k + 1)) (hind : IndepNumLe G k) :
    IsHamiltonConnected G := by
  let _ := hcard
  intro u v huv
  -- Step 1: Since G is (k + 1)-connected with k + 1 ≥ 1, there exists a u-v path.
  have hdel0 : (deleteVerts G ∅).Connected := hconn.2 ∅ (by simp)
  obtain ⟨p₀⟩ := hdel0.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  let q₀ := p₀.toPath
  let L₀ : List V :=
    (q₀ : (deleteVerts G ∅).Walk ⟨u, by simp⟩ ⟨v, by simp⟩).support.map Subtype.val
  have hL₀_ne : L₀ ≠ [] := mt List.map_eq_nil_iff.mp (Walk.support_ne_nil _)
  have hL₀ : IsPathList G L₀ := {
    ne_nil := hL₀_ne
    nodup := q₀.property.support_nodup.map Subtype.val_injective
    chain := List.isChain_map_of_isChain Subtype.val (fun _ _ h => h)
      (isChain_support_walk (q₀ : (deleteVerts G ∅).Walk ⟨u, by simp⟩ ⟨v, by simp⟩))
  }
  have hL₀u : L₀.head hL₀.ne_nil = u := by
    change ((q₀ : (deleteVerts G ∅).Walk ⟨u, by simp⟩ ⟨v, by simp⟩).support.map
      Subtype.val).head hL₀_ne = u
    rw [List.head_map, Walk.head_support]
  have hL₀v : L₀.getLast hL₀.ne_nil = v := by
    change ((q₀ : (deleteVerts G ∅).Walk ⟨u, by simp⟩ ⟨v, by simp⟩).support.map
      Subtype.val).getLast hL₀_ne = v
    rw [List.getLast_map, Walk.getLast_support]
  -- Step 2: Take a longest u-v path L.
  let P : List V → Prop := fun L =>
    ∃ h : IsPathList G L, L.head h.ne_nil = u ∧ L.getLast h.ne_nil = v
  obtain ⟨L, ⟨hL, hLu, hLv⟩, hLmax⟩ := exists_longest_list
    (⟨L₀, hL₀, hL₀u, hL₀v⟩ : ∃ L, P L)
    (fun _ ⟨h, _, _⟩ => nodup_length_le_card h.nodup)
  have hLlen2 : 2 ≤ L.length := by
    have hpos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
    by_contra hlt
    have h1 : L.length = 1 := by omega
    apply huv
    rw [← hLu, ← hLv, List.head_eq_getElem_zero, List.getLast_eq_getElem]
    congr 1
    omega
  -- Step 3: If L visits all vertices, we are done.
  by_cases hcov : ∀ x : V, x ∈ L
  · exact exists_hamiltonian_walk_of_isPathList hL hLu hLv hcov
  push Not at hcov
  obtain ⟨w, hwL⟩ := hcov
  have hwS : w ∉ L.toFinset := by simpa using hwL
  let A := attachSet G L.toFinset w hwS
  -- Step 4: No two consecutive vertices on L belong to A.
  have hno_consec : ∀ i (hi : i + 1 < L.length),
      ¬ (L[i]'(by omega) ∈ A ∧ L[i + 1] ∈ A) := by
    intro i hi ⟨ha, hb⟩
    obtain ⟨_, x, hxH, hax⟩ := mem_attachSet_iff.mp ha
    obtain ⟨_, y, hyH, hby⟩ := mem_attachSet_iff.mp hb
    obtain ⟨Q, hQ, hQx, hQy, hQdisj⟩ := exists_pathList_in_Hcomp hxH hyH
    have hQdisj' : ∀ q ∈ Q, q ∉ L := fun q hq hqL => hQdisj q hq (List.mem_toFinset.mpr hqL)
    obtain ⟨L', hL', hL'u, hL'v, hlt⟩ := isPathList_detour hL hQ hQdisj' hi
      (by rw [hQx]; exact hax) (by rw [hQy]; exact hby.symm)
    have := hLmax L' ⟨hL', hL'u.trans hLu, hL'v.trans hLv⟩
    omega
  have hne_all : ∃ z ∈ L.toFinset, z ∉ A := by
    by_contra hall
    push Not at hall
    have h0 : L[0]'(by omega) ∈ A := hall _ (List.mem_toFinset.mpr (List.getElem_mem _))
    have h1 : L[1]'(by omega) ∈ A := hall _ (List.mem_toFinset.mpr (List.getElem_mem _))
    exact hno_consec 0 (by omega) ⟨h0, h1⟩
  -- Step 5: By (k + 1)-connectivity, |A| ≥ k + 1, so |A \ {v}| ≥ k.
  have hAcard : k + 1 ≤ A.card := card_attachSet_ge hwS hconn hne_all
  let A' : Finset V := A.erase v
  have hA'card : k ≤ A'.card := by
    by_cases hvA : v ∈ A
    · have hcard_eq : A'.card = A.card - 1 := Finset.card_erase_of_mem hvA
      omega
    · have : A' = A := Finset.erase_eq_of_notMem hvA
      rw [this]; omega
  have hA'_idx : ∀ a ∈ A', L.idxOf a + 1 < L.length := by
    intro a ha
    have haA : a ∈ A := Finset.mem_of_mem_erase ha
    have hav : a ≠ v := Finset.ne_of_mem_erase ha
    have haL : a ∈ L := List.mem_toFinset.mp (attachSet_subset hwS haA)
    have hia : L.idxOf a < L.length := List.idxOf_lt_length_of_mem haL
    by_contra hge
    have heq : L.idxOf a = L.length - 1 := by omega
    apply hav
    rw [← List.getElem_idxOf hia, ← hLv, List.getLast_eq_getElem]
    congr 1
  -- Step 6: Successors of A' along L together with w form an independent set of size ≥ k + 1.
  let psucc : V → V := fun x =>
    if h : L.idxOf x + 1 < L.length then L[L.idxOf x + 1] else x
  let Aplus : Finset V := A'.image psucc
  have hpsucc_eq : ∀ a (ha : a ∈ A'),
      psucc a = L[L.idxOf a + 1]'(hA'_idx a ha) := by
    intro a ha
    simp only [psucc, dif_pos (hA'_idx a ha)]
  have hpsucc_inj : Set.InjOn psucc (A' : Set V) := by
    intro a ha b hb heq
    rw [hpsucc_eq a ha, hpsucc_eq b hb] at heq
    have hidx : L.idxOf a + 1 = L.idxOf b + 1 :=
      nodup_getElem_inj hL.nodup (hA'_idx a ha) (hA'_idx b hb) heq
    have hia : L.idxOf a < L.length := by have := hA'_idx a ha; omega
    have hib : L.idxOf b < L.length := by have := hA'_idx b hb; omega
    rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]
    congr 1
    omega
  have hAplus_card : Aplus.card = A'.card := Finset.card_image_of_injOn hpsucc_inj
  have hw_not_Aplus : w ∉ Aplus := by
    intro hwmem
    rcases Finset.mem_image.mp hwmem with ⟨a, ha, rfl⟩
    rw [hpsucc_eq a ha] at hwL
    exact hwL (List.getElem_mem _)
  have hind_set : G.IsIndepSet ((insert w Aplus : Finset V) : Set V) := by
    have hw_nonadj : ∀ y ∈ Aplus, ¬ G.Adj w y := by
      intro y hy hadj
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have hia1 : L.idxOf a + 1 < L.length := hA'_idx a ha
      have hia : L.idxOf a < L.length := by omega
      have hsuccA : L[L.idxOf a + 1]'hia1 ∈ A := by
        rw [← hpsucc_eq a ha]
        exact mem_attachSet_iff.mpr ⟨List.mem_toFinset.mpr
          (by rw [hpsucc_eq a ha]; exact List.getElem_mem _), w, mem_Hcomp_self hwS, hadj.symm⟩
      exact hno_consec (L.idxOf a) hia1 ⟨by rwa [List.getElem_idxOf hia], hsuccA⟩
    have hno_chord : ∀ a (ha : a ∈ A'), ∀ b (hb : b ∈ A'),
        L.idxOf a < L.idxOf b → ¬ G.Adj (psucc a) (psucc b) := by
      intro a ha b hb hlt hadj
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb
      have hia1 : L.idxOf a + 1 < L.length := hA'_idx a ha
      have hib1 : L.idxOf b + 1 < L.length := hA'_idx b hb
      have hia : L.idxOf a < L.length := by omega
      have hib : L.idxOf b < L.length := by omega
      obtain ⟨_, x, hxH, hax⟩ := mem_attachSet_iff.mp haA
      obtain ⟨_, y, hyH, hby⟩ := mem_attachSet_iff.mp hbA
      obtain ⟨Q, hQ, hQx, hQy, hQdisj⟩ := exists_pathList_in_Hcomp hxH hyH
      have hQdisj' : ∀ q ∈ Q, q ∉ L := fun q hq hqL => hQdisj q hq (List.mem_toFinset.mpr hqL)
      rw [hpsucc_eq a ha, hpsucc_eq b hb] at hadj
      obtain ⟨L', hL', hL'u, hL'v, hlen_lt⟩ := isPathList_chordSplice hL hQ hQdisj' hlt hib1
        (by rw [List.getElem_idxOf hia, hQx]; exact hax)
        (by rw [List.getElem_idxOf hib, hQy]; exact hby.symm)
        hadj
      have := hLmax L' ⟨hL', hL'u.trans hLu, hL'v.trans hLv⟩
      omega
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
    · exact hxy rfl
    · exact hw_nonadj y hyA hadj
    · exact hw_nonadj x hxA hadj.symm
    · rcases Finset.mem_image.mp hxA with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyA with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (h ▸ rfl)
      have hia_ne : L.idxOf a ≠ L.idxOf b := by
        intro heq
        apply hab
        have hia : L.idxOf a < L.length := by have := hA'_idx a ha; omega
        have hib : L.idxOf b < L.length := by have := hA'_idx b hb; omega
        rw [← List.getElem_idxOf hia, ← List.getElem_idxOf hib]
        congr 1
      rcases lt_or_gt_of_ne hia_ne with hlt | hgt
      · exact hno_chord a ha b hb hlt hadj
      · exact hno_chord b hb a ha hgt hadj.symm
  have hle := hind (insert w Aplus) hind_set
  rw [Finset.card_insert_of_notMem hw_not_Aplus, hAplus_card] at hle
  omega

end ChvatalErdosHamiltonConnected

end BoundedTreeAlphaToughness

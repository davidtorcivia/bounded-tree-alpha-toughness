import BoundedTreeAlphaToughness.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Perm.Basic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-!
# Flexible Excursion Concatenation and Absorption

Formalization of:
1. Graph path/cycle list utilities (`walkOfChain`, `isHamiltonian_of_cycle_list`,
   `isHamiltonian_of_isHamiltonConnected`).
2. Euler tour ordering of a connected even multigraph (`exists_euler_cycle_order`, via Hierholzer).
3. Single-core flexible absorption (`absorb_one_core`): greedy edge concatenation down to `≤ b`
   paths, CDS-assisted merging into a single nontrivial path, `(b + 1)`-connectivity from the
   remaining untouched CDSs, and Chvátal–Erdős closure.
4. Full flexible absorption theorem (`flexible_absorption_hamiltonian`), inducting across all
   `N` cores (and handling `N = 1, 𝒲 = []` directly via Chvátal–Erdős) to prove `G.IsHamiltonian`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

/-! ## Section 1: Chain-to-Walk and Hamilton Cycle Helpers -/

section ChainWalkHelpers

variable {V : Type*} [DecidableEq V]

/-- Build a `SimpleGraph.Walk` from a nonempty `G.Adj`-chain list `L`. -/
def walkOfChain (G : SimpleGraph V) :
    (L : List V) → (hne : L ≠ []) → L.IsChain G.Adj →
    G.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | a :: b :: rest, _, hch =>
    have hadj : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hrest : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    let w := walkOfChain G (b :: rest) (List.cons_ne_nil b rest) hrest
    Walk.cons hadj (w.copy rfl (by simp))

omit [DecidableEq V] in
lemma walkOfChain_support (G : SimpleGraph V) :
    ∀ (L : List V) (hne : L ≠ []) (hch : L.IsChain G.Adj),
      (walkOfChain G L hne hch).support = L
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | a :: b :: rest, _, hch =>
    have ih := walkOfChain_support G (b :: rest) (List.cons_ne_nil b rest) (List.isChain_cons_cons.mp hch).2
    congrArg (a :: ·) ((Walk.support_copy _ _ _).trans ih)

omit [DecidableEq V] in
lemma walkOfChain_isPath (G : SimpleGraph V) {L : List V} (hne : L ≠ [])
    (hch : L.IsChain G.Adj) (hnd : L.Nodup) :
    (walkOfChain G L hne hch).IsPath := by
  rw [Walk.isPath_def, walkOfChain_support]
  exact hnd

/-- A simple cyclic list `L` of length `≥ 3` covering all vertices of `V` certifies `G.IsHamiltonian`. -/
theorem isHamiltonian_of_cycle_list [Fintype V] {G : SimpleGraph V}
    (L : List V) (hlen : 3 ≤ L.length) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hclose : G.Adj (L.getLast (List.ne_nil_of_length_pos (by omega)))
                    (L.head (List.ne_nil_of_length_pos (by omega))))
    (hcov : ∀ v : V, v ∈ L) : G.IsHamiltonian := by
  intro _
  rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · have hrest_ne : rest ≠ [] := by
      intro hr; simp [hr] at hlen
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch_br : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    have hlast_eq : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) := by
      simp
    have hclose' : G.Adj ((b :: rest).getLast (by simp)) a := by
      simpa [hlast_eq] using hclose
    let q0 : G.Walk b ((b :: rest).getLast (by simp)) :=
      walkOfChain G (b :: rest) (by simp) hch_br
    let q : G.Walk b a := q0.concat hclose'
    let c : G.Walk a a := Walk.cons hab q
    have hq0_supp : q0.support = b :: rest := walkOfChain_support G (b :: rest) (by simp) hch_br
    have hq_supp : q.support = (b :: rest) ++ [a] := by
      simp [q, Walk.support_concat, hq0_supp]
    have ha_not_br : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hnd_br : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
    have hq_nd : q.support.Nodup := by
      rw [hq_supp, List.nodup_append]
      refine ⟨hnd_br, List.nodup_singleton a, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy
      subst hy hxy
      exact ha_not_br hx
    have hq_path : q.IsPath := (Walk.isPath_def q).mpr hq_nd
    have hq_ham : q.IsHamiltonian := by
      refine hq_path.isHamiltonian_of_mem fun v => ?_
      rw [hq_supp, List.mem_append, List.mem_singleton]
      rcases List.mem_cons.mp (hcov v) with rfl | hv
      · exact Or.inr rfl
      · exact Or.inl hv
    have hsab_not_q : s(a, b) ∉ q.edges := by
      simp only [q, Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rintro (he | he)
      · have ha_mem : a ∈ q0.support := Walk.fst_mem_support_of_mem_edges q0 (by
          simpa using he)
        rw [hq0_supp] at ha_mem
        exact ha_not_br ha_mem
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨_, hba⟩ | ⟨_, hblast⟩
        · exact hab.ne hba.symm
        · have hlast_in_rest : (b :: rest).getLast (by simp) ∈ rest := by
            rw [List.getLast_cons hrest_ne]
            exact List.getLast_mem hrest_ne
          exact (List.nodup_cons.mp hnd_br).1 (hblast ▸ hlast_in_rest)
    have hc_cycle : c.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨(Walk.isTrail_cons hab q).mpr ⟨hq_path.isTrail, hsab_not_q⟩, by simp [c], ?_⟩
      simpa [c] using hq_nd
    refine ⟨a, c, ⟨hc_cycle, ?_⟩⟩
    intro v
    simpa [c, Walk.IsHamiltonian, Walk.support_copy] using hq_ham v

/-- Any Hamilton-connected finite graph on at least `3` vertices is Hamiltonian. -/
theorem isHamiltonian_of_isHamiltonConnected [Fintype V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hHC : IsHamiltonConnected G) : G.IsHamiltonian := by
  have h1lt : 1 < Fintype.card V := by omega
  obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card h1lt
  obtain ⟨p0, _⟩ := hHC u v huv
  have hp0_ne : ¬p0.Nil := Walk.not_nil_of_ne huv
  let w : V := p0.snd
  have huw : G.Adj u w := p0.adj_snd hp0_ne
  obtain ⟨p, hp⟩ := hHC w u huw.ne.symm
  have hlen : 3 ≤ p.support.length := by
    rw [hp.length_support]; exact hcard
  have hne : p.support ≠ [] := Walk.support_ne_nil p
  have hhead : p.support.head hne = w := Walk.head_support p
  have hlast : p.support.getLast hne = u := Walk.getLast_support p
  have hch : p.support.IsChain G.Adj := Walk.isChain_adj_support p
  refine isHamiltonian_of_cycle_list p.support hlen hp.isPath.support_nodup hch ?_ hp.mem_support
  rw [hlast, hhead]
  exact huw

end ChainWalkHelpers

/-! ## Section 2: Euler Tour of a Connected Even Multigraph -/

section EulerTour

variable {ι α : Type*} [DecidableEq ι]

/-- An oriented multigraph edge carrying opaque payload `data : α` and reversal bit `rev`. -/
structure OriEdge (ι α : Type*) where
  src : ι
  dst : ι
  data : α
  rev : Bool

/-- Recover the underlying unoriented edge `(u, v, data)` from an `OriEdge`. -/
def OriEdge.unorient (e : OriEdge ι α) : ι × ι × α :=
  if e.rev then (e.dst, e.src, e.data) else (e.src, e.dst, e.data)

/-- Degree of vertex `v` in an undirected multigraph edge list `E` (loops contribute `2`). -/
def mgDeg (E : List (ι × ι × α)) (v : ι) : ℕ :=
  (E.map (fun e => (if e.1 = v then 1 else 0) + (if e.2.1 = v then 1 else 0))).sum

lemma mgDeg_cons (e : ι × ι × α) (E : List (ι × ι × α)) (v : ι) :
    mgDeg (e :: E) v =
      (if e.1 = v then 1 else 0) + (if e.2.1 = v then 1 else 0) + mgDeg E v := rfl

lemma mgDeg_perm {E₁ E₂ : List (ι × ι × α)} (h : E₁.Perm E₂) (v : ι) :
    mgDeg E₁ v = mgDeg E₂ v :=
  (h.map _).sum_eq

/-- A nonempty cyclic list matching relation `R` on consecutive (and wrap-around) elements. -/
def IsCyclicMatch {β : Type*} (R : β → β → Prop) (Q : List β) : Prop :=
  ∃ hne : Q ≠ [], Q.IsChain R ∧ R (Q.getLast hne) (Q.head hne)

/-- A nonempty closed cyclic tour of oriented multigraph edges. -/
abbrev IsClosedTour (C : List (OriEdge ι α)) : Prop :=
  IsCyclicMatch (fun e₁ e₂ => e₁.dst = e₂.src) C

/-- A nonempty open trail from `v₀` to `w`. -/
private def IsOpenTrail (T : List (OriEdge ι α)) (v₀ w : ι) : Prop :=
  ∃ hne : T ≠ [],
    T.IsChain (fun e₁ e₂ => e₁.dst = e₂.src) ∧
    (T.head hne).src = v₀ ∧
    (T.getLast hne).dst = w

lemma isCyclicMatch_getElem {β : Type*} {R : β → β → Prop} {Q : List β}
    (hQ : IsCyclicMatch R Q) (j : Fin Q.length) :
    have hpos : 0 < Q.length := List.length_pos_of_ne_nil hQ.1
    R Q[j.1] (Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ hpos)) := by
  rcases hQ with ⟨hne, hch, hcl⟩
  have hpos : 0 < Q.length := List.length_pos_of_ne_nil hne
  by_cases hj : j.1 + 1 < Q.length
  · simp only [Nat.mod_eq_of_lt hj]
    exact List.isChain_iff_getElem.mp hch j.1 hj
  · have hj_eq : j.1 = Q.length - 1 := by omega
    have hmod : (j.1 + 1) % Q.length = 0 := by
      rw [show j.1 + 1 = Q.length by omega, Nat.mod_self]
    simp only [hmod]
    have hlast : Q[j.1] = Q.getLast hne := by
      rw [List.getLast_eq_getElem]
      congr 1
    have hhead : Q[0]'hpos = Q.head hne := (List.head_eq_getElem hne).symm
    rw [hlast, hhead]
    exact hcl

private lemma exists_remove_of_mem {β : Type*} {x : β} {L : List β} (hx : x ∈ L) :
    ∃ L' : List β, (x :: L').Perm L ∧ L'.length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨L, List.Perm.refl _, rfl⟩
    · obtain ⟨L', hperm, hlen⟩ := ih hx
      refine ⟨a :: L', (List.Perm.swap a x L').trans (hperm.cons a), by simp [hlen]⟩

private lemma exists_incident_of_mgDeg_pos {E : List (ι × ι × α)} {w : ι} (hpos : 0 < mgDeg E w) :
    ∃ e ∈ E, e.1 = w ∨ e.2.1 = w := by
  induction E with
  | nil => simp [mgDeg] at hpos
  | cons e E ih =>
    rw [mgDeg_cons] at hpos
    by_cases h1 : e.1 = w
    · exact ⟨e, by simp, Or.inl h1⟩
    · by_cases h2 : e.2.1 = w
      · exact ⟨e, by simp, Or.inr h2⟩
      · simp only [h1, h2, ↓reduceIte, zero_add] at hpos
        obtain ⟨e', he', hinc⟩ := ih hpos
        exact ⟨e', by simp [he'], hinc⟩

private lemma extend_open_trail :
    ∀ k : ℕ, ∀ (v₀ w : ι) (T : List (OriEdge ι α)) (E_rem : List (ι × ι × α)),
      E_rem.length = k →
      IsOpenTrail T v₀ w →
      (∀ x : ι, Even (mgDeg E_rem x + (if v₀ = x then 1 else 0) + (if w = x then 1 else 0))) →
      ∃ (C : List (OriEdge ι α)) (E' : List (ι × ι × α)),
        IsClosedTour C ∧
        (∃ hne : C ≠ [], (C.head hne).src = v₀) ∧
        (C.map OriEdge.unorient ++ E').Perm (T.map OriEdge.unorient ++ E_rem) ∧
        E'.length ≤ E_rem.length ∧
        (∀ x : ι, Even (mgDeg E' x)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v₀ w T E_rem hlen hT heven
    by_cases hweq : w = v₀
    · subst hweq
      rcases hT with ⟨hne, hch, hhd, hlt⟩
      refine ⟨T, E_rem, ⟨hne, hch, hlt.trans hhd.symm⟩, ⟨hne, hhd⟩, List.Perm.refl _, le_rfl, ?_⟩
      intro x
      have hx := heven x
      by_cases hxv : w = x
      · subst hxv
        simp only [↓reduceIte] at hx
        rcases hx with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      · simpa [hxv] using hx
    · have hw_odd : Odd (mgDeg E_rem w) := by
        have hw := heven w
        simp only [↓reduceIte, Ne.symm hweq, add_zero] at hw
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hw)
      have hw_pos : 0 < mgDeg E_rem w := by
        rcases hw_odd with ⟨m, hm⟩; omega
      obtain ⟨e, he_mem, he_inc⟩ := exists_incident_of_mgDeg_pos hw_pos
      obtain ⟨E_rem', hperm, hlen'⟩ := exists_remove_of_mem he_mem
      have hori : ∃ eo : OriEdge ι α, eo.src = w ∧ eo.unorient = e := by
        rcases he_inc with h1 | h2
        · exact ⟨⟨e.1, e.2.1, e.2.2, false⟩, h1, rfl⟩
        · exact ⟨⟨e.2.1, e.1, e.2.2, true⟩, h2, by simp [OriEdge.unorient]⟩
      obtain ⟨eo, heo_src, heo_un⟩ := hori
      rcases hT with ⟨hne, hch, hhd, hlt⟩
      let T' : List (OriEdge ι α) := T ++ [eo]
      have hT'_trail : IsOpenTrail T' v₀ eo.dst := by
        refine ⟨by simp [T'], ?_, ?_, ?_⟩
        · refine hch.append (List.isChain_singleton eo) ?_
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hne] at hx
          simp only [Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx hy
          exact hlt.trans heo_src.symm
        · rw [List.head_append_of_ne_nil hne]; exact hhd
        · simp [T']
      have heven' : ∀ x : ι,
          Even (mgDeg E_rem' x + (if v₀ = x then 1 else 0) + (if eo.dst = x then 1 else 0)) := by
        intro x
        have hx := heven x
        have hdeg_eq : mgDeg E_rem x =
            (if e.1 = x then 1 else 0) + (if e.2.1 = x then 1 else 0) + mgDeg E_rem' x := by
          rw [← mgDeg_perm hperm x, mgDeg_cons]
        have he_pair : (if e.1 = x then 1 else 0) + (if e.2.1 = x then 1 else 0) =
            (if w = x then 1 else 0) + (if eo.dst = x then 1 else 0) := by
          rw [← heo_un, ← heo_src]
          cases hrev : eo.rev <;> simp [OriEdge.unorient, hrev, add_comm]
        rw [hdeg_eq, he_pair] at hx
        rcases hx with ⟨m, hm⟩
        by_cases hwx : w = x <;> by_cases hdx : eo.dst = x <;> by_cases hvx : v₀ = x
        all_goals simp only [hwx, hdx, hvx, ↓reduceIte] at hm ⊢
        all_goals exact Nat.even_iff.mpr (by omega)
      have hlt_k : E_rem'.length < k := by omega
      obtain ⟨C, E', hC_tour, hC_hd, hC_perm, hE'_le, hE'_even⟩ :=
        ih E_rem'.length hlt_k v₀ eo.dst T' E_rem' rfl hT'_trail heven'
      refine ⟨C, E', hC_tour, hC_hd, ?_, hE'_le.trans (by omega), hE'_even⟩
      refine hC_perm.trans ?_
      simp only [T', List.map_append, List.map_singleton, heo_un, List.append_assoc,
        List.singleton_append]
      exact hperm.append_left _

private lemma extract_closed_tour {E : List (ι × ι × α)} (heven : ∀ x : ι, Even (mgDeg E x))
    {v₀ : ι} {e₀ : ι × ι × α} (he₀ : e₀ ∈ E) (hinc : e₀.1 = v₀ ∨ e₀.2.1 = v₀) :
    ∃ (C : List (OriEdge ι α)) (E' : List (ι × ι × α)),
      IsClosedTour C ∧
      (∃ hne : C ≠ [], (C.head hne).src = v₀) ∧
      (C.map OriEdge.unorient ++ E').Perm E ∧
      E'.length < E.length ∧
      (∀ x : ι, Even (mgDeg E' x)) := by
  obtain ⟨E_rem, hperm, hlen⟩ := exists_remove_of_mem he₀
  have hori : ∃ eo : OriEdge ι α, eo.src = v₀ ∧ eo.unorient = e₀ := by
    rcases hinc with h1 | h2
    · exact ⟨⟨e₀.1, e₀.2.1, e₀.2.2, false⟩, h1, rfl⟩
    · exact ⟨⟨e₀.2.1, e₀.1, e₀.2.2, true⟩, h2, by simp [OriEdge.unorient]⟩
  obtain ⟨eo, heo_src, heo_un⟩ := hori
  have hT : IsOpenTrail [eo] v₀ eo.dst := ⟨by simp, List.isChain_singleton eo, heo_src, rfl⟩
  have heven' : ∀ x : ι,
      Even (mgDeg E_rem x + (if v₀ = x then 1 else 0) + (if eo.dst = x then 1 else 0)) := by
    intro x
    have hx := heven x
    have hdeg_eq : mgDeg E x =
        (if e₀.1 = x then 1 else 0) + (if e₀.2.1 = x then 1 else 0) + mgDeg E_rem x := by
      rw [← mgDeg_perm hperm x, mgDeg_cons]
    have he_pair : (if e₀.1 = x then 1 else 0) + (if e₀.2.1 = x then 1 else 0) =
        (if v₀ = x then 1 else 0) + (if eo.dst = x then 1 else 0) := by
      rw [← heo_un, ← heo_src]
      cases hrev : eo.rev <;> simp [OriEdge.unorient, hrev, add_comm]
    rw [hdeg_eq, he_pair] at hx
    rcases hx with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  obtain ⟨C, E', hC_tour, hC_hd, hC_perm, hE'_le, hE'_even⟩ :=
    extend_open_trail E_rem.length v₀ eo.dst [eo] E_rem rfl hT heven'
  refine ⟨C, E', hC_tour, hC_hd, ?_, by omega, hE'_even⟩
  refine hC_perm.trans ?_
  simpa [heo_un] using hperm

omit [DecidableEq ι] in
private lemma isClosedTour_exists_src_of_mem {C : List (OriEdge ι α)} (hC : IsClosedTour C)
    {u : ι} {e : OriEdge ι α} (he : e ∈ C) (hu : e.src = u ∨ e.dst = u) :
    ∃ e' ∈ C, e'.src = u := by
  rcases hu with hsrc | hdst
  · exact ⟨e, he, hsrc⟩
  · rcases hC with ⟨hne, hch, hclose⟩
    rcases List.append_of_mem he with ⟨pre, suf, rfl⟩
    cases suf with
    | nil =>
      refine ⟨(pre ++ [e]).head hne, List.head_mem hne, ?_⟩
      have hlast : (pre ++ [e]).getLast hne = e := by simp
      rw [← hclose, hlast, hdst]
    | cons e2 suf' =>
      refine ⟨e2, by simp, ?_⟩
      have hadj : e.dst = e2.src := (List.isChain_append_cons_cons.mp hch).2.1
      rw [← hadj, hdst]

/-- Rotate any cyclic match `Q` so that a specified element `a ∈ Q` becomes its head. -/
lemma rotate_isCyclicMatch {β : Type*} {R : β → β → Prop} {Q : List β}
    (hQ : IsCyclicMatch R Q) {a : β} (ha : a ∈ Q) :
    ∃ Q' : List β, Q'.Perm Q ∧ IsCyclicMatch R Q' ∧ ∃ hne : Q' ≠ [], Q'.head hne = a := by
  rcases hQ with ⟨hne, hch, hclose⟩
  rcases List.append_of_mem ha with ⟨pre, suf, rfl⟩
  let Q' : List β := (a :: suf) ++ pre
  have hQ'_perm : Q'.Perm (pre ++ a :: suf) := List.perm_append_comm
  have hQ'_ne : Q' ≠ [] := by simp [Q']
  have hQ'_hd : Q'.head hQ'_ne = a := by simp [Q']
  cases pre with
  | nil =>
    exact ⟨Q', hQ'_perm, ⟨hQ'_ne, by simpa [Q'] using hch, by simpa [Q'] using hclose⟩,
      ⟨hQ'_ne, hQ'_hd⟩⟩
  | cons p pre' =>
    have hch1 : (p :: pre' ++ [a]).IsChain R := (List.isChain_split.mp hch).1
    have hch2 : (a :: suf).IsChain R := (List.isChain_split.mp hch).2
    have hch_pre : (p :: pre').IsChain R := hch1.left_of_append
    have hpre_last_a : R ((p :: pre').getLast (by simp)) a := by
      have := hch1.rel_getLast_head_of_append (by simp) (by simp)
      simpa using this
    have hsuf_last_p : R ((a :: suf).getLast (by simp)) p := by
      have h1 : ((p :: pre') ++ (a :: suf)).getLast hne = (a :: suf).getLast (by simp) :=
        List.getLast_append_of_ne_nil _ (by simp)
      have h2 : ((p :: pre') ++ (a :: suf)).head hne = p := by simp
      have hc := hclose
      rw [h1, h2] at hc
      exact hc
    have hQ'_ch : Q'.IsChain R := by
      refine hch2.append hch_pre ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (by simp)] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact hsuf_last_p
    have hQ'_close : R (Q'.getLast hQ'_ne) (Q'.head hQ'_ne) := by
      have h1 : Q'.getLast hQ'_ne = (p :: pre').getLast (by simp) :=
        List.getLast_append_of_ne_nil _ (by simp)
      rw [h1, hQ'_hd]
      exact hpre_last_a
    exact ⟨Q', hQ'_perm, ⟨hQ'_ne, hQ'_ch, hQ'_close⟩, ⟨hQ'_ne, hQ'_hd⟩⟩

/-- Rotate any cyclic match `Q` so that a specified cyclic-adjacent pair `(x, y)` becomes the
wrap-around pair `(Q'.getLast, Q'.head)`, while preserving all cyclic-adjacent pairs. -/
lemma rotate_isCyclicMatch_to_pair {β : Type*} {R : β → β → Prop} {Q : List β}
    (hQ : IsCyclicMatch R Q) {j : Fin Q.length} :
    ∃ Q' : List β, Q'.Perm Q ∧ IsCyclicMatch R Q' ∧
      (∃ hne : Q' ≠ [],
        Q'.getLast hne = Q[j.1] ∧
        Q'.head hne = Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2))) ∧
      (∀ P_rel : β → β → Prop,
        (∃ idx : Fin Q.length, P_rel Q[idx.1]
          (Q[(idx.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)))) →
        ∃ idx' : Fin Q'.length, P_rel Q'[idx'.1]
          (Q'[(idx'.1 + 1) % Q'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx'.2)))) := by
  rcases hQ with ⟨hne, hch, hclose⟩
  have hpos : 0 < Q.length := List.length_pos_of_ne_nil hne
  by_cases hj : j.1 + 1 < Q.length
  · let k := j.1 + 1
    let pre := Q.take k
    let suf := Q.drop k
    have hQ_eq : pre ++ suf = Q := List.take_append_drop k Q
    have hlen_pre : pre.length = k := List.length_take_of_le (by omega)
    have hlen_suf : suf.length = Q.length - k := List.length_drop
    have hpre_ne : pre ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsuf_ne : suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    let Q' := suf ++ pre
    have hQ'_ne : Q' ≠ [] := List.append_ne_nil_of_left_ne_nil hsuf_ne pre
    have hQ'_perm : Q'.Perm Q := List.perm_append_comm.trans (by rw [hQ_eq])
    have hQ'_len : Q'.length = Q.length := hQ'_perm.length_eq
    have hch_split : (pre ++ suf).IsChain R := by rwa [hQ_eq]
    have hch_pre : pre.IsChain R := hch_split.left_of_append
    have hch_suf : suf.IsChain R := hch_split.right_of_append
    have hpre_suf : R (pre.getLast hpre_ne) (suf.head hsuf_ne) :=
      hch_split.rel_getLast_head_of_append hpre_ne hsuf_ne
    have hsuf_pre : R (suf.getLast hsuf_ne) (pre.head hpre_ne) := by
      have h1 : Q.getLast hne = suf.getLast hsuf_ne := by
        have := List.getLast_append_of_ne_nil (l := pre) (by rw [hQ_eq]; exact hne) hsuf_ne
        grind
      have h2 : Q.head hne = pre.head hpre_ne := by
        have := List.head_append_of_ne_nil (l' := suf) (w₁ := by rw [hQ_eq]; exact hne) hpre_ne
        grind
      have hc := hclose
      rw [h1, h2] at hc
      exact hc
    have hQ'_ch : Q'.IsChain R := by
      refine hch_suf.append hch_pre ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hsuf_ne] at hx
      rw [List.head?_eq_some_head hpre_ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact hsuf_pre
    have hQ'_close : R (Q'.getLast hQ'_ne) (Q'.head hQ'_ne) := by
      rw [List.getLast_append_of_ne_nil _ hpre_ne, List.head_append_of_ne_nil hsuf_ne]
      exact hpre_suf
    have hrot_get : ∀ t : ℕ, (ht : t < Q'.length) →
        Q'[t] = Q[(t + k) % Q.length]'(Nat.mod_lt _ hpos) := by
      intro t ht
      by_cases hts : t < suf.length
      · have hmod : (t + k) % Q.length = t + k := Nat.mod_eq_of_lt (by omega)
        simp only [Q', List.getElem_append_left hts, suf, List.getElem_drop, hmod]
        congr 1; omega
      · have hmod : (t + k) % Q.length = t - suf.length := by
          have : t + k = (t - suf.length) + Q.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [Q', List.getElem_append_right (Nat.le_of_not_lt hts), pre, List.getElem_take,
          hmod]
    refine ⟨Q', hQ'_perm, ⟨hQ'_ne, hQ'_ch, hQ'_close⟩, ⟨hQ'_ne, ?_, ?_⟩, ?_⟩
    · rw [List.getLast_append_of_ne_nil _ hpre_ne, List.getLast_eq_getElem]
      simp only [hlen_pre, pre, List.getElem_take]
      congr 1
    · rw [List.head_append_of_ne_nil hsuf_ne, List.head_eq_getElem]
      simp only [Nat.mod_eq_of_lt hj, suf, List.getElem_drop, k, Nat.add_zero]
    · rintro P_rel ⟨idx, hidx⟩
      let t : ℕ := if k ≤ idx.1 then idx.1 - k else idx.1 + (Q.length - k)
      have ht_lt : t < Q'.length := by
        rw [hQ'_len]; simp only [t]; split_ifs <;> omega
      have ht_mod : (t + k) % Q.length = idx.1 := by
        simp only [t]
        split_ifs with hle
        · rw [show idx.1 - k + k = idx.1 by omega, Nat.mod_eq_of_lt idx.2]
        · rw [show idx.1 + (Q.length - k) + k = idx.1 + Q.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.2]
      have ht1_mod : ((t + 1) % Q'.length + k) % Q.length = (idx.1 + 1) % Q.length := by
        rw [hQ'_len, Nat.mod_add_mod]
        have : t + 1 + k = (t + k) + 1 := by omega
        rw [this, ← Nat.mod_add_mod, ht_mod]
      refine ⟨⟨t, ht_lt⟩, ?_⟩
      rw [hrot_get t ht_lt, hrot_get ((t + 1) % Q'.length) (Nat.mod_lt _ (by omega))]
      simp only [ht_mod, ht1_mod]
      exact hidx
  · have hj_eq : j.1 = Q.length - 1 := by omega
    have hmod : (j.1 + 1) % Q.length = 0 := by
      rw [show j.1 + 1 = Q.length by omega, Nat.mod_self]
    refine ⟨Q, List.Perm.refl _, ⟨hne, hch, hclose⟩, ⟨hne, ?_, ?_⟩, fun _ h => h⟩
    · rw [List.getLast_eq_getElem]; congr 1; omega
    · simp only [hmod]; exact List.head_eq_getElem hne

omit [DecidableEq ι] in
private lemma rotate_closed_tour {C : List (OriEdge ι α)} (hC : IsClosedTour C)
    {u : ι} {e : OriEdge ι α} (he : e ∈ C) (hu : e.src = u ∨ e.dst = u) :
    ∃ C' : List (OriEdge ι α), C'.Perm C ∧ IsClosedTour C' ∧
      (∃ hne : C' ≠ [], (C'.head hne).src = u) := by
  obtain ⟨e', he', he'_src⟩ := isClosedTour_exists_src_of_mem hC he hu
  obtain ⟨C', hperm, htour, hne, hhd⟩ := rotate_isCyclicMatch hC he'
  exact ⟨C', hperm, htour, hne, hhd ▸ he'_src⟩

omit [DecidableEq ι] in
private lemma splice_closed_tours {C₁ C₂ : List (OriEdge ι α)} {u : ι}
    (hC₁ : IsClosedTour C₁) (hC₂ : IsClosedTour C₂)
    (h₁ : ∃ hne : C₁ ≠ [], (C₁.head hne).src = u)
    (h₂ : ∃ hne : C₂ ≠ [], (C₂.head hne).src = u) :
    IsClosedTour (C₁ ++ C₂) ∧ (∃ hne : C₁ ++ C₂ ≠ [], ((C₁ ++ C₂).head hne).src = u) := by
  rcases hC₁ with ⟨hne1, hch1, hcl1⟩
  rcases hC₂ with ⟨hne2, hch2, hcl2⟩
  rcases h₁ with ⟨_, hhd1⟩
  rcases h₂ with ⟨_, hhd2⟩
  have hne : C₁ ++ C₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 C₂
  have hch : (C₁ ++ C₂).IsChain (fun a b => a.dst = b.src) := by
    refine hch1.append hch2 ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast hne1] at hx
    rw [List.head?_eq_some_head hne2] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst hx hy
    rw [hcl1, hhd1, hhd2]
  have hcl : ((C₁ ++ C₂).getLast hne).dst = ((C₁ ++ C₂).head hne).src := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hcl2, hhd2, hhd1]
  have hhd : ((C₁ ++ C₂).head hne).src = u := by
    rw [List.head_append_of_ne_nil hne1]; exact hhd1
  exact ⟨⟨hne, hch, hcl⟩, ⟨hne, hhd⟩⟩

/-- Simple adjacency graph induced by an undirected multigraph edge list `E`. -/
def mgSimpleGraph (E : List (ι × ι × α)) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, (e.1 = u ∧ e.2.1 = v) ∨ (e.1 = v ∧ e.2.1 = u)
  symm := ⟨by
    rintro u v ⟨hne, e, he, h | h⟩
    · exact ⟨hne.symm, e, he, Or.inr h⟩
    · exact ⟨hne.symm, e, he, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Hierholzer's theorem for finite connected even multigraphs. -/
theorem exists_euler_cycle_abstract (E : List (ι × ι × α)) (hE_ne : E ≠ [])
    (heven : ∀ x : ι, Even (mgDeg E x))
    (hconn : ∀ u v : ι, (∃ e ∈ E, e.1 = u ∨ e.2.1 = u) →
      (∃ e ∈ E, e.1 = v ∨ e.2.1 = v) → (mgSimpleGraph E).Reachable u v) :
    ∃ C : List (OriEdge ι α),
      IsClosedTour C ∧ (C.map OriEdge.unorient).Perm E := by
  have hloop : ∀ k : ℕ, ∀ (C : List (OriEdge ι α)) (E_rem : List (ι × ι × α)),
      E_rem.length = k →
      IsClosedTour C →
      (C.map OriEdge.unorient ++ E_rem).Perm E →
      (∀ x : ι, Even (mgDeg E_rem x)) →
      ∃ C_full : List (OriEdge ι α),
        IsClosedTour C_full ∧ (C_full.map OriEdge.unorient).Perm E := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro C E_rem hlen hC hperm hE_rem_even
      cases E_rem with
      | nil =>
        exact ⟨C, hC, by simpa using hperm⟩
      | cons e0 E_tail =>
        let E_rem' := e0 :: E_tail
        let S : Set ι := {v | ∃ c ∈ C, c.src = v ∨ c.dst = v}
        have ⟨hC_ne, _, _⟩ := hC
        have hv0_in_S : (C.head hC_ne).src ∈ S := ⟨C.head hC_ne, List.head_mem hC_ne, Or.inl rfl⟩
        have hC_sub_E : ∀ c ∈ C, c.unorient ∈ E := fun c hc =>
          hperm.subset (List.mem_append_left _ (List.mem_map_of_mem hc))
        have hErem_sub_E : ∀ e ∈ E_rem', e ∈ E := fun e he =>
          hperm.subset (List.mem_append_right _ he)
        have hv0_touched : ∃ e ∈ E, e.1 = (C.head hC_ne).src ∨ e.2.1 = (C.head hC_ne).src := by
          refine ⟨(C.head hC_ne).unorient, hC_sub_E _ (List.head_mem hC_ne), ?_⟩
          cases hrev : (C.head hC_ne).rev <;> simp [OriEdge.unorient, hrev]
        have he0_touched : ∃ e ∈ E, e.1 = e0.1 ∨ e.2.1 = e0.1 :=
          ⟨e0, hErem_sub_E e0 (by simp [E_rem']), Or.inl rfl⟩
        have hshared : ∃ u : ι, (∃ c ∈ C, c.src = u ∨ c.dst = u) ∧
            (∃ e ∈ E_rem', e.1 = u ∨ e.2.1 = u) := by
          by_cases h0 : e0.1 ∈ S
          · exact ⟨e0.1, h0, ⟨e0, by simp [E_rem'], Or.inl rfl⟩⟩
          · obtain ⟨w⟩ := hconn (C.head hC_ne).src e0.1 hv0_touched he0_touched
            have hwalk_cross : ∀ {a b : ι} (p : (mgSimpleGraph E).Walk a b),
                a ∈ S → b ∉ S → ∃ x y : ι, x ∈ S ∧ y ∉ S ∧ (mgSimpleGraph E).Adj x y := by
              intro a b p
              induction p with
              | nil => intro ha hb; exact absurd ha hb
              | @cons x y z hxy q ihq =>
                intro hx hz
                by_cases hy : y ∈ S
                · exact ihq hy hz
                · exact ⟨x, y, hx, hy, hxy⟩
            obtain ⟨x, y, hxS, hyS, _, e, heE, hexy⟩ := hwalk_cross w hv0_in_S h0
            have he_in_perm := hperm.symm.subset heE
            rw [List.mem_append, List.mem_map] at he_in_perm
            rcases he_in_perm with ⟨c, hcC, hcu⟩ | he_rem
            · exfalso
              have hy_in_c : c.src = y ∨ c.dst = y := by
                rcases hexy with ⟨_, hy'⟩ | ⟨hy', _⟩
                · rw [← hcu] at hy'
                  cases hrev : c.rev <;> simp [OriEdge.unorient, hrev] at hy'
                  · exact Or.inr hy'
                  · exact Or.inl hy'
                · rw [← hcu] at hy'
                  cases hrev : c.rev <;> simp [OriEdge.unorient, hrev] at hy'
                  · exact Or.inl hy'
                  · exact Or.inr hy'
              exact hyS ⟨c, hcC, hy_in_c⟩
            · refine ⟨x, hxS, e, he_rem, ?_⟩
              rcases hexy with ⟨hx', _⟩ | ⟨_, hx'⟩
              · exact Or.inl hx'
              · exact Or.inr hx'
        obtain ⟨u, ⟨c, hcC, hcu⟩, ⟨eu, heu_mem, heu_inc⟩⟩ := hshared
        obtain ⟨C_rot, hC_rot_perm, hC_rot_tour, hC_rot_hd⟩ := rotate_closed_tour hC hcC hcu
        obtain ⟨C2, E_rem2, hC2_tour, hC2_hd, hC2_perm, hlen2, hE2_even⟩ :=
          extract_closed_tour hE_rem_even heu_mem heu_inc
        obtain ⟨hSplice_tour, _⟩ := splice_closed_tours hC_rot_tour hC2_tour hC_rot_hd hC2_hd
        have hperm_new : ((C_rot ++ C2).map OriEdge.unorient ++ E_rem2).Perm E := by
          rw [List.map_append, List.append_assoc]
          exact ((hC_rot_perm.map _).append hC2_perm).trans hperm
        exact ih E_rem2.length (by omega) (C_rot ++ C2) E_rem2 rfl hSplice_tour hperm_new hE2_even
  cases E with
  | nil => exact absurd rfl hE_ne
  | cons e0 E_tail =>
    obtain ⟨C0, E_rem0, hC0_tour, _, hC0_perm, _, hE0_even⟩ :=
      extract_closed_tour heven (e₀ := e0) (v₀ := e0.1) (by simp) (Or.inl rfl)
    exact hloop E_rem0.length C0 E_rem0 rfl hC0_tour hC0_perm hE0_even

/-- Core index of a vertex relative to disjoint cores `P : Fin N → Finset V` (`N ≥ 1`). -/
private noncomputable def absCoreOf {V : Type*} [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Finset V) (v : V) : Fin N :=
  if h : ∃ i : Fin N, v ∈ P i then Classical.choose h else ⟨0, by omega⟩

private lemma absCoreOf_eq_of_mem {V : Type*} [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    {i : Fin N} {v : V} (hv : v ∈ P i) : absCoreOf hN P v = i := by
  have hex : ∃ j : Fin N, v ∈ P j := ⟨i, hv⟩
  simp only [absCoreOf, dif_pos hex]
  by_contra hne
  exact Finset.disjoint_left.mp (hP _ _ hne) (Classical.choose_spec hex) hv

private lemma mem_core_absCoreOf {V : Type*} [DecidableEq V] {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} {v : V} (hv : v ∈ Finset.univ.biUnion P) :
    v ∈ P (absCoreOf hN P v) := by
  have hex : ∃ j : Fin N, v ∈ P j := by simpa [Finset.mem_biUnion] using hv
  simp only [absCoreOf, dif_pos hex]
  exact Classical.choose_spec hex

/-- Two paths `q₁, q₂` meet at an auxiliary edge inside some core `P i` with `i ∈ S`. -/
def SameCorePair {V : Type*} {N : ℕ} (P : Fin N → Finset V) (S : Finset (Fin N))
    (q₁ q₂ : List V) : Prop :=
  ∃ i ∈ S, ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [], q₁.getLast h1 ∈ P i ∧ q₂.head h2 ∈ P i

/-- Union of vertex sets of a list of paths. -/
def listPathVerts {V : Type*} [DecidableEq V] (L : List (List V)) : Finset V :=
  L.foldr (fun q acc => q.toFinset ∪ acc) ∅

lemma mem_listPathVerts {V : Type*} [DecidableEq V] {L : List (List V)} {v : V} :
    v ∈ listPathVerts L ↔ ∃ q ∈ L, v ∈ q := by
  induction L with
  | nil => simp [listPathVerts]
  | cons q L ih =>
    simp only [listPathVerts, List.foldr_cons, mem_union, List.mem_toFinset, List.mem_cons]
    change v ∈ q ∨ v ∈ listPathVerts L ↔ _
    rw [ih]
    grind

lemma listPathVerts_append {V : Type*} [DecidableEq V] (L₁ L₂ : List (List V)) :
    listPathVerts (L₁ ++ L₂) = listPathVerts L₁ ∪ listPathVerts L₂ := by
  induction L₁ with
  | nil => simp [listPathVerts]
  | cons q L₁ ih =>
    simp only [listPathVerts, List.cons_append, List.foldr_cons]
    change q.toFinset ∪ listPathVerts (L₁ ++ L₂) = (q.toFinset ∪ listPathVerts L₁) ∪ listPathVerts L₂
    rw [ih, Finset.union_assoc]

lemma listPathVerts_perm {V : Type*} [DecidableEq V] {L₁ L₂ : List (List V)} (h : L₁.Perm L₂) :
    listPathVerts L₁ = listPathVerts L₂ := by
  ext v
  simp only [mem_listPathVerts]
  exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, h.subset hq, hv⟩, fun ⟨q, hq, hv⟩ => ⟨q, h.symm.subset hq, hv⟩⟩

/-- Simple core graph associated to a list `𝒲` of paths between cores `P : Fin N → Finset V`. -/
def pathCoreGraph {V : Type*} {N : ℕ} (P : Fin N → Finset V) (𝒲 : List (List V)) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ p ∈ 𝒲, ∃ hne : p ≠ [],
    (p.head hne ∈ P i ∧ p.getLast hne ∈ P j) ∨ (p.head hne ∈ P j ∧ p.getLast hne ∈ P i)
  symm := ⟨by
    rintro i j ⟨hne, p, hp, hne', h | h⟩
    · exact ⟨hne.symm, p, hp, hne', Or.inr h⟩
    · exact ⟨hne.symm, p, hp, hne', Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Cyclic Euler-tour ordering and orientation of a nonempty family `𝒲` of pairwise vertex-disjoint
core-to-core paths whose contracted core multigraph on `Fin N` is connected and even. -/
theorem exists_euler_cycle_order {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (𝒲 : List (List V)) (h𝒲_ne : 𝒲 ≠ [])
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N,
      Even ((𝒲.map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
        else 0)).sum)) :
    ∃ Q : List (List V),
      IsCyclicMatch (SameCorePair P Finset.univ) Q ∧
      (∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) ∧
      Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
      listPathVerts Q = listPathVerts 𝒲 ∧
      (∀ i : Fin N, ∃ j : Fin Q.length,
        SameCorePair P {i} Q[j.1]
          (Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)))) := by
  classical
  let toEdge : List V → Fin N × Fin N × List V := fun p =>
    if hne : p ≠ [] then
      (absCoreOf hN P (p.head hne), absCoreOf hN P (p.getLast hne), p)
    else (⟨0, by omega⟩, ⟨0, by omega⟩, p)
  let E : List (Fin N × Fin N × List V) := 𝒲.map toEdge
  have hE_ne : E ≠ [] := by simp [E, h𝒲_ne]
  have hE_deg : ∀ i : Fin N, mgDeg E i =
      (𝒲.map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
        else 0)).sum := by
    intro i
    simp only [mgDeg, E, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hp; omega)
    simp only [Function.comp_apply, toEdge, dif_pos hne]
    have hep := h𝒲_ep p hp hne
    have h1 : absCoreOf hN P (p.head hne) = i ↔ p.head hne ∈ P i :=
      ⟨fun h => h ▸ mem_core_absCoreOf hN hep.1, fun h => absCoreOf_eq_of_mem hN hP_disj h⟩
    have h2 : absCoreOf hN P (p.getLast hne) = i ↔ p.getLast hne ∈ P i :=
      ⟨fun h => h ▸ mem_core_absCoreOf hN hep.2, fun h => absCoreOf_eq_of_mem hN hP_disj h⟩
    simp [h1, h2]
  have hE_even : ∀ i : Fin N, Even (mgDeg E i) := fun i => by rw [hE_deg i]; exact h𝒲_even i
  have hE_conn : ∀ u v : Fin N, (∃ e ∈ E, e.1 = u ∨ e.2.1 = u) →
      (∃ e ∈ E, e.1 = v ∨ e.2.1 = v) → (mgSimpleGraph E).Reachable u v := by
    intro u v _ _
    refine (h𝒲_conn.mono ?_) u v
    rintro a b ⟨hab, p, hp, hne, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · refine ⟨hab, toEdge p, List.mem_map_of_mem hp, Or.inl ?_⟩
      simp only [toEdge, dif_pos hne]
      exact ⟨absCoreOf_eq_of_mem hN hP_disj ha, absCoreOf_eq_of_mem hN hP_disj hb⟩
    · refine ⟨hab, toEdge p, List.mem_map_of_mem hp, Or.inr ?_⟩
      simp only [toEdge, dif_pos hne]
      exact ⟨absCoreOf_eq_of_mem hN hP_disj ha, absCoreOf_eq_of_mem hN hP_disj hb⟩
  obtain ⟨C, hC_tour, hC_perm⟩ := exists_euler_cycle_abstract E hE_ne hE_even hE_conn
  let orientPath : OriEdge (Fin N) (List V) → List V := fun e =>
    if e.rev then e.data.reverse else e.data
  let Q : List (List V) := C.map orientPath
  have hC_data_perm : (C.map OriEdge.data).Perm 𝒲 := by
    have h1 : (C.map (fun e => e.unorient.2.2)).Perm (E.map (fun x => x.2.2)) := by
      have hm := hC_perm.map (fun x : Fin N × Fin N × List V => x.2.2)
      rw [List.map_map] at hm
      exact hm
    have h2 : C.map (fun e => e.unorient.2.2) = C.map OriEdge.data := by
      refine List.map_congr_left fun e _ => ?_
      cases hrev : e.rev <;> simp [OriEdge.unorient, hrev]
    have h3 : E.map (fun x => x.2.2) = 𝒲 := by
      simp only [E, List.map_map]
      conv_rhs => rw [← List.map_id 𝒲]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, toEdge, id_eq]
      split_ifs <;> rfl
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
      have hsrc : absCoreOf hN P (p.head hne) = c.src := by
        have := congrArg Prod.fst hp_eq
        simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      have hdst : absCoreOf hN P (p.getLast hne) = c.dst := by
        have := congrArg (fun x => x.2.1) hp_eq
        simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      refine ⟨hne_o, ?_, ?_⟩
      · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte]
        have hhd_eq : c.data.head hne_c = p.head hne := by subst hdata_eq; rfl
        rw [hhd_eq, ← hsrc]
        exact mem_core_absCoreOf hN hep.1
      · simp only [orientPath, hrev, Bool.false_eq_true, ↓reduceIte]
        have hlt_eq : c.data.getLast hne_c = p.getLast hne := by subst hdata_eq; rfl
        rw [hlt_eq, ← hdst]
        exact mem_core_absCoreOf hN hep.2
    · have hne_o : orientPath c ≠ [] := by simp [orientPath, hrev, hne_c]
      have hsrc : absCoreOf hN P (p.getLast hne) = c.src := by
        have := congrArg (fun x => x.2.1) hp_eq
        simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      have hdst : absCoreOf hN P (p.head hne) = c.dst := by
        have := congrArg Prod.fst hp_eq
        simpa [toEdge, hne, OriEdge.unorient, hrev] using this
      refine ⟨hne_o, ?_, ?_⟩
      · simp only [orientPath, hrev, ↓reduceIte]
        rw [List.head_reverse]
        have hlt_eq : c.data.getLast hne_c = p.getLast hne := by subst hdata_eq; rfl
        rw [hlt_eq, ← hsrc]
        exact mem_core_absCoreOf hN hep.2
      · simp only [orientPath, hrev, ↓reduceIte]
        rw [List.getLast_reverse]
        have hhd_eq : c.data.head hne_c = p.head hne := by subst hdata_eq; rfl
        rw [hhd_eq, ← hdst]
        exact mem_core_absCoreOf hN hep.1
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
  have hQ_pw : Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
    have hpw_data : (C.map OriEdge.data).Pairwise (fun p q => Disjoint p.toFinset q.toFinset) :=
      (hC_data_perm.pairwise_iff (fun h => h.symm)).mpr h𝒲_pw
    have hpw_C : C.Pairwise (fun c₁ c₂ => Disjoint c₁.data.toFinset c₂.data.toFinset) :=
      (List.pairwise_map (R := fun p q : List V => Disjoint p.toFinset q.toFinset)).mp hpw_data
    rw [List.pairwise_map]
    refine hpw_C.imp fun {c₁ c₂} hdisj => ?_
    have h1 : (orientPath c₁).toFinset = c₁.data.toFinset := by
      cases hrev : c₁.rev <;> simp [orientPath, hrev]
    have h2 : (orientPath c₂).toFinset = c₂.data.toFinset := by
      cases hrev : c₂.rev <;> simp [orientPath, hrev]
    rw [h1, h2]
    exact hdisj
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
  rcases hC_tour with ⟨hC_ne, hC_ch, hC_cl⟩
  have hQ_ne : Q ≠ [] := by simp [Q, hC_ne]
  have hQ_pair : ∀ c₁ c₂, c₁ ∈ C → c₂ ∈ C → c₁.dst = c₂.src →
      SameCorePair P {c₁.dst} (orientPath c₁) (orientPath c₂) := by
    intro c₁ c₂ hc₁ hc₂ heq
    obtain ⟨hne1, _, hdst1⟩ := hC_edge_in c₁ hc₁
    obtain ⟨hne2, hsrc2, _⟩ := hC_edge_in c₂ hc₂
    exact ⟨c₁.dst, Finset.mem_singleton_self _, hne1, hne2, hdst1, heq ▸ hsrc2⟩
  have hQ_match : IsCyclicMatch (SameCorePair P Finset.univ) Q := by
    refine ⟨hQ_ne, ?_, ?_⟩
    · rw [List.isChain_map]
      refine List.IsChain.imp_of_mem_imp (fun c₁ c₂ hc₁ hc₂ heq => ?_) hC_ch
      rcases hQ_pair c₁ c₂ hc₁ hc₂ heq with ⟨i, _, h1, h2, hm1, hm2⟩
      exact ⟨i, Finset.mem_univ i, h1, h2, hm1, hm2⟩
    · have hlt : Q.getLast hQ_ne = orientPath (C.getLast hC_ne) := List.getLast_map hQ_ne
      have hhd : Q.head hQ_ne = orientPath (C.head hC_ne) := List.head_map hQ_ne
      rw [hlt, hhd]
      rcases hQ_pair (C.getLast hC_ne) (C.head hC_ne) (List.getLast_mem hC_ne)
          (List.head_mem hC_ne) hC_cl with ⟨i, _, h1, h2, hm1, hm2⟩
      exact ⟨i, Finset.mem_univ i, h1, h2, hm1, hm2⟩
  refine ⟨Q, hQ_match, hQ_props, hQ_pw, hQ_verts, ?_⟩
  -- Every core i : Fin N is touched by some path in 𝒲, hence appears at some transition of Q
  intro i
  have hi_touched : ∃ c ∈ C, c.src = i ∨ c.dst = i := by
    have hex_W : ∃ p ∈ 𝒲, ∃ hne : p ≠ [], p.head hne ∈ P i ∨ p.getLast hne ∈ P i := by
      by_cases hN1 : N = 1
      · rcases List.exists_mem_of_ne_nil 𝒲 h𝒲_ne with ⟨p, hp⟩
        have hne : p ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p hp; omega)
        have hm := mem_core_absCoreOf hN (h𝒲_ep p hp hne).1
        have heq : absCoreOf hN P (p.head hne) = i := by
          ext; omega
        exact ⟨p, hp, hne, Or.inl (heq ▸ hm)⟩
      · have h1lt : 1 < N := by omega
        have hne0 : ∃ j : Fin N, j ≠ i := by
          by_cases hi0 : i.1 = 0
          · exact ⟨⟨1, h1lt⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        obtain ⟨j, hji⟩ := hne0
        obtain ⟨w⟩ := h𝒲_conn i j
        have hw_ne : ¬w.Nil := Walk.not_nil_of_ne hji.symm
        rcases w.adj_snd hw_ne with ⟨_, p, hp, hne, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact ⟨p, hp, hne, Or.inl h1⟩
        · exact ⟨p, hp, hne, Or.inr h2⟩
    rcases hex_W with ⟨p, hpW, hne, hp_in⟩
    rcases List.mem_map.mp (hC_data_perm.symm.subset hpW) with ⟨c, hcC, hcdata⟩
    refine ⟨c, hcC, ?_⟩
    have hc_in_E : c.unorient ∈ E := hC_perm.subset (List.mem_map_of_mem hcC)
    rcases List.mem_map.mp hc_in_E with ⟨p', hp'W, hp'_eq⟩
    have hne' : p' ≠ [] := List.ne_nil_of_length_pos (by have := h𝒲_len p' hp'W; omega)
    have hp'_eq_p : p' = p := by
      have := congrArg (fun x => x.2.2) hp'_eq
      cases hrev : c.rev <;> simp [toEdge, hne', OriEdge.unorient, hrev] at this
      · exact this.trans hcdata
      · exact this.trans hcdata
    subst hp'_eq_p
    rcases hp_in with hhd | hlt
    · have hcore := absCoreOf_eq_of_mem hN hP_disj hhd
      have := congrArg Prod.fst hp'_eq
      cases hrev : c.rev <;> simp [toEdge, hne, OriEdge.unorient, hrev, hcore] at this
      · exact Or.inl this.symm
      · exact Or.inr this.symm
    · have hcore := absCoreOf_eq_of_mem hN hP_disj hlt
      have := congrArg (fun x => x.2.1) hp'_eq
      cases hrev : c.rev <;> simp [toEdge, hne, OriEdge.unorient, hrev, hcore] at this
      · exact Or.inr this.symm
      · exact Or.inl this.symm
  rcases hi_touched with ⟨c, hcC, hci⟩
  obtain ⟨c', hc'C, hc'_src⟩ := isClosedTour_exists_src_of_mem ⟨hC_ne, hC_ch, hC_cl⟩ hcC hci
  -- Find index k of c' in C, then index j = (k + C.length - 1) % C.length has dst = c'.src = i
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hc'C
  have hC_pos : 0 < C.length := List.length_pos_of_ne_nil hC_ne
  let jIdx : ℕ := if k = 0 then C.length - 1 else k - 1
  have hj_lt : jIdx < Q.length := by
    simp only [Q, List.length_map, jIdx]
    split_ifs <;> omega
  have hj_C : jIdx < C.length := by simpa [Q] using hj_lt
  have hnext_eq : (jIdx + 1) % C.length = k := by
    simp only [jIdx]
    split_ifs with hk0
    · rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self, hk0]
    · rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt hk_lt]
  have hQ_len_eq : Q.length = C.length := List.length_map _
  have hdst_eq : C[jIdx].dst = i := by
    have hmatch := isCyclicMatch_getElem ⟨hC_ne, hC_ch, hC_cl⟩ ⟨jIdx, hj_C⟩
    dsimp only at hmatch
    simp only [hnext_eq, hk_eq, hc'_src] at hmatch
    exact hmatch
  refine ⟨⟨jIdx, hj_lt⟩, ?_⟩
  have hnext_Q : (jIdx + 1) % Q.length = k := by rw [hQ_len_eq]; exact hnext_eq
  have hQ_j : Q[jIdx] = orientPath C[jIdx] := List.getElem_map _
  have hQ_next : Q[(jIdx + 1) % Q.length]'(Nat.mod_lt _ (by omega)) = orientPath C[k] := by
    simp only [hnext_Q, Q, List.getElem_map]
  rw [hQ_j, hQ_next]
  have hpair := hQ_pair C[jIdx] C[k] (List.getElem_mem hj_C) (List.getElem_mem hk_lt)
    (by rw [hdst_eq, hk_eq, hc'_src])
  simpa [hdst_eq] using hpair

end EulerTour

/-! ## Section 3: Single-Core Flexible Absorption -/

section SingleCoreAbsorption

variable {V : Type*} [DecidableEq V]

/-- A chain of pairwise vertex-disjoint simple paths representing a segment between two ports of
the currently processed core `P_i` (or a singleton vertex `[[x]]` in `P_i`). -/
def BlockValid (G : SimpleGraph V) (P_i : Finset V) (R_aux : V → V → Prop) (B : List (List V)) :
    Prop :=
  ∃ hB : B ≠ [],
    (∀ q ∈ B, ∃ _ : q ≠ [], q.Nodup ∧ q.IsChain G.Adj) ∧
    B.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
    (∃ h1 : (B.head hB) ≠ [], (B.head hB).head h1 ∈ P_i) ∧
    (∃ h2 : (B.getLast hB) ≠ [], (B.getLast hB).getLast h2 ∈ P_i) ∧
    B.IsChain (fun q₁ q₂ => ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [], R_aux (q₁.getLast h1) (q₂.head h2))

/-- First vertex (left outer port) of a valid block `B`. -/
def blockFirst {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : V :=
  (B.head hB.1).head hB.2.2.2.1.1

/-- Last vertex (right outer port) of a valid block `B`. -/
def blockLast {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : V :=
  (B.getLast hB.1).getLast hB.2.2.2.2.1.1

lemma blockFirst_mem_core {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : blockFirst hB ∈ P_i :=
  hB.2.2.2.1.2

lemma blockLast_mem_core {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : blockLast hB ∈ P_i :=
  hB.2.2.2.2.1.2

lemma blockFirst_mem_verts {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : blockFirst hB ∈ listPathVerts B :=
  mem_listPathVerts.mpr ⟨B.head hB.1, List.head_mem hB.1, List.head_mem _⟩

lemma blockLast_mem_verts {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B : List (List V)} (hB : BlockValid G P_i R_aux B) : blockLast hB ∈ listPathVerts B :=
  mem_listPathVerts.mpr ⟨B.getLast hB.1, List.getLast_mem hB.1, List.getLast_mem _⟩

/-- Does block `B` contain an internal auxiliary pair with both ends in `Q_set`? -/
def BlockHasAuxIn (Q_set : Finset V) (B : List (List V)) : Prop :=
  ∃ q₁ q₂ : List V, [q₁, q₂] <:+: B ∧
    ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [], q₁.getLast h1 ∈ Q_set ∧ q₂.head h2 ∈ Q_set

/-- Reversal of a block (reversing path order and each individual path). -/
def reverseBlock (B : List (List V)) : List (List V) :=
  (B.map List.reverse).reverse

lemma reverseBlock_verts (B : List (List V)) :
    listPathVerts (reverseBlock B) = listPathVerts B := by
  ext v
  simp only [mem_listPathVerts, reverseBlock, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hv⟩
    exact ⟨p, hp, List.mem_reverse.mp hv⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨p.reverse, ⟨p, hp, rfl⟩, List.mem_reverse.mpr hv⟩

omit [DecidableEq V] in
lemma reverseBlock_length (B : List (List V)) : (reverseBlock B).length = B.length := by
  simp [reverseBlock]

lemma reverseBlock_valid {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {B : List (List V)}
    (hB : BlockValid G P_i R_aux B) :
    BlockValid G P_i R_aux (reverseBlock B) := by
  rcases hB with ⟨hne, hpaths, hpw, ⟨h1, hm1⟩, ⟨h2, hm2⟩, hch⟩
  have hne' : reverseBlock B ≠ [] := by simp [reverseBlock, hne]
  have hhead_eq : (reverseBlock B).head hne' = (B.getLast hne).reverse := by
    simp [reverseBlock, List.head_reverse, List.getLast_map]
  have hlast_eq : (reverseBlock B).getLast hne' = (B.head hne).reverse := by
    simp [reverseBlock, List.getLast_reverse, List.head_map]
  refine ⟨hne', ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [reverseBlock, List.mem_reverse, List.mem_map] at hq
    rcases hq with ⟨p, hp, rfl⟩
    obtain ⟨hpne, hpnd, hpch⟩ := hpaths p hp
    exact ⟨List.reverse_ne_nil_iff.mpr hpne, List.nodup_reverse.mpr hpnd,
      List.isChain_reverse.mpr (hpch.imp fun _ _ h => h.symm)⟩
  · rw [reverseBlock, List.pairwise_reverse, List.pairwise_map]
    exact hpw.imp fun h => by simpa using h.symm
  · refine ⟨by rw [hhead_eq]; exact List.reverse_ne_nil_iff.mpr h2, ?_⟩
    simp only [hhead_eq, List.head_reverse]
    exact hm2
  · refine ⟨by rw [hlast_eq]; exact List.reverse_ne_nil_iff.mpr h1, ?_⟩
    simp only [hlast_eq, List.getLast_reverse]
    exact hm1
  · rw [reverseBlock, List.isChain_reverse, List.isChain_map]
    refine hch.imp fun q₁ q₂ ⟨hq1, hq2, hrel⟩ => ?_
    refine ⟨List.reverse_ne_nil_iff.mpr hq2, List.reverse_ne_nil_iff.mpr hq1, ?_⟩
    rw [List.getLast_reverse, List.head_reverse]
    exact hR_symm _ _ hrel

lemma reverseBlock_first {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {B : List (List V)}
    (hB : BlockValid G P_i R_aux B) :
    blockFirst (reverseBlock_valid hR_symm hB) = blockLast hB := by
  simp only [blockFirst, blockLast]
  have hne' : reverseBlock B ≠ [] := (reverseBlock_valid hR_symm hB).1
  have hhead_eq : (reverseBlock B).head hne' = (B.getLast hB.1).reverse := by
    simp [reverseBlock, List.head_reverse, List.getLast_map]
  grind

lemma reverseBlock_last {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {B : List (List V)}
    (hB : BlockValid G P_i R_aux B) :
    blockLast (reverseBlock_valid hR_symm hB) = blockFirst hB := by
  simp only [blockFirst, blockLast]
  have hne' : reverseBlock B ≠ [] := (reverseBlock_valid hR_symm hB).1
  have hlast_eq : (reverseBlock B).getLast hne' = (B.head hB.1).reverse := by
    simp [reverseBlock, List.getLast_reverse, List.head_map]
  grind

omit [DecidableEq V] in
lemma reverseBlock_hasAuxIn {Q_set : Finset V} {B : List (List V)} :
    BlockHasAuxIn Q_set (reverseBlock B) ↔ BlockHasAuxIn Q_set B := by
  constructor
  · rintro ⟨q₁, q₂, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩
    have hrev : B = (suf.reverse.map List.reverse) ++ [q₂.reverse, q₁.reverse] ++
        (pre.reverse.map List.reverse) := by
      have h1' := congrArg (fun L => (L.reverse).map List.reverse) heq
      simp only [reverseBlock, List.reverse_reverse, List.map_map, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, List.append_assoc] at h1'
      have hid : (List.reverse ∘ List.reverse : List V → List V) = id := by
        funext x; simp
      rw [hid, List.map_id] at h1'
      simpa [List.append_assoc] using h1'.symm
    refine ⟨q₂.reverse, q₁.reverse, ⟨suf.reverse.map List.reverse, pre.reverse.map List.reverse,
      by simpa [List.append_assoc] using hrev.symm⟩,
      List.reverse_ne_nil_iff.mpr h2, List.reverse_ne_nil_iff.mpr h1, ?_, ?_⟩
    · rwa [List.getLast_reverse]
    · rwa [List.head_reverse]
  · rintro ⟨q₁, q₂, ⟨pre, suf, heq⟩, h1, h2, hm1, hm2⟩
    refine ⟨q₂.reverse, q₁.reverse, ⟨suf.reverse.map List.reverse, pre.reverse.map List.reverse, ?_⟩,
      List.reverse_ne_nil_iff.mpr h2, List.reverse_ne_nil_iff.mpr h1, ?_, ?_⟩
    · rw [← heq, reverseBlock]
      simp [List.reverse_append, List.map_append, List.append_assoc]
    · rwa [List.getLast_reverse]
    · rwa [List.head_reverse]

/-- Merge two vertex-disjoint blocks `B₁, B₂` by inserting a simple connecting path `mid`
between `B₁.last` and `B₂.first` (where `mid = []` means direct edge `G.Adj B₁.last B₂.first`). -/
def mergeBlocks {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (mid : List V) : List (List V) :=
  B₁.dropLast ++ ((B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1) :: B₂.tail)

lemma mergeBlocks_verts {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (mid : List V) :
    listPathVerts (mergeBlocks hB₁ hB₂ mid) =
      listPathVerts B₁ ∪ listPathVerts B₂ ∪ mid.toFinset := by
  have hB1_eq : B₁ = B₁.dropLast ++ [B₁.getLast hB₁.1] := (List.dropLast_append_getLast hB₁.1).symm
  have hB2_eq : B₂ = B₂.head hB₂.1 :: B₂.tail := (List.cons_head_tail hB₂.1).symm
  ext v
  simp only [mergeBlocks, mem_listPathVerts, mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, hv⟩
    rw [List.mem_append, List.mem_cons] at hq
    rcases hq with hdl | rfl | htl
    · exact Or.inl (Or.inl ⟨q, hB1_eq ▸ List.mem_append_left _ hdl, hv⟩)
    · simp only [List.mem_append] at hv
      rcases hv with (h1 | h2) | h3
      · exact Or.inl (Or.inl ⟨B₁.getLast hB₁.1, List.getLast_mem hB₁.1, h1⟩)
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨B₂.head hB₂.1, List.head_mem hB₂.1, h3⟩)
    · exact Or.inl (Or.inr ⟨q, hB2_eq ▸ List.mem_cons_of_mem _ htl, hv⟩)
  · rintro ((⟨q, hq, hv⟩ | ⟨q, hq, hv⟩) | hmid)
    · rw [hB1_eq, List.mem_append, List.mem_singleton] at hq
      rcases hq with hdl | rfl
      · exact ⟨q, List.mem_append_left _ hdl, hv⟩
      · exact ⟨B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1, by simp, by simp [hv]⟩
    · rw [hB2_eq, List.mem_cons] at hq
      rcases hq with rfl | htl
      · exact ⟨B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1, by simp, by simp [hv]⟩
      · exact ⟨q, List.mem_append_right _ (List.mem_cons_of_mem _ htl), hv⟩
    · exact ⟨B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1, by simp, by simp [hmid]⟩

lemma mergeBlocks_length {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (mid : List V) :
    (mergeBlocks hB₁ hB₂ mid).length = B₁.length + B₂.length - 1 := by
  have h1 : 1 ≤ B₁.length := List.length_pos_of_ne_nil hB₁.1
  have h2 : 1 ≤ B₂.length := List.length_pos_of_ne_nil hB₂.1
  simp only [mergeBlocks, List.length_append, List.length_dropLast, List.length_cons,
    List.length_tail]
  omega

lemma mergeBlocks_valid {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (hdisj12 : Disjoint (listPathVerts B₁) (listPathVerts B₂))
    (mid : List V) (hmid_nd : mid.Nodup)
    (hmid_chain : (blockLast hB₁ :: mid ++ [blockFirst hB₂]).IsChain G.Adj)
    (hmid_disj1 : Disjoint mid.toFinset (listPathVerts B₁))
    (hmid_disj2 : Disjoint mid.toFinset (listPathVerts B₂)) :
    BlockValid G P_i R_aux (mergeBlocks hB₁ hB₂ mid) := by
  rcases hB₁ with ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
  rcases hB₂ with ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩
  let qL := B₁.getLast hne1
  let qF := B₂.head hne2
  let qM := qL ++ mid ++ qF
  have hB1_eq : B₁ = B₁.dropLast ++ [qL] := (List.dropLast_append_getLast hne1).symm
  have hB2_eq : B₂ = qF :: B₂.tail := (List.cons_head_tail hne2).symm
  have hqL_props := hpaths1 qL (List.getLast_mem hne1)
  have hqF_props := hpaths2 qF (List.head_mem hne2)
  have hqL_ne : qL ≠ [] := hl1
  have hqF_ne : qF ≠ [] := hf2
  have hqM_ne : qM ≠ [] := by simp [qM, hqL_ne]
  have hqM_head : qM.head hqM_ne = qL.head hqL_ne := by
    simp only [qM, List.append_assoc]
    exact List.head_append_of_ne_nil hqL_ne
  have hqM_last : qM.getLast hqM_ne = qF.getLast hqF_ne := by
    simp only [qM]
    exact List.getLast_append_of_ne_nil _ hqF_ne
  have hqM_nd : qM.Nodup := by
    have hqL_disj_mid : Disjoint qL.toFinset mid.toFinset :=
      hmid_disj1.symm.mono_left (fun v hv => mem_listPathVerts.mpr ⟨qL, List.getLast_mem hne1,
        List.mem_toFinset.mp hv⟩)
    have hqL_disj_qF : Disjoint qL.toFinset qF.toFinset :=
      hdisj12.mono
        (fun v hv => mem_listPathVerts.mpr ⟨qL, List.getLast_mem hne1, List.mem_toFinset.mp hv⟩)
        (fun v hv => mem_listPathVerts.mpr ⟨qF, List.head_mem hne2, List.mem_toFinset.mp hv⟩)
    have hmid_disj_qF : Disjoint mid.toFinset qF.toFinset :=
      hmid_disj2.mono_right (fun v hv => mem_listPathVerts.mpr ⟨qF, List.head_mem hne2,
        List.mem_toFinset.mp hv⟩)
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hqL_props.2.1, hmid_nd, fun a ha b hb hab =>
        Finset.disjoint_left.mp hqL_disj_mid (List.mem_toFinset.mpr ha) (hab ▸ List.mem_toFinset.mpr hb)⟩,
      hqF_props.2.1, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact Finset.disjoint_left.mp hqL_disj_qF (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr hb)
    · exact Finset.disjoint_left.mp hmid_disj_qF (List.mem_toFinset.mpr ha2) (List.mem_toFinset.mpr hb)
  have hqM_ch : qM.IsChain G.Adj := by
    cases mid with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.isChain_pair] at hmid_chain
      simp only [qM, List.append_nil]
      refine hqL_props.2.2.append hqF_props.2.2 ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hqL_ne] at hx
      rw [List.head?_eq_some_head hqF_ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact hmid_chain
    | cons m ms =>
      have h1 : G.Adj (qL.getLast hqL_ne) m := (List.isChain_cons_cons.mp hmid_chain).1
      have h2 : ((m :: ms) ++ [qF.head hqF_ne]).IsChain G.Adj := (List.isChain_cons_cons.mp hmid_chain).2
      have hmid_ch : (m :: ms).IsChain G.Adj := h2.left_of_append
      have h3 : G.Adj ((m :: ms).getLast (by simp)) (qF.head hqF_ne) := by
        have := h2.rel_getLast_head_of_append (by simp) (by simp)
        simpa using this
      have hqL_mid : (qL ++ (m :: ms)).IsChain G.Adj := by
        refine hqL_props.2.2.append hmid_ch ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hqL_ne] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        exact h1
      refine hqL_mid.append hqF_props.2.2 ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (by simp), List.getLast_append_of_ne_nil _ (by simp)] at hx
      rw [List.head?_eq_some_head hqF_ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact h3
  have hM_ne : mergeBlocks (G := G) (P_i := P_i) (R_aux := R_aux)
      ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
      ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩ mid ≠ [] := by
    simp [mergeBlocks]
  refine ⟨hM_ne, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [mergeBlocks, List.mem_append, List.mem_cons] at hq
    rcases hq with hdl | rfl | htl
    · exact hpaths1 q (hB1_eq ▸ List.mem_append_left _ hdl)
    · exact ⟨hqM_ne, hqM_nd, hqM_ch⟩
    · exact hpaths2 q (hB2_eq ▸ List.mem_cons_of_mem _ htl)
  · -- Pairwise disjointness of paths in mergeBlocks
    have hpw1' : (B₁.dropLast ++ [qL]).Pairwise (fun a b => Disjoint a.toFinset b.toFinset) :=
      hB1_eq ▸ hpw1
    have hpw2' : (qF :: B₂.tail).Pairwise (fun a b => Disjoint a.toFinset b.toFinset) :=
      hB2_eq ▸ hpw2
    rw [List.pairwise_append] at hpw1'
    rw [List.pairwise_cons] at hpw2'
    simp only [mergeBlocks]
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpw1'.1, ⟨?_, hpw2'.2⟩, ?_⟩
    · intro q hq
      have hqB2 : q ∈ B₂ := hB2_eq ▸ List.mem_cons_of_mem _ hq
      have hqM_set : qM.toFinset = qL.toFinset ∪ mid.toFinset ∪ qF.toFinset := by
        ext v; simp [qM]
      rw [hqM_set]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, hpw2'.1 q hq⟩
      · exact hdisj12.mono
          (fun v hv => mem_listPathVerts.mpr ⟨qL, List.getLast_mem hne1, List.mem_toFinset.mp hv⟩)
          (fun v hv => mem_listPathVerts.mpr ⟨q, hqB2, List.mem_toFinset.mp hv⟩)
      · exact hmid_disj2.mono_right
          (fun v hv => mem_listPathVerts.mpr ⟨q, hqB2, List.mem_toFinset.mp hv⟩)
    · intro p hp q hq
      have hpB1 : p ∈ B₁ := hB1_eq ▸ List.mem_append_left _ hp
      rcases List.mem_cons.mp hq with rfl | hqtl
      · have hqM_set : qM.toFinset = qL.toFinset ∪ mid.toFinset ∪ qF.toFinset := by
          ext v; simp [qM]
        rw [hqM_set]
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
        · exact hpw1'.2.2 p hp qL (by simp)
        · exact hmid_disj1.symm.mono_left
            (fun v hv => mem_listPathVerts.mpr ⟨p, hpB1, List.mem_toFinset.mp hv⟩)
        · exact hdisj12.mono
            (fun v hv => mem_listPathVerts.mpr ⟨p, hpB1, List.mem_toFinset.mp hv⟩)
            (fun v hv => mem_listPathVerts.mpr ⟨qF, List.head_mem hne2, List.mem_toFinset.mp hv⟩)
      · have hqB2 : q ∈ B₂ := hB2_eq ▸ List.mem_cons_of_mem _ hqtl
        exact hdisj12.mono
          (fun v hv => mem_listPathVerts.mpr ⟨p, hpB1, List.mem_toFinset.mp hv⟩)
          (fun v hv => mem_listPathVerts.mpr ⟨q, hqB2, List.mem_toFinset.mp hv⟩)
  · -- First vertex in P_i
    cases hdl : B₁.dropLast with
    | nil =>
      have hB1_sing : B₁ = [qL] := by rw [hB1_eq, hdl]; rfl
      have hheadM : (mergeBlocks (G := G) (P_i := P_i) (R_aux := R_aux)
          ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
          ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩ mid).head hM_ne = qM := by
        simp [mergeBlocks, hdl, qM, qL, qF]
      refine ⟨by rw [hheadM]; exact hqM_ne, ?_⟩
      rw [show ((mergeBlocks _ _ mid).head hM_ne).head _ = qM.head hqM_ne by grind, hqM_head]
      have hheadB1 : B₁.head hne1 = qL := by simp [hB1_sing]
      grind
    | cons a as =>
      have hheadM : (mergeBlocks (G := G) (P_i := P_i) (R_aux := R_aux)
          ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
          ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩ mid).head hM_ne = a := by
        simp [mergeBlocks, hdl]
      have hheadB1 : B₁.head hne1 = a := by
        have := hB1_eq; rw [hdl] at this; simp [this]
      refine ⟨by rw [hheadM, ← hheadB1]; exact hf1, ?_⟩
      grind
  · -- Last vertex in P_i
    cases htl : B₂.tail with
    | nil =>
      have hB2_sing : B₂ = [qF] := by rw [hB2_eq, htl]
      have hlastM : (mergeBlocks (G := G) (P_i := P_i) (R_aux := R_aux)
          ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
          ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩ mid).getLast hM_ne = qM := by
        simp [mergeBlocks, htl, qM, qL, qF]
      refine ⟨by rw [hlastM]; exact hqM_ne, ?_⟩
      rw [show ((mergeBlocks _ _ mid).getLast hM_ne).getLast _ = qM.getLast hqM_ne by grind, hqM_last]
      have hlastB2 : B₂.getLast hne2 = qF := by simp [hB2_sing]
      grind
    | cons b bs =>
      have hlastM : (mergeBlocks (G := G) (P_i := P_i) (R_aux := R_aux)
          ⟨hne1, hpaths1, hpw1, ⟨hf1, hmf1⟩, ⟨hl1, hml1⟩, hch1⟩
          ⟨hne2, hpaths2, hpw2, ⟨hf2, hmf2⟩, ⟨hl2, hml2⟩, hch2⟩ mid).getLast hM_ne =
          (b :: bs).getLast (by simp) := by
        simp [mergeBlocks, htl]
      have hlastB2 : B₂.getLast hne2 = (b :: bs).getLast (by simp) := by
        have := hB2_eq; rw [htl] at this; simp [this]
      refine ⟨by rw [hlastM, ← hlastB2]; exact hl2, ?_⟩
      grind
  · -- Internal auxiliary chain preserved
    have hch1' : (B₁.dropLast ++ [qL]).IsChain
        (fun a b => ∃ ha : a ≠ [], ∃ hb : b ≠ [], R_aux (a.getLast ha) (b.head hb)) :=
      hB1_eq ▸ hch1
    have hch2' : (qF :: B₂.tail).IsChain
        (fun a b => ∃ ha : a ≠ [], ∃ hb : b ≠ [], R_aux (a.getLast ha) (b.head hb)) :=
      hB2_eq ▸ hch2
    have hch_right : (qM :: B₂.tail).IsChain
        (fun a b => ∃ ha : a ≠ [], ∃ hb : b ≠ [], R_aux (a.getLast ha) (b.head hb)) := by
      rw [List.isChain_cons] at hch2' ⊢
      refine ⟨?_, hch2'.2⟩
      intro y hy
      rcases hch2'.1 y hy with ⟨h1, h2, hrel⟩
      exact ⟨hqM_ne, h2, by rw [hqM_last]; exact hrel⟩
    refine hch1'.left_of_append.append hch_right ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hdl_ne : B₁.dropLast ≠ [] := by
      intro h; simp [h] at hx
    rw [List.getLast?_eq_some_getLast hdl_ne, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases hch1'.rel_getLast_head_of_append hdl_ne (by simp) with ⟨h1, h2, hrel⟩
    simp only [List.head_cons] at hrel
    exact ⟨h1, hqM_ne, by rw [hqM_head]; exact hrel⟩

lemma mergeBlocks_first {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (hdisj12 : Disjoint (listPathVerts B₁) (listPathVerts B₂))
    (mid : List V) (hmid_nd : mid.Nodup)
    (hmid_chain : (blockLast hB₁ :: mid ++ [blockFirst hB₂]).IsChain G.Adj)
    (hmid_disj1 : Disjoint mid.toFinset (listPathVerts B₁))
    (hmid_disj2 : Disjoint mid.toFinset (listPathVerts B₂)) :
    blockFirst (mergeBlocks_valid hB₁ hB₂ hdisj12 mid hmid_nd hmid_chain hmid_disj1 hmid_disj2) =
      blockFirst hB₁ := by
  have hM := mergeBlocks_valid hB₁ hB₂ hdisj12 mid hmid_nd hmid_chain hmid_disj1 hmid_disj2
  have hB1_eq : B₁ = B₁.dropLast ++ [B₁.getLast hB₁.1] := (List.dropLast_append_getLast hB₁.1).symm
  cases hdl : B₁.dropLast with
  | nil =>
    have hB1_sing : B₁ = [B₁.getLast hB₁.1] := by simpa [hdl] using hB1_eq
    simp only [blockFirst, mergeBlocks, hdl, List.nil_append, List.head_cons, List.append_assoc]
    have hqL_ne : B₁.getLast hB₁.1 ≠ [] := hB₁.2.2.2.2.1.1
    rw [List.head_append_of_ne_nil hqL_ne]
    grind
  | cons a as =>
    simp only [blockFirst, mergeBlocks, hdl, List.cons_append, List.head_cons]
    have hheadB1 : B₁.head hB₁.1 = a := by
      have h := congrArg List.head? hB1_eq
      rw [hdl, List.head?_eq_some_head hB₁.1] at h
      simpa using h
    grind

lemma mergeBlocks_last {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (hdisj12 : Disjoint (listPathVerts B₁) (listPathVerts B₂))
    (mid : List V) (hmid_nd : mid.Nodup)
    (hmid_chain : (blockLast hB₁ :: mid ++ [blockFirst hB₂]).IsChain G.Adj)
    (hmid_disj1 : Disjoint mid.toFinset (listPathVerts B₁))
    (hmid_disj2 : Disjoint mid.toFinset (listPathVerts B₂)) :
    blockLast (mergeBlocks_valid hB₁ hB₂ hdisj12 mid hmid_nd hmid_chain hmid_disj1 hmid_disj2) =
      blockLast hB₂ := by
  have hB2_eq : B₂ = B₂.head hB₂.1 :: B₂.tail := (List.cons_head_tail hB₂.1).symm
  cases htl : B₂.tail with
  | nil =>
    have hB2_sing : B₂ = [B₂.head hB₂.1] := by simpa [htl] using hB2_eq
    simp only [blockLast, mergeBlocks, htl]
    have hlastM : (B₁.dropLast ++ [B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1]).getLast (by simp) =
        B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1 := by simp
    have hqF_ne : B₂.head hB₂.1 ≠ [] := hB₂.2.2.2.1.1
    grind [List.getLast_append_of_ne_nil]
  | cons b bs =>
    simp only [blockLast, mergeBlocks, htl]
    have hlastB2 : B₂.getLast hB₂.1 = (b :: bs).getLast (by simp) := by
      have h := congrArg List.getLast? hB2_eq
      rw [htl, List.getLast?_eq_some_getLast hB₂.1, List.getLast?_eq_some_getLast (by simp)] at h
      simpa using h
    have hlastM : (B₁.dropLast ++ (B₁.getLast hB₁.1 ++ mid ++ B₂.head hB₂.1) :: b :: bs).getLast
        (by simp) = (b :: bs).getLast (by simp) := by simp
    grind

lemma mergeBlocks_hasAuxIn {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (mid : List V) (Q_set : Finset V) :
    BlockHasAuxIn Q_set B₁ ∨ BlockHasAuxIn Q_set B₂ →
      BlockHasAuxIn Q_set (mergeBlocks hB₁ hB₂ mid) := by
  have hB1_eq : B₁ = B₁.dropLast ++ [B₁.getLast hB₁.1] := (List.dropLast_append_getLast hB₁.1).symm
  have hB2_eq : B₂ = B₂.head hB₂.1 :: B₂.tail := (List.cons_head_tail hB₂.1).symm
  let qL := B₁.getLast hB₁.1
  let qF := B₂.head hB₂.1
  let qM := qL ++ mid ++ qF
  have hqL_ne : qL ≠ [] := hB₁.2.2.2.2.1.1
  have hqF_ne : qF ≠ [] := hB₂.2.2.2.1.1
  have hqM_ne : qM ≠ [] := by simp [qM, hqL_ne]
  rintro (⟨a, b, ⟨pre, suf, heq⟩, ha, hb, hma, hmb⟩ | ⟨a, b, ⟨pre, suf, heq⟩, ha, hb, hma, hmb⟩)
  · cases suf with
    | nil =>
      simp only [List.append_nil] at heq
      have hb_eq : b = qL := by
        have h1 : (pre ++ [a, b]).getLast (by simp) = b := by simp
        grind
      have hdl_eq : B₁.dropLast = pre ++ [a] := by
        rw [← heq]
        simp [List.dropLast_append_of_ne_nil]
      refine ⟨a, qM, ⟨pre, B₂.tail, ?_⟩, ha, hqM_ne, hma, ?_⟩
      · simp only [mergeBlocks, hdl_eq, qM, qL, qF, List.append_assoc, List.cons_append,
          List.nil_append]
      · simp only [qM, List.append_assoc, List.head_append_of_ne_nil hqL_ne]
        grind
    | cons c cs =>
      have hdl_eq : B₁.dropLast = pre ++ [a, b] ++ (c :: cs).dropLast := by
        have h1 : (pre ++ [a, b] ++ (c :: cs)).dropLast = pre ++ [a, b] ++ (c :: cs).dropLast := by
          rw [List.dropLast_append_of_ne_nil (by simp)]
        rw [heq] at h1
        exact h1
      refine ⟨a, b, ⟨pre, (c :: cs).dropLast ++ (qM :: B₂.tail), ?_⟩, ha, hb, hma, hmb⟩
      simp only [mergeBlocks, hdl_eq, qM, qL, qF, List.append_assoc]
  · cases pre with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      have ha_eq : a = qF := by
        have h1 : (a :: b :: suf).head (by simp) = a := rfl
        grind
      have htl_eq : B₂.tail = b :: suf := by
        rw [← heq]; rfl
      refine ⟨qM, b, ⟨B₁.dropLast, suf, ?_⟩, hqM_ne, hb, ?_, hmb⟩
      · simp only [mergeBlocks, htl_eq, qM, qL, qF, List.append_assoc, List.cons_append,
          List.nil_append]
      · simp only [qM, List.getLast_append_of_ne_nil _ hqF_ne]
        grind
    | cons c cs =>
      have htl_eq : B₂.tail = cs ++ [a, b] ++ suf := by
        have h1 : ((c :: cs) ++ [a, b] ++ suf).tail = cs ++ [a, b] ++ suf := by simp
        rw [heq] at h1
        exact h1
      refine ⟨a, b, ⟨B₁.dropLast ++ qM :: cs, suf, ?_⟩, ha, hb, hma, hmb⟩
      simp only [mergeBlocks, htl_eq, qM, qL, qF, List.append_assoc, List.cons_append]

lemma mergeBlocks_all_len_ge_two {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    {B₁ B₂ : List (List V)} (hB₁ : BlockValid G P_i R_aux B₁) (hB₂ : BlockValid G P_i R_aux B₂)
    (mid : List V)
    (h1 : ∀ q ∈ B₁.dropLast, 2 ≤ q.length) (h2 : ∀ q ∈ B₂.tail, 2 ≤ q.length) :
    ∀ q ∈ mergeBlocks hB₁ hB₂ mid, 2 ≤ q.length := by
  intro q hq
  simp only [mergeBlocks, List.mem_append, List.mem_cons] at hq
  rcases hq with hdl | rfl | htl
  · exact h1 q hdl
  · have ha : 1 ≤ (B₁.getLast hB₁.1).length := List.length_pos_of_ne_nil hB₁.2.2.2.2.1.1
    have hb : 1 ≤ (B₂.head hB₂.1).length := List.length_pos_of_ne_nil hB₂.2.2.2.1.1
    simp only [List.length_append]
    omega
  · exact h2 q htl

/-- Connected dominating set predicate for a subset `D ⊆ P_i` inside `G.induce (P_i : Set V)`. -/
def IsCoreCDS (G : SimpleGraph V) (P_i D : Finset V) : Prop :=
  D ⊆ P_i ∧ D.Nonempty ∧ (G.induce (D : Set V)).Connected ∧
    ∀ v ∈ P_i, v ∈ D ∨ ∃ d ∈ D, G.Adj d v

/-- Equivalence between `IsConnectedDominatingSet (G.induce P_i)` and `IsCoreCDS G P_i`. -/
lemma isCoreCDS_of_isConnectedDominatingSet {G : SimpleGraph V} {P_i : Finset V}
    {D : Finset {v : V // v ∈ (P_i : Set V)}}
    (hD : IsConnectedDominatingSet (G.induce (P_i : Set V)) D) :
    IsCoreCDS G P_i (D.image Subtype.val) := by
  rcases hD with ⟨hne, hconn, hdom⟩
  refine ⟨?_, hne.image _, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact x.2
  · have : Nonempty {v : V // v ∈ ((D.image Subtype.val : Finset V) : Set V)} := by
      rcases hne with ⟨x, hx⟩
      exact ⟨⟨x.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hx)⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    rcases Finset.mem_image.mp (Finset.mem_coe.mp a.2) with ⟨x, hx, hxa⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp b.2) with ⟨y, hy, hyb⟩
    obtain ⟨w⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
    let f : (G.induce (P_i : Set V)).induce (D : Set {v : V // v ∈ (P_i : Set V)}) →g
        G.induce ((D.image Subtype.val : Finset V) : Set V) :=
      { toFun := fun z => ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val z.2)⟩
        map_rel' := fun h => h }
    have ha : f ⟨x, hx⟩ = a := Subtype.ext hxa
    have hb : f ⟨y, hy⟩ = b := Subtype.ext hyb
    exact ⟨(w.map f).copy ha hb⟩
  · intro v hv
    rcases hdom ⟨v, hv⟩ with hmem | ⟨u, huD, hadj⟩
    · exact Or.inl (Finset.mem_image_of_mem Subtype.val hmem)
    · exact Or.inr ⟨u.1, Finset.mem_image_of_mem Subtype.val huD, hadj⟩

/-- Deleting fewer than `k` vertices from a subset `U ⊆ P_i` containing at least `k + 1` pairwise
disjoint CDSs of `P_i` leaves a connected graph, establishing `IsKConnected (G.induce U) k`. -/
lemma isKConnected_of_disjoint_CDS {G : SimpleGraph V} {P_i U : Finset V} {k : ℕ}
    (hU_sub : U ⊆ P_i)
    (D_list : List (Finset V)) (hD_len : k + 1 ≤ D_list.length)
    (hD_pw : D_list.Pairwise Disjoint)
    (hD_cds : ∀ D ∈ D_list, IsCoreCDS G P_i D)
    (hD_sub : ∀ D ∈ D_list, D ⊆ U) :
    IsKConnected (G.induce (U : Set V)) k := by
  have hcard_list : ∀ (L : List (Finset V)), L.Pairwise Disjoint →
      (∀ D ∈ L, D.Nonempty ∧ D ⊆ U) → L.length ≤ U.card := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons D L ih =>
      intro hpw hsub
      rw [List.pairwise_cons] at hpw
      have hD_ne := (hsub D (by simp)).1
      have hD_subU := (hsub D (by simp)).2
      have hdisj_U : ∀ D' ∈ L, D' ⊆ U \ D := fun D' hD' =>
        Finset.subset_sdiff.mpr ⟨(hsub D' (by simp [hD'])).2, (hpw.1 D' hD').symm⟩
      -- Simpler: card of foldr union
      have hfold_card : ∀ (M : List (Finset V)), M.Pairwise Disjoint →
          (∀ X ∈ M, X.Nonempty) → M.length ≤ (M.foldr (· ∪ ·) ∅).card := by
        intro M
        induction M with
        | nil => intro _ _; simp
        | cons X M ihM =>
          intro hpwM hneM
          rw [List.pairwise_cons] at hpwM
          have hdisjM : Disjoint X (M.foldr (· ∪ ·) ∅) := by
            clear * - hpwM
            induction M with
            | nil => simp
            | cons Y M ihY =>
              simp only [List.foldr_cons]
              exact Finset.disjoint_union_right.mpr
                ⟨hpwM.1 Y (by simp), ihY ⟨fun Z hZ => hpwM.1 Z (by simp [hZ]), (List.pairwise_cons.mp hpwM.2).2⟩⟩
          simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisjM, List.length_cons]
          have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (hneM X (by simp))
          have := ihM hpwM.2 (fun Y hY => hneM Y (by simp [hY]))
          omega
      have hsub_fold : ∀ (K : List (Finset V)), (∀ X ∈ K, X.Nonempty ∧ X ⊆ U) →
          K.foldr (· ∪ ·) ∅ ⊆ U := by
        intro K hK v hv
        induction K with
        | nil => simp at hv
        | cons X M ihM =>
          simp only [List.foldr_cons, mem_union] at hv
          rcases hv with hX | hM
          · exact (hK X (by simp)).2 hX
          · exact ihM (fun Y hY => hK Y (by simp [hY])) hM
      exact (hfold_card (D :: L) (List.pairwise_cons.mpr hpw)
        (fun X hX => (hsub X hX).1)).trans (Finset.card_le_card (hsub_fold (D :: L) hsub))
  have hU_card : k < Fintype.card {v : V // v ∈ (U : Set V)} := by
    simp only [Finset.mem_coe, Fintype.card_coe]
    have := hcard_list D_list hD_pw (fun D hD => ⟨(hD_cds D hD).2.1, hD_sub D hD⟩)
    omega
  refine ⟨hU_card, fun S hS_card => ?_⟩
  let S_V : Finset V := S.image Subtype.val
  have hS_V_card : S_V.card < D_list.length := by
    have : S_V.card = S.card := Finset.card_image_of_injective S Subtype.val_injective
    omega
  -- Pigeonhole: at least one D ∈ D_list is disjoint from S_V
  have hex_D : ∃ D ∈ D_list, Disjoint D S_V := by
    by_contra hall
    push Not at hall
    have hhit : ∀ (M : List (Finset V)), M.Pairwise Disjoint →
        (∀ D ∈ M, ¬Disjoint D S_V) → M.length ≤ S_V.card := by
      intro M
      induction M with
      | nil => intro _ _; simp
      | cons D M _ =>
        intro hpw hnot
        rw [List.pairwise_cons] at hpw
        have hdisj_inter : ∀ (K : List (Finset V)), K.Pairwise Disjoint →
            (∀ X ∈ K, (X ∩ S_V).Nonempty) → K.length ≤ (K.foldr (fun X acc => (X ∩ S_V) ∪ acc) ∅).card := by
          intro K
          induction K with
          | nil => intro _ _; simp
          | cons X K ihK =>
            intro hpwK hneK
            rw [List.pairwise_cons] at hpwK
            have hdisjK : Disjoint (X ∩ S_V) (K.foldr (fun Y acc => (Y ∩ S_V) ∪ acc) ∅) := by
              clear * - hpwK
              induction K with
              | nil => simp
              | cons Y K ihY =>
                simp only [List.foldr_cons]
                exact Finset.disjoint_union_right.mpr
                  ⟨(hpwK.1 Y (by simp)).mono Finset.inter_subset_left Finset.inter_subset_left,
                    ihY ⟨fun Z hZ => hpwK.1 Z (by simp [hZ]), (List.pairwise_cons.mp hpwK.2).2⟩⟩
            simp only [List.foldr_cons, Finset.card_union_of_disjoint hdisjK, List.length_cons]
            have hXpos : 1 ≤ (X ∩ S_V).card := Finset.card_pos.mpr (hneK X (by simp))
            have := ihK hpwK.2 (fun Y hY => hneK Y (by simp [hY]))
            omega
        have hsub_S : ∀ (K : List (Finset V)), (K.foldr (fun X acc => (X ∩ S_V) ∪ acc) ∅) ⊆ S_V := by
          intro K v hv
          induction K with
          | nil => simp at hv
          | cons X K ihK =>
            simp only [List.foldr_cons, mem_union] at hv
            rcases hv with hX | hK
            · exact (Finset.mem_inter.mp hX).2
            · exact ihK hK
        exact (hdisj_inter (D :: M) (List.pairwise_cons.mpr hpw) fun X hX => by
          obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp (hnot X hX)
          exact ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩).trans (Finset.card_le_card (hsub_S (D :: M)))
    have := hhit D_list hD_pw hall
    omega
  obtain ⟨D, hD_mem, hD_disj_S⟩ := hex_D
  obtain ⟨hD_subP, ⟨d₀, hd₀⟩, hD_conn, hD_dom⟩ := hD_cds D hD_mem
  have hd_surv : ∀ d ∈ D, ∃ x : {u : {v : V // v ∈ (U : Set V)} // u ∉ S}, x.1.1 = d := by
    intro d hd
    have hdU : d ∈ U := hD_sub D hD_mem hd
    refine ⟨⟨⟨d, hdU⟩, ?_⟩, rfl⟩
    intro hm
    exact Finset.disjoint_left.mp hD_disj_S hd (Finset.mem_image_of_mem Subtype.val hm)
  obtain ⟨x₀, hx₀⟩ := hd_surv d₀ hd₀
  have hreach_x0 : ∀ d ∈ D, ∀ x : {u : {v : V // v ∈ (U : Set V)} // u ∉ S}, x.1.1 = d →
      (deleteVerts (G.induce (U : Set V)) S).Reachable x₀ x := by
    intro d hd x hx
    obtain ⟨w⟩ := hD_conn ⟨d₀, hd₀⟩ ⟨d, hd⟩
    let f : G.induce (D : Set V) →g deleteVerts (G.induce (U : Set V)) S :=
      { toFun := fun z => ⟨⟨z.1, hD_sub D hD_mem z.2⟩, fun hm =>
          Finset.disjoint_left.mp hD_disj_S z.2 (Finset.mem_image_of_mem Subtype.val hm)⟩
        map_rel' := fun h => h }
    have h1 : f ⟨d₀, hd₀⟩ = x₀ := Subtype.ext (Subtype.ext hx₀.symm)
    have h2 : f ⟨d, hd⟩ = x := Subtype.ext (Subtype.ext hx.symm)
    exact ⟨(w.map f).copy h1 h2⟩
  have hall_reach : ∀ y : {u : {v : V // v ∈ (U : Set V)} // u ∉ S},
      (deleteVerts (G.induce (U : Set V)) S).Reachable x₀ y := by
    intro y
    rcases hD_dom y.1.1 (hU_sub y.1.2) with hyD | ⟨d, hdD, hadj⟩
    · exact hreach_x0 y.1.1 hyD y rfl
    · obtain ⟨xd, hxd⟩ := hd_surv d hdD
      have hadj' : (deleteVerts (G.induce (U : Set V)) S).Adj xd y := by
        show G.Adj xd.1.1 y.1.1
        rw [hxd]; exact hadj
      exact (hreach_x0 d hdD xd hxd).trans hadj'.reachable
  have : Nonempty {u : {v : V // v ∈ (U : Set V)} // u ∉ S} := ⟨x₀⟩
  exact ⟨fun a b => (hall_reach a).symm.trans (hall_reach b)⟩

/-- Monotonicity of `IndepNumLe` to induced subgraphs of a subset `U ⊆ P_i`. -/
lemma indepNumLe_of_subset {G : SimpleGraph V} {P_i U : Finset V} {b : ℕ}
    (hsub : U ⊆ P_i) (hInd : IndepNumLe (G.induce (P_i : Set V)) b) :
    IndepNumLe (G.induce (U : Set V)) b := by
  intro s hs
  let emb : {v : V // v ∈ (U : Set V)} → {v : V // v ∈ (P_i : Set V)} :=
    fun x => ⟨x.1, hsub x.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h =>
    Subtype.ext (congrArg (fun z : {v : V // v ∈ (P_i : Set V)} => z.1) h)
  let s' := s.image emb
  have hs'_ind : (G.induce (P_i : Set V)).IsIndepSet (s' : Set {v : V // v ∈ (P_i : Set V)}) := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
    exact hs (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (fun h => hab (congrArg emb h))
  have hcard : s'.card = s.card := Finset.card_image_of_injective s hemb_inj
  rw [← hcard]
  exact hInd s' hs'_ind

/-- Phase 1 (Greedy edge concatenation): given a nonempty list of pairwise vertex-disjoint valid
blocks whose outer ends lie in `P_i`, greedily merge any two blocks having adjacent outer ends
until `p ≤ b` blocks remain. -/
private lemma greedy_concat_blocks {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {b : ℕ}
    (hInd : IndepNumLe (G.induce (P_i : Set V)) b) :
    ∀ n : ℕ, ∀ (blocks : List (List (List V))),
      blocks.length = n →
      blocks ≠ [] →
      (∀ B ∈ blocks, BlockValid G P_i R_aux B) →
      blocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) →
      (∃ B ∈ blocks, ∀ q ∈ B, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.dropLast, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.tail, 2 ≤ q.length) →
      ∃ blocks' : List (List (List V)),
        blocks' ≠ [] ∧
        blocks'.length ≤ b ∧
        (∀ B ∈ blocks', BlockValid G P_i R_aux B) ∧
        blocks'.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) ∧
        blocks'.foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
          blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∧
        (blocks'.map (fun B => B.length - 1)).sum = (blocks.map (fun B => B.length - 1)).sum ∧
        (∀ Q_set : Finset V, (∃ B ∈ blocks, BlockHasAuxIn Q_set B) →
          ∃ B ∈ blocks', BlockHasAuxIn Q_set B) ∧
        (∃ B ∈ blocks', ∀ q ∈ B, 2 ≤ q.length) ∧
        (∀ B ∈ blocks', ∀ q ∈ B.dropLast, 2 ≤ q.length) ∧
        (∀ B ∈ blocks', ∀ q ∈ B.tail, 2 ≤ q.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro blocks hlen hne hval hpw hnt hdl_len htl_len
    -- Check whether any two distinct blocks have adjacent outer ends
    by_cases hadj_ex : ∃ (i₁ i₂ : Fin blocks.length), i₁ ≠ i₂ ∧
        let h1 := hval blocks[i₁.1] (List.getElem_mem i₁.2)
        let h2 := hval blocks[i₂.1] (List.getElem_mem i₂.2)
        G.Adj (blockFirst h1) (blockFirst h2) ∨ G.Adj (blockFirst h1) (blockLast h2) ∨
        G.Adj (blockLast h1) (blockFirst h2) ∨ G.Adj (blockLast h1) (blockLast h2)
    · rcases hadj_ex with ⟨i₁, i₂, hi_ne, hadj⟩
      -- Remove blocks[i₁] and blocks[i₂] from blocks
      let B₁ := blocks[i₁.1]
      let B₂ := blocks[i₂.1]
      have hB1_mem : B₁ ∈ blocks := List.getElem_mem i₁.2
      have hB2_mem : B₂ ∈ blocks := List.getElem_mem i₂.2
      have hdisj12 : Disjoint (listPathVerts B₁) (listPathVerts B₂) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi_ne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hpw i₁.1 i₂.1 i₁.2 i₂.2 hlt
        · exact (List.pairwise_iff_getElem.mp hpw i₂.1 i₁.1 i₂.2 i₁.2 hgt).symm
      -- Build rest : List (List (List V)) with (B₁ :: B₂ :: rest).Perm blocks
      obtain ⟨L1, hperm1, hlen1⟩ := exists_remove_of_mem hB1_mem
      have hB2_in_L1 : B₂ ∈ L1 := by
        have hB1_ne_B2 : B₁ ≠ B₂ := by
          intro heq
          have h1 := hval B₁ hB1_mem
          exact Finset.disjoint_left.mp hdisj12 (blockFirst_mem_verts h1) (heq ▸ blockFirst_mem_verts h1)
        have hm := hperm1.symm.subset hB2_mem
        exact (List.mem_cons.mp hm).resolve_left hB1_ne_B2.symm
      obtain ⟨rest, hperm2, hlen2⟩ := exists_remove_of_mem hB2_in_L1
      have hperm_all : (B₁ :: B₂ :: rest).Perm blocks := (hperm2.cons B₁).trans hperm1
      have hpw_all : (B₁ :: B₂ :: rest).Pairwise
          (fun X Y => Disjoint (listPathVerts X) (listPathVerts Y)) :=
        (hperm_all.pairwise_iff (fun h => h.symm)).mpr hpw
      rw [List.pairwise_cons, List.pairwise_cons] at hpw_all
      -- Orient B₁, B₂ so that blockLast B₁' is adjacent to blockFirst B₂'
      have hB1_val := hval B₁ hB1_mem
      have hB2_val := hval B₂ hB2_mem
      have hori : ∃ (B₁' B₂' : List (List V)) (h1' : BlockValid G P_i R_aux B₁')
          (h2' : BlockValid G P_i R_aux B₂'),
          G.Adj (blockLast h1') (blockFirst h2') ∧
          listPathVerts B₁' = listPathVerts B₁ ∧ listPathVerts B₂' = listPathVerts B₂ ∧
          B₁'.length = B₁.length ∧ B₂'.length = B₂.length ∧
          (∀ Q_set, BlockHasAuxIn Q_set B₁ → BlockHasAuxIn Q_set B₁') ∧
          (∀ Q_set, BlockHasAuxIn Q_set B₂ → BlockHasAuxIn Q_set B₂') ∧
          (∀ q ∈ B₁'.dropLast, 2 ≤ q.length) ∧ (∀ q ∈ B₂'.tail, 2 ≤ q.length) := by
        have hrev_dl : ∀ B ∈ blocks, ∀ q ∈ (reverseBlock B).dropLast, 2 ≤ q.length := by
          intro B hB q hq
          have hrev_eq : (reverseBlock B).dropLast = (B.tail.map List.reverse).reverse := by
            cases B with
            | nil => simp [reverseBlock]
            | cons a t => simp [reverseBlock, List.reverse_cons]
          rw [hrev_eq, List.mem_reverse, List.mem_map] at hq
          rcases hq with ⟨p, hp, rfl⟩
          simpa using htl_len B hB p hp
        have hrev_tl : ∀ B ∈ blocks, ∀ q ∈ (reverseBlock B).tail, 2 ≤ q.length := by
          intro B hB q hq
          have hrev_eq : (reverseBlock B).tail = (B.dropLast.map List.reverse).reverse := by
            cases B with
            | nil => simp [reverseBlock]
            | cons a t =>
              have hneB : (a :: t) ≠ [] := by simp
              conv_lhs => rw [← List.dropLast_append_getLast hneB]
              simp [reverseBlock, List.reverse_append]
          rw [hrev_eq, List.mem_reverse, List.mem_map] at hq
          rcases hq with ⟨p, hp, rfl⟩
          simpa using hdl_len B hB p hp
        rcases hadj with hff | hfl | hlf | hll
        · refine ⟨reverseBlock B₁, B₂, reverseBlock_valid hR_symm hB1_val, hB2_val,
            by rw [reverseBlock_last hR_symm]; exact hff, reverseBlock_verts B₁, rfl,
            reverseBlock_length B₁, rfl, fun Q h => reverseBlock_hasAuxIn.mpr h, fun _ h => h,
            hrev_dl B₁ hB1_mem, htl_len B₂ hB2_mem⟩
        · refine ⟨reverseBlock B₁, reverseBlock B₂, reverseBlock_valid hR_symm hB1_val,
            reverseBlock_valid hR_symm hB2_val,
            by rw [reverseBlock_last hR_symm, reverseBlock_first hR_symm]; exact hfl,
            reverseBlock_verts B₁, reverseBlock_verts B₂,
            reverseBlock_length B₁, reverseBlock_length B₂,
            fun Q h => reverseBlock_hasAuxIn.mpr h, fun Q h => reverseBlock_hasAuxIn.mpr h,
            hrev_dl B₁ hB1_mem, hrev_tl B₂ hB2_mem⟩
        · refine ⟨B₁, B₂, hB1_val, hB2_val, hlf, rfl, rfl, rfl, rfl,
            fun _ h => h, fun _ h => h, hdl_len B₁ hB1_mem, htl_len B₂ hB2_mem⟩
        · refine ⟨B₁, reverseBlock B₂, hB1_val, reverseBlock_valid hR_symm hB2_val,
            by rw [reverseBlock_first hR_symm]; exact hll, rfl, reverseBlock_verts B₂,
            rfl, reverseBlock_length B₂, fun _ h => h, fun Q h => reverseBlock_hasAuxIn.mpr h,
            hdl_len B₁ hB1_mem, hrev_tl B₂ hB2_mem⟩
      obtain ⟨B₁', B₂', h1', h2', hadj', hv1', hv2', hlen1', hlen2', haux1', haux2', hdl1', htl2'⟩ := hori
      have hdisj12' : Disjoint (listPathVerts B₁') (listPathVerts B₂') := by
        rw [hv1', hv2']; exact hdisj12
      let BM := mergeBlocks h1' h2' []
      have hBM_val : BlockValid G P_i R_aux BM :=
        mergeBlocks_valid h1' h2' hdisj12' [] List.nodup_nil
          (by simp [hadj']) (by simp) (by simp)
      have hBM_verts : listPathVerts BM = listPathVerts B₁ ∪ listPathVerts B₂ := by
        simp [BM, mergeBlocks_verts, hv1', hv2']
      have hBM_all2 : ∀ q ∈ BM, 2 ≤ q.length := mergeBlocks_all_len_ge_two h1' h2' [] hdl1' htl2'
      let blocks1 := BM :: rest
      have hlen_lt : blocks1.length < n := by
        have : blocks1.length = rest.length + 1 := rfl
        omega
      have hval1 : ∀ B ∈ blocks1, BlockValid G P_i R_aux B := by
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hBM_val
        · exact hval B (hperm_all.subset (by simp [hB]))
      have hpw1 : blocks1.Pairwise (fun X Y => Disjoint (listPathVerts X) (listPathVerts Y)) := by
        rw [List.pairwise_cons]
        refine ⟨fun X hX => ?_, hpw_all.2.2⟩
        rw [hBM_verts]
        exact Finset.disjoint_union_left.mpr ⟨hpw_all.1 X (by simp [hX]), hpw_all.2.1 X hX⟩
      have hverts_eq1 : blocks1.foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
          blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ := by
        have hfold_perm : ∀ {L₁ L₂ : List (List (List V))}, L₁.Perm L₂ →
            L₁.foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
            L₂.foldr (fun B acc => listPathVerts B ∪ acc) ∅ := by
          intro L₁ L₂ hp
          induction hp with
          | nil => rfl
          | cons x _ ihp => simp [ihp]
          | swap x y l => ext v; simp; tauto
          | trans _ _ ih1 ih2 => exact ih1.trans ih2
        rw [← hfold_perm hperm_all]
        simp [blocks1, hBM_verts, Finset.union_assoc]
      have hsum_eq1 : (blocks1.map (fun B => B.length - 1)).sum =
          (blocks.map (fun B => B.length - 1)).sum := by
        rw [← (hperm_all.map _).sum_eq]
        simp only [blocks1, List.map_cons, List.sum_cons, BM, mergeBlocks_length, hlen1', hlen2']
        have ha : 1 ≤ B₁.length := List.length_pos_of_ne_nil hB1_val.1
        have hb : 1 ≤ B₂.length := List.length_pos_of_ne_nil hB2_val.1
        omega
      have haux_step : ∀ Q_set, (∃ B ∈ blocks, BlockHasAuxIn Q_set B) →
          ∃ B ∈ blocks1, BlockHasAuxIn Q_set B := by
        rintro Q_set ⟨B, hB, haux⟩
        have hBm := hperm_all.symm.subset hB
        rcases List.mem_cons.mp hBm with rfl | hBm
        · exact ⟨BM, by simp [blocks1], mergeBlocks_hasAuxIn h1' h2' [] Q_set (Or.inl (haux1' Q_set haux))⟩
        · rcases List.mem_cons.mp hBm with rfl | hBm
          · exact ⟨BM, by simp [blocks1], mergeBlocks_hasAuxIn h1' h2' [] Q_set (Or.inr (haux2' Q_set haux))⟩
          · exact ⟨B, by simp [blocks1, hBm], haux⟩
      have hdl1 : ∀ B ∈ blocks1, ∀ q ∈ B.dropLast, 2 ≤ q.length := by
        intro B hB q hq
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hBM_all2 q (List.mem_of_mem_dropLast hq)
        · exact hdl_len B (hperm_all.subset (by simp [hB])) q hq
      have htl1 : ∀ B ∈ blocks1, ∀ q ∈ B.tail, 2 ≤ q.length := by
        intro B hB q hq
        rcases List.mem_cons.mp hB with rfl | hB
        · exact hBM_all2 q (List.mem_of_mem_tail hq)
        · exact htl_len B (hperm_all.subset (by simp [hB])) q hq
      obtain ⟨blocks', hne', hle', hval', hpw', hverts', hsum', haux', hnt', hdl', htl'⟩ :=
        ih blocks1.length hlen_lt blocks1 rfl (by simp [blocks1]) hval1 hpw1
          ⟨BM, by simp [blocks1], hBM_all2⟩ hdl1 htl1
      exact ⟨blocks', hne', hle', hval', hpw', hverts'.trans hverts_eq1, hsum'.trans hsum_eq1,
        fun Q h => haux' Q (haux_step Q h), hnt', hdl', htl'⟩
    · -- No two distinct blocks have adjacent outer ends: pick blockFirst from each block!
      push Not at hadj_ex
      let f : Fin blocks.length → {v : V // v ∈ (P_i : Set V)} := fun i =>
        ⟨blockFirst (hval blocks[i.1] (List.getElem_mem i.2)),
          blockFirst_mem_core (hval blocks[i.1] (List.getElem_mem i.2))⟩
      have hf_inj : Function.Injective f := by
        intro i₁ i₂ heq
        by_contra hne_i
        have hdisj : Disjoint (listPathVerts blocks[i₁.1]) (listPathVerts blocks[i₂.1]) := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_i) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hpw i₁.1 i₂.1 i₁.2 i₂.2 hlt
          · exact (List.pairwise_iff_getElem.mp hpw i₂.1 i₁.1 i₂.2 i₁.2 hgt).symm
        have hv1 := blockFirst_mem_verts (hval blocks[i₁.1] (List.getElem_mem i₁.2))
        have hv2 := blockFirst_mem_verts (hval blocks[i₂.1] (List.getElem_mem i₂.2))
        have hveq : blockFirst (hval blocks[i₁.1] (List.getElem_mem i₁.2)) =
            blockFirst (hval blocks[i₂.1] (List.getElem_mem i₂.2)) :=
          congrArg (fun z : {v : V // v ∈ (P_i : Set V)} => z.1) heq
        exact Finset.disjoint_left.mp hdisj hv1 (hveq ▸ hv2)
      let S_ind : Finset {v : V // v ∈ (P_i : Set V)} := Finset.univ.image f
      have hS_ind : (G.induce (P_i : Set V)).IsIndepSet (S_ind : Set {v : V // v ∈ (P_i : Set V)}) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i₂, _, rfl⟩
        have hi_ne : i₁ ≠ i₂ := fun h => hxy (congrArg f h)
        intro hadj_xy
        exact hadj_ex i₁ i₂ hi_ne (Or.inl hadj_xy)
      have hlen_le : blocks.length ≤ b := by
        have hc : S_ind.card = blocks.length := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
        rw [← hc]
        exact hInd S_ind hS_ind
      exact ⟨blocks, hne, hlen_le, hval, hpw, rfl, rfl, fun _ h => h, hnt, hdl_len, htl_len⟩

private lemma blockFirst_ne_blockLast_of_all2 {G : SimpleGraph V} {P_i : Finset V}
    {R_aux : V → V → Prop} :
    ∀ {B : List (List V)} (hB : BlockValid G P_i R_aux B),
      (∀ q ∈ B, 2 ≤ q.length) → blockFirst hB ≠ blockLast hB
  | [], hB, _ => absurd rfl hB.1
  | [q₀], hB, h2 => by
    have hq₀_nd := (hB.2.1 q₀ (by simp)).2.1
    have hq₀_len := h2 q₀ (by simp)
    revert hB h2 hq₀_nd hq₀_len
    cases q₀ with
    | nil => intro _ _ _ hlen; simp at hlen
    | cons a t =>
      intro hB _ hq₀_nd hq₀_len
      have ht_ne : t ≠ [] := by intro ht; simp [ht] at hq₀_len
      have ha_not_t : a ∉ t := (List.nodup_cons.mp hq₀_nd).1
      have hfst : blockFirst hB = a := by simp [blockFirst]
      have hlst : blockLast hB = t.getLast ht_ne := by simp [blockLast, List.getLast_cons ht_ne]
      rw [hfst, hlst]
      intro heq
      exact ha_not_t (heq ▸ List.getLast_mem ht_ne)
  | q₀ :: q₁ :: qs', hB, _ => by
    have hdisj_fl : Disjoint ((q₀ :: q₁ :: qs').head hB.1).toFinset
        ((q₀ :: q₁ :: qs').getLast hB.1).toFinset := by
      have hpw1 := hB.2.2.1
      rw [List.pairwise_cons] at hpw1
      have hlt_in : (q₀ :: q₁ :: qs').getLast hB.1 ∈ q₁ :: qs' := by simp
      exact hpw1.1 _ hlt_in
    intro heq
    have h1 : blockFirst hB ∈ ((q₀ :: q₁ :: qs').head hB.1).toFinset :=
      List.mem_toFinset.mpr (List.head_mem _)
    have h2 : blockLast hB ∈ ((q₀ :: q₁ :: qs').getLast hB.1).toFinset :=
      List.mem_toFinset.mpr (List.getLast_mem _)
    exact Finset.disjoint_left.mp hdisj_fl h1 (heq ▸ h2)

/-- Phase 2 (CDS-assisted merging): merge `p` pairwise disjoint valid blocks into ONE single valid
block using at most `p - 1` fresh reserved CDSs from `D_list`. -/
private lemma cds_merge_blocks {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop} :
    ∀ (blocks : List (List (List V))) (D_list : List (Finset V)),
      blocks ≠ [] →
      blocks.length - 1 ≤ D_list.length →
      (∀ B ∈ blocks, BlockValid G P_i R_aux B) →
      blocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) →
      D_list.Pairwise Disjoint →
      (∀ D ∈ D_list, IsCoreCDS G P_i D) →
      (∀ D ∈ D_list, ∀ B ∈ blocks, Disjoint D (listPathVerts B)) →
      (∃ B ∈ blocks, ∀ q ∈ B, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.dropLast, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.tail, 2 ≤ q.length) →
      ∃ (B_final : List (List V)) (D_rem : List (Finset V)),
        ∃ hBf : BlockValid G P_i R_aux B_final,
          (∀ q ∈ B_final, 2 ≤ q.length) ∧
          blockFirst hBf ≠ blockLast hBf ∧
          B_final.length - 1 = (blocks.map (fun B => B.length - 1)).sum ∧
          blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ⊆ listPathVerts B_final ∧
          listPathVerts B_final ⊆ blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i ∧
          D_rem.length = D_list.length - (blocks.length - 1) ∧
          D_rem.Pairwise Disjoint ∧
          (∀ D ∈ D_rem, IsCoreCDS G P_i D) ∧
          (∀ D ∈ D_rem, Disjoint D (listPathVerts B_final)) ∧
          (∀ Q_set : Finset V, (∃ B ∈ blocks, BlockHasAuxIn Q_set B) →
            BlockHasAuxIn Q_set B_final) := by
  suffices hmain : ∀ n : ℕ, ∀ (blocks : List (List (List V))) (D_list : List (Finset V)),
      blocks.length = n →
      blocks ≠ [] →
      blocks.length - 1 ≤ D_list.length →
      (∀ B ∈ blocks, BlockValid G P_i R_aux B) →
      blocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) →
      D_list.Pairwise Disjoint →
      (∀ D ∈ D_list, IsCoreCDS G P_i D) →
      (∀ D ∈ D_list, ∀ B ∈ blocks, Disjoint D (listPathVerts B)) →
      (∃ B ∈ blocks, ∀ q ∈ B, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.dropLast, 2 ≤ q.length) →
      (∀ B ∈ blocks, ∀ q ∈ B.tail, 2 ≤ q.length) →
      ∃ (B_final : List (List V)) (D_rem : List (Finset V)),
        ∃ hBf : BlockValid G P_i R_aux B_final,
          (∀ q ∈ B_final, 2 ≤ q.length) ∧
          blockFirst hBf ≠ blockLast hBf ∧
          B_final.length - 1 = (blocks.map (fun B => B.length - 1)).sum ∧
          blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ⊆ listPathVerts B_final ∧
          listPathVerts B_final ⊆ blocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i ∧
          D_rem.length = D_list.length - (blocks.length - 1) ∧
          D_rem.Pairwise Disjoint ∧
          (∀ D ∈ D_rem, IsCoreCDS G P_i D) ∧
          (∀ D ∈ D_rem, Disjoint D (listPathVerts B_final)) ∧
          (∀ Q_set : Finset V, (∃ B ∈ blocks, BlockHasAuxIn Q_set B) →
            BlockHasAuxIn Q_set B_final) by
    intro blocks D_list
    exact hmain blocks.length blocks D_list rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro blocks D_list hblen hne hDlen hval hpw hDpw hDcds hDdisj hnt hdl htl
    cases blocks with
    | nil => exact absurd rfl hne
    | cons B₁ rest =>
      cases rest with
      | nil =>
        have hB1 := hval B₁ (by simp)
        have hB1_all2 : ∀ q ∈ B₁, 2 ≤ q.length := by
          rcases hnt with ⟨B, hB, h2⟩
          simp only [List.mem_singleton] at hB
          exact hB ▸ h2
        have hne_ends : blockFirst hB1 ≠ blockLast hB1 :=
          blockFirst_ne_blockLast_of_all2 hB1 hB1_all2
        exact ⟨B₁, D_list, hB1, hB1_all2, hne_ends, by simp, by simp,
          by simp [Finset.subset_union_left], by simp, hDpw, hDcds,
          fun D hD => hDdisj D hD B₁ (by simp),
          fun Q ⟨B, hB, haux⟩ => by simp only [List.mem_singleton] at hB; exact hB ▸ haux⟩
      | cons B₂ rest' =>
        cases D_list with
        | nil => simp at hDlen
        | cons D D_rest =>
          have hB1 := hval B₁ (by simp)
          have hB2 := hval B₂ (by simp)
          rw [List.pairwise_cons, List.pairwise_cons] at hpw
          rw [List.pairwise_cons] at hDpw
          obtain ⟨hD_subP, _, hD_conn, hD_dom⟩ := hDcds D (by simp)
          have hv1_notD : blockLast hB1 ∉ D :=
            Finset.disjoint_right.mp (hDdisj D (by simp) B₁ (by simp)) (blockLast_mem_verts hB1)
          have hv2_notD : blockFirst hB2 ∉ D :=
            Finset.disjoint_right.mp (hDdisj D (by simp) B₂ (by simp)) (blockFirst_mem_verts hB2)
          obtain ⟨d₁, hd₁, hadj1⟩ := (hD_dom (blockLast hB1) (blockLast_mem_core hB1)).resolve_left hv1_notD
          obtain ⟨d₂, hd₂, hadj2⟩ := (hD_dom (blockFirst hB2) (blockFirst_mem_core hB2)).resolve_left hv2_notD
          obtain ⟨w_path, hw_isPath⟩ := hD_conn.exists_isPath ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
          let mid : List V := w_path.support.map Subtype.val
          have hmid_nd : mid.Nodup := hw_isPath.support_nodup.map Subtype.val_injective
          have hmid_subD : mid.toFinset ⊆ D := by
            intro v hv
            rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨x, _, rfl⟩
            exact x.2
          have hmid_ne : mid ≠ [] := by
            rw [ne_eq, List.map_eq_nil_iff]; exact Walk.support_ne_nil w_path
          have hmid_head : mid.head hmid_ne = d₁ := by
            rw [List.head_map]; exact congrArg Subtype.val (Walk.head_support w_path)
          have hmid_last : mid.getLast hmid_ne = d₂ := by
            rw [List.getLast_map]; exact congrArg Subtype.val (Walk.getLast_support w_path)
          have hmid_ch0 : mid.IsChain G.Adj :=
            List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) (Walk.isChain_adj_support w_path)
          have hmid_chain : (blockLast hB1 :: mid ++ [blockFirst hB2]).IsChain G.Adj := by
            have h1 : (blockLast hB1 :: mid).IsChain G.Adj :=
              hmid_ch0.cons_of_ne_nil hmid_ne (by rw [hmid_head]; exact hadj1.symm)
            refine h1.append (List.isChain_singleton _) ?_
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons hmid_ne, hmid_last] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx hy
            exact hadj2
          let BM := mergeBlocks hB1 hB2 mid
          have hBM_val : BlockValid G P_i R_aux BM :=
            mergeBlocks_valid hB1 hB2 (hpw.1 B₂ (by simp)) mid hmid_nd hmid_chain
              ((hDdisj D (by simp) B₁ (by simp)).mono_left hmid_subD)
              ((hDdisj D (by simp) B₂ (by simp)).mono_left hmid_subD)
          have hBM_verts : listPathVerts BM = listPathVerts B₁ ∪ listPathVerts B₂ ∪ mid.toFinset :=
            mergeBlocks_verts hB1 hB2 mid
          have hBM_all2 : ∀ q ∈ BM, 2 ≤ q.length :=
            mergeBlocks_all_len_ge_two hB1 hB2 mid (hdl B₁ (by simp)) (htl B₂ (by simp))
          have hlen_rem : (BM :: rest').length - 1 ≤ D_rest.length := by
            simp only [List.length_cons] at hDlen ⊢; omega
          have hval_rem : ∀ B ∈ BM :: rest', BlockValid G P_i R_aux B := by
            intro B hB
            rcases List.mem_cons.mp hB with rfl | hB
            · exact hBM_val
            · exact hval B (by simp [hB])
          have hpw_rem : (BM :: rest').Pairwise
              (fun X Y => Disjoint (listPathVerts X) (listPathVerts Y)) := by
            rw [List.pairwise_cons]
            refine ⟨fun X hX => ?_, hpw.2.2⟩
            rw [hBM_verts]
            exact Finset.disjoint_union_left.mpr
              ⟨Finset.disjoint_union_left.mpr ⟨hpw.1 X (by simp [hX]), hpw.2.1 X hX⟩,
                (hDdisj D (by simp) X (by simp [hX])).mono_left hmid_subD⟩
          have hDdisj_rem : ∀ D' ∈ D_rest, ∀ B ∈ BM :: rest', Disjoint D' (listPathVerts B) := by
            intro D' hD' B hB
            rcases List.mem_cons.mp hB with rfl | hB
            · rw [hBM_verts]
              exact Finset.disjoint_union_right.mpr
                ⟨Finset.disjoint_union_right.mpr
                  ⟨hDdisj D' (by simp [hD']) B₁ (by simp), hDdisj D' (by simp [hD']) B₂ (by simp)⟩,
                  (hDpw.1 D' hD').symm.mono_right hmid_subD⟩
            · exact hDdisj D' (by simp [hD']) B (by simp [hB])
          have hdl_rem : ∀ B ∈ BM :: rest', ∀ q ∈ B.dropLast, 2 ≤ q.length := by
            intro B hB q hq
            rcases List.mem_cons.mp hB with rfl | hB
            · exact hBM_all2 q (List.mem_of_mem_dropLast hq)
            · exact hdl B (by simp [hB]) q hq
          have htl_rem : ∀ B ∈ BM :: rest', ∀ q ∈ B.tail, 2 ≤ q.length := by
            intro B hB q hq
            rcases List.mem_cons.mp hB with rfl | hB
            · exact hBM_all2 q (List.mem_of_mem_tail hq)
            · exact htl B (by simp [hB]) q hq
          obtain ⟨B_final, D_rem, hBf, hBf_all2, hBf_ne, hBf_len, hBf_sup, hBf_sub, hDrem_len,
            hDrem_pw, hDrem_cds, hDrem_disj, hBf_aux⟩ :=
            ih (BM :: rest').length (by simp only [List.length_cons] at hblen ⊢; omega)
              (BM :: rest') D_rest rfl (by simp) hlen_rem hval_rem hpw_rem hDpw.2
              (fun D' hD' => hDcds D' (by simp [hD'])) hDdisj_rem
              ⟨BM, by simp, hBM_all2⟩ hdl_rem htl_rem
          refine ⟨B_final, D_rem, hBf, hBf_all2, hBf_ne, ?_, ?_, ?_, ?_, hDrem_pw, hDrem_cds,
            hDrem_disj, ?_⟩
          · rw [hBf_len]
            simp only [List.map_cons, List.sum_cons, BM, mergeBlocks_length]
            have ha : 1 ≤ B₁.length := List.length_pos_of_ne_nil hB1.1
            have hb : 1 ≤ B₂.length := List.length_pos_of_ne_nil hB2.1
            omega
          · intro v hv
            refine hBf_sup ?_
            simp only [List.foldr_cons, hBM_verts, mem_union] at hv ⊢
            tauto
          · intro v hv
            have hv' := hBf_sub hv
            simp only [List.foldr_cons, hBM_verts, mem_union] at hv' ⊢
            rcases hv' with (((h1 | h2) | hmid) | hrest) | hP
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl h2))
            · exact Or.inr (hD_subP (hmid_subD hmid))
            · exact Or.inl (Or.inr (Or.inr hrest))
            · exact Or.inr hP
          · rw [hDrem_len]
            simp only [List.length_cons]
            omega
          · rintro Q_set ⟨B, hB, haux⟩
            refine hBf_aux Q_set ?_
            rcases List.mem_cons.mp hB with rfl | hB
            · exact ⟨BM, by simp, mergeBlocks_hasAuxIn hB1 hB2 mid Q_set (Or.inl haux)⟩
            · rcases List.mem_cons.mp hB with rfl | hB
              · exact ⟨BM, by simp, mergeBlocks_hasAuxIn hB1 hB2 mid Q_set (Or.inr haux)⟩
              · exact ⟨B, by simp [hB], haux⟩

/-- Core single-core absorption step: given a nonempty list `extBlocks` of pairwise vertex-disjoint
nontrivial blocks with outer ports in `P_i` and internal auxiliary edges satisfying `R_aux`,
plus `≥ 2 * b + 2` pairwise disjoint connected dominating sets of `P_i` avoiding `extBlocks`,
uses greedy edge concatenation, CDS-assisted merging, `(b + 1)`-connectivity, and `hCE`
to produce ONE single merged block `B_final` and a closing `B_final.last → B_final.first` path
`hlist` inside `P_i` whose combined vertices equal `allExtVerts ∪ P_i`. -/
theorem absorb_one_core_merge {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {b : ℕ}
    (hInd : IndepNumLe (G.induce (P_i : Set V)) b)
    (hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)))
    (extBlocks : List (List (List V))) (hext_ne : extBlocks ≠ [])
    (hext_val : ∀ B ∈ extBlocks, BlockValid G P_i R_aux B)
    (hext_pw : extBlocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)))
    (hext_len2 : ∀ B ∈ extBlocks, ∀ q ∈ B, 2 ≤ q.length)
    (D_list : List (Finset V)) (hD_len : 2 * b + 2 ≤ D_list.length)
    (hD_pw : D_list.Pairwise Disjoint)
    (hD_cds : ∀ D ∈ D_list, IsCoreCDS G P_i D)
    (hD_disj : ∀ D ∈ D_list, ∀ B ∈ extBlocks, Disjoint D (listPathVerts B)) :
    ∃ (B_final : List (List V)) (hBf : BlockValid G P_i R_aux B_final) (hlist : List V),
      (∀ q ∈ B_final, 2 ≤ q.length) ∧
      B_final.length - 1 = (extBlocks.map (fun B => B.length - 1)).sum ∧
      3 ≤ hlist.length ∧ hlist.Nodup ∧ hlist.IsChain G.Adj ∧
      (∃ hne : hlist ≠ [], hlist.head hne = blockLast hBf ∧ hlist.getLast hne = blockFirst hBf) ∧
      Disjoint hlist.tail.dropLast.toFinset (listPathVerts B_final) ∧
      listPathVerts B_final ∪ hlist.tail.dropLast.toFinset =
        extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i ∧
      (∀ Q_set : Finset V, (∃ B ∈ extBlocks, BlockHasAuxIn Q_set B) →
        BlockHasAuxIn Q_set B_final) := by
  -- Add singleton blocks [[x]] for uncovered non-reserve vertices of P_i
  let extVerts : Finset V := extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅
  let resVerts : Finset V := D_list.foldr (· ∪ ·) ∅
  let singlesSet : Finset V := P_i \ (extVerts ∪ resVerts)
  let singles : List (List (List V)) := singlesSet.toList.map (fun x => [[x]])
  let initBlocks : List (List (List V)) := extBlocks ++ singles
  have hinit_ne : initBlocks ≠ [] := List.append_ne_nil_of_left_ne_nil hext_ne singles
  have hsing_val : ∀ x ∈ singlesSet, BlockValid G P_i R_aux [[x]] := by
    intro x hx
    have hxP : x ∈ P_i := (Finset.mem_sdiff.mp hx).1
    exact ⟨by simp, fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨by simp, List.nodup_singleton x, List.isChain_singleton x⟩,
      List.pairwise_singleton _ _, ⟨by simp, hxP⟩, ⟨by simp, hxP⟩, List.isChain_singleton _⟩
  have hinit_val : ∀ B ∈ initBlocks, BlockValid G P_i R_aux B := by
    intro B hB
    rcases List.mem_append.mp hB with hE | hS
    · exact hext_val B hE
    · rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
      exact hsing_val x (Finset.mem_toList.mp hx)
  have hsing_verts : ∀ x : V, listPathVerts [[x]] = {x} := by
    intro x; simp [listPathVerts]
  have hsing_pw : singles.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) := by
    rw [List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList singlesSet)).imp fun {x y} hne => ?_
    simp [hsing_verts, hne]
  have hinit_pw : initBlocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)) := by
    rw [List.pairwise_append]
    refine ⟨hext_pw, hsing_pw, ?_⟩
    intro B hB S hS
    rcases List.mem_map.mp hS with ⟨x, hx, rfl⟩
    rw [hsing_verts, Finset.disjoint_singleton_right]
    have hx_not : x ∉ extVerts := by
      have := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).2
      exact fun hm => this (Finset.mem_union_left _ hm)
    intro hm
    refine hx_not ?_
    clear * - hB hm
    induction extBlocks with
    | nil => cases hB
    | cons A M ihM =>
      rcases List.mem_cons.mp hB with rfl | hB
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (ihM hB)
  have hinit_nt : ∃ B ∈ initBlocks, ∀ q ∈ B, 2 ≤ q.length := by
    rcases List.exists_mem_of_ne_nil extBlocks hext_ne with ⟨B, hB⟩
    exact ⟨B, List.mem_append_left _ hB, hext_len2 B hB⟩
  have hinit_dl : ∀ B ∈ initBlocks, ∀ q ∈ B.dropLast, 2 ≤ q.length := by
    intro B hB q hq
    rcases List.mem_append.mp hB with hE | hS
    · exact hext_len2 B hE q (List.mem_of_mem_dropLast hq)
    · rcases List.mem_map.mp hS with ⟨x, _, rfl⟩
      simp at hq
  have hinit_tl : ∀ B ∈ initBlocks, ∀ q ∈ B.tail, 2 ≤ q.length := by
    intro B hB q hq
    rcases List.mem_append.mp hB with hE | hS
    · exact hext_len2 B hE q (List.mem_of_mem_tail hq)
    · rcases List.mem_map.mp hS with ⟨x, _, rfl⟩
      simp at hq
  -- Phase 1: greedy concatenation down to ≤ b blocks
  obtain ⟨midBlocks, hmid_ne, hmid_le_b, hmid_val, hmid_pw, hmid_verts, hmid_sum, hmid_aux,
    hmid_nt, hmid_dl, hmid_tl⟩ :=
    greedy_concat_blocks hR_symm hInd initBlocks.length initBlocks rfl hinit_ne hinit_val hinit_pw
      hinit_nt hinit_dl hinit_tl
  have hinit_verts_eq : initBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
      extVerts ∪ singlesSet := by
    have hfold_app : ∀ (L₁ L₂ : List (List (List V))),
        (L₁ ++ L₂).foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
        L₁.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪
        L₂.foldr (fun B acc => listPathVerts B ∪ acc) ∅ := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp
      | cons a l ih => simp [ih, Finset.union_assoc]
    have hsing_fold : singles.foldr (fun B acc => listPathVerts B ∪ acc) ∅ = singlesSet := by
      have : ∀ L : List V, (L.map (fun x => [[x]])).foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
          L.toFinset := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih => simp [hsing_verts, ih]
      rw [this, Finset.toList_toFinset]
    rw [hfold_app, hsing_fold]
  have hD_disj_mid : ∀ D ∈ D_list, ∀ B ∈ midBlocks, Disjoint D (listPathVerts B) := by
    intro D hD B hB
    have hB_sub : listPathVerts B ⊆ initBlocks.foldr (fun X acc => listPathVerts X ∪ acc) ∅ := by
      rw [← hmid_verts]
      clear * - hB
      induction midBlocks with
      | nil => cases hB
      | cons X M ihM =>
        rcases List.mem_cons.mp hB with rfl | hB
        · exact Finset.subset_union_left
        · exact (ihM hB).trans Finset.subset_union_right
    rw [hinit_verts_eq] at hB_sub
    refine (Finset.disjoint_union_right.mpr ⟨?_, ?_⟩).mono_right hB_sub
    · clear * - hD_disj hD
      induction extBlocks with
      | nil => simp [extVerts]
      | cons X M ihM =>
        simp only [extVerts, List.foldr_cons]
        exact Finset.disjoint_union_right.mpr
          ⟨hD_disj D hD X (by simp), ihM (fun D' hD' Y hY => hD_disj D' hD' Y (by simp [hY]))⟩
    · rw [Finset.disjoint_left]
      intro v hvD hvS
      have hvRes : v ∈ resVerts := by
        clear * - hD hvD
        induction D_list with
        | nil => cases hD
        | cons X M ihM =>
          rcases List.mem_cons.mp hD with rfl | hD
          · exact Finset.mem_union_left _ hvD
          · exact Finset.mem_union_right _ (ihM hD)
      exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_union_right _ hvRes)
  -- Phase 2: CDS-assisted merging into 1 block
  have hmid_len_le : midBlocks.length - 1 ≤ D_list.length := by omega
  obtain ⟨B_final, D_rem, hBf, hBf_all2, hBf_ne, hBf_len, hBf_sup, hBf_sub, hDrem_len,
    hDrem_pw, hDrem_cds, hDrem_disj, hBf_aux⟩ :=
    cds_merge_blocks midBlocks D_list hmid_ne hmid_len_le hmid_val hmid_pw hD_pw hD_cds
      hD_disj_mid hmid_nt hmid_dl hmid_tl
  -- Phase 3: (b + 1)-connectivity on U := {u, v} ∪ (P_i \ listPathVerts B_final) & Chvátal–Erdős
  let u : V := blockFirst hBf
  let v : V := blockLast hBf
  let uncov : Finset V := P_i \ listPathVerts B_final
  let U : Finset V := insert u (insert v uncov)
  have hU_sub_P : U ⊆ P_i := by
    intro x hx
    simp only [U, mem_insert, uncov, mem_sdiff] at hx
    rcases hx with rfl | rfl | ⟨hxP, _⟩
    · exact blockFirst_mem_core hBf
    · exact blockLast_mem_core hBf
    · exact hxP
  have hDrem_len_ge : (b + 1) + 1 ≤ D_rem.length := by omega
  have hDrem_sub_U : ∀ D ∈ D_rem, D ⊆ U := by
    intro D hD x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨(hDrem_cds D hD).1 hx, Finset.disjoint_left.mp (hDrem_disj D hD) hx⟩))
  have hU_conn : IsKConnected (G.induce (U : Set V)) (b + 1) :=
    isKConnected_of_disjoint_CDS hU_sub_P D_rem hDrem_len_ge hDrem_pw hDrem_cds hDrem_sub_U
  have hU_ind : IndepNumLe (G.induce (U : Set V)) b := indepNumLe_of_subset hU_sub_P hInd
  have hU_hc : IsHamiltonConnected (G.induce (U : Set V)) := hCE U hU_conn hU_ind
  have huU : u ∈ U := Finset.mem_insert_self u _
  have hvU : v ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
  have hvu_ne : (⟨v, hvU⟩ : {x : V // x ∈ (U : Set V)}) ≠ ⟨u, huU⟩ := fun h =>
    hBf_ne (congrArg Subtype.val h).symm
  obtain ⟨hp, hhp⟩ := hU_hc ⟨v, hvU⟩ ⟨u, huU⟩ hvu_ne
  let hlist : List V := hp.support.map Subtype.val
  have hh_ne : hlist ≠ [] := by
    rw [ne_eq, List.map_eq_nil_iff]; exact Walk.support_ne_nil hp
  have hh_nd : hlist.Nodup := hhp.isPath.support_nodup.map Subtype.val_injective
  have hh_ch : hlist.IsChain G.Adj :=
    List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) (Walk.isChain_adj_support hp)
  have hh_head : hlist.head hh_ne = v := by
    rw [List.head_map]; exact congrArg Subtype.val (Walk.head_support hp)
  have hh_last : hlist.getLast hh_ne = u := by
    rw [List.getLast_map]; exact congrArg Subtype.val (Walk.getLast_support hp)
  have hh_toFinset : hlist.toFinset = U := by
    ext x
    simp only [hlist, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩; exact y.2
    · intro hx; exact ⟨⟨x, hx⟩, hhp.mem_support ⟨x, hx⟩, rfl⟩
  have hb_pos : 1 ≤ b := by
    have hv_ind : (G.induce (P_i : Set V)).IsIndepSet
        ((({⟨u, blockFirst_mem_core hBf⟩} : Finset {x : V // x ∈ (P_i : Set V)}) : Set _)) := by
      simp [SimpleGraph.IsIndepSet]
    have := hInd {⟨u, blockFirst_mem_core hBf⟩} hv_ind
    simpa using this
  have hh_len3 : 3 ≤ hlist.length := by
    have hc : hlist.length = U.card := by
      rw [← List.toFinset_card_of_nodup hh_nd, hh_toFinset]
    have hU_gt : b + 1 < U.card := by
      simpa [Fintype.card_coe] using hU_conn.1
    omega
  have hh_decomp : hlist = v :: hlist.tail.dropLast ++ [u] := by
    rcases h : hlist with _ | ⟨a, t⟩
    · simp [h] at hh_len3
    · have ht_ne : t ≠ [] := by intro ht; simp [h, ht] at hh_len3
      have ha : a = v := by simpa [h] using hh_head
      have hl : t.getLast ht_ne = u := by simpa [h, List.getLast_cons ht_ne] using hh_last
      rw [← ha, ← hl]
      simp only [List.tail_cons, List.cons_append]
      congr 1
      exact (List.dropLast_append_getLast ht_ne).symm
  have hh_int_eq : hlist.tail.dropLast.toFinset = uncov := by
    have hu_not_uncov : u ∉ uncov := fun hm => (Finset.mem_sdiff.mp hm).2 (blockFirst_mem_verts hBf)
    have hv_not_uncov : v ∉ uncov := fun hm => (Finset.mem_sdiff.mp hm).2 (blockLast_mem_verts hBf)
    have hnd_decomp := hh_nd
    rw [hh_decomp] at hnd_decomp
    have hv_not_int : v ∉ hlist.tail.dropLast := fun hm =>
      (List.nodup_cons.mp hnd_decomp).1 (List.mem_append_left _ hm)
    have hu_not_int : u ∉ hlist.tail.dropLast := by
      have hnd2 : (hlist.tail.dropLast ++ [u]).Nodup := (List.nodup_cons.mp hnd_decomp).2
      rw [List.nodup_append] at hnd2
      intro hm
      exact hnd2.2.2 u hm u (by simp) rfl
    ext x
    have hmemU : x ∈ hlist ↔ x ∈ U := by rw [← List.mem_toFinset, hh_toFinset]
    conv_lhs at hmemU => rw [hh_decomp]
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, U,
      mem_insert] at hmemU
    simp only [List.mem_toFinset]
    constructor
    · intro hx
      have hxU : x = u ∨ x = v ∨ x ∈ uncov := hmemU.mp (Or.inr (Or.inl hx))
      rcases hxU with rfl | rfl | hxu
      · exact absurd hx hu_not_int
      · exact absurd hx hv_not_int
      · exact hxu
    · intro hxu
      have hxh : x = v ∨ x ∈ hlist.tail.dropLast ∨ x = u := hmemU.mpr (Or.inr (Or.inr hxu))
      rcases hxh with rfl | hx | rfl
      · exact absurd hxu hv_not_uncov
      · exact hx
      · exact absurd hxu hu_not_uncov
  have hsum_singles : (singles.map (fun B => B.length - 1)).sum = 0 := by
    simp only [singles, List.map_map]
    have : ∀ L : List V, (L.map (fun x => ([[x]] : List (List V)).length - 1)).sum = 0 := by
      intro L; induction L with | nil => rfl | cons _ _ _ => simp
    exact this singlesSet.toList
  refine ⟨B_final, hBf, hlist, hBf_all2, ?_, hh_len3, hh_nd, hh_ch, ⟨hh_ne, hh_head, hh_last⟩,
    ?_, ?_, ?_⟩
  · rw [hBf_len, hmid_sum]
    simp [initBlocks, hsum_singles]
  · rw [hh_int_eq]
    exact Finset.sdiff_disjoint
  · rw [hh_int_eq]
    ext x
    simp only [uncov, mem_union, mem_sdiff]
    constructor
    · rintro (hxB | ⟨hxP, _⟩)
      · have := hBf_sub hxB
        rw [hmid_verts, hinit_verts_eq] at this
        rcases Finset.mem_union.mp this with h1 | h2
        · rcases Finset.mem_union.mp h1 with h1a | h1b
          · exact Or.inl h1a
          · exact Or.inr (Finset.mem_sdiff.mp h1b).1
        · exact Or.inr h2
      · exact Or.inr hxP
    · rintro (hxE | hxP)
      · left
        refine hBf_sup ?_
        rw [hmid_verts, hinit_verts_eq]
        exact Finset.mem_union_left _ hxE
      · by_cases hxB : x ∈ listPathVerts B_final
        · exact Or.inl hxB
        · exact Or.inr ⟨hxP, hxB⟩
  · rintro Q_set ⟨B, hB, haux⟩
    exact hBf_aux Q_set (hmid_aux Q_set ⟨B, List.mem_append_left _ hB, haux⟩)

/-- Single-core absorption closing step: closes the merged block `B_final` via `hlist` either into
one spanning cycle list (when all external blocks had length `1`, i.e., `P_i` was the last core)
or into a new cyclic tour `Q_new` preserving all remaining auxiliary edges (when some external
block had length `≥ 2`). -/
theorem absorb_one_core {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {b : ℕ}
    (hInd : IndepNumLe (G.induce (P_i : Set V)) b)
    (hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)))
    (extBlocks : List (List (List V))) (hext_ne : extBlocks ≠ [])
    (hext_val : ∀ B ∈ extBlocks, BlockValid G P_i R_aux B)
    (hext_pw : extBlocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)))
    (hext_len2 : ∀ B ∈ extBlocks, ∀ q ∈ B, 2 ≤ q.length)
    (D_list : List (Finset V)) (hD_len : 2 * b + 2 ≤ D_list.length)
    (hD_pw : D_list.Pairwise Disjoint)
    (hD_cds : ∀ D ∈ D_list, IsCoreCDS G P_i D)
    (hD_disj : ∀ D ∈ D_list, ∀ B ∈ extBlocks, Disjoint D (listPathVerts B)) :
    (∀ B ∈ extBlocks, B.length = 1) →
      ∃ cyc : List V,
        3 ≤ cyc.length ∧ cyc.Nodup ∧ cyc.IsChain G.Adj ∧
        (∃ hne : cyc ≠ [], G.Adj (cyc.getLast hne) (cyc.head hne)) ∧
        cyc.toFinset = extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i := by
  intro hall1
  obtain ⟨B_final, hBf, hlist, hBf_all2, hBf_len, hh_len3, hh_nd, hh_ch, ⟨hh_ne, hh_hd, hh_lt⟩,
    hh_disj, hh_cov, _⟩ :=
    absorb_one_core_merge hR_symm hInd hCE extBlocks hext_ne hext_val hext_pw hext_len2
      D_list hD_len hD_pw hD_cds hD_disj
  have hsum0 : (extBlocks.map (fun B => B.length - 1)).sum = 0 := by
    have : ∀ L : List (List (List V)), (∀ B ∈ L, B.length = 1) →
        (L.map (fun B => B.length - 1)).sum = 0 := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons B L ih =>
        intro h
        simp [h B (by simp), ih (fun B' hB' => h B' (by simp [hB']))]
    exact this extBlocks hall1
  have hBf_len1 : B_final.length = 1 := by
    have hpos : 1 ≤ B_final.length := List.length_pos_of_ne_nil hBf.1
    omega
  rcases hBf_eq : B_final with _ | ⟨r₀, _ | ⟨r₁, rs⟩⟩
  · exact absurd hBf_eq hBf.1
  · let mid := hlist.tail.dropLast
    have hr₀_props := hBf.2.1 r₀ (by simp [hBf_eq])
    have hr₀_len2 := hBf_all2 r₀ (by simp [hBf_eq])
    have hr₀_ne : r₀ ≠ [] := hr₀_props.1
    have hbf_eq : blockFirst hBf = r₀.head hr₀_ne := by simp only [blockFirst]; grind
    have hbl_eq : blockLast hBf = r₀.getLast hr₀_ne := by simp only [blockLast]; grind
    have hmid_ne : mid ≠ [] := by
      have : mid.length = hlist.length - 2 := by simp [mid]; omega
      exact List.ne_nil_of_length_pos (by omega)
    have hh_decomp : hlist = r₀.getLast hr₀_ne :: mid ++ [r₀.head hr₀_ne] := by
      rcases h : hlist with _ | ⟨a, t⟩
      · simp [h] at hh_len3
      · have ht_ne : t ≠ [] := by intro ht; simp [h, ht] at hh_len3
        have ha : a = r₀.getLast hr₀_ne := by rw [← hbl_eq, ← hh_hd]; simp [h]
        have hl : t.getLast ht_ne = r₀.head hr₀_ne := by
          rw [← hbf_eq, ← hh_lt]; simp [h, List.getLast_cons ht_ne]
        rw [← ha, ← hl]
        simp only [mid, h, List.tail_cons, List.cons_append]
        congr 1
        exact (List.dropLast_append_getLast ht_ne).symm
    let cyc := r₀ ++ mid
    have hcyc_ne : cyc ≠ [] := by simp [cyc, hr₀_ne]
    have hcyc_len : 3 ≤ cyc.length := by
      have hm1 : 1 ≤ mid.length := List.length_pos_of_ne_nil hmid_ne
      simp only [cyc, List.length_append]; omega
    have hmid_nd : mid.Nodup := by
      rw [hh_decomp] at hh_nd
      exact (List.nodup_append.mp (List.nodup_cons.mp hh_nd).2).1
    have hr₀_disj_mid : Disjoint r₀.toFinset mid.toFinset := by
      have h1 : listPathVerts B_final = r₀.toFinset := by simp [hBf_eq, listPathVerts]
      rw [← h1]; exact hh_disj.symm
    have hcyc_nd : cyc.Nodup := by
      rw [List.nodup_append]
      exact ⟨hr₀_props.2.1, hmid_nd, fun a ha b hb hab =>
        Finset.disjoint_left.mp hr₀_disj_mid (List.mem_toFinset.mpr ha) (hab ▸ List.mem_toFinset.mpr hb)⟩
    have hh_ch' := hh_ch
    rw [hh_decomp] at hh_ch'
    have hmid_ch : mid.IsChain G.Adj := (hh_ch'.tail).left_of_append
    have h1_adj : G.Adj (r₀.getLast hr₀_ne) (mid.head hmid_ne) := by
      have h := List.isChain_cons.mp hh_ch'
      have hhd_app : (mid ++ [r₀.head hr₀_ne]).head? = some (mid.head hmid_ne) := by
        rw [List.head?_eq_some_head (by simp [hmid_ne]), List.head_append_of_ne_nil hmid_ne]
      exact h.1 _ hhd_app
    have h2_adj : G.Adj (mid.getLast hmid_ne) (r₀.head hr₀_ne) := by
      have := (hh_ch'.tail).rel_getLast_head_of_append hmid_ne (by simp)
      simpa using this
    have hcyc_ch : cyc.IsChain G.Adj := by
      refine hr₀_props.2.2.append hmid_ch ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hr₀_ne] at hx
      rw [List.head?_eq_some_head hmid_ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact h1_adj
    have hcyc_close : G.Adj (cyc.getLast hcyc_ne) (cyc.head hcyc_ne) := by
      rw [List.getLast_append_of_ne_nil _ hmid_ne, List.head_append_of_ne_nil hr₀_ne]
      exact h2_adj
    have hcyc_verts : cyc.toFinset = extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i := by
      rw [← hh_cov, hBf_eq]
      simp [cyc, mid, listPathVerts]
    exact ⟨cyc, hcyc_len, hcyc_nd, hcyc_ch, ⟨hcyc_ne, hcyc_close⟩, hcyc_verts⟩
  · simp [hBf_eq] at hBf_len1

/-- Single-core absorption step when other unprocessed cores remain (`∃ B ∈ extBlocks, 2 ≤ B.length`):
produces a new cyclic tour `Q_new` covering `allExtVerts ∪ P_i`, with all auxiliary edges still
satisfying `R_aux` and preserving presence of an auxiliary edge in every remaining core `Q_set`. -/
theorem absorb_one_core_continue {G : SimpleGraph V} {P_i : Finset V} {R_aux : V → V → Prop}
    (hR_symm : ∀ a b, R_aux a b → R_aux b a) {b : ℕ}
    (hInd : IndepNumLe (G.induce (P_i : Set V)) b)
    (hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)))
    (extBlocks : List (List (List V))) (hext_ne : extBlocks ≠ [])
    (hext_val : ∀ B ∈ extBlocks, BlockValid G P_i R_aux B)
    (hext_pw : extBlocks.Pairwise (fun B₁ B₂ => Disjoint (listPathVerts B₁) (listPathVerts B₂)))
    (hext_len2 : ∀ B ∈ extBlocks, ∀ q ∈ B, 2 ≤ q.length)
    (D_list : List (Finset V)) (hD_len : 2 * b + 2 ≤ D_list.length)
    (hD_pw : D_list.Pairwise Disjoint)
    (hD_cds : ∀ D ∈ D_list, IsCoreCDS G P_i D)
    (hD_disj : ∀ D ∈ D_list, ∀ B ∈ extBlocks, Disjoint D (listPathVerts B))
    (hrem : ∃ B ∈ extBlocks, 2 ≤ B.length) :
    ∃ Q_new : List (List V),
      IsCyclicMatch (fun q₁ q₂ => ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [],
        R_aux (q₁.getLast h1) (q₂.head h2)) Q_new ∧
      (∀ q ∈ Q_new, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) ∧
      Q_new.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) ∧
      listPathVerts Q_new = extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i ∧
      (∀ Q_set : Finset V, (∃ B ∈ extBlocks, BlockHasAuxIn Q_set B) →
        ∃ j : Fin Q_new.length,
          ∃ h1 : Q_new[j.1] ≠ [],
          ∃ h2 : (Q_new[(j.1 + 1) % Q_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2))) ≠ [],
            Q_new[j.1].getLast h1 ∈ Q_set ∧
            (Q_new[(j.1 + 1) % Q_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2))).head h2 ∈ Q_set) := by
  obtain ⟨B_final, hBf, hlist, hBf_all2, hBf_len, hh_len3, hh_nd, hh_ch, ⟨hh_ne, hh_hd, hh_lt⟩,
    hh_disj, hh_cov, hBf_aux⟩ :=
    absorb_one_core_merge hR_symm hInd hCE extBlocks hext_ne hext_val hext_pw hext_len2
      D_list hD_len hD_pw hD_cds hD_disj
  have hsum_pos : 1 ≤ (extBlocks.map (fun B => B.length - 1)).sum := by
    rcases hrem with ⟨B, hB, hB2⟩
    have hmem : B.length - 1 ∈ extBlocks.map (fun X => X.length - 1) := List.mem_map_of_mem hB
    exact (by omega : 1 ≤ B.length - 1).trans (List.le_sum_of_mem hmem)
  have hBf_len2 : 2 ≤ B_final.length := by omega
  rcases hBf_cons : B_final with _ | ⟨r₀, tailB⟩
  · simp [hBf_cons] at hBf_len2
  · have htail_ne : tailB ≠ [] := by intro h; simp [hBf_cons, h] at hBf_len2
    let midB := tailB.dropLast
    let rL := tailB.getLast htail_ne
    have hBf_decomp : B_final = r₀ :: (midB ++ [rL]) := by
      rw [hBf_cons, List.dropLast_append_getLast htail_ne]
    let midH := hlist.tail.dropLast
    have hr₀_props := hBf.2.1 r₀ (by rw [hBf_decomp]; simp)
    have hrL_props := hBf.2.1 rL (by rw [hBf_decomp]; simp)
    have hr₀_ne : r₀ ≠ [] := hr₀_props.1
    have hrL_ne : rL ≠ [] := hrL_props.1
    have hbf_eq : blockFirst hBf = r₀.head hr₀_ne := by simp only [blockFirst]; grind
    have hbl_eq : blockLast hBf = rL.getLast hrL_ne := by
      simp only [blockLast]
      have : B_final.getLast hBf.1 = rL := by simp [hBf_decomp]
      grind
    have hmidH_ne : midH ≠ [] := by
      have : midH.length = hlist.length - 2 := by simp [midH]; omega
      exact List.ne_nil_of_length_pos (by omega)
    have hh_decomp : hlist = rL.getLast hrL_ne :: midH ++ [r₀.head hr₀_ne] := by
      rcases h : hlist with _ | ⟨a, t⟩
      · simp [h] at hh_len3
      · have ht_ne : t ≠ [] := by intro ht; simp [h, ht] at hh_len3
        have ha : a = rL.getLast hrL_ne := by rw [← hbl_eq, ← hh_hd]; simp [h]
        have hl : t.getLast ht_ne = r₀.head hr₀_ne := by
          rw [← hbf_eq, ← hh_lt]; simp [h, List.getLast_cons ht_ne]
        rw [← ha, ← hl]
        simp only [midH, h, List.tail_cons, List.cons_append]
        congr 1
        exact (List.dropLast_append_getLast ht_ne).symm
    let rM := rL ++ midH ++ r₀
    have hrM_ne : rM ≠ [] := by simp [rM, hrL_ne]
    have hrM_head : rM.head hrM_ne = rL.head hrL_ne := by
      simp only [rM, List.append_assoc]; exact List.head_append_of_ne_nil hrL_ne
    have hrM_last : rM.getLast hrM_ne = r₀.getLast hr₀_ne := by
      simp only [rM]; exact List.getLast_append_of_ne_nil _ hr₀_ne
    have hmidH_nd : midH.Nodup := by
      rw [hh_decomp] at hh_nd
      exact (List.nodup_append.mp (List.nodup_cons.mp hh_nd).2).1
    have hpwB := hBf.2.2.1
    rw [hBf_decomp, List.pairwise_cons, List.pairwise_append] at hpwB
    have hr₀_disj_rL : Disjoint r₀.toFinset rL.toFinset := hpwB.1 rL (by simp)
    have hrL_disj_midH : Disjoint rL.toFinset midH.toFinset :=
      hh_disj.symm.mono_left (fun v hv => mem_listPathVerts.mpr
        ⟨rL, by rw [hBf_decomp]; simp, List.mem_toFinset.mp hv⟩)
    have hr₀_disj_midH : Disjoint r₀.toFinset midH.toFinset :=
      hh_disj.symm.mono_left (fun v hv => mem_listPathVerts.mpr
        ⟨r₀, by rw [hBf_decomp]; simp, List.mem_toFinset.mp hv⟩)
    have hrM_nd : rM.Nodup := by
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hrL_props.2.1, hmidH_nd, fun a ha b hb hab =>
          Finset.disjoint_left.mp hrL_disj_midH (List.mem_toFinset.mpr ha) (hab ▸ List.mem_toFinset.mpr hb)⟩,
        hr₀_props.2.1, ?_⟩
      intro a ha b hb hab
      subst hab
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact Finset.disjoint_left.mp hr₀_disj_rL.symm (List.mem_toFinset.mpr ha1) (List.mem_toFinset.mpr hb)
      · exact Finset.disjoint_left.mp hr₀_disj_midH.symm (List.mem_toFinset.mpr ha2) (List.mem_toFinset.mpr hb)
    have hh_ch' := hh_ch
    rw [hh_decomp] at hh_ch'
    have hmidH_ch : midH.IsChain G.Adj := (hh_ch'.tail).left_of_append
    have h1_adj : G.Adj (rL.getLast hrL_ne) (midH.head hmidH_ne) := by
      have h := List.isChain_cons.mp hh_ch'
      have hhd_app : (midH ++ [r₀.head hr₀_ne]).head? = some (midH.head hmidH_ne) := by
        rw [List.head?_eq_some_head (by simp [hmidH_ne]), List.head_append_of_ne_nil hmidH_ne]
      exact h.1 _ hhd_app
    have h2_adj : G.Adj (midH.getLast hmidH_ne) (r₀.head hr₀_ne) := by
      have := (hh_ch'.tail).rel_getLast_head_of_append hmidH_ne (by simp)
      simpa using this
    have hrM_ch : rM.IsChain G.Adj := by
      have h1 : (rL ++ midH).IsChain G.Adj := by
        refine hrL_props.2.2.append hmidH_ch ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast hrL_ne] at hx
        rw [List.head?_eq_some_head hmidH_ne] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact h1_adj
      refine h1.append hr₀_props.2.2 ?_
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (by simp [hrL_ne]), List.getLast_append_of_ne_nil _ hmidH_ne] at hx
      rw [List.head?_eq_some_head hr₀_ne] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy
      exact h2_adj
    let Q_new : List (List V) := rM :: midB
    have hchB := hBf.2.2.2.2.2
    rw [hBf_decomp] at hchB
    have hQ_match : IsCyclicMatch (fun q₁ q₂ => ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [],
        R_aux (q₁.getLast h1) (q₂.head h2)) Q_new := by
      refine ⟨by simp [Q_new], ?_, ?_⟩
      · dsimp only [Q_new]
        cases hmid : midB with
        | nil => exact List.isChain_singleton rM
        | cons m ms =>
          rw [hmid] at hchB
          have hch_r0_m : ∃ h1 : r₀ ≠ [], ∃ h2 : m ≠ [], R_aux (r₀.getLast h1) (m.head h2) :=
            (List.isChain_cons_cons.mp hchB).1
          have hch_ms : (m :: ms).IsChain
              (fun q₁ q₂ => ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [], R_aux (q₁.getLast h1) (q₂.head h2)) :=
            (List.isChain_cons_cons.mp hchB).2.left_of_append
          refine List.isChain_cons_cons.mpr ⟨?_, hch_ms⟩
          rcases hch_r0_m with ⟨_, h2, hrel⟩
          exact ⟨hrM_ne, h2, by rw [hrM_last]; exact hrel⟩
      · dsimp only [Q_new]
        cases hmid : midB with
        | nil =>
          rw [hmid] at hchB
          simp only [List.nil_append, List.isChain_pair] at hchB
          rcases hchB with ⟨_, _, hrel⟩
          simp only [List.getLast_singleton, List.head_cons]
          exact ⟨hrM_ne, hrM_ne, by rw [hrM_last, hrM_head]; exact hrel⟩
        | cons m ms =>
          rw [hmid] at hchB
          have hch_tail := hchB.tail
          have hlast_rel := hch_tail.rel_getLast_head_of_append (by simp) (by simp)
          simp only [List.head_cons] at hlast_rel
          rcases hlast_rel with ⟨h1, _, hrel⟩
          simp only [List.getLast_cons (List.cons_ne_nil m ms), List.head_cons]
          exact ⟨h1, hrM_ne, by rw [hrM_head]; exact hrel⟩
    have hQ_props : ∀ q ∈ Q_new, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqm
      · have hlenM : 2 ≤ rM.length := by
          have := hBf_all2 r₀ (by rw [hBf_decomp]; simp)
          simp only [rM, List.length_append]; omega
        exact ⟨hlenM, hrM_nd, hrM_ch⟩
      · have hqB : q ∈ B_final := by rw [hBf_decomp]; simp [hqm]
        exact ⟨hBf_all2 q hqB, (hBf.2.1 q hqB).2.1, (hBf.2.1 q hqB).2.2⟩
    have hQ_pw : Q_new.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) := by
      rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, hpwB.2.1⟩
      have hrM_set : rM.toFinset = rL.toFinset ∪ midH.toFinset ∪ r₀.toFinset := by
        ext v; simp [rM]
      rw [hrM_set]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (hpwB.2.2.2 q hq rL (by simp)).symm
      · exact hh_disj.mono_right (fun v hv => mem_listPathVerts.mpr
          ⟨q, by rw [hBf_decomp]; simp [hq], List.mem_toFinset.mp hv⟩)
      · exact hpwB.1 q (by simp [hq])
    have hQ_verts : listPathVerts Q_new =
        extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ ∪ P_i := by
      rw [← hh_cov, hBf_decomp]
      ext v
      simp only [Q_new, listPathVerts, List.foldr_cons, mem_union, List.mem_toFinset, rM,
        List.mem_append, midH]
      have hfold_app : ∀ (M : List (List V)),
          (M ++ [rL]).foldr (fun q acc => q.toFinset ∪ acc) ∅ =
          M.foldr (fun q acc => q.toFinset ∪ acc) ∅ ∪ rL.toFinset := by
        intro M; induction M with | nil => simp | cons a m ihm => simp [ihm, Finset.union_assoc]
      rw [hfold_app]
      simp only [mem_union, List.mem_toFinset]
      tauto
    refine ⟨Q_new, hQ_match, hQ_props, hQ_pw, hQ_verts, ?_⟩
    intro Q_set haux_ext
    obtain ⟨a, b, ⟨pre, suf, heq⟩, ha, hb, hma, hmb⟩ := hBf_aux Q_set haux_ext
    -- Map infix [a, b] in B_final = r₀ :: midB ++ [rL] to cyclic index j of Q_new = rM :: midB
    have hQ_len_eq : Q_new.length = midB.length + 1 := rfl
    cases pre with
    | nil =>
      -- a = r₀; if midB = [] then b = rL (index 0 wrap-around), else b = midB[0] (index 0 -> 1)
      simp only [List.nil_append, List.cons_append] at heq
      have hcons_eq : a :: b :: suf = r₀ :: (midB ++ [rL]) := heq.trans hBf_decomp
      have ha_eq : a = r₀ := (List.cons.inj hcons_eq).1
      have htl_eq : midB ++ [rL] = b :: suf := (List.cons.inj hcons_eq).2.symm
      by_cases hmid_nil : midB = []
      · rw [hmid_nil] at htl_eq
        simp only [List.nil_append, List.cons.injEq] at htl_eq
        rcases htl_eq with ⟨rfl, _⟩
        have hmod : (0 + 1) % Q_new.length = 0 := by simp [Q_new, hmid_nil]
        refine ⟨⟨0, by simp [Q_new]⟩, hrM_ne, by simp only [hmod]; exact hrM_ne, ?_, ?_⟩
        · simp only [Q_new, List.getElem_cons_zero, hrM_last]
          grind
        · simp only [hmod, Q_new, List.getElem_cons_zero, hrM_head]
          grind
      · obtain ⟨m, ms, hmid⟩ := List.exists_cons_of_ne_nil hmid_nil
        rw [hmid] at htl_eq
        simp only [List.cons_append, List.cons.injEq] at htl_eq
        rcases htl_eq with ⟨rfl, _⟩
        have hmod : (0 + 1) % Q_new.length = 1 := by
          rw [Nat.mod_eq_of_lt]; simp [Q_new, hmid]
        have hQ1 : Q_new[(0 + 1) % Q_new.length]'(Nat.mod_lt _ (by simp [Q_new])) = m := by
          simp only [hmod]
          simp [Q_new, hmid]
        refine ⟨⟨0, by simp [Q_new]⟩, hrM_ne, by rw [hQ1]; exact hb, ?_, ?_⟩
        · simp only [Q_new, List.getElem_cons_zero, hrM_last]
          grind
        · grind
    | cons p ps =>
      have hmid_eq : midB ++ [rL] = ps ++ [a, b] ++ suf := by
        have h1 : ((p :: ps) ++ [a, b] ++ suf).tail = ps ++ [a, b] ++ suf := by simp
        rw [heq, hBf_decomp] at h1; simpa [List.append_assoc] using h1
      cases suf with
      | nil =>
        -- b = rL, midB = ps ++ [a], index j = ps.length + 1 wraps to 0 (rM)!
        simp only [List.append_nil] at hmid_eq
        have hb_eq : b = rL := by
          have h1 : (ps ++ [a, b]).getLast (by simp) = b := by simp
          have h2 : (midB ++ [rL]).getLast (by simp) = rL := by simp
          grind
        have hmid_ps : midB = ps ++ [a] := by
          have h1 : (midB ++ [rL]).dropLast = (ps ++ [a, b]).dropLast := congrArg List.dropLast hmid_eq
          simpa [List.dropLast_append_of_ne_nil] using h1
        have hj_lt : ps.length + 1 < Q_new.length := by simp [Q_new, hmid_ps]
        have hmod : (ps.length + 1 + 1) % Q_new.length = 0 := by
          have : Q_new.length = ps.length + 2 := by simp [Q_new, hmid_ps]
          rw [this, Nat.mod_self]
        refine ⟨⟨ps.length + 1, hj_lt⟩, ?_⟩
        have hQj : Q_new[ps.length + 1] = a := by simp [Q_new, hmid_ps]
        have hQ0 : Q_new[(ps.length + 1 + 1) % Q_new.length]'(Nat.mod_lt _ (by omega)) = rM := by
          simp only [hmod]; rfl
        refine ⟨by rw [hQj]; exact ha, by rw [hQ0]; exact hrM_ne, ?_, ?_⟩
        · grind
        · simp only [hQ0, hrM_head]; grind
      | cons s ss =>
        -- [a, b] lies inside midB = ps ++ [a, b] ++ (s :: ss).dropLast, index j = ps.length + 1 -> ps.length + 2
        have hmid_ps : midB = ps ++ [a, b] ++ (s :: ss).dropLast := by
          have h1 : (midB ++ [rL]).dropLast = (ps ++ [a, b] ++ (s :: ss)).dropLast :=
            congrArg List.dropLast hmid_eq
          rw [List.dropLast_append_of_ne_nil (by simp)] at h1
          simpa [List.dropLast_append_of_ne_nil] using h1
        have hj_lt : ps.length + 1 < Q_new.length := by simp [Q_new, hmid_ps]
        have hj1_lt : ps.length + 2 < Q_new.length := by simp [Q_new, hmid_ps]
        have hmod : (ps.length + 1 + 1) % Q_new.length = ps.length + 2 :=
          Nat.mod_eq_of_lt hj1_lt
        refine ⟨⟨ps.length + 1, hj_lt⟩, ?_⟩
        have hQj : Q_new[ps.length + 1] = a := by
          simp only [Q_new, hmid_ps, List.getElem_cons_succ, List.append_assoc]
          simp
        have hQj1 : Q_new[(ps.length + 1 + 1) % Q_new.length]'(Nat.mod_lt _ (by omega)) = b := by
          simp only [hmod]
          show (rM :: midB)[ps.length + 2]'(by omega) = b
          simp only [hmid_ps, List.getElem_cons_succ, List.append_assoc]
          rw [List.getElem_append_right (by omega)]
          simp
        refine ⟨by rw [hQj]; exact ha, by rw [hQj1]; exact hb, ?_, ?_⟩
        · grind
        · grind

end SingleCoreAbsorption

/-! ## Section 4: Splitting a Cyclic Tour at One Core & Full Flexible Absorption Theorem -/

section FullAbsorption

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Split a list `L` into maximal contiguous blocks separated wherever `cut a b = true`. -/
def splitAtPred {α : Type*} (cut : α → α → Bool) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: rest =>
    match splitAtPred cut (b :: rest) with
    | [] => [[a]]
    | blk :: blks =>
      if cut a b then [a] :: blk :: blks
      else (a :: blk) :: blks

private lemma splitAtPred_ne_nil {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α), L ≠ [] → splitAtPred cut L ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [splitAtPred]
  | a :: b :: rest, _ => by
    unfold splitAtPred
    cases h : splitAtPred cut (b :: rest) with
    | nil => simp
    | cons blk blks => split_ifs <;> simp

private lemma splitAtPred_mem_ne_nil {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (B : List α), B ∈ splitAtPred cut L → B ≠ []
  | [], _, h => by simp [splitAtPred] at h
  | [_], B, h => by simp [splitAtPred] at h; subst h; simp
  | a :: b :: rest, B, h => by
    unfold splitAtPred at h
    have hrec_ne := splitAtPred_ne_nil cut (b :: rest) (by simp)
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      rw [hsp] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hB
        · simp
        · exact splitAtPred_mem_ne_nil cut (b :: rest) B (hsp ▸ hB)
      · rcases List.mem_cons.mp h with rfl | hB
        · simp
        · exact splitAtPred_mem_ne_nil cut (b :: rest) B (hsp ▸ List.mem_cons_of_mem _ hB)

private lemma splitAtPred_flatten {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α), (splitAtPred cut L).flatten = L
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := splitAtPred_flatten cut (b :: rest)
    have hrec_ne := splitAtPred_ne_nil cut (b :: rest) (by simp)
    unfold splitAtPred
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      rw [hsp] at ih
      split_ifs <;> simp [← ih]

private lemma splitAtPred_struct {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (hL : L ≠ []),
      let sp := splitAtPred cut L
      have hsp : sp ≠ [] := splitAtPred_ne_nil cut L hL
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
    obtain ⟨ih_ch, ih_hd, ih_tl, ih_lt, ih_dl⟩ := splitAtPred_struct cut (b :: rest) (by simp)
    have hrec_ne := splitAtPred_ne_nil cut (b :: rest) (by simp)
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      have hblk_ne : blk ≠ [] := splitAtPred_mem_ne_nil cut (b :: rest) blk (hsp ▸ by simp)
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
        · have hlt_eq : (splitAtPred cut (a :: b :: rest)).getLast (splitAtPred_ne_nil cut _ (by simp)) =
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
            have hlt1 : (splitAtPred cut (a :: b :: rest)).getLast (splitAtPred_ne_nil cut _ (by simp)) =
                a :: blk := by simp [hsp_eq]
            have h := ih_lt (by simpa [hsp] using hblk_ne)
            simp only [hsp, List.getLast_singleton] at h
            grind [List.getLast_cons]
          | cons b2 bs2 =>
            have hlt1 : (splitAtPred cut (a :: b :: rest)).getLast (splitAtPred_ne_nil cut _ (by simp)) =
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

private lemma splitAtPred_chain_false {α : Type*} (cut : α → α → Bool)
    (L : List α) (hL : L ≠ []) (B : List α) (hB : B ∈ splitAtPred cut L) :
    B.IsChain (fun x y => cut x y = false) ∧
    (∀ hne : B ≠ [], B.head hne = L.head hL ∨ ∃ prev ∈ L, cut prev (B.head hne) = true) ∧
    (∀ hne : B ≠ [], B.getLast hne = L.getLast hL ∨ ∃ next ∈ L, cut (B.getLast hne) next = true) := by
  obtain ⟨hch, hhd, htl, hlt, hdl⟩ := splitAtPred_struct cut L hL
  have hsp_ne : splitAtPred cut L ≠ [] := splitAtPred_ne_nil cut L hL
  refine ⟨hch B hB, fun hne => ?_, fun hne => ?_⟩
  · have hcons : splitAtPred cut L = (splitAtPred cut L).head hsp_ne :: (splitAtPred cut L).tail :=
      (List.cons_head_tail hsp_ne).symm
    rw [hcons, List.mem_cons] at hB
    rcases hB with rfl | hBtl
    · exact Or.inl (hhd hne)
    · exact Or.inr (htl B hBtl hne)
  · have hsnoc : splitAtPred cut L = (splitAtPred cut L).dropLast ++ [(splitAtPred cut L).getLast hsp_ne] :=
      (List.dropLast_append_getLast hsp_ne).symm
    rw [hsnoc, List.mem_append, List.mem_singleton] at hB
    rcases hB with hBdl | rfl
    · exact Or.inr (hdl B hBdl hne)
    · exact Or.inl (hlt hne)

/-- Auxiliary pair preservation under `splitAtPred`: any consecutive pair `[x, y]` in `L` with
`cut x y = false` remains consecutive inside some block `B ∈ splitAtPred cut L`. -/
private lemma splitAtPred_preserves_false_pair {α : Type*} (cut : α → α → Bool) :
    ∀ (L : List α) (x y : α), [x, y] <:+: L → cut x y = false →
      ∃ B ∈ splitAtPred cut L, [x, y] <:+: B
  | [], _, _, ⟨pre, suf, h⟩, _ => by simp at h
  | [_], _, _, ⟨pre, suf, h⟩, _ => by
    have := congrArg List.length h; simp at this; omega
  | a :: b :: rest, x, y, ⟨pre, suf, heq⟩, hcut_xy => by
    have hrec_ne := splitAtPred_ne_nil cut (b :: rest) (by simp)
    unfold splitAtPred
    cases hsp : splitAtPred cut (b :: rest) with
    | nil => exact absurd hsp hrec_ne
    | cons blk blks =>
      have hblk_ne : blk ≠ [] := splitAtPred_mem_ne_nil cut (b :: rest) blk (hsp ▸ by simp)
      have hblk_hd : blk.head hblk_ne = b := by
        have hfl := splitAtPred_flatten cut (b :: rest)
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
          simp only [List.cons_append, List.cons.injEq] at heq
          exact heq.2⟩
        obtain ⟨B, hB, hinfB⟩ := splitAtPred_preserves_false_pair cut (b :: rest) x y hinf_rec hcut_xy
        rw [hsp] at hB
        split_ifs
        · exact ⟨B, List.mem_cons_of_mem _ hB, hinfB⟩
        · rcases List.mem_cons.mp hB with rfl | hB'
          · rcases hinfB with ⟨p1, s1, h1⟩
            exact ⟨a :: B, by simp, a :: p1, s1, by rw [← h1]; simp⟩
          · exact ⟨B, List.mem_cons_of_mem _ hB', hinfB⟩

/-- Full Flexible Absorption Theorem:
Given disjoint cores `P : Fin N → Finset V` (`N ≥ 1`) with `IndepNumLe (G.induce (P i)) b`,
a family `𝒲` of pairwise vertex-disjoint core-to-core paths covering all exterior vertices
`E = univ \ ⋃ P` internally whose core multigraph is connected and has even degree at every core,
and at least `2 * b + 2` pairwise disjoint connected dominating sets in each core `P i` avoiding
all vertices of `𝒲`, assuming Chvátal–Erdős Hamilton-connectedness `hCE`, proves `G.IsHamiltonian`. -/
theorem flexible_absorption_hamiltonian
    (G : SimpleGraph V) (N : ℕ) (hN : 1 ≤ N) (b : ℕ)
    (P : Fin N → Finset V) (hP_disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hIndep : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)))
    (𝒲 : List (List V))
    (h𝒲_len : ∀ p ∈ 𝒲, 2 ≤ p.length)
    (h𝒲_nd : ∀ p ∈ 𝒲, p.Nodup)
    (h𝒲_ch : ∀ p ∈ 𝒲, p.IsChain G.Adj)
    (h𝒲_ep : ∀ p ∈ 𝒲, ∀ hne : p ≠ [],
      p.head hne ∈ Finset.univ.biUnion P ∧ p.getLast hne ∈ Finset.univ.biUnion P)
    (h𝒲_int : ∀ p ∈ 𝒲, ∀ v ∈ p.tail.dropLast, v ∉ Finset.univ.biUnion P)
    (h𝒲_pw : 𝒲.Pairwise (fun p q => Disjoint p.toFinset q.toFinset))
    (h𝒲_cover_E : ∀ v : V, v ∉ Finset.univ.biUnion P → v ∈ listPathVerts 𝒲)
    (h𝒲_conn : (pathCoreGraph P 𝒲).Connected)
    (h𝒲_even : ∀ i : Fin N,
      Even ((𝒲.map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
        else 0)).sum))
    (hReserve : ∀ i : Fin N, ∃ D_list : List (Finset V),
      2 * b + 2 ≤ D_list.length ∧
      D_list.Pairwise Disjoint ∧
      (∀ D ∈ D_list, IsCoreCDS G (P i) D) ∧
      (∀ D ∈ D_list, Disjoint D (listPathVerts 𝒲))) :
    G.IsHamiltonian := by
  classical
  -- Case 1: 𝒲 = [] (forces N = 1 and P 0 = univ; apply Chvátal–Erdős directly)
  by_cases h𝒲_empty : 𝒲 = []
  · subst h𝒲_empty
    have hC_univ : Finset.univ.biUnion P = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hv
      have := h𝒲_cover_E v hv
      simp [listPathVerts] at this
    have hN1 : N = 1 := by
      by_contra hne1
      have hgt : 1 < N := by omega
      obtain ⟨w⟩ := h𝒲_conn ⟨0, by omega⟩ ⟨1, hgt⟩
      have hw_ne : ¬w.Nil := Walk.not_nil_of_ne (by intro h; have := congrArg Fin.val h; simp at this)
      rcases w.adj_snd hw_ne with ⟨_, p, hp, _⟩
      cases hp
    let i0 : Fin N := ⟨0, by omega⟩
    have hP0_univ : P i0 = Finset.univ := by
      rw [← hC_univ]
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨i0, h⟩, fun ⟨i, hi⟩ => by
        have : i = i0 := by ext; omega
        exact this ▸ hi⟩
    obtain ⟨D_list, hD_len, hD_pw, hD_cds, _⟩ := hReserve i0
    have hP0_conn : IsKConnected (G.induce (P i0 : Set V)) (b + 1) :=
      isKConnected_of_disjoint_CDS Subset.rfl D_list (by omega) hD_pw hD_cds
        (fun D hD => (hD_cds D hD).1)
    have hP0_hc : IsHamiltonConnected (G.induce (P i0 : Set V)) := hCE (P i0) hP0_conn (hIndep i0)
    have hV_nonempty : Nonempty {v : V // v ∈ (P i0 : Set V)} := by
      cases D_list with
      | nil => simp at hD_len
      | cons D _ =>
        obtain ⟨d, hd⟩ := (hD_cds D (by simp)).2.1
        exact ⟨⟨d, (hD_cds D (by simp)).1 hd⟩⟩
    have hb_pos : 1 ≤ b := by
      obtain ⟨x⟩ := hV_nonempty
      have hx_ind : (G.induce (P i0 : Set V)).IsIndepSet
          ((({x} : Finset {v : V // v ∈ (P i0 : Set V)}) : Set _)) := by
        simp [SimpleGraph.IsIndepSet]
      have := hIndep i0 {x} hx_ind
      simpa using this
    have hP0_card3 : 3 ≤ Fintype.card {v : V // v ∈ (P i0 : Set V)} := by
      have := hP0_conn.1
      simp only [Finset.coe_sort_coe, Finset.mem_coe, Fintype.card_coe] at this ⊢
      omega
    have hP0_ham : (G.induce (P i0 : Set V)).IsHamiltonian :=
      isHamiltonian_of_isHamiltonConnected hP0_card3 hP0_hc
    -- Transfer IsHamiltonian from G.induce (P i0) to G since P i0 = Finset.univ
    let e : {v : V // v ∈ (P i0 : Set V)} ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => ⟨v, by rw [hP0_univ]; exact Finset.mem_univ v⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    let iso : G.induce (P i0 : Set V) ≃g G := { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
    intro hcard1
    have hcard1' : Fintype.card {v : V // v ∈ (P i0 : Set V)} ≠ 1 := by
      rw [Fintype.card_congr e]; exact hcard1
    obtain ⟨a, p, hp⟩ := hP0_ham hcard1'
    exact ⟨iso a, p.map iso.toHom, hp.map iso.bijective⟩
  · -- Case 2: 𝒲 ≠ []; build Euler tour Q₀ and induct over unprocessed cores!
    obtain ⟨Q₀, hQ₀_match, hQ₀_props, hQ₀_pw, hQ₀_verts, hQ₀_all⟩ :=
      exists_euler_cycle_order G N hN P hP_disj 𝒲 h𝒲_empty h𝒲_len h𝒲_nd h𝒲_ch h𝒲_ep
        h𝒲_pw h𝒲_conn h𝒲_even
    have hloop : ∀ k : ℕ, ∀ (U_cores : Finset (Fin N)) (Q : List (List V)),
        U_cores.card = k →
        1 ≤ k →
        IsCyclicMatch (SameCorePair P U_cores) Q →
        (∀ q ∈ Q, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj) →
        Q.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) →
        (∀ v : V, v ∉ U_cores.biUnion P → v ∈ listPathVerts Q) →
        (∀ i ∈ U_cores, ∃ j : Fin Q.length,
          SameCorePair P {i} Q[j.1]
            (Q[(j.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)))) →
        (∀ i ∈ U_cores, ∃ D_list : List (Finset V),
          2 * b + 2 ≤ D_list.length ∧
          D_list.Pairwise Disjoint ∧
          (∀ D ∈ D_list, IsCoreCDS G (P i) D) ∧
          (∀ D ∈ D_list, Disjoint D (listPathVerts Q))) →
        G.IsHamiltonian := by
      intro k
      induction k with
      | zero => intro _ _ _ h1; omega
      | succ m ih =>
        intro U_cores Q hcard _ hQ_match hQ_props hQ_pw hQ_cov hQ_touch hQ_res
        obtain ⟨i, hiU⟩ := Finset.card_pos.mp (by omega : 0 < U_cores.card)
        obtain ⟨j_i, hj_i⟩ := hQ_touch i hiU
        -- Rotate Q so that the wrap-around transition lies in P i
        obtain ⟨Q_rot, hQr_perm, hQr_match, ⟨hQr_ne, hQr_last_eq, hQr_head_eq⟩, hQr_pairs⟩ :=
          rotate_isCyclicMatch_to_pair hQ_match (j := j_i)
        have hQr_props : ∀ q ∈ Q_rot, 2 ≤ q.length ∧ q.Nodup ∧ q.IsChain G.Adj :=
          fun q hq => hQ_props q (hQr_perm.subset hq)
        have hQr_pw : Q_rot.Pairwise (fun q₁ q₂ => Disjoint q₁.toFinset q₂.toFinset) :=
          (hQr_perm.pairwise_iff (fun h => h.symm)).mpr hQ_pw
        have hQr_verts : listPathVerts Q_rot = listPathVerts Q := listPathVerts_perm hQr_perm
        have hQr_wrap_i : SameCorePair P {i} (Q_rot.getLast hQr_ne) (Q_rot.head hQr_ne) := by
          rw [hQr_last_eq, hQr_head_eq]; exact hj_i
        -- Cut Q_rot at all transitions inside P i
        let cut_i : List V → List V → Bool := fun q₁ q₂ =>
          decide (SameCorePair P {i} q₁ q₂)
        let extBlocks := splitAtPred cut_i Q_rot
        let U_rem := U_cores.erase i
        let R_aux : V → V → Prop := fun x y => ∃ j ∈ U_rem, x ∈ P j ∧ y ∈ P j
        have hR_symm : ∀ a b, R_aux a b → R_aux b a := fun _ _ ⟨j, hj, ha, hb⟩ => ⟨j, hj, hb, ha⟩
        have hext_ne : extBlocks ≠ [] := splitAtPred_ne_nil cut_i Q_rot hQr_ne
        have hext_flat : extBlocks.flatten = Q_rot := splitAtPred_flatten cut_i Q_rot
        have hfold_ext : extBlocks.foldr (fun B acc => listPathVerts B ∪ acc) ∅ =
            listPathVerts Q_rot := by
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
        have hext_len2 : ∀ B ∈ extBlocks, ∀ q ∈ B, 2 ≤ q.length := fun B hB q hq =>
          (hQr_props q (hext_flat ▸ List.mem_flatten.mpr ⟨B, hB, hq⟩)).1
        have hext_val : ∀ B ∈ extBlocks, BlockValid G (P i) R_aux B := by
          intro B hB
          have hB_ne : B ≠ [] := splitAtPred_mem_ne_nil cut_i Q_rot B hB
          obtain ⟨hch_f, hhd_or, hlt_or⟩ := splitAtPred_chain_false cut_i Q_rot hQr_ne B hB
          refine ⟨hB_ne, ?_, hext_pw_all.2 B hB, ?_, ?_, ?_⟩
          · intro q hq
            have hqp := hQr_props q (hext_flat ▸ List.mem_flatten.mpr ⟨B, hB, hq⟩)
            exact ⟨List.ne_nil_of_length_pos (by omega), hqp.2.1, hqp.2.2⟩
          · rcases hhd_or hB_ne with hhd_eq | ⟨prev, _, hcut_t⟩
            · rcases hQr_wrap_i with ⟨i', hi', _, h2, _, hm2⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨by rw [hhd_eq]; exact h2, by grind⟩
            · have hscp : SameCorePair P {i} prev (B.head hB_ne) := by
                simpa [cut_i] using hcut_t
              rcases hscp with ⟨i', hi', _, h2, _, hm2⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨h2, hm2⟩
          · rcases hlt_or hB_ne with hlt_eq | ⟨next, _, hcut_t⟩
            · rcases hQr_wrap_i with ⟨i', hi', h1, _, hm1, _⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨by rw [hlt_eq]; exact h1, by grind⟩
            · have hscp : SameCorePair P {i} (B.getLast hB_ne) next := by
                simpa [cut_i] using hcut_t
              rcases hscp with ⟨i', hi', h1, _, hm1, _⟩
              simp only [Finset.mem_singleton] at hi'; subst hi'
              exact ⟨h1, hm1⟩
          · -- Consecutive pairs in B have cut_i = false, and also SameCorePair P U_cores from Q_rot
            have hch_U : B.IsChain (SameCorePair P U_cores) := by
              have hinf : B <:+: Q_rot := by
                rcases List.append_of_mem hB with ⟨pre, suf, heq⟩
                refine ⟨pre.flatten, suf.flatten, ?_⟩
                rw [← hext_flat, heq]
                simp [List.flatten_append]
              exact hQr_match.2.1.infix hinf
            have hzip : ∀ {L : List (List V)}, L.IsChain (SameCorePair P U_cores) →
                L.IsChain (fun x y => cut_i x y = false) →
                L.IsChain (fun q₁ q₂ => ∃ h1 : q₁ ≠ [], ∃ h2 : q₂ ≠ [],
                  R_aux (q₁.getLast h1) (q₂.head h2)) := by
              intro L h1 h2
              rw [List.isChain_iff_getElem] at h1 h2 ⊢
              intro k hk
              rcases h1 k hk with ⟨j, hjU, ha, hb, hma, hmb⟩
              have hji : j ≠ i := by
                rintro rfl
                have htr : cut_i L[k] L[k + 1] = true := by
                  simp only [cut_i, decide_eq_true_eq]
                  exact ⟨_, Finset.mem_singleton_self _, ha, hb, hma, hmb⟩
                have hfl := h2 k hk
                rw [htr] at hfl
                exact Bool.noConfusion hfl
              exact ⟨ha, hb, j, Finset.mem_erase.mpr ⟨hji, hjU⟩, hma, hmb⟩
            exact hzip hch_U hch_f
        obtain ⟨D_list, hD_len, hD_pw, hD_cds, hD_disjQ⟩ := hQ_res i hiU
        have hD_disj_ext : ∀ D ∈ D_list, ∀ B ∈ extBlocks, Disjoint D (listPathVerts B) := by
          intro D hD B hB
          refine (hD_disjQ D hD).mono_right ?_
          rw [← hQr_verts, ← hfold_ext]
          have hsub : ∀ (L : List (List (List V))), B ∈ L →
              listPathVerts B ⊆ L.foldr (fun X acc => listPathVerts X ∪ acc) ∅ := by
            intro L
            induction L with
            | nil => intro h; cases h
            | cons X M ihM =>
              intro h
              rcases List.mem_cons.mp h with rfl | h
              · exact Finset.subset_union_left
              · exact (ihM h).trans Finset.subset_union_right
          exact hsub extBlocks hB
        -- Split on whether m = 0 (last core!) or m ≥ 1 (more cores remain!)
        by_cases hm0 : m = 0
        · subst hm0
          have hU_sing : U_cores = {i} := by
            have hc1 : U_cores.card = 1 := hcard
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
            have : i = x := Finset.mem_singleton.mp (hx ▸ hiU)
            exact this ▸ hx
          have hall1 : ∀ B ∈ extBlocks, B.length = 1 := by
            intro B hB
            have hBv := hext_val B hB
            rcases hBeq : B with _ | ⟨q₁, _ | ⟨q₂, qs⟩⟩
            · exact absurd hBeq hBv.1
            · rfl
            · exfalso
              have hchB := hBv.2.2.2.2.2
              rw [hBeq, List.isChain_cons_cons] at hchB
              rcases hchB.1 with ⟨_, _, j, hj, _, _⟩
              rw [show U_rem = ∅ by simp [U_rem, hU_sing]] at hj
              exact Finset.notMem_empty j hj
          obtain ⟨cyc, hcyc_len, hcyc_nd, hcyc_ch, ⟨hcyc_ne, hcyc_close⟩, hcyc_verts⟩ :=
            absorb_one_core hR_symm (hIndep i) hCE extBlocks hext_ne hext_val hext_pw_all.1
              hext_len2 D_list hD_len hD_pw hD_cds hD_disj_ext hall1
          refine isHamiltonian_of_cycle_list cyc hcyc_len hcyc_nd hcyc_ch hcyc_close fun v => ?_
          rw [← List.mem_toFinset, hcyc_verts, hfold_ext, hQr_verts]
          by_cases hvP : v ∈ P i
          · exact Finset.mem_union_right _ hvP
          · refine Finset.mem_union_left _ (hQ_cov v ?_)
            simp [hU_sing, hvP]
        · -- More cores remain: U_rem is nonempty!
          have hUrem_card : U_rem.card = m := by
            rw [Finset.card_erase_of_mem hiU]; omega
          have hUrem_touch : ∀ j ∈ U_rem, ∃ B ∈ extBlocks, BlockHasAuxIn (P j) B := by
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
              rcases hidx' with ⟨j', hj', hne1, _, hmj, _⟩
              rcases hQr_wrap_i with ⟨i', hi', _, _, hmi, _⟩
              simp only [Finset.mem_singleton] at hj' hi'
              rw [hj'] at hmj; rw [hi'] at hmi
              exact Finset.disjoint_left.mp (hP_disj j i hji) hmj hmi
            have hmod_eq : (idx'.1 + 1) % Q_rot.length = idx'.1 + 1 := Nat.mod_eq_of_lt hidx'_lt
            let a := Q_rot[idx'.1]
            let b_path := Q_rot[idx'.1 + 1]
            have hab_j : SameCorePair P {j} a b_path := by
              simpa [a, b_path, hmod_eq] using hidx'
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
                  · simp only [List.getElem_drop, List.getElem_cons_succ]
                    congr 1; omega
              rw [h2] at h1
              simpa [List.append_assoc] using h1.symm
            have hcut_f : cut_i a b_path = false := by
              simp only [cut_i, decide_eq_false_iff_not]
              rintro ⟨i', hi', hne1, _, hmi, _⟩
              rcases hab_j with ⟨j', hj', _, _, hmj, _⟩
              simp only [Finset.mem_singleton] at hi' hj'
              rw [hj'] at hmj; rw [hi'] at hmi
              exact Finset.disjoint_left.mp (hP_disj j i hji) hmj hmi
            obtain ⟨B, hB, hinfB⟩ := splitAtPred_preserves_false_pair cut_i Q_rot a b_path hab_inf hcut_f
            rcases hab_j with ⟨j', hj', hne1, hne2, hm1, hm2⟩
            simp only [Finset.mem_singleton] at hj'; subst hj'
            exact ⟨B, hB, a, b_path, hinfB, hne1, hne2, hm1, hm2⟩
          obtain ⟨j0, hj0⟩ := Finset.card_pos.mp (by omega : 0 < U_rem.card)
          have hrem_len2 : ∃ B ∈ extBlocks, 2 ≤ B.length := by
            obtain ⟨B, hB, ⟨a, b, ⟨pre, suf, heq⟩, _⟩⟩ := hUrem_touch j0 hj0
            refine ⟨B, hB, ?_⟩
            rw [← heq]; simp; omega
          obtain ⟨Q_new, hQn_match, hQn_props, hQn_pw, hQn_verts, hQn_aux⟩ :=
            absorb_one_core_continue hR_symm (hIndep i) hCE extBlocks hext_ne hext_val
              hext_pw_all.1 hext_len2 D_list hD_len hD_pw hD_cds hD_disj_ext hrem_len2
          have hQn_match' : IsCyclicMatch (SameCorePair P U_rem) Q_new := by
            rcases hQn_match with ⟨hne, hch, hcl⟩
            refine ⟨hne, hch.imp fun _ _ ⟨h1, h2, j, hj, hm1, hm2⟩ => ⟨j, hj, h1, h2, hm1, hm2⟩, ?_⟩
            rcases hcl with ⟨h1, h2, j, hj, hm1, hm2⟩
            exact ⟨j, hj, h1, h2, hm1, hm2⟩
          have hQn_cov : ∀ v : V, v ∉ U_rem.biUnion P → v ∈ listPathVerts Q_new := by
            intro v hv
            rw [hQn_verts, hfold_ext, hQr_verts]
            by_cases hvP : v ∈ P i
            · exact Finset.mem_union_right _ hvP
            · refine Finset.mem_union_left _ (hQ_cov v ?_)
              intro hbi
              rcases Finset.mem_biUnion.mp hbi with ⟨j, hjU, hvj⟩
              by_cases hji : j = i
              · exact hvP (hji ▸ hvj)
              · exact hv (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, hjU⟩, hvj⟩)
          have hQn_touch : ∀ j ∈ U_rem, ∃ idx : Fin Q_new.length,
              SameCorePair P {j} Q_new[idx.1]
                (Q_new[(idx.1 + 1) % Q_new.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2))) := by
            intro j hj
            obtain ⟨idx, h1, h2, hm1, hm2⟩ := hQn_aux (P j) (hUrem_touch j hj)
            exact ⟨idx, j, Finset.mem_singleton_self j, h1, h2, hm1, hm2⟩
          have hQn_res : ∀ j ∈ U_rem, ∃ D_list' : List (Finset V),
              2 * b + 2 ≤ D_list'.length ∧
              D_list'.Pairwise Disjoint ∧
              (∀ D ∈ D_list', IsCoreCDS G (P j) D) ∧
              (∀ D ∈ D_list', Disjoint D (listPathVerts Q_new)) := by
            intro j hj
            obtain ⟨D_list', hDl, hDp, hDc, hDd⟩ := hQ_res j (Finset.mem_of_mem_erase hj)
            refine ⟨D_list', hDl, hDp, hDc, fun D hD => ?_⟩
            rw [hQn_verts, hfold_ext, hQr_verts]
            exact Finset.disjoint_union_right.mpr
              ⟨hDd D hD, (hP_disj j i (Finset.ne_of_mem_erase hj)).mono_left (hDc D hD).1⟩
          exact ih U_rem Q_new hUrem_card (by omega) hQn_match' hQn_props hQn_pw hQn_cov
            hQn_touch hQn_res
    refine hloop N Finset.univ Q₀ (by simp) hN hQ₀_match hQ₀_props hQ₀_pw ?_
      (fun i _ => hQ₀_all i) ?_
    · intro v hv; rw [hQ₀_verts]; exact h𝒲_cover_E v hv
    · intro i _
      obtain ⟨D_list, hDl, hDp, hDc, hDd⟩ := hReserve i
      exact ⟨D_list, hDl, hDp, hDc, fun D hD => by rw [hQ₀_verts]; exact hDd D hD⟩

end FullAbsorption

end BoundedTreeAlphaToughness

import BoundedTreeAlphaToughness.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Fork-Free Toughness and Modular Path-Cover Cluster Compression

This module formalizes three self-contained components for fork-free graphs:
1. **Prime fork-free dichotomy**: assuming the Dyer–Jerrum–Müller–Vušković (2021) prime
   fork-free structural hypotheses (`DJMVPrimeForkFree`), every prime fork-free graph is
   either claw-free or `P_36`-free (`prime_forkFree_clawFree_or_P36Free`).
2. **Two-layer modular decomposition**: every fork-free graph whose prime induced subgraphs
   are claw-free or `P_h`-free (`h ≥ 10`) admits a modular partition into claw-free modules
   with a `P_h`-free quotient (`forkFree_twoLayer_modular_partition`,
   `forkFree_modular_partition_clawFree_P36Free`).
3. **Modular path-cover cluster compression**: ordinary and endpoint-aware cluster
   replacement (`modular_cluster_replacement_hamiltonian`,
   `modular_cluster_replacement_hamiltonConnected`) and end-to-end fork-free transfer
   theorems (`forkFree_transfer_hamiltonian`, `forkFree_transfer_hamiltonConnected`,
   `forkFree_transfer_rHamiltonian`).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

/-! ## Section 0: Core Definitions and Basic Helpers -/

section CoreDefs

variable {V : Type u}

/-- A graph `G` is fork-free if it contains no 5 distinct vertices `c, a, b, u, z` inducing
the fork (edges exactly `ca, cb, cu, uz`). -/
def IsForkFree (G : SimpleGraph V) : Prop :=
  ∀ c a b u z : V,
    a ≠ b → a ≠ u → a ≠ z → b ≠ u → b ≠ z → c ≠ z →
    G.Adj c a → G.Adj c b → G.Adj c u → G.Adj u z →
    ¬ G.Adj a b → ¬ G.Adj a u → ¬ G.Adj b u →
    ¬ G.Adj c z → ¬ G.Adj a z → ¬ G.Adj b z → False

/-- A graph `G` is claw-free if it contains no 4 distinct vertices `c, a, b, u` inducing
`K_{1,3}` (edges `ca, cb, cu` and no edges among `a, b, u`). -/
def IsClawFree (G : SimpleGraph V) : Prop :=
  ∀ c a b u : V,
    a ≠ b → a ≠ u → b ≠ u →
    G.Adj c a → G.Adj c b → G.Adj c u →
    ¬ G.Adj a b → ¬ G.Adj a u → ¬ G.Adj b u → False

/-- `G` contains an induced path of order `h` (on `h` vertices). -/
def HasInducedPathLen (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ f : Fin h → V, Function.Injective f ∧
    ∀ i j : Fin h, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- A nonempty vertex subset `M` is a module of `G` if every vertex outside `M` is either
complete or anti-complete to `M`. -/
def IsModule (G : SimpleGraph V) (M : Finset V) : Prop :=
  M.Nonempty ∧ ∀ x : V, x ∉ M → (∀ m ∈ M, G.Adj x m) ∨ (∀ m ∈ M, ¬ G.Adj x m)

/-- A finite graph `G` is prime if its only modules are singletons and `Finset.univ`. -/
def IsPrimeGraph [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ M : Finset V, IsModule G M → M.card = 1 ∨ M = Finset.univ

/-- Explicit structural hypotheses from Dyer–Jerrum–Müller–Vušković (2021) (Lemma 3.5 &
Theorem 3.7) for prime fork-free graphs. -/
structure DJMVPrimeForkFree.{v} : Prop where
  prime_claw_small_ext :
    ∀ {W : Type v} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      IsPrimeGraph G → IsForkFree G → ¬ IsClawFree G →
      ∃ H : Finset W, H.card ≤ 7 ∧
        IsPrimeGraph (G.induce (H : Set W)) ∧ ¬ IsClawFree (G.induce (H : Set W))
  prime_antineighborhood_clawFree :
    ∀ {W : Type v} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      IsPrimeGraph G → IsForkFree G →
      ∀ (v : W) (H : Finset W), (∀ x ∈ H, x ≠ v ∧ ¬ G.Adj v x) →
        IsPrimeGraph (G.induce (H : Set W)) → IsClawFree (G.induce (H : Set W))

lemma IsForkFree.not_fork {G : SimpleGraph V} (hF : IsForkFree G)
    {c a b u z : V} (hab : a ≠ b)
    (hca : G.Adj c a) (hcb : G.Adj c b) (hcu : G.Adj c u) (huz : G.Adj u z)
    (hnab : ¬ G.Adj a b) (hnau : ¬ G.Adj a u) (hnbu : ¬ G.Adj b u)
    (hncz : ¬ G.Adj c z) (hnaz : ¬ G.Adj a z) (hnbz : ¬ G.Adj b z) : False := by
  have hau : a ≠ u := fun h => hnaz (h ▸ huz)
  have haz : a ≠ z := fun h => hncz (h ▸ hca)
  have hbu : b ≠ u := fun h => hnbz (h ▸ huz)
  have hbz : b ≠ z := fun h => hncz (h ▸ hcb)
  have hcz : c ≠ z := fun h => hnaz (h ▸ hca.symm)
  exact hF c a b u z hab hau haz hbu hbz hcz hca hcb hcu huz hnab hnau hnbu hncz hnaz hnbz

lemma isClawFree_iff_indep_neighbor_le_two [DecidableEq V] (G : SimpleGraph V) :
    IsClawFree G ↔
      ∀ c : V, ∀ I : Finset V, (∀ x ∈ I, G.Adj c x) → G.IsIndepSet (I : Set V) → I.card ≤ 2 := by
  constructor
  · intro hC c I hN hI
    by_contra hgt
    have h3 : 3 ≤ I.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hcard1 : 2 ≤ (I.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase a).card)
    have hcard2 : 1 ≤ ((I.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase a).erase b).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbI : b ∈ I := (Finset.mem_erase.mp hb).2
    have hub : u ≠ b := (Finset.mem_erase.mp hu).1
    have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have huI : u ∈ I := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
    exact hC c a b u hba.symm hua.symm hub.symm (hN a ha) (hN b hbI) (hN u huI)
      (hI (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hbI) hba.symm)
      (hI (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr huI) hua.symm)
      (hI (Finset.mem_coe.mpr hbI) (Finset.mem_coe.mpr huI) hub.symm)
  · intro h c a b u hab hau hbu hca hcb hcu hnab hnau hnbu
    let I : Finset V := {a, b, u}
    have hcard : I.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbu]
      · simp [hab, hau]
    have hN : ∀ x ∈ I, G.Adj c x := by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hI : G.IsIndepSet (I : Set V) := by
      intro x hx y hy hxy
      simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hnab
      · exact hnau
      · exact fun h' => hnab h'.symm
      · exact absurd rfl hxy
      · exact hnbu
      · exact fun h' => hnau h'.symm
      · exact fun h' => hnbu h'.symm
      · exact absurd rfl hxy
    have hle := h c I hN hI
    omega

lemma IsForkFree.induce {G : SimpleGraph V} (hF : IsForkFree G) (S : Set V) :
    IsForkFree (G.induce S) := by
  intro c a b u z hab hau haz hbu hbz hcz hca hcb hcu huz hnab hnau hnbu hncz hnaz hnbz
  exact hF c.1 a.1 b.1 u.1 z.1
    (fun h => hab (Subtype.ext h)) (fun h => hau (Subtype.ext h)) (fun h => haz (Subtype.ext h))
    (fun h => hbu (Subtype.ext h)) (fun h => hbz (Subtype.ext h)) (fun h => hcz (Subtype.ext h))
    hca hcb hcu huz hnab hnau hnbu hncz hnaz hnbz

lemma IsClawFree.induce {G : SimpleGraph V} (hC : IsClawFree G) (S : Set V) :
    IsClawFree (G.induce S) := by
  intro c a b u hab hau hbu hca hcb hcu hnab hnau hnbu
  exact hC c.1 a.1 b.1 u.1
    (fun h => hab (Subtype.ext h)) (fun h => hau (Subtype.ext h)) (fun h => hbu (Subtype.ext h))
    hca hcb hcu hnab hnau hnbu

lemma IsForkFree.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsForkFree H) : IsForkFree G := by
  intro c a b u z hab hau haz hbu hbz hcz hca hcb hcu huz hnab hnau hnbu hncz hnaz hnbz
  exact hH (e c) (e a) (e b) (e u) (e z)
    (e.injective.ne hab) (e.injective.ne hau) (e.injective.ne haz)
    (e.injective.ne hbu) (e.injective.ne hbz) (e.injective.ne hcz)
    (e.map_rel_iff.mpr hca) (e.map_rel_iff.mpr hcb) (e.map_rel_iff.mpr hcu)
    (e.map_rel_iff.mpr huz)
    (fun h => hnab (e.map_rel_iff.mp h)) (fun h => hnau (e.map_rel_iff.mp h))
    (fun h => hnbu (e.map_rel_iff.mp h)) (fun h => hncz (e.map_rel_iff.mp h))
    (fun h => hnaz (e.map_rel_iff.mp h)) (fun h => hnbz (e.map_rel_iff.mp h))

lemma IsClawFree.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsClawFree H) : IsClawFree G := by
  intro c a b u hab hau hbu hca hcb hcu hnab hnau hnbu
  exact hH (e c) (e a) (e b) (e u)
    (e.injective.ne hab) (e.injective.ne hau) (e.injective.ne hbu)
    (e.map_rel_iff.mpr hca) (e.map_rel_iff.mpr hcb) (e.map_rel_iff.mpr hcu)
    (fun h => hnab (e.map_rel_iff.mp h)) (fun h => hnau (e.map_rel_iff.mp h))
    (fun h => hnbu (e.map_rel_iff.mp h))

lemma IsPrimeGraph.of_iso {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hH : IsPrimeGraph H) : IsPrimeGraph G := by
  intro M hM
  let M' : Finset W := M.image e
  have hM' : IsModule H M' := by
    refine ⟨hM.1.image e, ?_⟩
    intro y hy
    have hxy : e.symm y ∉ M := fun h => hy (Finset.mem_image.mpr ⟨e.symm y, h, e.apply_symm_apply y⟩)
    rcases hM.2 (e.symm y) hxy with hall | hnone
    · left
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have := hall x hx
      rw [← e.apply_symm_apply y]
      exact e.map_rel_iff.mpr this
    · right
      intro m hm hAdj
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      rw [← e.apply_symm_apply y] at hAdj
      exact hnone x hx (e.map_rel_iff.mp hAdj)
  rcases hH M' hM' with h1 | huniv
  · left
    rwa [Finset.card_image_of_injective M e.injective] at h1
  · right
    ext x
    simp only [Finset.mem_univ, iff_true]
    have : e x ∈ M' := huniv ▸ Finset.mem_univ (e x)
    rcases Finset.mem_image.mp this with ⟨z, hz, hzx⟩
    rwa [← e.injective hzx]

lemma HasInducedPathLen.mono {G : SimpleGraph V} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂)
    (h : HasInducedPathLen G h₂) : HasInducedPathLen G h₁ := by
  obtain ⟨f, hinj, hadj⟩ := h
  refine ⟨fun i => f (Fin.castLE hle i), fun i j hij => ?_, fun i j => ?_⟩
  · have hval := congrArg Fin.val (hinj hij)
    exact Fin.ext (by simpa using hval)
  · exact hadj (Fin.castLE hle i) (Fin.castLE hle j)

lemma HasInducedPathLen.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {h : ℕ} (hH : HasInducedPathLen H h) : HasInducedPathLen G h := by
  obtain ⟨f, hinj, hadj⟩ := hH
  refine ⟨fun i => e.symm (f i), e.symm.injective.comp hinj, fun i j => ?_⟩
  rw [e.symm.map_rel_iff]
  exact hadj i j

lemma HasInducedPathLen.of_induce {G : SimpleGraph V} {S : Set V} {h : ℕ}
    (hS : HasInducedPathLen (G.induce S) h) : HasInducedPathLen G h := by
  obtain ⟨f, hinj, hadj⟩ := hS
  exact ⟨fun i => (f i).1, fun i j hij => hinj (Subtype.ext hij), fun i j => hadj i j⟩

/-- Along any walk whose endpoints differ on a predicate `P`, there is an edge where `P` flips. -/
private lemma walk_exists_edge_transition {W : Type*} {H : SimpleGraph W}
    (P : W → Prop) {a b : W} (w : H.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y : W, x ∈ w.support ∧ y ∈ w.support ∧ H.Adj x y ∧ P x ∧ ¬ P y := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hxy q ih =>
    by_cases hy : P y
    · obtain ⟨u, v, hu, hv, huv, hPu, hPv⟩ := ih hy hb
      exact ⟨u, v, List.mem_cons_of_mem x hu, List.mem_cons_of_mem x hv, huv, hPu, hPv⟩
    · exact ⟨x, y, List.mem_cons_self, List.mem_cons_of_mem x q.start_mem_support, hxy, ha, hy⟩

end CoreDefs

/-! ## Section 1: Part 1 — Prime Fork-Free Dichotomy -/

section Part1

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- If `G` is fork-free, `f : Fin k → V` is an induced path, and `y ∉ range f` has both a
neighbor and a nonneighbor on the path, then `y` has at most `5` neighbors on the path. -/
theorem forkFree_mixed_path_attachment_le_five
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsForkFree G) {k : ℕ}
    {f : Fin k → V} (hinj : Function.Injective f)
    (hpath : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {y : V} (_hy_out : ∀ i : Fin k, y ≠ f i)
    (h_adj : ∃ i : Fin k, G.Adj y (f i))
    (h_nonadj : ∃ i : Fin k, ¬ G.Adj y (f i)) :
    (Finset.univ.filter (fun i : Fin k => G.Adj y (f i))).card ≤ 5 := by
  have hk_pos : 0 < k := by
    obtain ⟨i, _⟩ := h_adj
    exact Nat.pos_of_ne_zero (fun hk => Fin.elim0 (hk ▸ i))
  -- Find a consecutive transition (j, j+1) on the path where adjacency to y changes.
  have h_trans : ∃ j : ℕ, ∃ hj : j + 1 < k,
      (G.Adj y (f ⟨j, by omega⟩) ∧ ¬ G.Adj y (f ⟨j + 1, hj⟩)) ∨
      (¬ G.Adj y (f ⟨j, by omega⟩) ∧ G.Adj y (f ⟨j + 1, hj⟩)) := by
    by_contra hno
    push Not at hno
    have hconst : ∀ n (hn : n < k), G.Adj y (f ⟨n, hn⟩) ↔ G.Adj y (f ⟨0, hk_pos⟩) := by
      intro n
      induction n with
      | zero => intro _; exact Iff.rfl
      | succ m ih =>
        intro hm
        have hstep := hno m hm
        have hiff : G.Adj y (f ⟨m, by omega⟩) ↔ G.Adj y (f ⟨m + 1, hm⟩) :=
          ⟨hstep.1, fun h2 => by by_contra h1; exact hstep.2 h1 h2⟩
        exact hiff.symm.trans (ih (by omega))
    obtain ⟨i₁, hi₁⟩ := h_adj
    obtain ⟨i₀, hi₀⟩ := h_nonadj
    have h1 := (hconst i₁.val i₁.isLt).mp (by simpa using hi₁)
    have h0 := (hconst i₀.val i₀.isLt).not.mp (by simpa using hi₀)
    exact h0 h1
  obtain ⟨j, hj, htr⟩ := h_trans
  -- Pick u, z ∈ {j, j+1} with y ~ f u and y ≁ f z.
  have huz_ex : ∃ u z : Fin k,
      (u.val = j ∨ u.val = j + 1) ∧ (z.val = j ∨ z.val = j + 1) ∧
      (u.val + 1 = z.val ∨ z.val + 1 = u.val) ∧
      G.Adj y (f u) ∧ ¬ G.Adj y (f z) := by
    rcases htr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨j, by omega⟩, ⟨j + 1, hj⟩, Or.inl rfl, Or.inr rfl, Or.inl rfl, h1, h2⟩
    · exact ⟨⟨j + 1, hj⟩, ⟨j, by omega⟩, Or.inr rfl, Or.inl rfl, Or.inr rfl, h2, h1⟩
  obtain ⟨u, z, hu_val, hz_val, huz_adj_idx, hyu, hnyz⟩ := huz_ex
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => G.Adj y (f i))
  let W : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => j ≤ i.val + 1 ∧ i.val ≤ j + 2)
  -- Bound |W| ≤ 4 via the injection i ↦ i.val + 1 into Icc j (j + 3).
  have hW_card : W.card ≤ 4 := by
    have himg : W.image (fun i : Fin k => i.val + 1) ⊆ Finset.Icc j (j + 3) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Icc]
      omega
    have hinj_map : Set.InjOn (fun i : Fin k => i.val + 1) (W : Set (Fin k)) := by
      intro a _ b _ hab
      dsimp only at hab
      exact Fin.ext (by omega)
    calc W.card = (W.image (fun i : Fin k => i.val + 1)).card :=
          (Finset.card_image_of_injOn hinj_map).symm
      _ ≤ (Finset.Icc j (j + 3)).card := Finset.card_le_card himg
      _ = 4 := by rw [Nat.card_Icc]; omega
  -- Since z ∈ W and z ∉ S, |S ∩ W| ≤ |W.erase z| ≤ 3.
  have hzW : z ∈ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hzS : z ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hnyz
  have hSW_card : (S ∩ W).card ≤ 3 := by
    have hsub : S ∩ W ⊆ W.erase z := by
      intro i hi
      rcases Finset.mem_inter.mp hi with ⟨hiS, hiW⟩
      exact Finset.mem_erase.mpr ⟨fun h => hzS (h ▸ hiS), hiW⟩
    calc (S ∩ W).card ≤ (W.erase z).card := Finset.card_le_card hsub
      _ = W.card - 1 := Finset.card_erase_of_mem hzW
      _ ≤ 3 := by omega
  -- Bound |S \ W| ≤ 2; otherwise min and max form a fork with y, f u, f z.
  have hT_card : (S \ W).card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ (S \ W).card := by omega
    have hTne : (S \ W).Nonempty := Finset.card_pos.mp (by omega)
    let a : Fin k := (S \ W).min' hTne
    let b : Fin k := (S \ W).max' hTne
    have haT : a ∈ S \ W := Finset.min'_mem (S \ W) hTne
    have hbT : b ∈ S \ W := Finset.max'_mem (S \ W) hTne
    have hsub_Icc : (S \ W).image Fin.val ⊆ Finset.Icc a.val b.val := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
    have hab_le : a.val ≤ b.val := Finset.min'_le _ b hbT
    have hab_gap : a.val + 2 ≤ b.val := by
      have hcard_le : (S \ W).card ≤ (Finset.Icc a.val b.val).card := by
        calc (S \ W).card = ((S \ W).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc a.val b.val).card := Finset.card_le_card hsub_Icc
      rw [Nat.card_Icc] at hcard_le
      omega
    have haS : a ∈ S := (Finset.mem_sdiff.mp haT).1
    have haW : a ∉ W := (Finset.mem_sdiff.mp haT).2
    have hbS : b ∈ S := (Finset.mem_sdiff.mp hbT).1
    have hbW : b ∉ W := (Finset.mem_sdiff.mp hbT).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at haS hbS
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at haW hbW
    have hfab : f a ≠ f b := fun h => by
      have := congrArg Fin.val (hinj h); omega
    have hnab : ¬ G.Adj (f a) (f b) := by
      rw [hpath]; omega
    have hnau : ¬ G.Adj (f a) (f u) := by
      rw [hpath]; omega
    have hnbu : ¬ G.Adj (f b) (f u) := by
      rw [hpath]; omega
    have hnaz : ¬ G.Adj (f a) (f z) := by
      rw [hpath]; omega
    have hnbz : ¬ G.Adj (f b) (f z) := by
      rw [hpath]; omega
    have huz : G.Adj (f u) (f z) := (hpath u z).mpr huz_adj_idx
    exact hF.not_fork hfab haS hbS hyu huz hnab hnau hnbu hnyz hnaz hnbz
  have hsplit : S.card = (S ∩ W).card + (S \ W).card :=
    (Finset.card_inter_add_card_sdiff S W).symm
  change S.card ≤ 5
  omega

omit [Fintype V] [DecidableEq V] in
/-- Helper: on an induced path of order `k`, any index set `R` of size `≥ 3` contains two
distinct nonadjacent indices. -/
private lemma induced_path_nonadj_pair {G : SimpleGraph V} {k : ℕ}
    {f : Fin k → V} (hinj : Function.Injective f)
    (hpath : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {R : Finset (Fin k)} (hR : 3 ≤ R.card) :
    ∃ a ∈ R, ∃ b ∈ R, f a ≠ f b ∧ ¬ G.Adj (f a) (f b) := by
  have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
  let a := R.min' hRne
  let b := R.max' hRne
  have haR : a ∈ R := Finset.min'_mem R hRne
  have hbR : b ∈ R := Finset.max'_mem R hRne
  have hsub : R.image Fin.val ⊆ Finset.Icc a.val b.val := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩
  have hle : a.val ≤ b.val := Finset.min'_le _ b hbR
  have hgap : a.val + 2 ≤ b.val := by
    have hc : R.card ≤ (Finset.Icc a.val b.val).card := by
      calc R.card = (R.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.Icc a.val b.val).card := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    omega
  refine ⟨a, haR, b, hbR, fun h => by have := congrArg Fin.val (hinj h); omega, ?_⟩
  rw [hpath]
  omega

/-- If `G` is fork-free, `f : Fin k → V` is an induced path of order `k ≥ 10`, and there is
at least one vertex complete to `P`, then the connected component `B` of `G - U` (where `U` is
the set of vertices complete to `P`) containing `P` is a proper nontrivial module
(`2 ≤ B.card ∧ B.card < Fintype.card V`). -/
theorem forkFree_complete_P10_forces_module
    {G : SimpleGraph V} (hF : IsForkFree G) {k : ℕ} (hk : 10 ≤ k)
    {f : Fin k → V} (hinj : Function.Injective f)
    (hpath : ∀ i j : Fin k, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hU_ne : ∃ u : V, ∀ i : Fin k, G.Adj u (f i)) :
    ∃ B : Finset V, IsModule G B ∧ 2 ≤ B.card ∧ B.card < Fintype.card V := by
  classical
  let U : Finset V := Finset.univ.filter (fun u : V => ∀ i : Fin k, G.Adj u (f i))
  have hU_nonempty : U.Nonempty := by
    obtain ⟨u, hu⟩ := hU_ne
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hf_not_U : ∀ i : Fin k, f i ∉ U := by
    intro i hi
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact G.loopless.irrefl (f i) (hi i)
  let p0 : {v : V // v ∉ U} := ⟨f ⟨0, by omega⟩, hf_not_U ⟨0, by omega⟩⟩
  let B : Finset V := Finset.univ.filter (fun v : V =>
    ∃ hv : v ∉ U, (deleteVerts G U).Reachable p0 ⟨v, hv⟩)
  -- Every f i is in B.
  have hf_mem_B : ∀ i : Fin k, f i ∈ B := by
    intro i
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hf_not_U i, ?_⟩
    obtain ⟨n, hn⟩ := i
    induction n with
    | zero => exact SimpleGraph.Reachable.refl p0
    | succ m ih =>
      have hprev := ih (by omega)
      have hadj : (deleteVerts G U).Adj
          ⟨f ⟨m, by omega⟩, hf_not_U ⟨m, by omega⟩⟩
          ⟨f ⟨m + 1, hn⟩, hf_not_U ⟨m + 1, hn⟩⟩ :=
        (hpath ⟨m, by omega⟩ ⟨m + 1, hn⟩).mpr (Or.inl rfl)
      exact hprev.trans hadj.reachable
  have hB_card_ge : 2 ≤ B.card := by
    have hsub : Finset.univ.image f ⊆ B := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact hf_mem_B i
    calc 2 ≤ k := by omega
      _ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ B.card := Finset.card_le_card hsub
  have hB_card_lt : B.card < Fintype.card V := by
    obtain ⟨u₀, hu₀⟩ := hU_nonempty
    have hu₀_not_B : u₀ ∉ B := by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨hnotU, _⟩
      exact hnotU hu₀
    calc B.card < (insert u₀ B).card := by rw [Finset.card_insert_of_notMem hu₀_not_B]; omega
      _ ≤ Fintype.card V := Finset.card_le_univ _
  refine ⟨B, ⟨Finset.card_pos.mp (by omega), ?_⟩, hB_card_ge, hB_card_lt⟩
  -- Prove IsModule G B.
  intro x hxB
  by_cases hxU : x ∈ U
  · -- x ∈ U: prove x is complete to B.
    left
    have hx_comp_P : ∀ i : Fin k, G.Adj x (f i) := (Finset.mem_filter.mp hxU).2
    by_contra hnotall
    push Not at hnotall
    obtain ⟨b₀, hb₀B, hnx_b₀⟩ := hnotall
    -- First check whether any nonneighbor z ∈ B of x has a neighbor on P.
    by_cases h_direct : ∃ z ∈ B, ¬ G.Adj x z ∧ ∃ i : Fin k, G.Adj z (f i)
    · obtain ⟨z, hzB, hnxz, i, hzi⟩ := h_direct
      have hz_not_U : z ∉ U := (Finset.mem_filter.mp hzB).2.1
      have hz_nonadj_P : ∃ j : Fin k, ¬ G.Adj z (f j) := by
        by_contra hall
        push Not at hall
        exact hz_not_U (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hall⟩)
      have hz_out_P : ∀ j : Fin k, z ≠ f j := by
        intro j hzj
        exact hnxz (hzj ▸ hx_comp_P j)
      let A : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => G.Adj z (f j))
      have hA_le : A.card ≤ 5 := by
        simpa [A] using
          forkFree_mixed_path_attachment_le_five hF hinj hpath hz_out_P ⟨i, hzi⟩ hz_nonadj_P
      let C : Finset (Fin k) :=
        Finset.univ.filter (fun j : Fin k => j.val + 1 = i.val ∨ i.val + 1 = j.val)
      have hC_le : C.card ≤ 2 := by
        have hsub : C ⊆ Finset.univ.filter (fun j : Fin k => j.val + 1 = i.val) ∪
            Finset.univ.filter (fun j : Fin k => i.val + 1 = j.val) := by
          intro j hj
          simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj
        have h1 : (Finset.univ.filter (fun j : Fin k => j.val + 1 = i.val)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        have h2 : (Finset.univ.filter (fun j : Fin k => i.val + 1 = j.val)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Fin.ext (by omega)
        calc C.card ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ 2 := by omega
      let R : Finset (Fin k) := Finset.univ \ (A ∪ C)
      have hR_card : 3 ≤ R.card := by
        have hAC : (A ∪ C).card ≤ 7 := by
          calc (A ∪ C).card ≤ A.card + C.card := Finset.card_union_le A C
            _ ≤ 5 + 2 := by omega
        have hsub : A ∪ C ⊆ Finset.univ := Finset.subset_univ _
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a, haR, b, hbR, hfab, hnab⟩ := induced_path_nonadj_pair hinj hpath hR_card
      have ha_not_AC : a ∉ A ∪ C := (Finset.mem_sdiff.mp haR).2
      have hb_not_AC : b ∉ A ∪ C := (Finset.mem_sdiff.mp hbR).2
      have hnaz : ¬ G.Adj (f a) z := fun h => ha_not_AC (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h.symm⟩))
      have hnbz : ¬ G.Adj (f b) z := fun h => hb_not_AC (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h.symm⟩))
      have hnau : ¬ G.Adj (f a) (f i) := by
        rw [hpath]; intro h
        exact ha_not_AC (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
      have hnbu : ¬ G.Adj (f b) (f i) := by
        rw [hpath]; intro h
        exact hb_not_AC (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩))
      exact hF.not_fork hfab (hx_comp_P a) (hx_comp_P b) (hx_comp_P i) hzi.symm
        hnab hnau hnbu hnxz hnaz hnbz
    · -- No nonneighbor z ∈ B of x has any neighbor on P.
      push Not at h_direct
      obtain ⟨hb₀_not_U, hreach⟩ := (Finset.mem_filter.mp hb₀B).2
      obtain ⟨w⟩ := hreach
      obtain ⟨y', z', hy'w, hz'w, hy'z', hxy', hnxz'⟩ :=
        walk_exists_edge_transition (fun v : {v : V // v ∉ U} => G.Adj x v.1) w
          (hx_comp_P ⟨0, by omega⟩) hnx_b₀
      have hz'_mem_B : z'.1 ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨z'.2, ⟨w.takeUntil z' hz'w⟩⟩
      have hz'_no_P : ∀ i : Fin k, ¬ G.Adj z'.1 (f i) := h_direct z'.1 hz'_mem_B hnxz'
      have hy'_out_P : ∀ i : Fin k, y'.1 ≠ f i := by
        intro i hyi
        exact hz'_no_P i (hyi ▸ hy'z'.symm)
      have hy'_nonadj_P : ∃ i : Fin k, ¬ G.Adj y'.1 (f i) := by
        by_contra hall
        push Not at hall
        exact y'.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y'.1, hall⟩)
      let A : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => G.Adj y'.1 (f j))
      have hA_le : A.card ≤ 5 := by
        by_cases h_some : ∃ i : Fin k, G.Adj y'.1 (f i)
        · simpa [A] using
            forkFree_mixed_path_attachment_le_five hF hinj hpath hy'_out_P h_some hy'_nonadj_P
        · push Not at h_some
          have hA_empty : A = ∅ := by
            ext j
            simp [A, h_some j]
          simp [hA_empty]
      let R : Finset (Fin k) := Finset.univ \ A
      have hR_card : 3 ≤ R.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a, haR, b, hbR, hfab, hnab⟩ := induced_path_nonadj_pair hinj hpath hR_card
      have haA : a ∉ A := (Finset.mem_sdiff.mp haR).2
      have hbA : b ∉ A := (Finset.mem_sdiff.mp hbR).2
      have hnau : ¬ G.Adj (f a) y'.1 := fun h =>
        haA (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h.symm⟩)
      have hnbu : ¬ G.Adj (f b) y'.1 := fun h =>
        hbA (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h.symm⟩)
      have hnaz : ¬ G.Adj (f a) z'.1 := fun h => hz'_no_P a h.symm
      have hnbz : ¬ G.Adj (f b) z'.1 := fun h => hz'_no_P b h.symm
      exact hF.not_fork hfab (hx_comp_P a) (hx_comp_P b) hxy' hy'z'
        hnab hnau hnbu hnxz' hnaz hnbz
  · -- x ∉ U and x ∉ B: x has no neighbor in B since B is a component of G - U.
    right
    intro b hbB hxb
    obtain ⟨hb_not_U, hreach⟩ := (Finset.mem_filter.mp hbB).2
    have hadj : (deleteVerts G U).Adj ⟨b, hb_not_U⟩ ⟨x, hxU⟩ := hxb.symm
    exact hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxU, hreach.trans hadj.reachable⟩)

/-- **Part 1 Main Theorem (Prime Fork-Free Dichotomy):** assuming `DJMVPrimeForkFree`,
every prime fork-free graph is either claw-free or `P_36`-free. -/
theorem prime_forkFree_clawFree_or_P36Free
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} (hPrime : IsPrimeGraph G) (hF : IsForkFree G) :
    IsClawFree G ∨ ¬ HasInducedPathLen G 36 := by
  classical
  by_cases hC : IsClawFree G
  · exact Or.inl hC
  · right
    intro hP36
    obtain ⟨f, hinj, hpath⟩ := hP36
    obtain ⟨H, hH_card, hH_prime, hH_not_claw⟩ := hDJMV.prime_claw_small_ext G hPrime hF hC
    -- H dominates every vertex of G (by prime_antineighborhood_clawFree).
    have hH_dom : ∀ v : V, v ∈ H ∨ ∃ x ∈ H, G.Adj x v := by
      intro v
      by_contra hnot
      push Not at hnot
      have hanti : ∀ x ∈ H, x ≠ v ∧ ¬ G.Adj v x := by
        intro x hx
        exact ⟨fun h => hnot.1 (h ▸ hx), fun hadj => hnot.2 x hx hadj.symm⟩
      exact hH_not_claw (hDJMV.prime_antineighborhood_clawFree G hPrime hF v H hanti hH_prime)
    -- Each x ∈ H covers (equals or is adjacent to) at most 5 indices on P_36.
    let cov (x : V) : Finset (Fin 36) :=
      Finset.univ.filter (fun i : Fin 36 => x = f i ∨ G.Adj x (f i))
    have hcov_le : ∀ x ∈ H, (cov x).card ≤ 5 := by
      intro x _
      by_cases hxP : ∃ j : Fin 36, x = f j
      · obtain ⟨j, rfl⟩ := hxP
        have himg : (cov (f j)).image (fun i : Fin 36 => i.val + 1) ⊆ Finset.Icc j.val (j.val + 2) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_Icc]
          rcases hi with heq | hadj
          · have := congrArg Fin.val (hinj heq); omega
          · rw [hpath] at hadj; omega
        have hinj_m : Set.InjOn (fun i : Fin 36 => i.val + 1) (cov (f j) : Set (Fin 36)) := by
          intro a _ b _ hab
          dsimp only at hab
          exact Fin.ext (by omega)
        calc (cov (f j)).card = ((cov (f j)).image (fun i : Fin 36 => i.val + 1)).card :=
              (Finset.card_image_of_injOn hinj_m).symm
          _ ≤ (Finset.Icc j.val (j.val + 2)).card := Finset.card_le_card himg
          _ = 3 := by rw [Nat.card_Icc]; omega
          _ ≤ 5 := by omega
      · push Not at hxP
        -- x ∉ range f cannot be complete to P_36 since G is prime and 36 ≥ 10.
        have hx_nonadj : ∃ i : Fin 36, ¬ G.Adj x (f i) := by
          by_contra hall
          push Not at hall
          obtain ⟨B, hBmod, hBge, hBlt⟩ :=
            forkFree_complete_P10_forces_module hF (by omega : 10 ≤ 36) hinj hpath ⟨x, hall⟩
          rcases hPrime B hBmod with h1 | huniv
          · omega
          · rw [huniv, Finset.card_univ] at hBlt; omega
        have hcov_eq : cov x = Finset.univ.filter (fun i : Fin 36 => G.Adj x (f i)) := by
          ext i
          simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.resolve_left (hxP i), Or.inr⟩
        rw [hcov_eq]
        by_cases hx_adj : ∃ i : Fin 36, G.Adj x (f i)
        · exact forkFree_mixed_path_attachment_le_five hF hinj hpath hxP hx_adj hx_nonadj
        · push Not at hx_adj
          have hempty : Finset.univ.filter (fun i : Fin 36 => G.Adj x (f i)) = ∅ := by
            ext i; simp [hx_adj i]
          simp [hempty]
    -- Covering all 36 vertices of P_36 by H gives 36 ≤ 5 * |H| ≤ 35, contradiction.
    have huniv_sub : (Finset.univ : Finset (Fin 36)) ⊆ H.biUnion cov := by
      intro i _
      rcases hH_dom (f i) with hmem | ⟨x, hxH, hxf⟩
      · exact Finset.mem_biUnion.mpr ⟨f i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hxH, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hxf⟩⟩
    have hcard_le : 36 ≤ 35 := by
      calc 36 = (Finset.univ : Finset (Fin 36)).card := by simp
        _ ≤ (H.biUnion cov).card := Finset.card_le_card huniv_sub
        _ ≤ ∑ x ∈ H, (cov x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ H, 5 := Finset.sum_le_sum (fun x hx => hcov_le x hx)
        _ = H.card * 5 := by simp
        _ ≤ 35 := by omega
    omega

end Part1

/-! ## Section 2: Part 2 — Two-Layer Modular Decomposition -/

section Part2

variable {V : Type u}

/-- A modular partition of `G` into `s` nonempty, pairwise disjoint modules covering `V`. -/
structure ModularPartition (G : SimpleGraph V) (s : ℕ) where
  part : Fin s → Finset V
  nonempty : ∀ i : Fin s, (part i).Nonempty
  disjoint : ∀ i j : Fin s, i ≠ j → Disjoint (part i) (part j)
  cover : ∀ v : V, ∃ i : Fin s, v ∈ part i
  isModule : ∀ i : Fin s, IsModule G (part i)

/-- The quotient graph on `Fin s` associated with a modular partition `P`. -/
def ModularPartition.quotientGraph {G : SimpleGraph V} {s : ℕ} (P : ModularPartition G s) :
    SimpleGraph (Fin s) where
  Adj i j := i ≠ j ∧ ∃ u ∈ P.part i, ∃ v ∈ P.part j, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, huv⟩ => ⟨hne.symm, v, hv, u, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Between distinct modules of a modular partition, adjacency is uniform and equals adjacency
in the quotient graph. -/
lemma ModularPartition.quotientGraph_adj_iff {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) {i j : Fin s} (hij : i ≠ j)
    {u v : V} (hu : u ∈ P.part i) (hv : v ∈ P.part j) :
    P.quotientGraph.Adj i j ↔ G.Adj u v := by
  constructor
  · rintro ⟨_, u', hu', v', hv', hu'v'⟩
    have hv'_not_i : v' ∉ P.part i :=
      Finset.disjoint_right.mp (P.disjoint i j hij) hv'
    have hv'_adj_u : G.Adj v' u := by
      rcases (P.isModule i).2 v' hv'_not_i with hall | hnone
      · exact hall u hu
      · exact absurd hu'v'.symm (hnone u' hu')
    have hu_not_j : u ∉ P.part j :=
      Finset.disjoint_left.mp (P.disjoint i j hij) hu
    rcases (P.isModule j).2 u hu_not_j with hall | hnone
    · exact hall v hv
    · exact absurd hv'_adj_u.symm (hnone v' hv')
  · intro huv
    exact ⟨hij, u, hu, v, hv, huv⟩

/-- The unique module index containing `v`. -/
noncomputable def ModularPartition.indexOf {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (v : V) : Fin s :=
  Classical.choose (P.cover v)

lemma ModularPartition.mem_part_indexOf {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (v : V) : v ∈ P.part (P.indexOf v) :=
  Classical.choose_spec (P.cover v)

lemma ModularPartition.indexOf_eq_of_mem {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) {v : V} {i : Fin s} (hv : v ∈ P.part i) :
    P.indexOf v = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.disjoint _ _ hne) (P.mem_part_indexOf v) hv

/-- Choosing one representative per module embeds `P.quotientGraph` as an induced subgraph of `G`. -/
private lemma ModularPartition.quotient_iso_induce [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) :
    ∃ R : Finset V, Nonempty (P.quotientGraph ≃g G.induce (R : Set V)) := by
  let rep : Fin s → V := fun i => Classical.choose (P.nonempty i)
  have hrep_mem : ∀ i : Fin s, rep i ∈ P.part i := fun i => Classical.choose_spec (P.nonempty i)
  have hrep_inj : Function.Injective rep := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint i j hne) (hrep_mem i) (hij ▸ hrep_mem j)
  let R : Finset V := Finset.univ.image rep
  refine ⟨R, ⟨{
    toFun := fun i => ⟨rep i, Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ i))⟩
    invFun := fun x => P.indexOf x.1
    left_inv := fun i => P.indexOf_eq_of_mem (hrep_mem i)
    right_inv := fun x => by
      ext
      rcases Finset.mem_image.mp (Finset.mem_coe.mp x.2) with ⟨i, _, hi⟩
      dsimp only
      rw [← hi, P.indexOf_eq_of_mem (hrep_mem i)]
    map_rel_iff' := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [SimpleGraph.irrefl]
      · exact (P.quotientGraph_adj_iff hij (hrep_mem i) (hrep_mem j)).symm
  }⟩⟩

/-- Canonical path graph on `Fin n`. -/
private def canonPathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- `P_n` is a prime graph for every `n ≥ 4`. -/
private lemma canonPathGraph_isPrime {n : ℕ} (hn : 4 ≤ n) :
    IsPrimeGraph (canonPathGraph n) := by
  intro M hM
  by_contra hnot
  push Not at hnot
  obtain ⟨hcard_ne1, hM_ne_univ⟩ := hnot
  have hcard_ge2 : 2 ≤ M.card := by
    have hpos : 0 < M.card := Finset.card_pos.mpr hM.1
    omega
  have hex_out : ∃ x : Fin n, x ∉ M := by
    by_contra hall
    push Not at hall
    apply hM_ne_univ
    ext x; simp [hall x]
  -- Find a consecutive pair (j, j+1) crossing between M and Mᶜ.
  have hcross : ∃ j : ℕ, ∃ hj : j + 1 < n,
      (⟨j, by omega⟩ ∈ M ∧ ⟨j + 1, hj⟩ ∉ M) ∨ (⟨j, by omega⟩ ∉ M ∧ ⟨j + 1, hj⟩ ∈ M) := by
    by_contra hno
    push Not at hno
    have hconst : ∀ k (hk : k < n), (⟨k, hk⟩ : Fin n) ∈ M ↔ (⟨0, by omega⟩ : Fin n) ∈ M := by
      intro k
      induction k with
      | zero => intro _; exact Iff.rfl
      | succ m ih =>
        intro hm
        have hstep := hno m hm
        have hiff : (⟨m, by omega⟩ : Fin n) ∈ M ↔ (⟨m + 1, hm⟩ : Fin n) ∈ M :=
          ⟨hstep.1, fun h2 => by by_contra h1; exact hstep.2 h1 h2⟩
        exact hiff.symm.trans (ih (by omega))
    obtain ⟨m₀, hm₀⟩ := hM.1
    obtain ⟨x₀, hx₀⟩ := hex_out
    have h1 := (hconst m₀.val m₀.isLt).mp (by simpa using hm₀)
    have h0 := (hconst x₀.val x₀.isLt).not.mp (by simpa using hx₀)
    exact h0 h1
  obtain ⟨j, hj, hcr⟩ := hcross
  have hxm : ∃ x m : Fin n, x ∉ M ∧ m ∈ M ∧ (canonPathGraph n).Adj x m := by
    rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨j + 1, hj⟩, ⟨j, by omega⟩, h2, h1, Or.inr rfl⟩
    · exact ⟨⟨j, by omega⟩, ⟨j + 1, hj⟩, h1, h2, Or.inl rfl⟩
  obtain ⟨x, m, hxM, hmM, hxm_adj⟩ := hxm
  -- Since M is a module and x ∉ M has neighbor m ∈ M, x is complete to M.
  have hx_all : ∀ y ∈ M, (canonPathGraph n).Adj x y := by
    rcases hM.2 x hxM with hall | hnone
    · exact hall
    · exact absurd hxm_adj (hnone m hmM)
  -- Every y ∈ M satisfies y.val + 1 = x.val ∨ x.val + 1 = y.val; since |M| ≥ 2, M = {x-1, x+1}.
  have hx_lo : ∃ a ∈ M, a.val + 1 = x.val := by
    by_contra hno
    push Not at hno
    have hle1 : M.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := hx_all a ha
      have hb' := hx_all b hb
      have hna := hno a ha
      have hnb := hno b hb
      change x.val + 1 = a.val ∨ a.val + 1 = x.val at ha'
      change x.val + 1 = b.val ∨ b.val + 1 = x.val at hb'
      exact Fin.ext (by omega)
    omega
  have hx_hi : ∃ b ∈ M, x.val + 1 = b.val := by
    by_contra hno
    push Not at hno
    have hle1 : M.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := hx_all a ha
      have hb' := hx_all b hb
      have hna := hno a ha
      have hnb := hno b hb
      change x.val + 1 = a.val ∨ a.val + 1 = x.val at ha'
      change x.val + 1 = b.val ∨ b.val + 1 = x.val at hb'
      exact Fin.ext (by omega)
    omega
  obtain ⟨a, haM, ha_val⟩ := hx_lo
  obtain ⟨b, hbM, hb_val⟩ := hx_hi
  -- Since n ≥ 4, either x - 2 or x + 2 exists outside M and distinguishes a and b.
  by_cases hge2 : 2 ≤ x.val
  · let z : Fin n := ⟨x.val - 2, by omega⟩
    have hz_val : z.val = x.val - 2 := rfl
    have hzM : z ∉ M := by
      intro hz
      have hxz := hx_all z hz
      change x.val + 1 = z.val ∨ z.val + 1 = x.val at hxz
      omega
    have hza : (canonPathGraph n).Adj z a := Or.inl (by omega)
    have hnzb : ¬ (canonPathGraph n).Adj z b := by
      change ¬ (z.val + 1 = b.val ∨ b.val + 1 = z.val)
      omega
    rcases hM.2 z hzM with hall | hnone
    · exact hnzb (hall b hbM)
    · exact hnone a haM hza
  · let z : Fin n := ⟨x.val + 2, by omega⟩
    have hz_val : z.val = x.val + 2 := rfl
    have hzM : z ∉ M := by
      intro hz
      have hxz := hx_all z hz
      change x.val + 1 = z.val ∨ z.val + 1 = x.val at hxz
      omega
    have hzb : (canonPathGraph n).Adj z b := Or.inr (by omega)
    have hnza : ¬ (canonPathGraph n).Adj z a := by
      change ¬ (z.val + 1 = a.val ∨ a.val + 1 = z.val)
      omega
    rcases hM.2 z hzM with hall | hnone
    · exact hnza (hall a haM)
    · exact hnone b hbM hzb

/-- Every induced path `P_n` (`n ≥ 4`) in any graph `G` is a prime induced subgraph. -/
theorem induced_path_isPrime [DecidableEq V] {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    {f : Fin n → V} (hinj : Function.Injective f)
    (hpath : ∀ i j : Fin n, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    IsPrimeGraph (G.induce ((Finset.univ.image f : Finset V) : Set V)) := by
  let e : G.induce ((Finset.univ.image f : Finset V) : Set V) ≃g canonPathGraph n :=
    { toFun := fun x => Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
      invFun := fun i => ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
      left_inv := fun x => by
        ext
        exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp x.2))).2
      right_inv := fun i =>
        hinj (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))))).2
      map_rel_iff' := by
        intro x y
        let ix := Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp x.2))
        let iy := Classical.choose (Finset.mem_image.mp (Finset.mem_coe.mp y.2))
        have hx : f ix = x.1 :=
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp x.2))).2
        have hy : f iy = y.1 :=
          (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_coe.mp y.2))).2
        change (canonPathGraph n).Adj ix iy ↔ G.Adj x.1 y.1
        rw [← hx, ← hy, hpath ix iy]
        rfl }
  exact (canonPathGraph_isPrime hn).of_iso e

/-- Unified prime-substitution `P_h`-freeness lemma: if `P` is a modular partition of `G` whose
quotient and every module are `P_h`-free (`h ≥ 4`), then `G` itself is `P_h`-free. -/
theorem modular_partition_not_hasInducedPathLen [DecidableEq V]
    {G : SimpleGraph V} {s h : ℕ} (hh : 4 ≤ h)
    (P : ModularPartition G s)
    (hQ : ¬ HasInducedPathLen P.quotientGraph h)
    (hParts : ∀ i : Fin s, ¬ HasInducedPathLen (G.induce (P.part i : Set V)) h) :
    ¬ HasInducedPathLen G h := by
  classical
  rintro ⟨f, hinj, hpath⟩
  let π : Fin h → Fin s := fun t => P.indexOf (f t)
  -- For every i : Fin s, the fiber F_i = {t | π t = i} is a module of P_h if nonempty.
  have hfiber_mod : ∀ i : Fin s,
      (Finset.univ.filter (fun t : Fin h => π t = i)).Nonempty →
      IsModule (canonPathGraph h) (Finset.univ.filter (fun t : Fin h => π t = i)) := by
    intro i hne
    refine ⟨hne, ?_⟩
    intro t ht
    have hti : π t ≠ i := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ht
    by_cases hadjQ : P.quotientGraph.Adj (π t) i
    · left
      intro r hr
      have hri : π r = i := (Finset.mem_filter.mp hr).2
      have hG : G.Adj (f t) (f r) :=
        (P.quotientGraph_adj_iff hti (P.mem_part_indexOf (f t))
          (hri ▸ P.mem_part_indexOf (f r))).mp hadjQ
      exact (hpath t r).mp hG
    · right
      intro r hr hPr
      have hri : π r = i := (Finset.mem_filter.mp hr).2
      have hG : G.Adj (f t) (f r) := (hpath t r).mpr hPr
      exact hadjQ ((P.quotientGraph_adj_iff hti (P.mem_part_indexOf (f t))
        (hri ▸ P.mem_part_indexOf (f r))).mpr hG)
  have hprime := canonPathGraph_isPrime hh
  -- Case 1: some fiber equals Finset.univ, giving an induced P_h inside that part.
  by_cases hsingle : ∃ i : Fin s, Finset.univ.filter (fun t : Fin h => π t = i) = Finset.univ
  · obtain ⟨i, hi⟩ := hsingle
    have hall : ∀ t : Fin h, f t ∈ P.part i := by
      intro t
      have ht : t ∈ Finset.univ.filter (fun r : Fin h => π r = i) := by
        rw [hi]; exact Finset.mem_univ t
      have hπ : π t = i := (Finset.mem_filter.mp ht).2
      exact hπ ▸ P.mem_part_indexOf (f t)
    apply hParts i
    refine ⟨fun t => ⟨f t, Finset.mem_coe.mpr (hall t)⟩,
      fun a b hab => hinj (congrArg Subtype.val hab), fun a b => hpath a b⟩
  · -- Case 2: every nonempty fiber has size 1, so π is injective and gives P_h in quotientGraph.
    push Not at hsingle
    have hπ_inj : Function.Injective π := by
      intro a b hab
      let F := Finset.univ.filter (fun t : Fin h => π t = π a)
      have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
      have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
      have hmod := hfiber_mod (π a) ⟨a, haF⟩
      rcases hprime F hmod with h1 | huniv
      · exact Finset.card_le_one.mp (le_of_eq h1) a haF b hbF
      · exact absurd huniv (hsingle (π a))
    apply hQ
    refine ⟨π, hπ_inj, ?_⟩
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [SimpleGraph.irrefl]
    · have hne : π a ≠ π b := hπ_inj.ne hab
      rw [P.quotientGraph_adj_iff hne (P.mem_part_indexOf (f a)) (P.mem_part_indexOf (f b))]
      exact hpath a b

/-- In a modular partition of a fork-free graph with quotient `Q`, if part `P.part v` is not a
clique, then `v` is not an endpoint of an induced `P_4` in `Q`. -/
theorem forkFree_substitution_nonclique_not_P4_end
    {G : SimpleGraph V} (hF : IsForkFree G) {s : ℕ}
    (P : ModularPartition G s) {v : Fin s}
    (hnonclique : ∃ a ∈ P.part v, ∃ b ∈ P.part v, a ≠ b ∧ ¬ G.Adj a b) :
    ¬ ∃ f : Fin 4 → Fin s, Function.Injective f ∧
      (∀ i j : Fin 4, P.quotientGraph.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      f 0 = v := by
  rintro ⟨f, hinj, hpath, hf0⟩
  obtain ⟨a, ha, b, hb, hab, hnab⟩ := hnonclique
  rw [← hf0] at ha hb
  obtain ⟨c, hc⟩ := P.nonempty (f 1)
  obtain ⟨u, hu⟩ := P.nonempty (f 2)
  obtain ⟨z, hz⟩ := P.nonempty (f 3)
  have hne01 : f 0 ≠ f 1 := hinj.ne (by decide)
  have hne10 : f 1 ≠ f 0 := hne01.symm
  have hne02 : f 0 ≠ f 2 := hinj.ne (by decide)
  have hne03 : f 0 ≠ f 3 := hinj.ne (by decide)
  have hne12 : f 1 ≠ f 2 := hinj.ne (by decide)
  have hne13 : f 1 ≠ f 3 := hinj.ne (by decide)
  have hne23 : f 2 ≠ f 3 := hinj.ne (by decide)
  have hca : G.Adj c a :=
    (P.quotientGraph_adj_iff hne10 hc ha).mp ((hpath 1 0).mpr (by decide))
  have hcb : G.Adj c b :=
    (P.quotientGraph_adj_iff hne10 hc hb).mp ((hpath 1 0).mpr (by decide))
  have hcu : G.Adj c u :=
    (P.quotientGraph_adj_iff hne12 hc hu).mp ((hpath 1 2).mpr (by decide))
  have huz : G.Adj u z :=
    (P.quotientGraph_adj_iff hne23 hu hz).mp ((hpath 2 3).mpr (by decide))
  have hnau : ¬ G.Adj a u := by
    rw [← P.quotientGraph_adj_iff hne02 ha hu, hpath 0 2]; decide
  have hnbu : ¬ G.Adj b u := by
    rw [← P.quotientGraph_adj_iff hne02 hb hu, hpath 0 2]; decide
  have hncz : ¬ G.Adj c z := by
    rw [← P.quotientGraph_adj_iff hne13 hc hz, hpath 1 3]; decide
  have hnaz : ¬ G.Adj a z := by
    rw [← P.quotientGraph_adj_iff hne03 ha hz, hpath 0 3]; decide
  have hnbz : ¬ G.Adj b z := by
    rw [← P.quotientGraph_adj_iff hne03 hb hz, hpath 0 3]; decide
  exact hF.not_fork hab hca hcb hcu huz hnab hnau hnbu hncz hnaz hnbz

/-- In a prime graph `Q`, if `v` is not an endpoint of an induced `P_4`, then the
antineighborhood `Q - N_Q[v]` is an independent set. -/
theorem prime_not_P4_endpoint_indep_antineighborhood
    {W : Type*} [Fintype W] [DecidableEq W] {Q : SimpleGraph W}
    (hPrime : IsPrimeGraph Q) (v : W)
    (hnoP4 : ¬ ∃ f : Fin 4 → W, Function.Injective f ∧
      (∀ i j : Fin 4, Q.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ f 0 = v) :
    ∀ x y : W, x ≠ v → y ≠ v → ¬ Q.Adj v x → ¬ Q.Adj v y → ¬ Q.Adj x y := by
  classical
  intro x y hxv hyv hnvx hnvy hxy
  let A : Set W := {w : W | w ≠ v ∧ ¬ Q.Adj v w}
  have hxA : x ∈ A := ⟨hxv, hnvx⟩
  have hyA : y ∈ A := ⟨hyv, hnvy⟩
  let C : Finset W := Finset.univ.filter (fun z : W =>
    ∃ hz : z ∈ A, (Q.induce A).Reachable ⟨x, hxA⟩ ⟨z, hz⟩)
  have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA, SimpleGraph.Reachable.refl _⟩
  have hyC : y ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_univ y, hyA, (show (Q.induce A).Adj ⟨x, hxA⟩ ⟨y, hyA⟩ from hxy).reachable⟩
  have hC_ge2 : 2 ≤ C.card := by
    have hsub : ({x, y} : Finset W) ⊆ C := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({x, y} : Finset W).card := (Finset.card_pair (Q.ne_of_adj hxy)).symm
      _ ≤ C.card := Finset.card_le_card hsub
  have hvC : v ∉ C := by
    intro hv
    exact (Finset.mem_filter.mp hv).2.1.1 rfl
  have hnotmod : ¬ IsModule Q C := by
    intro hmod
    rcases hPrime C hmod with h1 | huniv
    · omega
    · exact hvC (huniv ▸ Finset.mem_univ v)
  have hmixed : ∃ w : W, w ∉ C ∧ (∃ c₁ ∈ C, Q.Adj w c₁) ∧ (∃ c₂ ∈ C, ¬ Q.Adj w c₂) := by
    by_contra hno
    push Not at hno
    apply hnotmod
    refine ⟨⟨x, hxC⟩, ?_⟩
    intro w hwC
    by_cases hsome : ∃ c₁ ∈ C, Q.Adj w c₁
    · left; exact hno w hwC hsome
    · right
      push Not at hsome
      exact hsome
  obtain ⟨w, hwC, ⟨c₁, hc₁C, hwc₁⟩, ⟨c₂, hc₂C, hnwc₂⟩⟩ := hmixed
  have hw_ne_v : w ≠ v := by
    intro hwv
    exact (Finset.mem_filter.mp hc₁C).2.1.2 (hwv ▸ hwc₁)
  have hw_not_A : w ∉ A := by
    intro hwA
    obtain ⟨hc₁A, hreach₁⟩ := (Finset.mem_filter.mp hc₁C).2
    have hadj : (Q.induce A).Adj ⟨c₁, hc₁A⟩ ⟨w, hwA⟩ := hwc₁.symm
    exact hwC (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwA, hreach₁.trans hadj.reachable⟩)
  have hvw : Q.Adj v w := by
    by_contra hnvw
    exact hw_not_A ⟨hw_ne_v, hnvw⟩
  -- Walk in Q.induce A from c₁ to c₂ yields an edge u - z inside A with w ~ u and w ≁ z.
  obtain ⟨hc₁A, hreach₁⟩ := (Finset.mem_filter.mp hc₁C).2
  obtain ⟨hc₂A, hreach₂⟩ := (Finset.mem_filter.mp hc₂C).2
  obtain ⟨p⟩ := hreach₁.symm.trans hreach₂
  obtain ⟨u, z, _, _, huz, hwu, hnwz⟩ :=
    walk_exists_edge_transition (fun a : A => Q.Adj w a.1) p hwc₁ hnwc₂
  -- Build induced P_4: (v, w, u.1, z.1).
  let f : Fin 4 → W := fun i =>
    match i.val with
    | 0 => v
    | 1 => w
    | 2 => u.1
    | _ => z.1
  have hne_vw : v ≠ w := Q.ne_of_adj hvw
  have hne_vu : v ≠ u.1 := u.2.1.symm
  have hne_vz : v ≠ z.1 := z.2.1.symm
  have hne_wu : w ≠ u.1 := Q.ne_of_adj hwu
  have hne_wz : w ≠ z.1 := fun h => hw_not_A (h ▸ z.2)
  have hne_uz : u.1 ≠ z.1 := Q.ne_of_adj huz
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact absurd hij hne_vw | exact absurd hij.symm hne_vw
      | exact absurd hij hne_vu | exact absurd hij.symm hne_vu
      | exact absurd hij hne_vz | exact absurd hij.symm hne_vz
      | exact absurd hij hne_wu | exact absurd hij.symm hne_wu
      | exact absurd hij hne_wz | exact absurd hij.symm hne_wz
      | exact absurd hij hne_uz | exact absurd hij.symm hne_uz
  have hfpath : ∀ i j : Fin 4, Q.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, SimpleGraph.irrefl]
    all_goals first
      | exact hvw | exact hvw.symm
      | exact hwu | exact hwu.symm
      | exact huz | exact huz.symm
      | exact u.2.2 | exact fun h => u.2.2 h.symm
      | exact z.2.2 | exact fun h => z.2.2 h.symm
      | exact hnwz | exact fun h => hnwz h.symm
  exact hnoP4 ⟨f, hfinj, hfpath, rfl⟩

/-- A claw-free graph containing an induced `P_10` has no vertex whose antineighborhood is
an independent set. -/
theorem clawFree_P10_no_indep_antineighborhood
    {W : Type*} {Q : SimpleGraph W}
    (hC : IsClawFree Q) (hP10 : HasInducedPathLen Q 10) (v : W) :
    ∃ x y : W, x ≠ v ∧ y ≠ v ∧ ¬ Q.Adj v x ∧ ¬ Q.Adj v y ∧ Q.Adj x y := by
  classical
  obtain ⟨f, hinj, hpath⟩ := hP10
  by_contra hind
  push Not at hind
  let D : Finset (Fin 10) := Finset.univ.filter (fun i : Fin 10 => f i = v ∨ Q.Adj v (f i))
  -- Lower bound: at least one vertex in each pair {2m, 2m+1} belongs to D, so |D| ≥ 5.
  have hD_ge5 : 5 ≤ D.card := by
    have hsurj : (Finset.univ : Finset (Fin 5)) ⊆ D.image (fun i : Fin 10 => (⟨i.val / 2, by omega⟩ : Fin 5)) := by
      intro m _
      let i0 : Fin 10 := ⟨2 * m.val, by omega⟩
      let i1 : Fin 10 := ⟨2 * m.val + 1, by omega⟩
      have hadj01 : Q.Adj (f i0) (f i1) := (hpath i0 i1).mpr (Or.inl rfl)
      by_cases h0 : i0 ∈ D
      · exact Finset.mem_image.mpr ⟨i0, h0, Fin.ext (by show (2 * m.val) / 2 = m.val; omega)⟩
      · have h1 : i1 ∈ D := by
          by_contra h1'
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h0 h1'
          exact hind (f i0) (f i1) h0.1 h1'.1 h0.2 h1'.2 hadj01
        exact Finset.mem_image.mpr ⟨i1, h1, Fin.ext (by show (2 * m.val + 1) / 2 = m.val; omega)⟩
    calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
      _ ≤ (D.image (fun i : Fin 10 => (⟨i.val / 2, by omega⟩ : Fin 5))).card :=
            Finset.card_le_card hsurj
      _ ≤ D.card := Finset.card_image_le
  -- Upper bound: |D| ≤ 4.
  by_cases hvP : ∃ j : Fin 10, f j = v
  · obtain ⟨j, hj⟩ := hvP
    have himg : D.image (fun i : Fin 10 => i.val + 1) ⊆ Finset.Icc j.val (j.val + 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_Icc]
      rcases hi with heq | hadj
      · have := congrArg Fin.val (hinj (heq.trans hj.symm)); omega
      · rw [← hj, hpath] at hadj; omega
    have hinj_m : Set.InjOn (fun i : Fin 10 => i.val + 1) (D : Set (Fin 10)) := by
      intro a _ b _ hab
      dsimp only at hab
      exact Fin.ext (by omega)
    have hD_le3 : D.card ≤ 3 := by
      calc D.card = (D.image (fun i : Fin 10 => i.val + 1)).card :=
            (Finset.card_image_of_injOn hinj_m).symm
        _ ≤ (Finset.Icc j.val (j.val + 2)).card := Finset.card_le_card himg
        _ = 3 := by rw [Nat.card_Icc]; omega
    omega
  · push Not at hvP
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    let i0 : Fin 10 := D.min' hDne
    have hi0D : i0 ∈ D := D.min'_mem hDne
    let D1 : Finset (Fin 10) := D.filter (fun i => i0.val + 2 ≤ i.val)
    have hD1_ge3 : 3 ≤ D1.card := by
      have hdrop : (D \ D1).card ≤ 2 := by
        have hsub : (D \ D1).image Fin.val ⊆ Finset.Icc i0.val (i0.val + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          have hiD : i ∈ D := (Finset.mem_sdiff.mp hi).1
          have hiD1 : i ∉ D1 := (Finset.mem_sdiff.mp hi).2
          have hge : i0.val ≤ i.val := D.min'_le i hiD
          have hlt : ¬ (i0.val + 2 ≤ i.val) := fun h => hiD1 (Finset.mem_filter.mpr ⟨hiD, h⟩)
          exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
        calc (D \ D1).card = ((D \ D1).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc i0.val (i0.val + 1)).card := Finset.card_le_card hsub
          _ = 2 := by rw [Nat.card_Icc]; omega
      have hD1_sub : D1 ⊆ D := Finset.filter_subset _ D
      have := Finset.card_sdiff_add_card_eq_card hD1_sub
      omega
    have hD1ne : D1.Nonempty := Finset.card_pos.mp (by omega)
    let i2 : Fin 10 := D1.min' hD1ne
    have hi2D1 : i2 ∈ D1 := D1.min'_mem hD1ne
    have hi2D : i2 ∈ D := (Finset.mem_filter.mp hi2D1).1
    have h02 : i0.val + 2 ≤ i2.val := (Finset.mem_filter.mp hi2D1).2
    let D2 : Finset (Fin 10) := D1.filter (fun i => i2.val + 2 ≤ i.val)
    have hD2_ge1 : 1 ≤ D2.card := by
      have hdrop : (D1 \ D2).card ≤ 2 := by
        have hsub : (D1 \ D2).image Fin.val ⊆ Finset.Icc i2.val (i2.val + 1) := by
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
          have hiD1 : i ∈ D1 := (Finset.mem_sdiff.mp hi).1
          have hiD2 : i ∉ D2 := (Finset.mem_sdiff.mp hi).2
          have hge : i2.val ≤ i.val := D1.min'_le i hiD1
          have hlt : ¬ (i2.val + 2 ≤ i.val) := fun h => hiD2 (Finset.mem_filter.mpr ⟨hiD1, h⟩)
          exact Finset.mem_Icc.mpr ⟨hge, by omega⟩
        calc (D1 \ D2).card = ((D1 \ D2).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc i2.val (i2.val + 1)).card := Finset.card_le_card hsub
          _ = 2 := by rw [Nat.card_Icc]; omega
      have hD2_sub : D2 ⊆ D1 := Finset.filter_subset _ D1
      have := Finset.card_sdiff_add_card_eq_card hD2_sub
      omega
    obtain ⟨i4, hi4D2⟩ := Finset.card_pos.mp (by omega : 0 < D2.card)
    have hi4D1 : i4 ∈ D1 := (Finset.mem_filter.mp hi4D2).1
    have hi4D : i4 ∈ D := (Finset.mem_filter.mp hi4D1).1
    have h24 : i2.val + 2 ≤ i4.val := (Finset.mem_filter.mp hi4D2).2
    have hv0 : Q.Adj v (f i0) := ((Finset.mem_filter.mp hi0D).2).resolve_left (hvP i0)
    have hv2 : Q.Adj v (f i2) := ((Finset.mem_filter.mp hi2D).2).resolve_left (hvP i2)
    have hv4 : Q.Adj v (f i4) := ((Finset.mem_filter.mp hi4D).2).resolve_left (hvP i4)
    exact hC v (f i0) (f i2) (f i4)
      (hinj.ne (fun h => by have := congrArg Fin.val h; omega))
      (hinj.ne (fun h => by have := congrArg Fin.val h; omega))
      (hinj.ne (fun h => by have := congrArg Fin.val h; omega))
      hv0 hv2 hv4
      (by rw [hpath]; omega) (by rw [hpath]; omega) (by rw [hpath]; omega)

/-- If the quotient of a modular partition is claw-free and every part is a clique, then `G`
itself is claw-free. -/
private lemma isClawFree_of_modularPartition_cliques {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (hQ : IsClawFree P.quotientGraph)
    (hcliques : ∀ i : Fin s, ∀ a ∈ P.part i, ∀ b ∈ P.part i, a ≠ b → G.Adj a b) :
    IsClawFree G := by
  intro c a b u hab hau hbu hca hcb hcu hnab hnau hnbu
  let ic := P.indexOf c
  let ia := P.indexOf a
  let ib := P.indexOf b
  let iu := P.indexOf u
  have hab_idx : ia ≠ ib := fun h => hnab (hcliques ia a (P.mem_part_indexOf a) b (h ▸ P.mem_part_indexOf b) hab)
  have hau_idx : ia ≠ iu := fun h => hnau (hcliques ia a (P.mem_part_indexOf a) u (h ▸ P.mem_part_indexOf u) hau)
  have hbu_idx : ib ≠ iu := fun h => hnbu (hcliques ib b (P.mem_part_indexOf b) u (h ▸ P.mem_part_indexOf u) hbu)
  have hca_idx : ic ≠ ia := by
    intro h
    have hcb' : P.quotientGraph.Adj ia ib :=
      (P.quotientGraph_adj_iff hab_idx (h ▸ P.mem_part_indexOf c) (P.mem_part_indexOf b)).mpr hcb
    exact hnab ((P.quotientGraph_adj_iff hab_idx (P.mem_part_indexOf a) (P.mem_part_indexOf b)).mp hcb')
  have hcb_idx : ic ≠ ib := by
    intro h
    have hca' : P.quotientGraph.Adj ib ia :=
      (P.quotientGraph_adj_iff hab_idx.symm (h ▸ P.mem_part_indexOf c) (P.mem_part_indexOf a)).mpr hca
    exact hnab ((P.quotientGraph_adj_iff hab_idx (P.mem_part_indexOf a) (P.mem_part_indexOf b)).mp hca'.symm)
  have hcu_idx : ic ≠ iu := by
    intro h
    have hca' : P.quotientGraph.Adj iu ia :=
      (P.quotientGraph_adj_iff hau_idx.symm (h ▸ P.mem_part_indexOf c) (P.mem_part_indexOf a)).mpr hca
    exact hnau ((P.quotientGraph_adj_iff hau_idx (P.mem_part_indexOf a) (P.mem_part_indexOf u)).mp hca'.symm)
  exact hQ ic ia ib iu hab_idx hau_idx hbu_idx
    ((P.quotientGraph_adj_iff hca_idx (P.mem_part_indexOf c) (P.mem_part_indexOf a)).mpr hca)
    ((P.quotientGraph_adj_iff hcb_idx (P.mem_part_indexOf c) (P.mem_part_indexOf b)).mpr hcb)
    ((P.quotientGraph_adj_iff hcu_idx (P.mem_part_indexOf c) (P.mem_part_indexOf u)).mpr hcu)
    (fun h => hnab ((P.quotientGraph_adj_iff hab_idx (P.mem_part_indexOf a) (P.mem_part_indexOf b)).mp h))
    (fun h => hnau ((P.quotientGraph_adj_iff hau_idx (P.mem_part_indexOf a) (P.mem_part_indexOf u)).mp h))
    (fun h => hnbu ((P.quotientGraph_adj_iff hbu_idx (P.mem_part_indexOf b) (P.mem_part_indexOf u)).mp h))

/-- Isomorphism `(G.induce C).induce S ≃g G.induce (S.image Subtype.val)`. -/
private def induceSubtypeIso [DecidableEq V] {G : SimpleGraph V} (C : Finset V)
    (S : Finset (C : Set V)) :
    (G.induce (C : Set V)).induce (S : Set (C : Set V)) ≃g
      G.induce ((S.image Subtype.val : Finset V) : Set V) where
  toFun x := ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp x.2))⟩
  invFun y :=
    have hyC : y.1 ∈ (C : Set V) := by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, _, hxy⟩
      exact hxy ▸ x.2
    ⟨⟨y.1, hyC⟩, by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨x, hx, hxy⟩
      have : (⟨y.1, hyC⟩ : (C : Set V)) = x := Subtype.ext hxy.symm
      exact Finset.mem_coe.mpr (this ▸ hx)⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Flattening a two-level modular partition preserves claw-free parts and `P_h`-free quotient
(`h ≥ 4`). -/
private lemma flatten_modularPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s h : ℕ} (hs : 1 ≤ s) (hh : 4 ≤ h)
    (P : ModularPartition G s)
    (hQ : ¬ HasInducedPathLen P.quotientGraph h)
    (hSub : ∀ i : Fin s, ∃ s_i : ℕ, 1 ≤ s_i ∧
      ∃ Pi : ModularPartition (G.induce (P.part i : Set V)) s_i,
        (∀ j : Fin s_i, IsClawFree ((G.induce (P.part i : Set V)).induce (Pi.part j : Set _))) ∧
        ¬ HasInducedPathLen Pi.quotientGraph h) :
    ∃ s' : ℕ, 1 ≤ s' ∧ ∃ P' : ModularPartition G s',
      (∀ k : Fin s', IsClawFree (G.induce (P'.part k : Set V))) ∧
      ¬ HasInducedPathLen P'.quotientGraph h := by
  classical
  let s_i : Fin s → ℕ := fun i => Classical.choose (hSub i)
  have hs_i : ∀ i, 1 ≤ s_i i := fun i => (Classical.choose_spec (hSub i)).1
  let Pi : (i : Fin s) → ModularPartition (G.induce (P.part i : Set V)) (s_i i) :=
    fun i => Classical.choose (Classical.choose_spec (hSub i)).2
  have hPi_claw : ∀ i j, IsClawFree ((G.induce (P.part i : Set V)).induce ((Pi i).part j : Set _)) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hSub i)).2).1
  have hPi_Ph : ∀ i, ¬ HasInducedPathLen (Pi i).quotientGraph h :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hSub i)).2).2
  let Idx := (i : Fin s) × Fin (s_i i)
  let s' := Fintype.card Idx
  let e : Fin s' ≃ Idx := (Fintype.equivFin Idx).symm
  have hs'_pos : 1 ≤ s' := by
    have : Nonempty Idx := ⟨⟨⟨0, by omega⟩, ⟨0, by have := hs_i ⟨0, by omega⟩; omega⟩⟩⟩
    exact Fintype.card_pos
  let part' : Fin s' → Finset V := fun k => ((Pi (e k).1).part (e k).2).image Subtype.val
  have hpart'_sub : ∀ k : Fin s', part' k ⊆ P.part (e k).1 := by
    intro k v hv
    rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
    exact Finset.mem_coe.mp x.2
  have hpart'_ne : ∀ k : Fin s', (part' k).Nonempty :=
    fun k => ((Pi (e k).1).nonempty (e k).2).image Subtype.val
  have hpart'_disj : ∀ k₁ k₂ : Fin s', k₁ ≠ k₂ → Disjoint (part' k₁) (part' k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    by_cases h1 : (e k₁).1 = (e k₂).1
    · rcases Finset.mem_image.mp hv₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨x₂, hx₂, hx21⟩
      have hne2 : (e k₁).2 ≠ (h1 ▸ (e k₂).2) := by
        intro heq
        apply hne
        apply e.injective
        exact Sigma.ext h1 (by simp [heq])
      have hcast : ∀ (i₁ i₂ : Fin s) (h : i₁ = i₂) (j₁ : Fin (s_i i₁)) (j₂ : Fin (s_i i₂))
          (x₁ : (P.part i₁ : Set V)) (x₂ : (P.part i₂ : Set V)),
          (⟨i₁, j₁⟩ : Idx) ≠ ⟨i₂, j₂⟩ → x₁ ∈ (Pi i₁).part j₁ → x₂ ∈ (Pi i₂).part j₂ →
          x₁.1 = x₂.1 → False := by
        intro i₁ i₂ h
        subst h
        intro j₁ j₂ x₁ x₂ hne' hx₁' hx₂' hval
        have hj : j₁ ≠ j₂ := fun h => hne' (by rw [h])
        have hx : x₁ = x₂ := Subtype.ext hval
        exact Finset.disjoint_left.mp ((Pi i₁).disjoint j₁ j₂ hj) hx₁' (hx ▸ hx₂')
      exact hcast (e k₁).1 (e k₂).1 h1 (e k₁).2 (e k₂).2 x₁ x₂
        (fun h => hne (e.injective h)) hx₁ hx₂ hx21.symm
    · exact Finset.disjoint_left.mp (P.disjoint _ _ h1) (hpart'_sub k₁ hv₁) (hpart'_sub k₂ hv₂)
  have hpart'_cov : ∀ v : V, ∃ k : Fin s', v ∈ part' k := by
    intro v
    let i := P.indexOf v
    have hv : v ∈ P.part i := P.mem_part_indexOf v
    obtain ⟨j, hj⟩ := (Pi i).cover ⟨v, Finset.mem_coe.mpr hv⟩
    refine ⟨e.symm ⟨i, j⟩, ?_⟩
    change v ∈ ((Pi (e (e.symm ⟨i, j⟩)).1).part (e (e.symm ⟨i, j⟩)).2).image Subtype.val
    rw [e.apply_symm_apply]
    exact Finset.mem_image.mpr ⟨⟨v, Finset.mem_coe.mpr hv⟩, hj, rfl⟩
  have hpart'_mod : ∀ k : Fin s', IsModule G (part' k) := by
    intro k
    refine ⟨hpart'_ne k, ?_⟩
    intro x hxk
    by_cases hxP : x ∈ P.part (e k).1
    · have hx_not : (⟨x, Finset.mem_coe.mpr hxP⟩ : (P.part (e k).1 : Set V)) ∉
          (Pi (e k).1).part (e k).2 := by
        intro hmem
        exact hxk (Finset.mem_image.mpr ⟨⟨x, Finset.mem_coe.mpr hxP⟩, hmem, rfl⟩)
      rcases ((Pi (e k).1).isModule (e k).2).2 ⟨x, Finset.mem_coe.mpr hxP⟩ hx_not with hall | hnone
      · left
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
        exact hall y hy
      · right
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
        exact hnone y hy
    · rcases (P.isModule (e k).1).2 x hxP with hall | hnone
      · left; exact fun m hm => hall m (hpart'_sub k hm)
      · right; exact fun m hm => hnone m (hpart'_sub k hm)
  let P' : ModularPartition G s' :=
    { part := part', nonempty := hpart'_ne, disjoint := hpart'_disj,
      cover := hpart'_cov, isModule := hpart'_mod }
  refine ⟨s', hs'_pos, P', ?_, ?_⟩
  · intro k
    exact (hPi_claw (e k).1 (e k).2).of_iso (induceSubtypeIso (P.part (e k).1) ((Pi (e k).1).part (e k).2)).symm
  · -- Prove P'.quotientGraph is P_h-free using modular_partition_not_hasInducedPathLen on fibers over Fin s.
    let QPart : ModularPartition P'.quotientGraph s :=
      { part := fun i => Finset.univ.filter (fun k : Fin s' => (e k).1 = i)
        nonempty := fun i => ⟨e.symm ⟨i, ⟨0, by have := hs_i i; omega⟩⟩, by simp⟩
        disjoint := fun i₁ i₂ hne => by
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          exact hne (hk₁.symm.trans hk₂)
        cover := fun k => ⟨(e k).1, by simp⟩
        isModule := fun i => by
          refine ⟨⟨e.symm ⟨i, ⟨0, by have := hs_i i; omega⟩⟩, by simp⟩, ?_⟩
          intro k hk
          have hki : (e k).1 ≠ i := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact hk
          by_cases hadjQ : P.quotientGraph.Adj (e k).1 i
          · left
            intro m hm
            have hmi : (e m).1 = i := (Finset.mem_filter.mp hm).2
            have hkm : k ≠ m := fun h => hki (h ▸ hmi)
            obtain ⟨u, hu⟩ := hpart'_ne k
            obtain ⟨v, hv⟩ := hpart'_ne m
            exact (P'.quotientGraph_adj_iff hkm hu hv).mpr
              ((P.quotientGraph_adj_iff hki (hpart'_sub k hu) (hmi ▸ hpart'_sub m hv)).mp hadjQ)
          · right
            intro m hm hAdj
            have hmi : (e m).1 = i := (Finset.mem_filter.mp hm).2
            have hkm : k ≠ m := fun h => hki (h ▸ hmi)
            obtain ⟨u, hu⟩ := hpart'_ne k
            obtain ⟨v, hv⟩ := hpart'_ne m
            have hG := (P'.quotientGraph_adj_iff hkm hu hv).mp hAdj
            exact hadjQ ((P.quotientGraph_adj_iff hki (hpart'_sub k hu) (hmi ▸ hpart'_sub m hv)).mpr hG) }
    have hQPart_iso : QPart.quotientGraph ≃g P.quotientGraph :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_rel_iff' := by
          intro i₁ i₂
          by_cases h12 : i₁ = i₂
          · subst h12; simp [SimpleGraph.irrefl]
          · obtain ⟨k₁, hk₁⟩ := QPart.nonempty i₁
            obtain ⟨k₂, hk₂⟩ := QPart.nonempty i₂
            have he₁ : (e k₁).1 = i₁ := (Finset.mem_filter.mp hk₁).2
            have he₂ : (e k₂).1 = i₂ := (Finset.mem_filter.mp hk₂).2
            have hk12 : k₁ ≠ k₂ := fun h => h12 (he₁.symm.trans (h ▸ he₂))
            obtain ⟨u, hu⟩ := hpart'_ne k₁
            obtain ⟨v, hv⟩ := hpart'_ne k₂
            change P.quotientGraph.Adj i₁ i₂ ↔ QPart.quotientGraph.Adj i₁ i₂
            rw [QPart.quotientGraph_adj_iff h12 hk₁ hk₂,
              P'.quotientGraph_adj_iff hk12 hu hv,
              P.quotientGraph_adj_iff h12 (he₁ ▸ hpart'_sub k₁ hu) (he₂ ▸ hpart'_sub k₂ hv)] }
    have hQPart_Ph : ¬ HasInducedPathLen QPart.quotientGraph h :=
      fun hP => hQ (hP.of_iso hQPart_iso.symm)
    have hFiber_Ph : ∀ i : Fin s,
        ¬ HasInducedPathLen (P'.quotientGraph.induce (QPart.part i : Set (Fin s'))) h := by
      intro i hP
      let ei : (Pi i).quotientGraph ≃g P'.quotientGraph.induce (QPart.part i : Set (Fin s')) :=
        { toFun := fun j => ⟨e.symm ⟨i, j⟩, by simp [QPart]⟩
          invFun := fun x =>
            have hx : (e x.1).1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
            hx ▸ (e x.1).2
          left_inv := fun j => by
            dsimp only
            have hsig : (⟨i, (by simp : (e (e.symm ⟨i, j⟩)).1 = i) ▸ (e (e.symm ⟨i, j⟩)).2⟩ : Idx) =
                ⟨i, j⟩ := by
              calc (⟨i, _⟩ : Idx) = e (e.symm ⟨i, j⟩) := Sigma.ext (by simp) (by simp)
                _ = ⟨i, j⟩ := e.apply_symm_apply _
            injection hsig
          right_inv := fun x => by
            ext
            have hx : (e x.1).1 = i := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
            have hsig : (⟨i, hx ▸ (e x.1).2⟩ : Idx) = e x.1 := Sigma.ext hx.symm (by simp)
            simp [hsig]
          map_rel_iff' := by
            intro j₁ j₂
            by_cases hj : j₁ = j₂
            · subst hj; simp [SimpleGraph.irrefl]
            · have hk_ne : e.symm ⟨i, j₁⟩ ≠ e.symm ⟨i, j₂⟩ :=
                e.symm.injective.ne (fun h => hj (by injection h))
              obtain ⟨u, hu⟩ := (Pi i).nonempty j₁
              obtain ⟨v, hv⟩ := (Pi i).nonempty j₂
              have hu' : u.1 ∈ P'.part (e.symm ⟨i, j₁⟩) := by
                change u.1 ∈ ((Pi (e (e.symm ⟨i, j₁⟩)).1).part (e (e.symm ⟨i, j₁⟩)).2).image Subtype.val
                rw [e.apply_symm_apply]
                exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
              have hv' : v.1 ∈ P'.part (e.symm ⟨i, j₂⟩) := by
                change v.1 ∈ ((Pi (e (e.symm ⟨i, j₂⟩)).1).part (e (e.symm ⟨i, j₂⟩)).2).image Subtype.val
                rw [e.apply_symm_apply]
                exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
              change P'.quotientGraph.Adj (e.symm ⟨i, j₁⟩) (e.symm ⟨i, j₂⟩) ↔
                (Pi i).quotientGraph.Adj j₁ j₂
              rw [P'.quotientGraph_adj_iff hk_ne hu' hv', (Pi i).quotientGraph_adj_iff hj hu hv]
              exact Iff.rfl }
      exact hPi_Ph i (hP.of_iso ei)
    exact modular_partition_not_hasInducedPathLen hh QPart hQPart_Ph hFiber_Ph

/-- A disconnected graph on `≥ 2` vertices has a proper modular partition with edgeless quotient. -/
private lemma modularPartition_of_disconnected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hdisc : ¬ G.Connected) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ P : ModularPartition G s,
      (∀ i : Fin s, (P.part i).card < Fintype.card V) ∧
      ∀ i j : Fin s, ¬ P.quotientGraph.Adj i j := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hfin : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk (fun c => c.exists_rep)
  let _instFin : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let s := Fintype.card G.ConnectedComponent
  let e : Fin s ≃ G.ConnectedComponent := (Fintype.equivFin G.ConnectedComponent).symm
  have hs_ge2 : 2 ≤ s := by
    by_contra hlt
    apply hdisc
    refine ⟨fun u v => ?_⟩
    have hle1 : Fintype.card G.ConnectedComponent ≤ 1 := by omega
    have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
      Fintype.card_le_one_iff.mp hle1 _ _
    exact SimpleGraph.ConnectedComponent.exact heq
  let part : Fin s → Finset V := fun i => Finset.univ.filter (fun v => G.connectedComponentMk v = e i)
  have hne : ∀ i : Fin s, (part i).Nonempty := by
    intro i
    obtain ⟨v, hv⟩ := (e i).exists_rep
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  have hdisj : ∀ i j : Fin s, i ≠ j → Disjoint (part i) (part j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
    exact hij (e.injective (hvi.symm.trans hvj))
  have hcov : ∀ v : V, ∃ i : Fin s, v ∈ part i := by
    intro v
    exact ⟨e.symm (G.connectedComponentMk v), by simp [part]⟩
  have hno_cross : ∀ i : Fin s, ∀ x : V, x ∉ part i → ∀ m ∈ part i, ¬ G.Adj x m := by
    intro i x hx m hm hxm
    simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hx hm
    apply hx
    exact (SimpleGraph.ConnectedComponent.sound hxm.reachable).trans hm
  let P : ModularPartition G s :=
    { part := part, nonempty := hne, disjoint := hdisj, cover := hcov
      isModule := fun i => ⟨hne i, fun x hx => Or.inr (hno_cross i x hx)⟩ }
  refine ⟨s, hs_ge2, P, ?_, ?_⟩
  · intro i
    have hj_ne : (⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) ≠ i := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      by_cases hlast : i.val + 1 < s
      · rw [Nat.mod_eq_of_lt hlast] at this; omega
      · have h1 : i.val + 1 = s := by omega
        rw [h1, Nat.mod_self] at this; omega
    obtain ⟨w, hw⟩ := hne ⟨(i.val + 1) % s, Nat.mod_lt _ (by omega)⟩
    have hw_not : w ∉ part i := Finset.disjoint_right.mp (hdisj i _ hj_ne.symm) hw
    calc (part i).card < (insert w (part i)).card := by rw [Finset.card_insert_of_notMem hw_not]; omega
      _ ≤ Fintype.card V := Finset.card_le_univ _
  · intro i j ⟨hij, u, hu, v, hv, huv⟩
    have hu_not : u ∉ part j := Finset.disjoint_left.mp (hdisj i j hij) hu
    exact hno_cross j u hu_not v hv huv

/-- A graph whose complement is disconnected on `≥ 2` vertices has a proper modular partition
with complete quotient. -/
private lemma modularPartition_of_codisconnected [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V) (hcodisc : ¬ Gᶜ.Connected) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ P : ModularPartition G s,
      (∀ i : Fin s, (P.part i).card < Fintype.card V) ∧
      ∀ i j : Fin s, i ≠ j → P.quotientGraph.Adj i j := by
  obtain ⟨s, hs, Pc, hlt, hno_adj⟩ := modularPartition_of_disconnected hcard hcodisc
  have hcomp_cross : ∀ i j : Fin s, i ≠ j → ∀ u ∈ Pc.part i, ∀ v ∈ Pc.part j, G.Adj u v := by
    intro i j hij u hu v hv
    have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp (Pc.disjoint i j hij) hu (h ▸ hv)
    have hn_compl : ¬ Gᶜ.Adj u v := fun hadj => hno_adj i j ⟨hij, u, hu, v, hv, hadj⟩
    by_contra hnG
    exact hn_compl ⟨huv_ne, hnG⟩
  let P : ModularPartition G s :=
    { part := Pc.part, nonempty := Pc.nonempty, disjoint := Pc.disjoint, cover := Pc.cover
      isModule := fun i => ⟨Pc.nonempty i, fun x hx => by
        left
        intro m hm
        have hxi : Pc.indexOf x ≠ i := fun h => hx (h ▸ Pc.mem_part_indexOf x)
        exact hcomp_cross (Pc.indexOf x) i hxi x (Pc.mem_part_indexOf x) m hm⟩ }
  refine ⟨s, hs, P, hlt, ?_⟩
  intro i j hij
  obtain ⟨u, hu⟩ := P.nonempty i
  obtain ⟨v, hv⟩ := P.nonempty j
  exact ⟨hij, u, hu, v, hv, hcomp_cross i j hij u hu v hv⟩

/-- Union of two intersecting modules is a module. -/
private lemma isModule_union_of_inter {G : SimpleGraph V} [DecidableEq V]
    {M₁ M₂ : Finset V} (h₁ : IsModule G M₁) (h₂ : IsModule G M₂)
    (hinter : (M₁ ∩ M₂).Nonempty) : IsModule G (M₁ ∪ M₂) := by
  obtain ⟨c, hc⟩ := hinter
  have hc₁ : c ∈ M₁ := (Finset.mem_inter.mp hc).1
  have hc₂ : c ∈ M₂ := (Finset.mem_inter.mp hc).2
  refine ⟨⟨c, Finset.mem_union_left _ hc₁⟩, ?_⟩
  intro x hx
  have hx₁ : x ∉ M₁ := fun h => hx (Finset.mem_union_left _ h)
  have hx₂ : x ∉ M₂ := fun h => hx (Finset.mem_union_right _ h)
  by_cases hxc : G.Adj x c
  · left
    intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · rcases h₁.2 x hx₁ with hall | hnone
      · exact hall m hm₁
      · exact absurd hxc (hnone c hc₁)
    · rcases h₂.2 x hx₂ with hall | hnone
      · exact hall m hm₂
      · exact absurd hxc (hnone c hc₂)
  · right
    intro m hm
    rcases Finset.mem_union.mp hm with hm₁ | hm₂
    · rcases h₁.2 x hx₁ with hall | hnone
      · exact absurd (hall c hc₁) hxc
      · exact hnone m hm₁
    · rcases h₂.2 x hx₂ with hall | hnone
      · exact absurd (hall c hc₂) hxc
      · exact hnone m hm₂

/-- In a graph where both `G` and `Gᶜ` are connected, two intersecting proper modules cannot
cover `Finset.univ`. -/
private lemma proper_modules_union_ne_univ [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcoconn : Gᶜ.Connected)
    {M₁ M₂ : Finset V} (h₁ : IsModule G M₁) (h₂ : IsModule G M₂)
    (hp₁ : M₁ ≠ Finset.univ) (hp₂ : M₂ ≠ Finset.univ)
    (hinter : (M₁ ∩ M₂).Nonempty) : M₁ ∪ M₂ ≠ Finset.univ := by
  intro huniv
  obtain ⟨c, hc⟩ := hinter
  have hc₁ : c ∈ M₁ := (Finset.mem_inter.mp hc).1
  have hc₂ : c ∈ M₂ := (Finset.mem_inter.mp hc).2
  -- A = M₁ \ M₂ and B = M₂ \ M₁ are nonempty.
  have hAne : (M₁ \ M₂).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hp₂ (by rw [← huniv]; exact (Finset.union_eq_right.mpr hemp).symm)
  have hBne : (M₂ \ M₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hp₁ (by rw [← huniv]; exact (Finset.union_eq_left.mpr hemp).symm)
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have ha₀₁ : a₀ ∈ M₁ := (Finset.mem_sdiff.mp ha₀).1
  have ha₀₂ : a₀ ∉ M₂ := (Finset.mem_sdiff.mp ha₀).2
  have hb₀₂ : b₀ ∈ M₂ := (Finset.mem_sdiff.mp hb₀).1
  have hb₀₁ : b₀ ∉ M₁ := (Finset.mem_sdiff.mp hb₀).2
  -- Every a ∈ M₁ \ M₂ has the exact same adjacency to every y ∈ M₂ as a₀ does to b₀.
  have hsame : ∀ a ∈ M₁ \ M₂, ∀ y ∈ M₂, G.Adj a y ↔ G.Adj a₀ b₀ := by
    intro a ha y hy
    have ha₁ : a ∈ M₁ := (Finset.mem_sdiff.mp ha).1
    have ha₂ : a ∉ M₂ := (Finset.mem_sdiff.mp ha).2
    have h1 : G.Adj a y ↔ G.Adj a b₀ := by
      rcases h₂.2 a ha₂ with hall | hnone
      · exact iff_of_true (hall y hy) (hall b₀ hb₀₂)
      · exact iff_of_false (hnone y hy) (hnone b₀ hb₀₂)
    have h2 : G.Adj a b₀ ↔ G.Adj a₀ b₀ := by
      rcases h₁.2 b₀ hb₀₁ with hall | hnone
      · exact iff_of_true (hall a ha₁).symm (hall a₀ ha₀₁).symm
      · exact iff_of_false (fun h => hnone a ha₁ h.symm) (fun h => hnone a₀ ha₀₁ h.symm)
    exact h1.trans h2
  -- Since M₁ ∪ M₂ = univ, M₂ = (M₁ \ M₂)ᶜ, so M₁ \ M₂ is either complete or anti-complete to its complement.
  by_cases hadj : G.Adj a₀ b₀
  · -- Complete to complement => Gᶜ is disconnected between a₀ and b₀.
    obtain ⟨w⟩ := hcoconn.preconnected a₀ b₀
    obtain ⟨x, y, _, _, hxy, hxM, hnyM⟩ :=
      walk_exists_edge_transition (fun v => v ∈ M₁ \ M₂) w ha₀ (by simp [hb₀₁])
    have hyM₂ : y ∈ M₂ := by
      have hyU : y ∈ M₁ ∪ M₂ := huniv ▸ Finset.mem_univ y
      rcases Finset.mem_union.mp hyU with hy₁ | hy₂
      · exfalso; exact hnyM (Finset.mem_sdiff.mpr ⟨hy₁, fun h => by
          have := (hsame x hxM y h).mpr hadj; exact hxy.2 this⟩)
      · exact hy₂
    exact hxy.2 ((hsame x hxM y hyM₂).mpr hadj)
  · -- Anti-complete to complement => G is disconnected between a₀ and b₀.
    obtain ⟨w⟩ := hconn.preconnected a₀ b₀
    obtain ⟨x, y, _, _, hxy, hxM, hnyM⟩ :=
      walk_exists_edge_transition (fun v => v ∈ M₁ \ M₂) w ha₀ (by simp [hb₀₁])
    have hyM₂ : y ∈ M₂ := by
      have hyU : y ∈ M₁ ∪ M₂ := huniv ▸ Finset.mem_univ y
      rcases Finset.mem_union.mp hyU with hy₁ | hy₂
      · exfalso
        by_cases hy₂' : y ∈ M₂
        · exact hadj ((hsame x hxM y hy₂').mp hxy)
        · exact hnyM (Finset.mem_sdiff.mpr ⟨hy₁, hy₂'⟩)
      · exact hy₂
    exact hadj ((hsame x hxM y hyM₂).mp hxy)

/-- Gallai's prime quotient theorem: when both `G` and `Gᶜ` are connected on `≥ 2` vertices,
the maximal proper modules form a proper modular partition whose quotient is prime. -/
private lemma modularPartition_of_conn_coconn [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 2 ≤ Fintype.card V)
    (hconn : G.Connected) (hcoconn : Gᶜ.Connected) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ P : ModularPartition G s,
      (∀ i : Fin s, (P.part i).card < Fintype.card V) ∧
      IsPrimeGraph P.quotientGraph := by
  classical
  let PropMods : Finset (Finset V) :=
    Finset.univ.filter (fun M : Finset V => IsModule G M ∧ M ≠ Finset.univ)
  let MaxMods : Finset (Finset V) :=
    PropMods.filter (fun M => ∀ M' ∈ PropMods, M ⊆ M' → M' = M)
  have hsingle_prop : ∀ v : V, ({v} : Finset V) ∈ PropMods := by
    intro v
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · refine ⟨Finset.singleton_nonempty v, ?_⟩
      intro x _
      by_cases hxv : G.Adj x v
      · left; intro m hm; rw [Finset.mem_singleton.mp hm]; exact hxv
      · right; intro m hm; rw [Finset.mem_singleton.mp hm]; exact hxv
    · intro huniv
      have : ({v} : Finset V).card = Fintype.card V := by rw [huniv, Finset.card_univ]
      rw [Finset.card_singleton] at this
      omega
  have hcov_max : ∀ v : V, ∃ M ∈ MaxMods, v ∈ M := by
    intro v
    let Cand := PropMods.filter (fun M => v ∈ M)
    have hCand_ne : Cand.Nonempty :=
      ⟨{v}, Finset.mem_filter.mpr ⟨hsingle_prop v, Finset.mem_singleton_self v⟩⟩
    obtain ⟨M, hMC, hMmax⟩ := Finset.exists_max_image Cand Finset.card hCand_ne
    have hMP : M ∈ PropMods := (Finset.mem_filter.mp hMC).1
    have hvM : v ∈ M := (Finset.mem_filter.mp hMC).2
    refine ⟨M, Finset.mem_filter.mpr ⟨hMP, ?_⟩, hvM⟩
    intro M' hM'P hsub
    have hM'C : M' ∈ Cand := Finset.mem_filter.mpr ⟨hM'P, hsub hvM⟩
    have hle : M'.card ≤ M.card := hMmax M' hM'C
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm
  have hdisj_max : ∀ M₁ ∈ MaxMods, ∀ M₂ ∈ MaxMods, M₁ ≠ M₂ → Disjoint M₁ M₂ := by
    intro M₁ h₁ M₂ h₂ hne
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have hP₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
    have hP₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    have hinter : (M₁ ∩ M₂).Nonempty := ⟨c, Finset.mem_inter.mpr ⟨hc₁, hc₂⟩⟩
    have hu_mod : IsModule G (M₁ ∪ M₂) := isModule_union_of_inter hP₁.1 hP₂.1 hinter
    have hu_prop : M₁ ∪ M₂ ≠ Finset.univ :=
      proper_modules_union_ne_univ hconn hcoconn hP₁.1 hP₂.1 hP₁.2 hP₂.2 hinter
    have hu_mem : M₁ ∪ M₂ ∈ PropMods := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mod, hu_prop⟩
    have heq₁ : M₁ ∪ M₂ = M₁ := (Finset.mem_filter.mp h₁).2 (M₁ ∪ M₂) hu_mem Finset.subset_union_left
    have heq₂ : M₁ ∪ M₂ = M₂ := (Finset.mem_filter.mp h₂).2 (M₁ ∪ M₂) hu_mem Finset.subset_union_right
    exact hne (heq₁.symm.trans heq₂)
  let s := MaxMods.card
  let e : Fin s ≃ MaxMods := (Fintype.equivFinOfCardEq (Fintype.card_coe MaxMods)).symm
  have hs_ge2 : 2 ≤ s := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨M₀, hM₀, _⟩ := hcov_max v₀
    have hM₀_ne_univ : M₀ ≠ Finset.univ := (Finset.mem_filter.mp (Finset.mem_filter.mp hM₀).1).2.2
    have hex_out : ∃ v₁ : V, v₁ ∉ M₀ := by
      by_contra hall
      push Not at hall
      apply hM₀_ne_univ
      ext x; simp [hall x]
    obtain ⟨v₁, hv₁⟩ := hex_out
    obtain ⟨M₁, hM₁, hv₁M₁⟩ := hcov_max v₁
    have hne : M₀ ≠ M₁ := fun h => hv₁ (h ▸ hv₁M₁)
    have hsub : ({M₀, M₁} : Finset (Finset V)) ⊆ MaxMods := by
      intro M hM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl <;> assumption
    calc 2 = ({M₀, M₁} : Finset (Finset V)).card := (Finset.card_pair hne).symm
      _ ≤ MaxMods.card := Finset.card_le_card hsub
  let P : ModularPartition G s :=
    { part := fun i => (e i).1
      nonempty := fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).2.1.1
      disjoint := fun i j hij => hdisj_max (e i).1 (e i).2 (e j).1 (e j).2
        (fun h => hij (e.injective (Subtype.ext h)))
      cover := fun v => by
        obtain ⟨M, hM, hvM⟩ := hcov_max v
        exact ⟨e.symm ⟨M, hM⟩, by simpa using hvM⟩
      isModule := fun i => (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).2.1 }
  refine ⟨s, hs_ge2, P, ?_, ?_⟩
  · intro i
    have hne : P.part i ≠ Finset.univ := (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).2.2
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  · -- Prove IsPrimeGraph P.quotientGraph.
    intro S hS
    by_cases hSuniv : S = Finset.univ
    · exact Or.inr hSuniv
    · left
      let MS : Finset V := S.biUnion P.part
      obtain ⟨i₀, hi₀S⟩ := hS.1
      have hMS_mod : IsModule G MS := by
        refine ⟨(P.nonempty i₀).mono (Finset.subset_biUnion_of_mem P.part hi₀S), ?_⟩
        intro x hxMS
        let j := P.indexOf x
        have hjS : j ∉ S := fun hj =>
          hxMS (Finset.mem_biUnion.mpr ⟨j, hj, P.mem_part_indexOf x⟩)
        rcases hS.2 j hjS with hall | hnone
        · left
          intro m hm
          rcases Finset.mem_biUnion.mp hm with ⟨i, hiS, hmi⟩
          have hji : j ≠ i := fun h => hjS (h ▸ hiS)
          exact (P.quotientGraph_adj_iff hji (P.mem_part_indexOf x) hmi).mp (hall i hiS)
        · right
          intro m hm hxm
          rcases Finset.mem_biUnion.mp hm with ⟨i, hiS, hmi⟩
          have hji : j ≠ i := fun h => hjS (h ▸ hiS)
          exact hnone i hiS ((P.quotientGraph_adj_iff hji (P.mem_part_indexOf x) hmi).mpr hxm)
      have hMS_prop : MS ≠ Finset.univ := by
        have hex_out : ∃ j : Fin s, j ∉ S := by
          by_contra hall
          push Not at hall
          apply hSuniv
          ext j; simp [hall j]
        obtain ⟨j, hjS⟩ := hex_out
        obtain ⟨w, hw⟩ := P.nonempty j
        intro huniv
        have hwMS : w ∈ MS := huniv ▸ Finset.mem_univ w
        rcases Finset.mem_biUnion.mp hwMS with ⟨i, hiS, hwi⟩
        have hij : i ≠ j := fun h => hjS (h ▸ hiS)
        exact Finset.disjoint_left.mp (P.disjoint i j hij) hwi hw
      have hMS_mem : MS ∈ PropMods := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMS_mod, hMS_prop⟩
      have hsub : P.part i₀ ⊆ MS := Finset.subset_biUnion_of_mem P.part hi₀S
      have heq : MS = P.part i₀ := (Finset.mem_filter.mp (e i₀).2).2 MS hMS_mem hsub
      have hS_eq : S = {i₀} := by
        ext i
        simp only [Finset.mem_singleton]
        constructor
        · intro hiS
          by_contra hne
          obtain ⟨w, hw⟩ := P.nonempty i
          have hwMS : w ∈ MS := Finset.mem_biUnion.mpr ⟨i, hiS, hw⟩
          rw [heq] at hwMS
          exact Finset.disjoint_left.mp (P.disjoint i i₀ hne) hw hwMS
        · rintro rfl; exact hi₀S
      rw [hS_eq, Finset.card_singleton]

/-- **Part 2 Main Theorem (Two-Layer Modular Decomposition):** for any `h ≥ 10`, if `G` is
fork-free on a nonempty finite vertex set and every prime induced subgraph of `G` is claw-free
or `P_h`-free, then `G` admits a modular partition into `s ≥ 1` claw-free modules with a
`P_h`-free quotient graph. -/
theorem forkFree_twoLayer_modular_partition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {h : ℕ} (hh : 10 ≤ h)
    (hcard : 1 ≤ Fintype.card V)
    (hF : IsForkFree G)
    (hPrimeDich : ∀ S : Finset V, IsPrimeGraph (G.induce (S : Set V)) →
      IsClawFree (G.induce (S : Set V)) ∨ ¬ HasInducedPathLen (G.induce (S : Set V)) h) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ P : ModularPartition G s,
      (∀ i : Fin s, IsClawFree (G.induce (P.part i : Set V))) ∧
      ¬ HasInducedPathLen P.quotientGraph h := by
  classical
  -- Strong induction on n = Fintype.card V.
  suffices key : ∀ n : ℕ, 1 ≤ n →
      ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
        Fintype.card W = n → IsForkFree H →
        (∀ S : Finset W, IsPrimeGraph (H.induce (S : Set W)) →
          IsClawFree (H.induce (S : Set W)) ∨ ¬ HasInducedPathLen (H.induce (S : Set W)) h) →
        ∃ s : ℕ, 1 ≤ s ∧ ∃ P : ModularPartition H s,
          (∀ i : Fin s, IsClawFree (H.induce (P.part i : Set W))) ∧
          ¬ HasInducedPathLen P.quotientGraph h from
    key (Fintype.card V) hcard V G rfl hF hPrimeDich
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn W _ _ H hWcard hHF hHDich
    -- Case 1: H is already claw-free -> 1-part partition {univ}.
    by_cases hC : IsClawFree H
    · let P1 : ModularPartition H 1 :=
        { part := fun _ => Finset.univ
          nonempty := fun _ => Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
          disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
          cover := fun v => ⟨0, Finset.mem_univ v⟩
          isModule := fun _ => ⟨Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega)),
            fun x hx => absurd (Finset.mem_univ x) hx⟩ }
      refine ⟨1, le_refl 1, P1, fun _ => hC.induce _, ?_⟩
      rintro ⟨f, hinj, _⟩
      have hle : h ≤ 1 := by
        calc h = Fintype.card (Fin h) := (Fintype.card_fin h).symm
          _ ≤ Fintype.card (Fin 1) := Fintype.card_le_of_injective f hinj
          _ = 1 := Fintype.card_fin 1
      omega
    -- Since H is not claw-free, |W| ≥ 2 (in fact ≥ 4).
    have hW_ge2 : 2 ≤ Fintype.card W := by
      by_contra hlt
      apply hC
      intro c a b u hab _ _ _ _ _ _ _ _
      have hle1 : Fintype.card W ≤ 1 := by omega
      exact hab (Fintype.card_le_one_iff.mp hle1 a b)
    -- Helper to apply IH to any proper subset C ⊂ W.
    have hIH_sub : ∀ (C : Finset W), C.Nonempty → C.card < Fintype.card W →
        ∃ s_c : ℕ, 1 ≤ s_c ∧ ∃ Pc : ModularPartition (H.induce (C : Set W)) s_c,
          (∀ j : Fin s_c, IsClawFree ((H.induce (C : Set W)).induce (Pc.part j : Set _))) ∧
          ¬ HasInducedPathLen Pc.quotientGraph h := by
      intro C hCne hClt
      have hCcard : Fintype.card (C : Set W) = C.card := Fintype.card_coe C
      have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hCne
      apply ih C.card (by omega) hCpos (C : Set W) (H.induce (C : Set W)) hCcard (hHF.induce _)
      intro S hSprime
      let iso := induceSubtypeIso (G := H) C S
      have hImgPrime : IsPrimeGraph (H.induce ((S.image Subtype.val : Finset W) : Set W)) :=
        hSprime.of_iso iso.symm
      rcases hHDich (S.image Subtype.val) hImgPrime with hCl | hNP
      · exact Or.inl (hCl.of_iso iso)
      · exact Or.inr (fun hP => hNP (hP.of_iso iso.symm))
    -- Case 2: H is disconnected -> flatten IH on connected components.
    by_cases hconn : H.Connected
    · -- Case 3: Hᶜ is disconnected -> flatten IH on co-components.
      by_cases hcoconn : Hᶜ.Connected
      · -- Case 4: both H and Hᶜ are connected -> Gallai prime quotient!
        obtain ⟨s, hs, P, hPlt, hQprime⟩ := modularPartition_of_conn_coconn hW_ge2 hconn hcoconn
        -- Quotient Q is isomorphic to an induced subgraph H.induce R, so prime dichotomy applies!
        obtain ⟨R, ⟨isoQ⟩⟩ := P.quotient_iso_induce
        have hRprime : IsPrimeGraph (H.induce (R : Set W)) := hQprime.of_iso isoQ.symm
        rcases hHDich R hRprime with hRclaw | hRnoPh
        · -- Subcase 4a: Q is claw-free.
          by_cases hQPh : HasInducedPathLen P.quotientGraph h
          · -- If Q has P_h (h ≥ 10), every part must be a clique, forcing H to be claw-free!
            have hQP10 : HasInducedPathLen P.quotientGraph 10 := hQPh.mono hh
            have hQclaw : IsClawFree P.quotientGraph := hRclaw.of_iso isoQ
            have hcliques : ∀ i : Fin s, ∀ a ∈ P.part i, ∀ b ∈ P.part i, a ≠ b → H.Adj a b := by
              intro i a ha b hb hab
              by_contra hnab
              have hnoP4 := forkFree_substitution_nonclique_not_P4_end hHF P ⟨a, ha, b, hb, hab, hnab⟩
              have hind := prime_not_P4_endpoint_indep_antineighborhood hQprime i hnoP4
              obtain ⟨x, y, hxi, hyi, hnx, hny, hxy⟩ :=
                clawFree_P10_no_indep_antineighborhood hQclaw hQP10 i
              exact hind x y hxi hyi hnx hny hxy
            exact absurd (isClawFree_of_modularPartition_cliques P hQclaw hcliques) hC
          · -- Q is P_h-free -> apply IH to every part and flatten!
            exact flatten_modularPartition (by omega) (by omega) P hQPh
              (fun i => hIH_sub (P.part i) (P.nonempty i) (hPlt i))
        · -- Subcase 4b: Q is P_h-free -> apply IH to every part and flatten!
          have hQnoPh : ¬ HasInducedPathLen P.quotientGraph h :=
            fun hP => hRnoPh (hP.of_iso isoQ.symm)
          exact flatten_modularPartition (by omega) (by omega) P hQnoPh
            (fun i => hIH_sub (P.part i) (P.nonempty i) (hPlt i))
      · obtain ⟨s, hs, P, hPlt, hQcomp⟩ := modularPartition_of_codisconnected hW_ge2 hcoconn
        have hQnoPh : ¬ HasInducedPathLen P.quotientGraph h := by
          rintro ⟨f, hinj, hpath⟩
          have hne : f ⟨0, by omega⟩ ≠ f ⟨2, by omega⟩ :=
            hinj.ne (fun heq => by have hval := congrArg Fin.val heq; dsimp only at hval; omega)
          have hadj := hQcomp _ _ hne
          rw [hpath] at hadj
          dsimp only at hadj
          omega
        exact flatten_modularPartition (by omega) (by omega) P hQnoPh
          (fun i => hIH_sub (P.part i) (P.nonempty i) (hPlt i))
    · obtain ⟨s, hs, P, hPlt, hQempty⟩ := modularPartition_of_disconnected hW_ge2 hconn
      have hQnoPh : ¬ HasInducedPathLen P.quotientGraph h := by
        rintro ⟨f, _, hpath⟩
        exact hQempty _ _ ((hpath ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl))
      exact flatten_modularPartition (by omega) (by omega) P hQnoPh
        (fun i => hIH_sub (P.part i) (P.nonempty i) (hPlt i))

/-- Corollary instantiating `forkFree_twoLayer_modular_partition` at `h = 36` from
`DJMVPrimeForkFree`. -/
theorem forkFree_modular_partition_clawFree_P36Free [Fintype V] [DecidableEq V]
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} (hcard : 1 ≤ Fintype.card V) (hF : IsForkFree G) :
    ∃ s : ℕ, 1 ≤ s ∧ ∃ P : ModularPartition G s,
      (∀ i : Fin s, IsClawFree (G.induce (P.part i : Set V))) ∧
      ¬ HasInducedPathLen P.quotientGraph 36 :=
  forkFree_twoLayer_modular_partition (by omega : 10 ≤ 36) hcard hF
    (fun S hSprime => prime_forkFree_clawFree_or_P36Free hDJMV hSprime (hF.induce _))

end Part2

/-! ## Section 3: Path Covers and Clique-Join Reductions -/

section PathCovers

variable {W : Type u}

lemma isTough_mono [Fintype W] [DecidableEq W] {H : SimpleGraph W} {τ₁ τ₂ : ℝ}
    (h : IsTough H τ₂) (hle : τ₁ ≤ τ₂) : IsTough H τ₁ := by
  intro S hS
  have h0 : (0 : ℝ) ≤ (numComponents (deleteVerts H S) : ℝ) := Nat.cast_nonneg _
  calc τ₁ * (numComponents (deleteVerts H S) : ℝ)
      ≤ τ₂ * (numComponents (deleteVerts H S) : ℝ) := mul_le_mul_of_nonneg_right hle h0
    _ ≤ (S.card : ℝ) := h S hS

lemma isTough_of_iso {W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {G : SimpleGraph W} {H : SimpleGraph W'} {τ : ℝ}
    (e : G ≃g H) (hH : IsTough H τ) : IsTough G τ := by
  intro S hS
  let S' : Finset W' := S.image e
  let eDel : deleteVerts G S ≃g deleteVerts H S' :=
    { toFun := fun x => ⟨e x.1, fun hmem => by
        rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
        exact x.2 (e.injective hyx ▸ hy)⟩
      invFun := fun y => ⟨e.symm y.1, fun hmem =>
        y.2 (Finset.mem_image.mpr ⟨e.symm y.1, hmem, e.apply_symm_apply y.1⟩)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_rel_iff' := fun {a b} => e.map_rel_iff }
  have hc : numComponents (deleteVerts G S) = numComponents (deleteVerts H S') :=
    Nat.card_congr eDel.connectedComponentEquiv
  have hcard : S'.card = S.card := Finset.card_image_of_injective S e.injective
  rw [hc] at hS ⊢
  rw [← hcard]
  exact hH S' hS

/-- A simple path in `H` represented as a nonempty duplicate-free `H.Adj`-chain. -/
def IsPathList (H : SimpleGraph W) (L : List W) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain H.Adj

private lemma isChain_reverse_of_symm {H : SimpleGraph W} {L : List W} (h : L.IsChain H.Adj) :
    L.reverse.IsChain H.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hadj => hadj.symm)

private lemma IsPathList.reverse {H : SimpleGraph W} {L : List W} (h : IsPathList H L) :
    IsPathList H L.reverse :=
  ⟨List.reverse_ne_nil_iff.mpr h.1, List.nodup_reverse.mpr h.2.1, isChain_reverse_of_symm h.2.2⟩

private lemma isChain_take {H : SimpleGraph W} {L : List W} (h : L.IsChain H.Adj) (n : ℕ) :
    (L.take n).IsChain H.Adj :=
  h.prefix (List.take_prefix n L)

private lemma isChain_drop {H : SimpleGraph W} {L : List W} (h : L.IsChain H.Adj) (n : ℕ) :
    (L.drop n).IsChain H.Adj :=
  h.suffix (List.drop_suffix n L)

/-- Convert a nonempty `H.Adj`-chain into a walk from its head to its last vertex. -/
private def walkOfChain (H : SimpleGraph W) :
    ∀ (L : List W) (hne : L ≠ []), L.IsChain H.Adj → H.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | _ :: y :: t, _, h =>
    have hxy := (List.isChain_cons_cons.mp h).1
    have ht := (List.isChain_cons_cons.mp h).2
    Walk.cons hxy (walkOfChain H (y :: t) (List.cons_ne_nil _ _) ht)

private lemma support_walkOfChain (H : SimpleGraph W) :
    ∀ (L : List W) (hne : L ≠ []) (h : L.IsChain H.Adj),
      (walkOfChain H L hne h).support = L
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | x :: y :: t, _, h => by
    change x :: (walkOfChain H (y :: t) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp h).2).support = x :: y :: t
    rw [support_walkOfChain H (y :: t)]

private lemma isChain_support_walk {H : SimpleGraph W} {a b : W} (w : H.Walk a b) :
    w.support.IsChain H.Adj := by
  induction w with
  | nil => exact List.isChain_singleton _
  | cons hadj q ih =>
    rw [Walk.support_cons]
    exact ih.cons_of_ne_nil q.support_ne_nil (by simpa [Walk.head_support] using hadj)

private lemma exists_hamiltonian_walk_of_pathList [DecidableEq W] {H : SimpleGraph W}
    {L : List W} {a b : W}
    (hL : IsPathList H L) (ha : L.head hL.1 = a) (hb : L.getLast hL.1 = b)
    (hcov : ∀ x : W, x ∈ L) :
    ∃ p : H.Walk a b, p.IsHamiltonian := by
  refine ⟨(walkOfChain H L hL.1 hL.2.2).copy ha hb, ?_⟩
  have hsupp : ((walkOfChain H L hL.1 hL.2.2).copy ha hb).support = L := by
    rw [Walk.support_copy, support_walkOfChain]
  have hpath : ((walkOfChain H L hL.1 hL.2.2).copy ha hb).IsPath := by
    rw [Walk.isPath_def, hsupp]
    exact hL.2.1
  exact hpath.isHamiltonian_of_mem (fun x => by rw [hsupp]; exact hcov x)

private lemma isHamiltonian_of_cycleList [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {L : List W} (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hch : L.IsChain H.Adj)
    (hclose : ∀ hne : L ≠ [], H.Adj (L.getLast hne) (L.head hne))
    (hcov : ∀ x : W, x ∈ L) :
    H.IsHamiltonian := by
  intro _
  have hne : L ≠ [] := fun h => by simp [h] at h3
  let q := walkOfChain H L hne hch
  let c : H.Walk (L.getLast hne) (L.getLast hne) := Walk.cons (hclose hne) q
  have hqsupp : q.support = L := support_walkOfChain H L hne hch
  have hqpath : q.IsPath := by
    rw [Walk.isPath_def, hqsupp]
    exact hnd
  have hclen : c.length = L.length := by
    change q.length + 1 = L.length
    have hls := q.length_support
    rw [hqsupp] at hls
    omega
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨by simpa [c] using hqpath, by rw [hclen]; exact h3⟩
  have hLlen : L.length = Fintype.card W := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hto : L.toFinset = Finset.univ := by ext x; simp [hcov x]
    rw [hto, Finset.card_univ]
  refine ⟨L.getLast hne, c, ?_⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hclen.trans hLlen⟩

private lemma isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {f : α → β} (hf : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {L : List α}, L.IsChain R → (L.map f).IsChain S
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    simpa [List.isChain_cons_cons] using ⟨hf a b h.1, isChain_map hf h.2⟩

private lemma exists_cycleList_of_isHamiltonian [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (hcard : 3 ≤ Fintype.card W) (hH : H.IsHamiltonian) :
    ∃ L : List W, 3 ≤ L.length ∧ L.Nodup ∧ L.IsChain H.Adj ∧
      (∀ hne : L ≠ [], H.Adj (L.getLast hne) (L.head hne)) ∧
      (∀ x : W, x ∈ L) := by
  obtain ⟨v, c, hc⟩ := hH (by omega)
  have hcyc_len := (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hc).2
  cases c with
  | nil => exact absurd rfl hc.isCycle.ne_nil
  | @cons _ u _ hadj q =>
    let L := q.support
    have hqpath : q.IsPath := by
      simpa using (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc.isCycle).1
    have hnd : L.Nodup := hqpath.support_nodup
    have hch : L.IsChain H.Adj := isChain_support_walk q
    have hLlen : L.length = Fintype.card W := by
      have hqs := q.length_support
      change q.length + 1 = Fintype.card W at hcyc_len
      dsimp only [L]
      omega
    have hcov : ∀ x : W, x ∈ L := by
      have hto : L.toFinset = Finset.univ :=
        Finset.eq_univ_of_card L.toFinset (by rw [List.toFinset_card_of_nodup hnd, hLlen])
      intro x
      exact List.mem_toFinset.mp (hto ▸ Finset.mem_univ x)
    refine ⟨L, by omega, hnd, hch, ?_, hcov⟩
    intro hne
    rw [Walk.head_support q, Walk.getLast_support q]
    exact hadj

private lemma isHamiltonian_of_iso {W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {G : SimpleGraph W} {H : SimpleGraph W'}
    (e : G ≃g H) (hH : H.IsHamiltonian) : G.IsHamiltonian := by
  intro hne1
  have hcard_eq : Fintype.card W = Fintype.card W' := Fintype.card_congr e.toEquiv
  obtain ⟨v, c, hc⟩ := hH (by omega)
  have h3 : 3 ≤ Fintype.card W' := by
    have h1 := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hc.isCycle).2
    have h2 := (Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp hc).2
    omega
  obtain ⟨L, hL3, hLnd, hLch, hLcl, hLcov⟩ := exists_cycleList_of_isHamiltonian h3 hH
  let L' := L.map e.symm
  have hL'3 : 3 ≤ L'.length := by simp [L', hL3]
  have hL'nd : L'.Nodup := hLnd.map e.symm.injective
  have hL'ch : L'.IsChain G.Adj := isChain_map (fun _ _ hab => e.symm.map_rel_iff.mpr hab) hLch
  have hL'cov : ∀ x : W, x ∈ L' := fun x => List.mem_map.mpr ⟨e x, hLcov (e x), e.symm_apply_apply x⟩
  have hL'cl : ∀ hne : L' ≠ [], G.Adj (L'.getLast hne) (L'.head hne) := by
    intro hne
    have hneL : L ≠ [] := fun h => hne (by simp [L', h])
    rw [List.getLast_map, List.head_map, e.symm.map_rel_iff]
    exact hLcl hneL
  exact isHamiltonian_of_cycleList hL'3 hL'nd hL'ch hL'cl hL'cov hne1

private lemma isHamiltonConnected_of_iso {W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    {G : SimpleGraph W} {H : SimpleGraph W'}
    (e : G ≃g H) (hH : IsHamiltonConnected H) : IsHamiltonConnected G := by
  intro u v huv
  obtain ⟨p, hp⟩ := hH (e u) (e v) (e.injective.ne huv)
  let L := p.support.map e.symm
  have hne : L ≠ [] := by simp [L, p.support_ne_nil]
  have hnd : L.Nodup := hp.isPath.support_nodup.map e.symm.injective
  have hch : L.IsChain G.Adj :=
    isChain_map (fun _ _ hab => e.symm.map_rel_iff.mpr hab) (isChain_support_walk p)
  have hhd : L.head hne = u := by
    rw [List.head_map, Walk.head_support p, e.symm_apply_apply]
  have hgl : L.getLast hne = v := by
    rw [List.getLast_map, Walk.getLast_support p, e.symm_apply_apply]
  have hcov : ∀ x : W, x ∈ L := fun x =>
    List.mem_map.mpr ⟨e x, hp.mem_support (e x), e.symm_apply_apply x⟩
  exact exists_hamiltonian_walk_of_pathList ⟨hne, hnd, hch⟩ hhd hgl hcov

private lemma isHamiltonian_of_isHamiltonConnected [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hcard : 3 ≤ Fintype.card W) (hHC : IsHamiltonConnected H) :
    H.IsHamiltonian := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card W)
  obtain ⟨p, _⟩ := hHC a b hab
  cases p with
  | nil => exact absurd rfl hab
  | @cons _ c _ hac _ =>
    obtain ⟨q, hq⟩ := hHC c a (H.ne_of_adj hac).symm
    have hnd : q.support.Nodup := hq.isPath.support_nodup
    have hcov : ∀ x : W, x ∈ q.support := fun x => hq.mem_support x
    have hlen : q.support.length = Fintype.card W := by
      rw [← List.toFinset_card_of_nodup hnd]
      have hto : q.support.toFinset = Finset.univ := by ext x; simp [hcov x]
      rw [hto, Finset.card_univ]
    refine isHamiltonian_of_cycleList (L := q.support) (by omega) hnd (isChain_support_walk q) ?_ hcov
    intro _
    rw [Walk.head_support q, Walk.getLast_support q]
    exact hac

/-- Join of a graph `H` on `W` with a complete graph `K_k` on `Fin k`. -/
def joinClique (H : SimpleGraph W) (k : ℕ) : SimpleGraph (W ⊕ Fin k) where
  Adj
    | Sum.inl x, Sum.inl y => H.Adj x y
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr i, Sum.inr j => i ≠ j
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h.symm
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun a h => by
    cases a
    · exact H.loopless.irrefl _ h
    · exact h rfl⟩

/-- Isomorphism `joinClique H 0 ≃g H`. -/
def joinCliqueZeroIso (H : SimpleGraph W) : joinClique H 0 ≃g H where
  toFun
    | Sum.inl w => w
    | Sum.inr i => Fin.elim0 i
  invFun w := Sum.inl w
  left_inv x := by cases x with | inl _ => rfl | inr i => exact Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' := fun {a b} => by
    cases a with
    | inr i => exact Fin.elim0 i
    | inl x =>
      cases b with
      | inr j => exact Fin.elim0 j
      | inl y => exact Iff.rfl

/-- Isomorphism lifting `H₁ ≃g H₂` to `joinClique H₁ k ≃g joinClique H₂ k`. -/
def joinCliqueIso {W' : Type*} {H₁ : SimpleGraph W} {H₂ : SimpleGraph W'}
    (e : H₁ ≃g H₂) (k : ℕ) : joinClique H₁ k ≃g joinClique H₂ k where
  toFun := Sum.map e id
  invFun := Sum.map e.symm id
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' := fun {a b} => by
    cases a <;> cases b <;> simp [joinClique, e.map_rel_iff]

/-- Every separating set of `joinClique H k` must contain all `k` universal clique vertices,
so failure of `τ`-toughness yields a separating set `R` of `H` with `|R| + k < τ * c(H - R)`. -/
lemma exists_cut_of_not_isTough_joinClique [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {k : ℕ} {τ : ℝ}
    (hnot : ¬ IsTough (joinClique H k) τ) :
    ∃ R : Finset W, 2 ≤ numComponents (deleteVerts H R) ∧
      ((R.card : ℝ) + (k : ℝ)) < τ * (numComponents (deleteVerts H R) : ℝ) := by
  classical
  unfold IsTough at hnot
  push Not at hnot
  obtain ⟨S, hS2, hSlt⟩ := hnot
  -- Every Sum.inr j must belong to S; otherwise deleteVerts (joinClique H k) S is connected.
  have hK_sub : ∀ j : Fin k, Sum.inr j ∈ S := by
    intro j
    by_contra hjS
    let u0 : {x : W ⊕ Fin k // x ∉ S} := ⟨Sum.inr j, hjS⟩
    have hreach : ∀ x : {x : W ⊕ Fin k // x ∉ S},
        (deleteVerts (joinClique H k) S).Reachable u0 x := by
      intro x
      by_cases hx : x = u0
      · rw [hx]
      · have hadj : (deleteVerts (joinClique H k) S).Adj u0 x := by
          cases hxv : x.1 with
          | inl w => simp [deleteVerts, u0, joinClique, hxv]
          | inr j' =>
            have hne : j ≠ j' := fun heq => hx (Subtype.ext (by rw [hxv, ← heq]))
            simpa [deleteVerts, u0, joinClique, hxv] using hne
        exact hadj.reachable
    have hcard1 : numComponents (deleteVerts (joinClique H k) S) = 1 := by
      unfold numComponents
      let _instUniq : Unique (deleteVerts (joinClique H k) S).ConnectedComponent :=
        { default := (deleteVerts (joinClique H k) S).connectedComponentMk u0
          uniq := fun c => by
            obtain ⟨a, rfl⟩ := c.exists_rep
            exact SimpleGraph.ConnectedComponent.sound (hreach a).symm }
      exact Nat.card_unique
    omega
  let R : Finset W := Finset.univ.filter (fun w : W => Sum.inl w ∈ S)
  have hScard : S.card = R.card + k := by
    have hS_eq : S = R.image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr := by
      ext x
      cases x with
      | inl w => simp [R]
      | inr j => simp [hK_sub j]
    have hdisj : Disjoint (R.image Sum.inl) ((Finset.univ : Finset (Fin k)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h
    rw [hS_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  let eDel : deleteVerts (joinClique H k) S ≃g deleteVerts H R :=
    { toFun := fun x =>
        match hx : x.1 with
        | Sum.inl w => ⟨w, fun hwR => x.2 (by rw [hx]; exact (Finset.mem_filter.mp hwR).2)⟩
        | Sum.inr j => absurd (hx ▸ hK_sub j) x.2
      invFun := fun y => ⟨Sum.inl y.1, fun hyS => y.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩)⟩
      left_inv := fun x => by
        rcases x with ⟨xv, hxv⟩
        cases xv with
        | inl w => rfl
        | inr j => exact absurd (hK_sub j) hxv
      right_inv := fun y => by ext; rfl
      map_rel_iff' := fun {a b} => by
        rcases a with ⟨av, hav⟩
        rcases b with ⟨bv, hbv⟩
        cases av with
        | inr j => exact absurd (hK_sub j) hav
        | inl wa =>
          cases bv with
          | inr j => exact absurd (hK_sub j) hbv
          | inl wb => exact Iff.rfl }
  have hc : numComponents (deleteVerts (joinClique H k) S) = numComponents (deleteVerts H R) :=
    Nat.card_congr eDel.connectedComponentEquiv
  refine ⟨R, hc ▸ hS2, ?_⟩
  rw [← hc]
  have hcast : (R.card : ℝ) + (k : ℝ) = (S.card : ℝ) := by exact_mod_cast hScard.symm
  linarith

/-- A partition of `W` into `p` nonempty vertex-disjoint simple paths in `H`. -/
structure PathCover (H : SimpleGraph W) (p : ℕ) where
  paths : Fin p → List W
  isPath : ∀ i : Fin p, IsPathList H (paths i)
  disjoint : ∀ i j : Fin p, i ≠ j → ∀ x : W, x ∈ paths i → x ∉ paths j
  cover : ∀ x : W, ∃ i : Fin p, x ∈ paths i

/-- `H` admits a partition into `p` nonempty vertex-disjoint simple paths. -/
def HasPathCover (H : SimpleGraph W) (p : ℕ) : Prop :=
  Nonempty (PathCover H p)

/-- `H` admits a `p`-path cover in which `u` is an endpoint of its path. -/
def HasPathCoverEnd (H : SimpleGraph W) (p : ℕ) (u : W) : Prop :=
  ∃ C : PathCover H p, ∃ i : Fin p, (C.paths i).head (C.isPath i).1 = u

/-- `H` admits a `p`-path cover in which `u` and `v` are endpoints of the same path. -/
def HasSamePathCover (H : SimpleGraph W) (p : ℕ) (u v : W) : Prop :=
  ∃ C : PathCover H p, ∃ i : Fin p,
    (C.paths i).head (C.isPath i).1 = u ∧ (C.paths i).getLast (C.isPath i).1 = v

/-- `H` admits a `p`-path cover in which `u` and `v` are endpoints of distinct paths. -/
def HasSepPathCover (H : SimpleGraph W) (p : ℕ) (u v : W) : Prop :=
  ∃ C : PathCover H p, ∃ i j : Fin p, i ≠ j ∧
    (C.paths i).head (C.isPath i).1 = u ∧ (C.paths j).head (C.isPath j).1 = v

/-- The sum of lengths of paths in a `PathCover` equals `Fintype.card W`. -/
private lemma PathCover.sum_length [Fintype W] [DecidableEq W] {H : SimpleGraph W} {p : ℕ}
    (C : PathCover H p) :
    ∑ i : Fin p, (C.paths i).length = Fintype.card W := by
  have hlen : ∀ i : Fin p, (C.paths i).length = (C.paths i).toFinset.card :=
    fun i => (List.toFinset_card_of_nodup (C.isPath i).2.1).symm
  simp_rw [hlen]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin p => (C.paths i).toFinset) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and, iff_true]
      exact C.cover x
    rw [huniv, Finset.card_univ]
  · intro i _ j _ hij
    change Disjoint (C.paths i).toFinset (C.paths j).toFinset
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact C.disjoint i j hij x (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)

/-- Splitting one path of length `≥ 2` increases the size of a `PathCover` by `1` while
preserving the head of every existing path. -/
private lemma PathCover.split_step [Fintype W] [DecidableEq W] {H : SimpleGraph W} {q : ℕ}
    (C : PathCover H q) (hq : q < Fintype.card W) :
    ∃ C' : PathCover H (q + 1),
      ∀ i : Fin q, (C'.paths i.castSucc).head (C'.isPath i.castSucc).1 =
        (C.paths i).head (C.isPath i).1 := by
  -- Some path has length ≥ 2.
  have hex2 : ∃ i₀ : Fin q, 2 ≤ (C.paths i₀).length := by
    by_contra hno
    push Not at hno
    have hsum : ∑ i : Fin q, (C.paths i).length ≤ q := by
      calc ∑ i : Fin q, (C.paths i).length ≤ ∑ _i : Fin q, 1 :=
            Finset.sum_le_sum (fun i _ => by have := hno i; omega)
        _ = q := by simp
    have := C.sum_length
    omega
  obtain ⟨i₀, hi₀_len⟩ := hex2
  cases hpi₀ : C.paths i₀ with
  | nil => simp [hpi₀] at hi₀_len
  | cons a rest =>
    cases rest with
    | nil => simp [hpi₀] at hi₀_len
    | cons b tail =>
      have hnd₀ : (a :: b :: tail).Nodup := hpi₀ ▸ (C.isPath i₀).2.1
      have hch₀ : (a :: b :: tail).IsChain H.Adj := hpi₀ ▸ (C.isPath i₀).2.2
      have ha_not_bt : a ∉ b :: tail := (List.nodup_cons.mp hnd₀).1
      have hbt_nd : (b :: tail).Nodup := (List.nodup_cons.mp hnd₀).2
      have hbt_ch : (b :: tail).IsChain H.Adj := (List.isChain_cons_cons.mp hch₀).2
      let paths' : Fin (q + 1) → List W := fun k =>
        if hk : k.val < q then
          let i : Fin q := ⟨k.val, hk⟩
          if i = i₀ then [a] else C.paths i
        else b :: tail
      have hisPath' : ∀ k : Fin (q + 1), IsPathList H (paths' k) := by
        intro k
        dsimp only [paths']
        split_ifs with hk hi
        · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton a, List.isChain_singleton a⟩
        · exact C.isPath ⟨k.val, hk⟩
        · exact ⟨List.cons_ne_nil _ _, hbt_nd, hbt_ch⟩
      have hdisj' : ∀ k₁ k₂ : Fin (q + 1), k₁ ≠ k₂ → ∀ x, x ∈ paths' k₁ → x ∉ paths' k₂ := by
        intro k₁ k₂ hne x hx₁ hx₂
        dsimp only [paths'] at hx₁ hx₂
        split_ifs at hx₁ with hk₁ hi₁ <;> split_ifs at hx₂ with hk₂ hi₂
        · apply hne
          exact Fin.ext (by
            have h1 : (⟨k₁.val, hk₁⟩ : Fin q) = i₀ := hi₁
            have h2 : (⟨k₂.val, hk₂⟩ : Fin q) = i₀ := hi₂
            have := congrArg Fin.val (h1.trans h2.symm)
            simpa using this)
        · have hx_a : x = a := List.mem_singleton.mp hx₁
          have hx_i₀ : x ∈ C.paths i₀ := by rw [hpi₀, hx_a]; exact List.mem_cons_self
          exact C.disjoint i₀ ⟨k₂.val, hk₂⟩ (Ne.symm hi₂) x hx_i₀ hx₂
        · have hx_a : x = a := List.mem_singleton.mp hx₁
          exact ha_not_bt (hx_a ▸ hx₂)
        · have hx_a : x = a := List.mem_singleton.mp hx₂
          have hx_i₀ : x ∈ C.paths i₀ := by rw [hpi₀, hx_a]; exact List.mem_cons_self
          exact C.disjoint i₀ ⟨k₁.val, hk₁⟩ (Ne.symm hi₁) x hx_i₀ hx₁
        · have hne_q : (⟨k₁.val, hk₁⟩ : Fin q) ≠ ⟨k₂.val, hk₂⟩ :=
            fun h => hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          exact C.disjoint _ _ hne_q x hx₁ hx₂
        · have hx_i₀ : x ∈ C.paths i₀ := by rw [hpi₀]; exact List.mem_cons_of_mem a hx₂
          exact C.disjoint _ _ hi₁ x hx₁ hx_i₀
        · have hx_a : x = a := List.mem_singleton.mp hx₂
          exact ha_not_bt (hx_a ▸ hx₁)
        · have hx_i₀ : x ∈ C.paths i₀ := by rw [hpi₀]; exact List.mem_cons_of_mem a hx₁
          exact C.disjoint _ _ hi₂ x hx₂ hx_i₀
        · apply hne; exact Fin.ext (by omega)
      have hcov' : ∀ x : W, ∃ k : Fin (q + 1), x ∈ paths' k := by
        intro x
        obtain ⟨i, hi⟩ := C.cover x
        by_cases hii₀ : i = i₀
        · subst hii₀
          rw [hpi₀] at hi
          rcases List.mem_cons.mp hi with rfl | hbt
          · refine ⟨i.castSucc, ?_⟩
            simp [paths', i.isLt]
          · refine ⟨Fin.last q, ?_⟩
            simp only [paths', Fin.val_last, lt_self_iff_false, ↓reduceDIte]
            exact hbt
        · refine ⟨i.castSucc, ?_⟩
          simp [paths', i.isLt, hii₀, hi]
      refine ⟨⟨paths', hisPath', hdisj', hcov'⟩, ?_⟩
      intro i
      by_cases hii₀ : i = i₀
      · subst hii₀
        simp only [paths', Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, ↓reduceIte,
          List.head_cons]
        simp [hpi₀]
      · simp only [paths', Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta, hii₀, ↓reduceIte]

/-- Any `PathCover H q` with `q ≤ p ≤ Fintype.card W` refines to a `PathCover H p`
preserving the head of every existing path. -/
private lemma PathCover.refine_size [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {q p : ℕ} (C : PathCover H q) (hqp : q ≤ p) (hp : p ≤ Fintype.card W) :
    ∃ C' : PathCover H p,
      ∀ i : Fin q, (C'.paths (Fin.castLE hqp i)).head (C'.isPath (Fin.castLE hqp i)).1 =
        (C.paths i).head (C.isPath i).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
  induction d with
  | zero =>
    refine ⟨C, fun i => rfl⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁⟩ := ih (by omega) (by omega)
    obtain ⟨C₂, hC₂⟩ := C₁.split_step (by omega)
    refine ⟨C₂, fun i => ?_⟩
    have h1 := hC₂ (Fin.castLE (by omega) i)
    have h2 := hC₁ i
    exact h1.trans h2

/-- Trivial full-size `PathCover` of `H` by `Fintype.card W` singleton paths. -/
private lemma PathCover.singletons [Fintype W] (H : SimpleGraph W) :
    ∃ C : PathCover H (Fintype.card W),
      ∀ i : Fin (Fintype.card W), (C.paths i).length = 1 := by
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  refine ⟨{
    paths := fun i => [e i]
    isPath := fun i => ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩
    disjoint := fun i j hij x hxi hxj => by
      rw [List.mem_singleton] at hxi hxj
      exact hij (e.injective (hxi.symm.trans hxj))
    cover := fun x => ⟨e.symm x, by simp⟩
  }, fun _ => rfl⟩

/-- Extract maximal contiguous `Sum.inl`-segments from a list in `W ⊕ Fin k`. -/
private def extractLeftSegs {k : ℕ} : List (W ⊕ Fin k) → List (List W)
  | [] => []
  | Sum.inr _ :: t => extractLeftSegs t
  | Sum.inl w :: t =>
    match t with
    | Sum.inl _ :: _ =>
      match extractLeftSegs t with
      | s :: rest => (w :: s) :: rest
      | [] => [[w]]
    | _ => [w] :: extractLeftSegs t

private lemma extractLeftSegs_cons_inl_inl {k : ℕ} (w₁ w₂ : W) (t : List (W ⊕ Fin k)) :
    ∃ s rest, extractLeftSegs (Sum.inl w₂ :: t) = s :: rest ∧
      extractLeftSegs (Sum.inl w₁ :: Sum.inl w₂ :: t) = (w₁ :: s) :: rest ∧
      s.head? = some w₂ := by
  cases t with
  | nil =>
    exact ⟨[w₂], [], rfl, rfl, rfl⟩
  | cons x t' =>
    cases x with
    | inr j =>
      exact ⟨[w₂], extractLeftSegs t', rfl, rfl, rfl⟩
    | inl w₃ =>
      obtain ⟨s, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₂ w₃ t'
      refine ⟨w₂ :: s, rest, h2, ?_, rfl⟩
      change (match extractLeftSegs (Sum.inl w₂ :: Sum.inl w₃ :: t') with
        | s :: rest => (w₁ :: s) :: rest
        | [] => [[w₁]]) = (w₁ :: w₂ :: s) :: rest
      rw [h2]

private lemma extractLeftSegs_ne_nil_mem {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)) (s : List W), s ∈ extractLeftSegs L → s ≠ []
  | [], _, hs => by simp [extractLeftSegs] at hs
  | Sum.inr _ :: t, s, hs => extractLeftSegs_ne_nil_mem t s hs
  | Sum.inl w :: [], s, hs => by
    simp [extractLeftSegs] at hs; subst hs; exact List.cons_ne_nil _ _
  | Sum.inl w :: Sum.inr j :: t, s, hs => by
    simp only [extractLeftSegs, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact List.cons_ne_nil _ _
    · exact extractLeftSegs_ne_nil_mem t s hmem
  | Sum.inl w₁ :: Sum.inl w₂ :: t, s, hs => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    rw [h2] at hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact List.cons_ne_nil _ _
    · exact extractLeftSegs_ne_nil_mem (Sum.inl w₂ :: t) s (by rw [h1]; exact List.mem_cons_of_mem _ hmem)

private lemma extractLeftSegs_flatten {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)), (extractLeftSegs L).flatten = L.filterMap Sum.getLeft?
  | [] => rfl
  | Sum.inr _ :: t => by
    change (extractLeftSegs t).flatten = t.filterMap Sum.getLeft?
    exact extractLeftSegs_flatten t
  | Sum.inl w :: [] => rfl
  | Sum.inl w :: Sum.inr j :: t => by
    change w :: (extractLeftSegs t).flatten = w :: t.filterMap Sum.getLeft?
    rw [extractLeftSegs_flatten t]
  | Sum.inl w₁ :: Sum.inl w₂ :: t => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    have ih := extractLeftSegs_flatten (Sum.inl w₂ :: t)
    rw [h1] at ih
    rw [h2]
    simpa [List.flatten_cons] using ih

private lemma extractLeftSegs_isChain {k : ℕ} {H : SimpleGraph W} :
    ∀ (L : List (W ⊕ Fin k)), L.IsChain (joinClique H k).Adj →
      ∀ s ∈ extractLeftSegs L, s.IsChain H.Adj
  | [], _, _, hs => by simp [extractLeftSegs] at hs
  | Sum.inr _ :: t, hch, s, hs =>
    extractLeftSegs_isChain t (hch.suffix (List.suffix_cons _ t)) s hs
  | Sum.inl w :: [], _, s, hs => by
    simp [extractLeftSegs] at hs; subst hs; exact List.isChain_singleton w
  | Sum.inl w :: Sum.inr j :: t, hch, s, hs => by
    simp only [extractLeftSegs, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact List.isChain_singleton w
    · have ht : t.IsChain (joinClique H k).Adj :=
        (List.isChain_cons_cons.mp hch).2.suffix (List.suffix_cons _ t)
      exact extractLeftSegs_isChain t ht s hmem
  | Sum.inl w₁ :: Sum.inl w₂ :: t, hch, s, hs => by
    obtain ⟨s₀, rest, h1, h2, hhd⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    have hadj : H.Adj w₁ w₂ := (List.isChain_cons_cons.mp hch).1
    have ht : (Sum.inl w₂ :: t).IsChain (joinClique H k).Adj := (List.isChain_cons_cons.mp hch).2
    have hmem_s₀ : s₀.IsChain H.Adj :=
      extractLeftSegs_isChain (Sum.inl w₂ :: t) ht s₀ (by rw [h1]; exact List.mem_cons_self)
    rw [h2] at hs
    rcases List.mem_cons.mp hs with rfl | hmem
    · cases s₀ with
      | nil => simp at hhd
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        exact List.isChain_cons_cons.mpr ⟨hadj, hmem_s₀⟩
    · exact extractLeftSegs_isChain (Sum.inl w₂ :: t) ht s
        (by rw [h1]; exact List.mem_cons_of_mem _ hmem)

private lemma extractLeftSegs_length_le {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)),
      (extractLeftSegs L).length ≤ (L.filter Sum.isRight).length + 1
  | [] => by simp [extractLeftSegs]
  | Sum.inr _ :: t => by
    have ih := extractLeftSegs_length_le t
    simp only [extractLeftSegs, List.filter_cons, Sum.isRight_inr, ↓reduceIte, List.length_cons]
    omega
  | Sum.inl w :: [] => by simp [extractLeftSegs]
  | Sum.inl w :: Sum.inr j :: t => by
    have ih := extractLeftSegs_length_le t
    simp only [extractLeftSegs, List.filter_cons, Sum.isRight_inl, Sum.isRight_inr,
      Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega
  | Sum.inl w₁ :: Sum.inl w₂ :: t => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    have ih := extractLeftSegs_length_le (Sum.inl w₂ :: t)
    rw [h1] at ih
    rw [h2]
    simp only [List.filter_cons, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, List.length_cons] at ih ⊢
    exact ih

private lemma extractLeftSegs_length_le_of_head_inr {k : ℕ} (j : Fin k) (t : List (W ⊕ Fin k)) :
    (extractLeftSegs (Sum.inr j :: t)).length ≤ ((Sum.inr j :: t).filter Sum.isRight).length := by
  have h := extractLeftSegs_length_le t
  simp only [extractLeftSegs, List.filter_cons, Sum.isRight_inr, ↓reduceIte, List.length_cons]
  omega

private lemma extractLeftSegs_length_le_of_last_inr {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)) (hne : L ≠ []), (L.getLast hne).isRight = true →
      (extractLeftSegs L).length ≤ (L.filter Sum.isRight).length
  | [], hne, _ => absurd rfl hne
  | [Sum.inr j], _, _ => by simp [extractLeftSegs]
  | [Sum.inl w], _, hr => by simp at hr
  | Sum.inr j :: x :: t, _, hr => by
    have ih := extractLeftSegs_length_le_of_last_inr (x :: t) (List.cons_ne_nil _ _) (by simpa using hr)
    change (extractLeftSegs (x :: t)).length ≤ (Sum.inr j :: (x :: t).filter Sum.isRight).length
    simp only [List.length_cons]
    omega
  | Sum.inl w :: Sum.inr j :: t, _, hr => by
    cases t with
    | nil =>
      change ([w] :: []).length ≤ ([Sum.inr j]).length
      simp
    | cons x t' =>
      have ih := extractLeftSegs_length_le_of_last_inr (x :: t')
        (List.cons_ne_nil _ _) (by simpa using hr)
      change ([w] :: extractLeftSegs (x :: t')).length ≤
        (Sum.inr j :: (x :: t').filter Sum.isRight).length
      simp only [List.length_cons]
      omega
  | Sum.inl w₁ :: Sum.inl w₂ :: t, _, hr => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    have ih := extractLeftSegs_length_le_of_last_inr (Sum.inl w₂ :: t)
      (List.cons_ne_nil _ _) (by simpa using hr)
    rw [h1] at ih
    rw [h2]
    change ((w₁ :: s₀) :: rest).length ≤ ((Sum.inl w₂ :: t).filter Sum.isRight).length
    simpa only [List.length_cons] using ih

private lemma extractLeftSegs_head_inl {k : ℕ} (u : W) (t : List (W ⊕ Fin k)) :
    ∃ s rest, extractLeftSegs (Sum.inl u :: t) = s :: rest ∧
      ∃ hne : s ≠ [], s.head hne = u := by
  cases t with
  | nil => exact ⟨[u], [], rfl, List.cons_ne_nil _ _, rfl⟩
  | cons x t' =>
    cases x with
    | inr j => exact ⟨[u], extractLeftSegs t', rfl, List.cons_ne_nil _ _, rfl⟩
    | inl w =>
      obtain ⟨s₀, rest, _, h2, _⟩ := extractLeftSegs_cons_inl_inl u w t'
      exact ⟨u :: s₀, rest, h2, List.cons_ne_nil _ _, rfl⟩

private lemma extractLeftSegs_last_inl {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)) (hne : L ≠ []) (v : W), L.getLast hne = Sum.inl v →
      ∃ hne' : extractLeftSegs L ≠ [],
        ∃ hne_s : (extractLeftSegs L).getLast hne' ≠ [],
          ((extractLeftSegs L).getLast hne').getLast hne_s = v
  | [], hne, _, _ => absurd rfl hne
  | [Sum.inl w], _, v, hgl => by
    simp only [List.getLast_singleton, Sum.inl.injEq] at hgl
    subst hgl
    exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl⟩
  | [Sum.inr j], _, _, hgl => by simp at hgl
  | Sum.inr j :: x :: t, _, v, hgl =>
    extractLeftSegs_last_inl (x :: t) (List.cons_ne_nil _ _) v (by simpa using hgl)
  | Sum.inl w :: Sum.inr j :: t, _, v, hgl => by
    cases t with
    | nil => simp at hgl
    | cons x t' =>
      obtain ⟨hne', hne_s, hlast⟩ :=
        extractLeftSegs_last_inl (x :: t') (List.cons_ne_nil _ _) v (by simpa using hgl)
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · simpa [extractLeftSegs, List.getLast_cons hne'] using hne_s
      · simpa [extractLeftSegs, List.getLast_cons hne'] using hlast
  | Sum.inl w₁ :: Sum.inl w₂ :: t, _, v, hgl => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    obtain ⟨hne', hne_s, hlast⟩ :=
      extractLeftSegs_last_inl (Sum.inl w₂ :: t) (List.cons_ne_nil _ _) v (by simpa using hgl)
    rw [h2]
    cases rest with
    | nil =>
      simp only [h1, List.getLast_singleton] at hne_s hlast
      refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
      simp only [List.getLast_singleton, List.getLast_cons hne_s, hlast]
    | cons r rs =>
      simp only [h1, List.getLast_cons (List.cons_ne_nil r rs)] at hne_s hlast
      refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
      · simpa [List.getLast_cons (List.cons_ne_nil r rs)] using hne_s
      · simpa [List.getLast_cons (List.cons_ne_nil r rs)] using hlast

private lemma extractLeftSegs_two_le {k : ℕ} :
    ∀ (L : List (W ⊕ Fin k)) (u v : W) (hne : L ≠ []),
      L.head hne = Sum.inl u → L.getLast hne = Sum.inl v →
      (∃ j : Fin k, Sum.inr j ∈ L) → 2 ≤ (extractLeftSegs L).length
  | [], _, _, hne, _, _, _ => absurd rfl hne
  | [Sum.inl _], _, _, _, _, _, ⟨_, hj⟩ => by simp at hj
  | [Sum.inr _], _, _, _, hhd, _, _ => by simp at hhd
  | Sum.inr _ :: _ :: _, _, _, _, hhd, _, _ => by simp at hhd
  | Sum.inl w :: Sum.inr j :: t, u, v, _, _, hgl, _ => by
    cases t with
    | nil => simp at hgl
    | cons x t' =>
      obtain ⟨hne', _, _⟩ :=
        extractLeftSegs_last_inl (x :: t') (List.cons_ne_nil _ _) v (by simpa using hgl)
      have hpos : 1 ≤ (extractLeftSegs (x :: t')).length := List.length_pos_of_ne_nil hne'
      simp only [extractLeftSegs, List.length_cons]
      omega
  | Sum.inl w₁ :: Sum.inl w₂ :: t, u, v, _, _, hgl, ⟨j, hj⟩ => by
    obtain ⟨s₀, rest, h1, h2, _⟩ := extractLeftSegs_cons_inl_inl w₁ w₂ t
    have hj' : Sum.inr j ∈ Sum.inl w₂ :: t := by
      rcases List.mem_cons.mp hj with h | h
      · cases h
      · exact h
    have ih := extractLeftSegs_two_le (Sum.inl w₂ :: t) w₂ v (List.cons_ne_nil _ _) rfl
      (by simpa using hgl) ⟨j, hj'⟩
    rw [h1] at ih
    rw [h2]
    exact ih

/-- Helper: convert a list of nonempty pairwise-disjoint covering `H`-paths into a `PathCover`. -/
private lemma pathCover_of_list {H : SimpleGraph W}
    (segs : List (List W))
    (hne : ∀ s ∈ segs, s ≠ [])
    (hch : ∀ s ∈ segs, s.IsChain H.Adj)
    (hnd : segs.flatten.Nodup)
    (hcov : ∀ w : W, w ∈ segs.flatten) :
    ∃ C : PathCover H segs.length,
      ∀ i : Fin segs.length, C.paths i = segs[i.val] := by
  have hnd_each : ∀ s ∈ segs, s.Nodup := List.nodup_flatten.mp hnd |>.1
  have hpw : segs.Pairwise List.Disjoint := List.nodup_flatten.mp hnd |>.2
  refine ⟨{
    paths := fun i => segs[i.val]
    isPath := fun i =>
      ⟨hne _ (List.getElem_mem i.isLt), hnd_each _ (List.getElem_mem i.isLt),
        hch _ (List.getElem_mem i.isLt)⟩
    disjoint := fun i j hij x hxi hxj => by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hlt hxi hxj
      · exact List.pairwise_iff_getElem.mp hpw j.val i.val j.isLt i.isLt hgt hxj hxi
    cover := fun w => by
      rcases List.mem_flatten.mp (hcov w) with ⟨s, hs, hws⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hs
      exact ⟨⟨idx, hidx⟩, hws⟩
  }, fun _ => rfl⟩

/-- Helper: properties of `filterMap Sum.getLeft?` and `filter Sum.isRight` on a complete
duplicate-free list of `W ⊕ Fin k`. -/
private lemma nodup_cover_sum_left_right [Fintype W] [DecidableEq W] {k : ℕ}
    {L : List (W ⊕ Fin k)} (hnd : L.Nodup) (hcov : ∀ x : W ⊕ Fin k, x ∈ L) :
    (L.filterMap Sum.getLeft?).Nodup ∧
    (∀ w : W, w ∈ L.filterMap Sum.getLeft?) ∧
    (L.filter Sum.isRight).length = k := by
  refine ⟨?_, ?_, ?_⟩
  · -- filterMap Sum.getLeft? preserves Nodup.
    clear hcov
    induction L with
    | nil => exact List.nodup_nil
    | cons x t ih =>
      rw [List.nodup_cons] at hnd
      cases x with
      | inr j =>
        change (t.filterMap Sum.getLeft?).Nodup
        exact ih hnd.2
      | inl w =>
        simp only [List.filterMap_cons, Sum.getLeft?_inl, List.nodup_cons]
        refine ⟨fun hmem => ?_, ih hnd.2⟩
        rcases List.mem_filterMap.mp hmem with ⟨y, hyt, hy⟩
        cases y with
        | inr j => simp at hy
        | inl w' =>
          simp only [Sum.getLeft?_inl, Option.some.injEq] at hy
          exact hnd.1 (hy ▸ hyt)
  · intro w
    exact List.mem_filterMap.mpr ⟨Sum.inl w, hcov (Sum.inl w), rfl⟩
  · have hnd_f : (L.filter Sum.isRight).Nodup := hnd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    have hto : (L.filter Sum.isRight).toFinset = (Finset.univ : Finset (Fin k)).image Sum.inr := by
      ext x
      cases x with
      | inl w => simp
      | inr j => simp [hcov (Sum.inr j)]
    rw [hto, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

/-- If `joinClique H p` is Hamiltonian (`1 ≤ p ≤ |W|`, `3 ≤ |W| + p`), then `H` admits a
`p`-path cover (`HasPathCover H p`). -/
lemma hasPathCover_of_joinClique_hamiltonian [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {p : ℕ} (hp1 : 1 ≤ p) (hpW : p ≤ Fintype.card W)
    (hcard3 : 3 ≤ Fintype.card W + p)
    (hHam : (joinClique H p).IsHamiltonian) :
    HasPathCover H p := by
  have hsum_card : 3 ≤ Fintype.card (W ⊕ Fin p) := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hcard3
  obtain ⟨L, hL3, hLnd, hLch, hLcl, hLcov⟩ := exists_cycleList_of_isHamiltonian hsum_card hHam
  -- Rotate L so that Sum.inr ⟨0, _⟩ is at the head.
  let j0 : Fin p := ⟨0, by omega⟩
  obtain ⟨r, hr_lt, hr_eq⟩ := List.getElem_of_mem (hLcov (Sum.inr j0))
  let L' := L.rotate r
  have hL'_ne : L' ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [L', List.length_rotate, List.length_nil] at this
    omega
  have hL'_hd : L'.head hL'_ne = Sum.inr j0 := by
    have hL'_pos : 0 < L'.length := by simp only [L', List.length_rotate]; omega
    rw [← List.getElem_zero hL'_pos]
    simp [L', List.getElem_rotate, Nat.mod_eq_of_lt hr_lt, hr_eq]
  have hL'_nd : L'.Nodup := List.nodup_rotate.mpr hLnd
  have hL'_cov : ∀ x : W ⊕ Fin p, x ∈ L' := fun x => List.mem_rotate.mpr (hLcov x)
  have hL'_ch : L'.IsChain (joinClique H p).Adj := by
    -- Cyclic chain is preserved by rotation.
    have hrot_step : ∀ (M : List (W ⊕ Fin p)), M.IsChain (joinClique H p).Adj →
        (∀ hne : M ≠ [], (joinClique H p).Adj (M.getLast hne) (M.head hne)) →
        ∀ n, (M.rotate n).IsChain (joinClique H p).Adj ∧
          (∀ hne : M.rotate n ≠ [], (joinClique H p).Adj ((M.rotate n).getLast hne) ((M.rotate n).head hne)) := by
      intro M hMch hMcl n
      induction n with
      | zero => simpa using ⟨hMch, hMcl⟩
      | succ m ih =>
        obtain ⟨hch_m, hcl_m⟩ := ih
        rw [← List.rotate_rotate]
        cases hm : M.rotate m with
        | nil => simp
        | cons a t =>
          rw [hm] at hch_m hcl_m
          cases t with
          | nil =>
            simp only [List.rotate_singleton, List.isChain_singleton, true_and]
            intro hne; exact hcl_m hne
          | cons b ts =>
            have hne_m : a :: b :: ts ≠ [] := List.cons_ne_nil _ _
            have hcl_ab := hcl_m hne_m
            simp only [List.head_cons] at hcl_ab
            rw [List.rotate_cons_succ, List.rotate_zero]
            have hbt_ch : (b :: ts).IsChain (joinClique H p).Adj := (List.isChain_cons_cons.mp hch_m).2
            have hab : (joinClique H p).Adj a b := (List.isChain_cons_cons.mp hch_m).1
            constructor
            · rw [List.isChain_append]
              refine ⟨hbt_ch, List.isChain_singleton a, ?_⟩
              intro x hx y hy
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b ts)] at hx
              simp only [Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hx; subst hy
              simpa [List.getLast_cons (List.cons_ne_nil b ts)] using hcl_ab
            · intro hne'
              have hhd' : ((b :: ts) ++ [a]).head hne' = b := by simp
              have hgl' : ((b :: ts) ++ [a]).getLast hne' = a := by simp
              rw [hhd', hgl']
              exact hab
    exact (hrot_step L hLch hLcl r).1
  cases hL'eq : L' with
  | nil => exact absurd hL'eq hL'_ne
  | cons x t =>
    simp only [hL'eq, List.head_cons] at hL'_hd
    rw [hL'eq] at hL'_nd hL'_cov hL'_ch
    subst hL'_hd
    let segs := extractLeftSegs (Sum.inr j0 :: t)
    obtain ⟨hflat_nd, hflat_cov, hcntR⟩ := nodup_cover_sum_left_right hL'_nd hL'_cov
    have hflat_eq : segs.flatten = (Sum.inr j0 :: t).filterMap Sum.getLeft? :=
      extractLeftSegs_flatten _
    obtain ⟨C0, _⟩ := pathCover_of_list segs
      (extractLeftSegs_ne_nil_mem _) (extractLeftSegs_isChain _ hL'_ch)
      (hflat_eq ▸ hflat_nd) (fun w => hflat_eq ▸ hflat_cov w)
    have hlen_le : segs.length ≤ p := by
      rw [← hcntR]
      exact extractLeftSegs_length_le_of_head_inr j0 t
    obtain ⟨C, _⟩ := C0.refine_size hlen_le hpW
    exact ⟨C⟩

/-- If `joinClique H p` is Hamilton-connected (`1 ≤ p ≤ |W|`, `3 ≤ |W| + p`), then `H` admits
a `p`-path cover with `u` as an endpoint (`HasPathCoverEnd H p u`). -/
lemma hasPathCoverEnd_of_joinClique_hamiltonConnected [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {p : ℕ} (hp1 : 1 ≤ p) (hpW : p ≤ Fintype.card W)
    (hHC : IsHamiltonConnected (joinClique H p)) (u : W) :
    HasPathCoverEnd H p u := by
  let j0 : Fin p := ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := hHC (Sum.inl u) (Sum.inr j0) (fun h => by cases h)
  let L := w.support
  have hLnd : L.Nodup := hw.isPath.support_nodup
  have hLch : L.IsChain (joinClique H p).Adj := isChain_support_walk w
  have hLcov : ∀ x : W ⊕ Fin p, x ∈ L := fun x => hw.mem_support x
  have hLhd : L.head w.support_ne_nil = Sum.inl u := Walk.head_support w
  have hLgl : L.getLast w.support_ne_nil = Sum.inr j0 := Walk.getLast_support w
  cases hLeq : L with
  | nil => exact absurd hLeq w.support_ne_nil
  | cons x t =>
    simp only [hLeq, List.head_cons] at hLhd
    have hLgl' : (x :: t).getLast (List.cons_ne_nil x t) = Sum.inr j0 := by
      simpa [hLeq] using hLgl
    rw [hLeq] at hLnd hLch hLcov
    subst hLhd
    let segs := extractLeftSegs (Sum.inl u :: t)
    obtain ⟨s0, rest, hsegs_eq, hne_s0, hhd_s0⟩ := extractLeftSegs_head_inl u t
    obtain ⟨hflat_nd, hflat_cov, hcntR⟩ := nodup_cover_sum_left_right hLnd hLcov
    have hflat_eq : segs.flatten = (Sum.inl u :: t).filterMap Sum.getLeft? :=
      extractLeftSegs_flatten _
    obtain ⟨C0, hC0_eq⟩ := pathCover_of_list segs
      (extractLeftSegs_ne_nil_mem _) (extractLeftSegs_isChain _ hLch)
      (hflat_eq ▸ hflat_nd) (fun x => hflat_eq ▸ hflat_cov x)
    have hlen_le : segs.length ≤ p := by
      rw [← hcntR]
      exact extractLeftSegs_length_le_of_last_inr (Sum.inl u :: t) (List.cons_ne_nil _ _)
        (by rw [hLgl']; rfl)
    have hlen_pos : 0 < segs.length := by dsimp only [segs]; rw [hsegs_eq]; simp
    obtain ⟨C, hC_hd⟩ := C0.refine_size hlen_le hpW
    let i0 : Fin segs.length := ⟨0, hlen_pos⟩
    refine ⟨C, Fin.castLE hlen_le i0, ?_⟩
    rw [hC_hd i0]
    have hpath0 : C0.paths i0 = s0 := by
      rw [hC0_eq i0]
      simp [segs, i0, hsegs_eq]
    simpa [hpath0] using hhd_s0

/-- If `joinClique H (p - 1)` is Hamilton-connected (`2 ≤ p ≤ |W|`), then for any `u ≠ v`,
`H` admits a `p`-path cover with `u` and `v` as endpoints of distinct paths
(`HasSepPathCover H p u v`). -/
lemma hasSepPathCover_of_joinClique_hamiltonConnected [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {p : ℕ} (hp2 : 2 ≤ p) (hpW : p ≤ Fintype.card W)
    (hHC : IsHamiltonConnected (joinClique H (p - 1))) {u v : W} (huv : u ≠ v) :
    HasSepPathCover H p u v := by
  obtain ⟨w, hw⟩ := hHC (Sum.inl u) (Sum.inl v) (fun h => huv (Sum.inl.inj h))
  let L := w.support
  have hLnd : L.Nodup := hw.isPath.support_nodup
  have hLch : L.IsChain (joinClique H (p - 1)).Adj := isChain_support_walk w
  have hLcov : ∀ x : W ⊕ Fin (p - 1), x ∈ L := fun x => hw.mem_support x
  have hLhd : L.head w.support_ne_nil = Sum.inl u := Walk.head_support w
  have hLgl : L.getLast w.support_ne_nil = Sum.inl v := Walk.getLast_support w
  cases hLeq : L with
  | nil => exact absurd hLeq w.support_ne_nil
  | cons x t =>
    simp only [hLeq, List.head_cons] at hLhd
    have hLgl' : (x :: t).getLast (List.cons_ne_nil x t) = Sum.inl v := by
      simpa [hLeq] using hLgl
    rw [hLeq] at hLnd hLch hLcov
    subst hLhd
    let segs := extractLeftSegs (Sum.inl u :: t)
    obtain ⟨s0, rest, hsegs_eq, hne_s0, hhd_s0⟩ := extractLeftSegs_head_inl u t
    obtain ⟨hne_segs, hne_last, hgl_last⟩ :=
      extractLeftSegs_last_inl (Sum.inl u :: t) (List.cons_ne_nil _ _) v hLgl'
    have h2_le : 2 ≤ segs.length :=
      extractLeftSegs_two_le (Sum.inl u :: t) u v (List.cons_ne_nil _ _) rfl hLgl'
        ⟨⟨0, by omega⟩, hLcov (Sum.inr ⟨0, by omega⟩)⟩
    obtain ⟨hflat_nd, hflat_cov, hcntR⟩ := nodup_cover_sum_left_right hLnd hLcov
    have hflat_eq : segs.flatten = (Sum.inl u :: t).filterMap Sum.getLeft? :=
      extractLeftSegs_flatten _
    have hlen_le : segs.length ≤ p := by
      have hle1 := extractLeftSegs_length_le (Sum.inl u :: t)
      rw [hcntR] at hle1
      dsimp only [segs]
      omega
    obtain ⟨C0, hC0_eq⟩ := pathCover_of_list segs
      (extractLeftSegs_ne_nil_mem _) (extractLeftSegs_isChain _ hLch)
      (hflat_eq ▸ hflat_nd) (fun x => hflat_eq ▸ hflat_cov x)
    -- Reverse the last path of C0 so that v is at its head while path 0 still has head u.
    let i0 : Fin segs.length := ⟨0, by omega⟩
    let ilast : Fin segs.length := ⟨segs.length - 1, by omega⟩
    have hi0_ne_last : i0 ≠ ilast := fun h => by
      have := congrArg Fin.val h; dsimp only [i0, ilast] at this; omega
    let C1 : PathCover H segs.length :=
      { paths := fun i => if i = ilast then (C0.paths i).reverse else C0.paths i
        isPath := fun i => by
          split_ifs with h
          · exact (C0.isPath i).reverse
          · exact C0.isPath i
        disjoint := fun i j hij x hxi hxj => by
          have hxi' : x ∈ C0.paths i := by split_ifs at hxi <;> simpa using hxi
          have hxj' : x ∈ C0.paths j := by split_ifs at hxj <;> simpa using hxj
          exact C0.disjoint i j hij x hxi' hxj'
        cover := fun x => by
          obtain ⟨i, hi⟩ := C0.cover x
          exact ⟨i, by split_ifs <;> simpa using hi⟩ }
    obtain ⟨C, hC_hd⟩ := C1.refine_size hlen_le hpW
    refine ⟨C, Fin.castLE hlen_le i0, Fin.castLE hlen_le ilast,
      fun h => hi0_ne_last (Fin.ext (by have := congrArg Fin.val h; simpa using this)), ?_, ?_⟩
    · rw [hC_hd i0]
      have hp0 : C1.paths i0 = s0 := by
        simp only [C1, hi0_ne_last, ↓reduceIte, hC0_eq i0]
        simp [segs, i0, hsegs_eq]
      simpa [hp0] using hhd_s0
    · rw [hC_hd ilast]
      have hplast : C1.paths ilast = (segs.getLast hne_segs).reverse := by
        simp only [C1, ↓reduceIte, hC0_eq ilast]
        congr 1
        rw [List.getLast_eq_getElem]
      have hhead_rev : ∀ (M : List W) (hM : M ≠ []),
          M.reverse.head (List.reverse_ne_nil_iff.mpr hM) = M.getLast hM :=
        fun M hM => List.head_reverse (List.reverse_ne_nil_iff.mpr hM)
      have h1 : (C1.paths ilast).head (C1.isPath ilast).1 =
          (segs.getLast hne_segs).reverse.head (List.reverse_ne_nil_iff.mpr hne_last) := by
        congr 1
      rw [h1, hhead_rev (segs.getLast hne_segs) hne_last]
      exact hgl_last

/-- A Hamilton-connected graph has a 1-path cover joining any two distinct vertices
(`HasSamePathCover H 1 u v`). -/
lemma hasSamePathCover_one_of_hamiltonConnected [DecidableEq W] {H : SimpleGraph W}
    (hHC : IsHamiltonConnected H) {u v : W} (huv : u ≠ v) :
    HasSamePathCover H 1 u v := by
  obtain ⟨w, hw⟩ := hHC u v huv
  let C : PathCover H 1 :=
    { paths := fun _ => w.support
      isPath := fun _ => ⟨w.support_ne_nil, hw.isPath.support_nodup, isChain_support_walk w⟩
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      cover := fun x => ⟨0, hw.mem_support x⟩ }
  exact ⟨C, 0, Walk.head_support w, Walk.getLast_support w⟩

end PathCovers

/-! ## Section 4: Cluster Graph, `P_h`-Freeness, Toughness, and Run-Slicing Lifting -/

section ClusterCompression

variable {V : Type u}

/-- Block index for a modular partition `P` equipped with path covers of sizes `k : Fin s → ℕ`. -/
abbrev ClusterBlockIdx {s : ℕ} (k : Fin s → ℕ) := (i : Fin s) × Fin (k i)

/-- The `b`-th path lifted to vertices of `V`. -/
def clusterBlockPath {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (b : ClusterBlockIdx k) : List V :=
  ((C b.1).paths b.2).map Subtype.val

/-- Unique block index containing vertex `v`. -/
noncomputable def clusterBlockOf {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (v : V) : ClusterBlockIdx k :=
  let i := P.indexOf v
  ⟨i, Classical.choose ((C i).cover ⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩)⟩

private lemma clusterBlockPath_isPath {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (b : ClusterBlockIdx k) :
    IsPathList G (clusterBlockPath P k C b) := by
  have hP := (C b.1).isPath b.2
  refine ⟨fun h => hP.1 (List.map_eq_nil_iff.mp h), hP.2.1.map Subtype.val_injective, ?_⟩
  exact isChain_map (R := (G.induce (P.part b.1 : Set V)).Adj) (S := G.Adj)
    (f := Subtype.val) (fun _ _ hab => hab) hP.2.2

private lemma mem_part_of_mem_clusterBlockPath {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {b : ClusterBlockIdx k} {v : V} (hv : v ∈ clusterBlockPath P k C b) :
    v ∈ P.part b.1 := by
  rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
  exact Finset.mem_coe.mp x.2

private lemma clusterBlockOf_fst {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (v : V) : (clusterBlockOf P k C v).1 = P.indexOf v := rfl

private lemma mem_clusterBlockPath_self {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (v : V) : v ∈ clusterBlockPath P k C (clusterBlockOf P k C v) := by
  refine List.mem_map.mpr ⟨⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩, ?_, rfl⟩
  exact Classical.choose_spec ((C (P.indexOf v)).cover ⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩)

private lemma clusterBlockOf_eq_of_mem {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {b : ClusterBlockIdx k} {v : V} (hv : v ∈ clusterBlockPath P k C b) :
    clusterBlockOf P k C v = b := by
  have hv_part : v ∈ P.part b.1 := mem_part_of_mem_clusterBlockPath P k C hv
  have hi : P.indexOf v = b.1 := P.indexOf_eq_of_mem hv_part
  rcases List.mem_map.mp hv with ⟨x, hxb, rfl⟩
  apply Sigma.ext hi
  -- Both second components contain x in (C b.1).paths, so they must agree by disjointness.
  have h1 := Classical.choose_spec ((C (P.indexOf x.1)).cover ⟨x.1, Finset.mem_coe.mpr (P.mem_part_indexOf x.1)⟩)
  generalize_proofs hp1 at h1
  have hcast : ∀ (i₁ i₂ : Fin s) (h : i₁ = i₂) (r₁ : Fin (k i₁)) (r₂ : Fin (k i₂))
      (y₁ : (P.part i₁ : Set V)) (y₂ : (P.part i₂ : Set V)),
      y₁.1 = y₂.1 → y₁ ∈ (C i₁).paths r₁ → y₂ ∈ (C i₂).paths r₂ → HEq r₁ r₂ := by
    intro i₁ i₂ h
    subst h
    intro r₁ r₂ y₁ y₂ hval hy₁ hy₂
    have hy : y₁ = y₂ := Subtype.ext hval
    have hr : r₁ = r₂ := by
      by_contra hne
      exact (C i₁).disjoint r₁ r₂ hne y₁ hy₁ (hy ▸ hy₂)
    rw [hr]
  exact hcast (P.indexOf x.1) b.1 hi _ b.2 ⟨x.1, hp1⟩ x rfl h1 hxb

/-- The cluster-replacement graph on the exact same vertex set `V`: each path cover block
becomes a clique, while inter-module edges remain identical to `G`. -/
noncomputable def clusterGraph {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i)) : SimpleGraph V where
  Adj x y := x ≠ y ∧
    (clusterBlockOf P k C x = clusterBlockOf P k C y ∨
      (P.indexOf x ≠ P.indexOf y ∧ G.Adj x y))
  symm := ⟨fun _x _y ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun heq => Or.inl heq.symm)
    (fun ⟨hidx, hadj⟩ => Or.inr ⟨hidx.symm, hadj.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `P` remains a modular partition of `clusterGraph P k C` with the exact same quotient graph. -/
private lemma clusterGraph_not_hasInducedPathLen [DecidableEq V] {G : SimpleGraph V} {s h : ℕ}
    (hh : 4 ≤ h) (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (hQ : ¬ HasInducedPathLen P.quotientGraph h) :
    ¬ HasInducedPathLen (clusterGraph P k C) h := by
  let Gstar := clusterGraph P k C
  let Pstar : ModularPartition Gstar s :=
    { part := P.part
      nonempty := P.nonempty
      disjoint := P.disjoint
      cover := P.cover
      isModule := fun i => ⟨P.nonempty i, fun x hx => by
        have hxi : P.indexOf x ≠ i := fun heq => hx (heq ▸ P.mem_part_indexOf x)
        rcases (P.isModule i).2 x hx with hall | hnone
        · left
          intro m hm
          have hmi : P.indexOf m = i := P.indexOf_eq_of_mem hm
          have hxm : x ≠ m := fun heq => hx (heq ▸ hm)
          exact ⟨hxm, Or.inr ⟨hmi ▸ hxi, hall m hm⟩⟩
        · right
          intro m hm ⟨_, hcase⟩
          have hmi : P.indexOf m = i := P.indexOf_eq_of_mem hm
          rcases hcase with hblk | ⟨_, hadj⟩
          · exact hxi (by rw [← clusterBlockOf_fst P k C x, hblk, clusterBlockOf_fst P k C m, hmi])
          · exact hnone m hm hadj⟩ }
  have hQ_iso : Pstar.quotientGraph ≃g P.quotientGraph :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
      map_rel_iff' := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [SimpleGraph.irrefl]
        · obtain ⟨u, hu⟩ := P.nonempty i
          obtain ⟨v, hv⟩ := P.nonempty j
          have hui : P.indexOf u = i := P.indexOf_eq_of_mem hu
          have hvj : P.indexOf v = j := P.indexOf_eq_of_mem hv
          have huv : u ≠ v := fun heq => hij (hui.symm.trans (heq ▸ hvj))
          change P.quotientGraph.Adj i j ↔ Pstar.quotientGraph.Adj i j
          rw [P.quotientGraph_adj_iff hij hu hv, Pstar.quotientGraph_adj_iff hij hu hv]
          constructor
          · intro hadj
            exact ⟨huv, Or.inr ⟨hui.symm ▸ hvj.symm ▸ hij, hadj⟩⟩
          · rintro ⟨_, hcase⟩
            rcases hcase with hblk | ⟨_, hadj⟩
            · exfalso
              have h1 := congrArg Sigma.fst hblk
              rw [clusterBlockOf_fst, clusterBlockOf_fst, hui, hvj] at h1
              exact hij h1
            · exact hadj }
  have hQstar : ¬ HasInducedPathLen Pstar.quotientGraph h :=
    fun hP => hQ (hP.of_iso hQ_iso.symm)
  have hParts : ∀ i : Fin s, ¬ HasInducedPathLen (Gstar.induce (Pstar.part i : Set V)) h := by
    intro i hPh
    obtain ⟨f, hinj, hpath⟩ := hPh.mono (by omega : 3 ≤ h)
    have h01 : Gstar.Adj (f 0).1 (f 1).1 := (hpath 0 1).mpr (Or.inl rfl)
    have h12 : Gstar.Adj (f 1).1 (f 2).1 := (hpath 1 2).mpr (Or.inl rfl)
    have hi0 : P.indexOf (f 0).1 = i := P.indexOf_eq_of_mem (Finset.mem_coe.mp (f 0).2)
    have hi1 : P.indexOf (f 1).1 = i := P.indexOf_eq_of_mem (Finset.mem_coe.mp (f 1).2)
    have hi2 : P.indexOf (f 2).1 = i := P.indexOf_eq_of_mem (Finset.mem_coe.mp (f 2).2)
    have hb01 : clusterBlockOf P k C (f 0).1 = clusterBlockOf P k C (f 1).1 :=
      h01.2.resolve_right (fun h => h.1 (hi0.trans hi1.symm))
    have hb12 : clusterBlockOf P k C (f 1).1 = clusterBlockOf P k C (f 2).1 :=
      h12.2.resolve_right (fun h => h.1 (hi1.trans hi2.symm))
    have hne02 : (f 0).1 ≠ (f 2).1 := fun h =>
      hinj.ne (by decide : (0 : Fin 3) ≠ 2) (Subtype.ext h)
    have h02 : Gstar.Adj (f 0).1 (f 2).1 := ⟨hne02, Or.inl (hb01.trans hb12)⟩
    have hbad := (hpath 0 2).mp h02
    omega
  exact modular_partition_not_hasInducedPathLen hh Pstar hQstar hParts

/-- **Unified Cluster Toughness Theorem:** if `G` is `(τc * t)`-tough (`τc ≥ 1`, `t ≥ 1`) and
every module with `k i ≥ 2` has a witness cut `R_i` with `|R_i| + k i ≤ τc * c(M_i - R_i)`,
then `clusterGraph P k C` is `t`-tough. -/
private lemma clusterGraph_isTough [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {τc : ℕ} (hτc : 1 ≤ τc) {t : ℝ} (ht : 1 ≤ t)
    (hG : IsTough G ((τc : ℝ) * t))
    (hCut : ∀ i : Fin s, 2 ≤ k i →
      ∃ R : Finset (P.part i : Set V),
        2 ≤ numComponents (deleteVerts (G.induce (P.part i : Set V)) R) ∧
        R.card + k i ≤ τc * numComponents (deleteVerts (G.induce (P.part i : Set V)) R)) :
    IsTough (clusterGraph P k C) t := by
  classical
  let Gstar := clusterGraph P k C
  intro S hS2
  change 2 ≤ numComponents (deleteVerts Gstar S) at hS2
  change t * (numComponents (deleteVerts Gstar S) : ℝ) ≤ (S.card : ℝ)
  let J_del : Finset (Fin s) := Finset.univ.filter (fun i => P.part i ⊆ S)
  let J_surv : Finset (Fin s) := Finset.univ \ J_del
  let J_iso : Finset (Fin s) := J_surv.filter (fun i => ∀ j ∈ J_surv, ¬ P.quotientGraph.Adj i j)
  let J_conn : Finset (Fin s) := J_surv \ J_iso
  have hsurv_ex : ∀ i ∈ J_surv, ∃ v ∈ P.part i, v ∉ S := by
    intro i hi
    have hnot : ¬ (P.part i ⊆ S) := by
      have hi' := (Finset.mem_sdiff.mp hi).2
      simpa [J_del] using hi'
    exact Finset.not_subset.mp hnot
  let B_surv : ∀ i : Fin s, Finset (Fin (k i)) := fun i =>
    Finset.univ.filter (fun r : Fin (k i) => ∃ v ∈ clusterBlockPath P k C ⟨i, r⟩, v ∉ S)
  let m : Fin s → ℕ := fun i => (B_surv i).card
  have hm_pos : ∀ i ∈ J_surv, 1 ≤ m i := by
    intro i hi
    obtain ⟨v, hvPi, hvS⟩ := hsurv_ex i hi
    have hbi : (clusterBlockOf P k C v).1 = i := by
      rw [clusterBlockOf_fst]; exact P.indexOf_eq_of_mem hvPi
    let r : Fin (k i) := hbi ▸ (clusterBlockOf P k C v).2
    have hmem_blk : v ∈ clusterBlockPath P k C ⟨i, r⟩ := by
      have hsig : (⟨i, r⟩ : ClusterBlockIdx k) = clusterBlockOf P k C v :=
        Sigma.ext hbi.symm (by simp [r])
      rw [hsig]
      exact mem_clusterBlockPath_self P k C v
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, v, hmem_blk, hvS⟩⟩
  have hm_le_k : ∀ i : Fin s, m i ≤ k i := fun i => by
    calc (B_surv i).card ≤ (Finset.univ : Finset (Fin (k i))).card := Finset.card_le_univ _
      _ = k i := Fintype.card_fin (k i)
  let J_big : Finset (Fin s) := J_iso.filter (fun i => 2 ≤ m i)
  let J_one : Finset (Fin s) := J_iso.filter (fun i => m i = 1)
  have hJ_iso_split : J_iso = J_big ∪ J_one := by
    ext i
    simp only [J_big, J_one, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hi
      have hpos := hm_pos i (Finset.filter_subset _ J_surv hi)
      by_cases h2 : 2 ≤ m i
      · exact Or.inl ⟨hi, h2⟩
      · exact Or.inr ⟨hi, by omega⟩
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
  have hJ_big_one_disj : Disjoint J_big J_one := by
    rw [Finset.disjoint_left]
    intro i hb ho
    have h2 := (Finset.mem_filter.mp hb).2
    have h1 := (Finset.mem_filter.mp ho).2
    omega
  let Q_conn := P.quotientGraph.induce (J_conn : Set (Fin s))
  let ω_conn := numComponents Q_conn
  -- STEP A: Upper bound numComponents (deleteVerts Gstar S) ≤ ω_conn + ∑ i ∈ J_iso, m i
  -- via a surjection from Q_conn.ConnectedComponent ⊕ ((i : J_iso) × (B_surv i.1)).
  have hUpper : numComponents (deleteVerts Gstar S) ≤ ω_conn + ∑ i ∈ J_iso, m i := by
    let Src := Q_conn.ConnectedComponent ⊕ ((i : J_iso) × (B_surv i.1))
    have h_iso_rep : ∀ (p : (i : J_iso) × (B_surv i.1)),
        ∃ v : V, v ∈ clusterBlockPath P k C ⟨p.1.1, p.2.1⟩ ∧ v ∉ S :=
      fun p => (Finset.mem_filter.mp p.2.2).2
    have h_conn_rep : ∀ (c : Q_conn.ConnectedComponent),
        ∃ v : V, v ∈ P.part (Classical.choose c.exists_rep).1 ∧ v ∉ S := by
      intro c
      let ic := Classical.choose c.exists_rep
      exact hsurv_ex ic.1 (Finset.mem_sdiff.mp (Finset.mem_coe.mp ic.2)).1
    let φ : Src → (deleteVerts Gstar S).ConnectedComponent
      | Sum.inl c =>
          let v := Classical.choose (h_conn_rep c)
          let hvS := (Classical.choose_spec (h_conn_rep c)).2
          (deleteVerts Gstar S).connectedComponentMk ⟨v, hvS⟩
      | Sum.inr p =>
          let v := Classical.choose (h_iso_rep p)
          let hvS := (Classical.choose_spec (h_iso_rep p)).2
          (deleteVerts Gstar S).connectedComponentMk ⟨v, hvS⟩
    have hφ_surj : Function.Surjective φ := by
      intro comp
      obtain ⟨⟨x, hxS⟩, rfl⟩ := comp.exists_rep
      let ix := P.indexOf x
      have hix_surv : ix ∈ J_surv := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ ix, ?_⟩
        simp only [J_del, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hsub
        exact hxS (hsub (P.mem_part_indexOf x))
      by_cases hix_iso : ix ∈ J_iso
      · let rx : Fin (k ix) := (clusterBlockOf P k C x).2
        have hrx_mem : rx ∈ B_surv ix :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ rx, x, mem_clusterBlockPath_self P k C x, hxS⟩
        let p : (i : J_iso) × (B_surv i.1) := ⟨⟨ix, hix_iso⟩, ⟨rx, hrx_mem⟩⟩
        refine ⟨Sum.inr p, ?_⟩
        dsimp only [φ]
        apply SimpleGraph.ConnectedComponent.sound
        let v := Classical.choose (h_iso_rep p)
        have hv_blk : v ∈ clusterBlockPath P k C ⟨ix, rx⟩ := (Classical.choose_spec (h_iso_rep p)).1
        have hvS : v ∉ S := (Classical.choose_spec (h_iso_rep p)).2
        by_cases hvx : v = x
        · have : (⟨v, hvS⟩ : {w : V // w ∉ S}) = ⟨x, hxS⟩ := Subtype.ext hvx
          rw [this]
        · have hblk_eq : clusterBlockOf P k C v = clusterBlockOf P k C x :=
            clusterBlockOf_eq_of_mem P k C hv_blk
          have hadj : (deleteVerts Gstar S).Adj ⟨v, hvS⟩ ⟨x, hxS⟩ := ⟨hvx, Or.inl hblk_eq⟩
          exact hadj.reachable
      · have hix_conn : ix ∈ J_conn := Finset.mem_sdiff.mpr ⟨hix_surv, hix_iso⟩
        let c : Q_conn.ConnectedComponent := Q_conn.connectedComponentMk ⟨ix, Finset.mem_coe.mpr hix_conn⟩
        refine ⟨Sum.inl c, ?_⟩
        dsimp only [φ]
        apply SimpleGraph.ConnectedComponent.sound
        let ic := Classical.choose c.exists_rep
        have hic_eq : Q_conn.connectedComponentMk ic = c := Classical.choose_spec c.exists_rep
        have hreachQ : Q_conn.Reachable ic ⟨ix, Finset.mem_coe.mpr hix_conn⟩ :=
          SimpleGraph.ConnectedComponent.exact hic_eq
        let v := Classical.choose (h_conn_rep c)
        have hvPi : v ∈ P.part ic.1 := (Classical.choose_spec (h_conn_rep c)).1
        have hvS : v ∉ S := (Classical.choose_spec (h_conn_rep c)).2
        -- Lift any walk in Q_conn between modules to a walk in deleteVerts Gstar S.
        have hlift_walk : ∀ {a b : (J_conn : Set (Fin s))} (w : Q_conn.Walk a b),
            ∀ (u₁ : {z : V // z ∉ S}) (u₂ : {z : V // z ∉ S}),
              u₁.1 ∈ P.part a.1 → u₂.1 ∈ P.part b.1 →
              (deleteVerts Gstar S).Reachable u₁ u₂ := by
          intro a b w
          induction w with
          | @nil a =>
            intro u₁ u₂ hu₁ hu₂
            -- Since a ∈ J_conn, a has a neighbor j ∈ J_surv in Q, giving a length-2 path u₁ - w - u₂.
            have ha_not_iso : a.1 ∉ J_iso := (Finset.mem_sdiff.mp (Finset.mem_coe.mp a.2)).2
            have ha_surv : a.1 ∈ J_surv := (Finset.mem_sdiff.mp (Finset.mem_coe.mp a.2)).1
            have hex_nb : ∃ j ∈ J_surv, P.quotientGraph.Adj a.1 j := by
              by_contra hno
              push Not at hno
              exact ha_not_iso (Finset.mem_filter.mpr ⟨ha_surv, hno⟩)
            obtain ⟨j, hj_surv, haj⟩ := hex_nb
            obtain ⟨w₀, hw₀Pj, hw₀S⟩ := hsurv_ex j hj_surv
            have haj_ne : a.1 ≠ j := P.quotientGraph.ne_of_adj haj
            have hu₁w : G.Adj u₁.1 w₀ := (P.quotientGraph_adj_iff haj_ne hu₁ hw₀Pj).mp haj
            have hu₂w : G.Adj u₂.1 w₀ := (P.quotientGraph_adj_iff haj_ne hu₂ hw₀Pj).mp haj
            have h1 : (deleteVerts Gstar S).Adj u₁ ⟨w₀, hw₀S⟩ := by
              change Gstar.Adj u₁.1 w₀
              exact ⟨G.ne_of_adj hu₁w, Or.inr ⟨by rw [P.indexOf_eq_of_mem hu₁, P.indexOf_eq_of_mem hw₀Pj]; exact haj_ne, hu₁w⟩⟩
            have h2 : (deleteVerts Gstar S).Adj ⟨w₀, hw₀S⟩ u₂ := by
              change Gstar.Adj w₀ u₂.1
              exact ⟨(G.ne_of_adj hu₂w).symm, Or.inr ⟨by rw [P.indexOf_eq_of_mem hw₀Pj, P.indexOf_eq_of_mem hu₂]; exact haj_ne.symm, hu₂w.symm⟩⟩
            exact h1.reachable.trans h2.reachable
          | @cons a b d hab q ih =>
            intro u₁ u₂ hu₁ hu₂
            have hb_surv : b.1 ∈ J_surv := (Finset.mem_sdiff.mp (Finset.mem_coe.mp b.2)).1
            obtain ⟨w₀, hw₀Pb, hw₀S⟩ := hsurv_ex b.1 hb_surv
            have hab_ne : a.1 ≠ b.1 := P.quotientGraph.ne_of_adj hab
            have hu₁w : G.Adj u₁.1 w₀ := (P.quotientGraph_adj_iff hab_ne hu₁ hw₀Pb).mp hab
            have h1 : (deleteVerts Gstar S).Adj u₁ ⟨w₀, hw₀S⟩ := by
              change Gstar.Adj u₁.1 w₀
              exact ⟨G.ne_of_adj hu₁w, Or.inr ⟨by rw [P.indexOf_eq_of_mem hu₁, P.indexOf_eq_of_mem hw₀Pb]; exact hab_ne, hu₁w⟩⟩
            exact h1.reachable.trans (ih ⟨w₀, hw₀S⟩ u₂ hw₀Pb hu₂)
        obtain ⟨w⟩ := hreachQ
        exact hlift_walk w ⟨v, hvS⟩ ⟨x, hxS⟩ hvPi (P.mem_part_indexOf x)
    have hfin_src : Finite Src := by
      have : Finite Q_conn.ConnectedComponent :=
        Finite.of_surjective Q_conn.connectedComponentMk (fun c => c.exists_rep)
      let _instF1 : Fintype Q_conn.ConnectedComponent := Fintype.ofFinite _
      exact Finite.of_fintype Src
    have hcard_le : Nat.card (deleteVerts Gstar S).ConnectedComponent ≤ Nat.card Src :=
      Nat.card_le_card_of_surjective φ hφ_surj
    have hcard_src : Nat.card Src = ω_conn + ∑ i ∈ J_iso, m i := by
      have : Finite Q_conn.ConnectedComponent :=
        Finite.of_surjective Q_conn.connectedComponentMk (fun c => c.exists_rep)
      let _instF1 : Fintype Q_conn.ConnectedComponent := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, ← Nat.card_eq_fintype_card]
      congr 1
      rw [Fintype.card_sigma, Finset.univ_eq_attach]
      simpa [m, Fintype.card_coe] using
        (Finset.sum_attach J_iso (fun i => (B_surv i).card))
    unfold numComponents
    omega
  -- STEP B: Choose witness cuts R_i for i ∈ J_big, form T in G, and lower-bound c(G - T).
  have hBig_k2 : ∀ i ∈ J_big, 2 ≤ k i := fun i hi =>
    le_trans (Finset.mem_filter.mp hi).2 (hm_le_k i)
  let R_of : ∀ i : Fin s, 2 ≤ k i → Finset (P.part i : Set V) :=
    fun i hi => Classical.choose (hCut i hi)
  have hR_spec : ∀ (i : Fin s) (hi : 2 ≤ k i),
      2 ≤ numComponents (deleteVerts (G.induce (P.part i : Set V)) (R_of i hi)) ∧
      (R_of i hi).card + k i ≤
        τc * numComponents (deleteVerts (G.induce (P.part i : Set V)) (R_of i hi)) :=
    fun i hi => Classical.choose_spec (hCut i hi)
  let R_lift : Fin s → Finset V := fun i =>
    if hi : i ∈ J_big then (R_of i (hBig_k2 i hi)).image Subtype.val else ∅
  have hR_lift_sub : ∀ i : Fin s, R_lift i ⊆ P.part i := by
    intro i v hv
    dsimp only [R_lift] at hv
    split_ifs at hv with hi
    · rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
      exact Finset.mem_coe.mp x.2
    · exact absurd hv (Finset.notMem_empty v)
  have hR_lift_card : ∀ (i : Fin s) (hi : i ∈ J_big),
      (R_lift i).card = (R_of i (hBig_k2 i hi)).card := by
    intro i hi
    simp only [R_lift, hi, ↓reduceDIte]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  let T : Finset V := J_del.biUnion P.part ∪ J_big.biUnion R_lift
  have hT_card : T.card ≤ S.card + ∑ i ∈ J_big, (R_lift i).card := by
    have hdel_sub : J_del.biUnion P.part ⊆ S := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      exact (Finset.mem_filter.mp hi).2 hvi
    calc T.card ≤ (J_del.biUnion P.part).card + (J_big.biUnion R_lift).card :=
          Finset.card_union_le _ _
      _ ≤ S.card + ∑ i ∈ J_big, (R_lift i).card :=
          Nat.add_le_add (Finset.card_le_card hdel_sub) Finset.card_biUnion_le
  -- Lower bound numComponents (deleteVerts G T) via a surjective component-invariant labeling.
  let ω_i : ∀ i : J_big, ℕ := fun i =>
    numComponents (deleteVerts (G.induce (P.part i.1 : Set V)) (R_of i.1 (hBig_k2 i.1 i.2)))
  let LType := Q_conn.ConnectedComponent ⊕ J_one ⊕
    ((i : J_big) × (deleteVerts (G.induce (P.part i.1 : Set V)) (R_of i.1 (hBig_k2 i.1 i.2))).ConnectedComponent)
  have hLower : ω_conn + J_one.card + ∑ i ∈ J_big.attach, ω_i i ≤ numComponents (deleteVerts G T) := by
    have hv_not_del : ∀ v : V, v ∉ T → P.indexOf v ∈ J_surv := by
      intro v hvT
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hdel => hvT ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P.indexOf v, hdel, P.mem_part_indexOf v⟩)
    let label : {v : V // v ∉ T} → LType := fun x =>
      let i := P.indexOf x.1
      have hi_surv : i ∈ J_surv := hv_not_del x.1 x.2
      if hi_conn : i ∈ J_conn then
        Sum.inl (Q_conn.connectedComponentMk ⟨i, Finset.mem_coe.mpr hi_conn⟩)
      else if hi_one : i ∈ J_one then
        Sum.inr (Sum.inl ⟨i, hi_one⟩)
      else
        have hi_big : i ∈ J_big := by
          have hi_iso : i ∈ J_iso := by
            by_contra hni
            exact hi_conn (Finset.mem_sdiff.mpr ⟨hi_surv, hni⟩)
          rw [hJ_iso_split] at hi_iso
          exact (Finset.mem_union.mp hi_iso).resolve_right hi_one
        have hx_not_R : (⟨x.1, Finset.mem_coe.mpr (P.mem_part_indexOf x.1)⟩ : (P.part i : Set V)) ∉
            R_of i (hBig_k2 i hi_big) := by
          intro hxR
          apply x.2
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_big, ?_⟩)
          simp only [R_lift, hi_big, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨⟨x.1, Finset.mem_coe.mpr (P.mem_part_indexOf x.1)⟩, hxR, rfl⟩
        Sum.inr (Sum.inr ⟨⟨i, hi_big⟩,
          (deleteVerts (G.induce (P.part i : Set V)) (R_of i (hBig_k2 i hi_big))).connectedComponentMk
            ⟨⟨x.1, Finset.mem_coe.mpr (P.mem_part_indexOf x.1)⟩, hx_not_R⟩⟩)
    have hlabel_adj : ∀ a b : {v : V // v ∉ T}, (deleteVerts G T).Adj a b → label a = label b := by
      intro a b hab
      have ha_surv := hv_not_del a.1 a.2
      have hb_surv := hv_not_del b.1 b.2
      by_cases hsame : P.indexOf a.1 = P.indexOf b.1
      · by_cases ha_c : P.indexOf a.1 ∈ J_conn
        · have hb_c : P.indexOf b.1 ∈ J_conn := hsame ▸ ha_c
          simp only [label, ha_c, hb_c, ↓reduceDIte]
          congr 1
          exact congrArg Q_conn.connectedComponentMk (Subtype.ext hsame)
        · have hb_c : P.indexOf b.1 ∉ J_conn := fun h => ha_c (hsame.symm ▸ h)
          by_cases ha_o : P.indexOf a.1 ∈ J_one
          · have hb_o : P.indexOf b.1 ∈ J_one := hsame ▸ ha_o
            simp only [label, ha_c, hb_c, ha_o, hb_o, ↓reduceDIte]
            exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext hsame)
          · have hb_o : P.indexOf b.1 ∉ J_one := fun h => ha_o (hsame.symm ▸ h)
            have ha_big : P.indexOf a.1 ∈ J_big := by
              have ha_iso : P.indexOf a.1 ∈ J_iso := by
                by_contra hni; exact ha_c (Finset.mem_sdiff.mpr ⟨ha_surv, hni⟩)
              rw [hJ_iso_split] at ha_iso
              exact (Finset.mem_union.mp ha_iso).resolve_right ha_o
            have hb_big : P.indexOf b.1 ∈ J_big := hsame ▸ ha_big
            simp only [label, ha_c, hb_c, ha_o, hb_o, ↓reduceDIte]
            congr 2
            apply Sigma.ext (Subtype.ext hsame)
            have hheq : ∀ (i₁ i₂ : Fin s) (h : i₁ = i₂) (hi₁ : i₁ ∈ J_big) (hi₂ : i₂ ∈ J_big)
                (x₁ : {z : (P.part i₁ : Set V) // z ∉ R_of i₁ (hBig_k2 i₁ hi₁)})
                (x₂ : {z : (P.part i₂ : Set V) // z ∉ R_of i₂ (hBig_k2 i₂ hi₂)}),
                G.Adj x₁.1.1 x₂.1.1 →
                HEq ((deleteVerts (G.induce (P.part i₁ : Set V)) (R_of i₁ (hBig_k2 i₁ hi₁))).connectedComponentMk x₁)
                    ((deleteVerts (G.induce (P.part i₂ : Set V)) (R_of i₂ (hBig_k2 i₂ hi₂))).connectedComponentMk x₂) := by
              intro i₁ i₂ h
              subst h
              intro hi₁ hi₂ x₁ x₂ hadj
              exact heq_of_eq (SimpleGraph.ConnectedComponent.sound (show (deleteVerts (G.induce (P.part i₁ : Set V)) (R_of i₁ (hBig_k2 i₁ hi₁))).Adj x₁ x₂ from hadj).reachable)
            exact hheq (P.indexOf a.1) (P.indexOf b.1) hsame ha_big hb_big _ _ hab
      · -- Different surviving modules connected by an edge -> both in J_conn and adjacent in Q_conn!
        have hadjQ : P.quotientGraph.Adj (P.indexOf a.1) (P.indexOf b.1) :=
          (P.quotientGraph_adj_iff hsame (P.mem_part_indexOf a.1) (P.mem_part_indexOf b.1)).mpr hab
        have ha_conn : P.indexOf a.1 ∈ J_conn :=
          Finset.mem_sdiff.mpr ⟨ha_surv, fun h => (Finset.mem_filter.mp h).2 _ hb_surv hadjQ⟩
        have hb_conn : P.indexOf b.1 ∈ J_conn :=
          Finset.mem_sdiff.mpr ⟨hb_surv, fun h => (Finset.mem_filter.mp h).2 _ ha_surv hadjQ.symm⟩
        simp only [label, ha_conn, hb_conn, ↓reduceDIte]
        congr 1
        exact SimpleGraph.ConnectedComponent.sound (show Q_conn.Adj ⟨_, _⟩ ⟨_, _⟩ from hadjQ).reachable
    have hlabel_reach : ∀ a b : {v : V // v ∉ T},
        (deleteVerts G T).Reachable a b → label a = label b := by
      intro a b ⟨w⟩
      induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hlabel_adj _ _ hadj).trans ih
    let ψ : (deleteVerts G T).ConnectedComponent → LType :=
      Quot.lift label (fun a b h => hlabel_reach a b h)
    have hψ_surj : Function.Surjective ψ := by
      intro y
      rcases y with c | (⟨i, hi_one⟩ | ⟨⟨i, hi_big⟩, comp⟩)
      · obtain ⟨⟨i, hi_conn⟩, rfl⟩ := c.exists_rep
        obtain ⟨v, hvPi⟩ := P.nonempty i
        have hi_conn' : i ∈ J_conn := Finset.mem_coe.mp hi_conn
        have hvT : v ∉ T := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne; exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi hvj
            exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi_conn').1).2 (hij ▸ hj)
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi (hR_lift_sub j hvj)
            exact (Finset.mem_sdiff.mp hi_conn').2 (hij ▸ Finset.filter_subset _ J_iso hj)
        refine ⟨(deleteVerts G T).connectedComponentMk ⟨v, hvT⟩, ?_⟩
        change label ⟨v, hvT⟩ = _
        have hidx : P.indexOf v = i := P.indexOf_eq_of_mem hvPi
        simp only [label, hidx, hi_conn', ↓reduceDIte]
        rfl
      · obtain ⟨v, hvPi⟩ := P.nonempty i
        have hi_iso : i ∈ J_iso := Finset.filter_subset _ J_iso hi_one
        have hi_not_conn : i ∉ J_conn := fun h => (Finset.mem_sdiff.mp h).2 hi_iso
        have hi_not_big : i ∉ J_big := Finset.disjoint_right.mp hJ_big_one_disj hi_one
        have hvT : v ∉ T := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne; exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi hvj
            exact (Finset.mem_sdiff.mp (Finset.filter_subset _ J_surv hi_iso)).2 (hij ▸ hj)
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi (hR_lift_sub j hvj)
            exact hi_not_big (hij ▸ hj)
        refine ⟨(deleteVerts G T).connectedComponentMk ⟨v, hvT⟩, ?_⟩
        change label ⟨v, hvT⟩ = _
        have hidx : P.indexOf v = i := P.indexOf_eq_of_mem hvPi
        simp only [label, hidx, hi_not_conn, hi_one, ↓reduceDIte]
      · obtain ⟨⟨⟨v, hvPi⟩, hvR⟩, rfl⟩ := comp.exists_rep
        have hvPi' : v ∈ P.part i := Finset.mem_coe.mp hvPi
        have hi_iso : i ∈ J_iso := Finset.filter_subset _ J_iso hi_big
        have hi_not_conn : i ∉ J_conn := fun h => (Finset.mem_sdiff.mp h).2 hi_iso
        have hi_not_one : i ∉ J_one := Finset.disjoint_left.mp hJ_big_one_disj hi_big
        have hvT : v ∉ T := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne; exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi' hvj
            exact (Finset.mem_sdiff.mp (Finset.filter_subset _ J_surv hi_iso)).2 (hij ▸ hj)
          · rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hvj⟩
            have hij : i = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (P.disjoint i j hne) hvPi' (hR_lift_sub j hvj)
            subst hij
            simp only [R_lift, hi_big, ↓reduceDIte, Finset.mem_image] at hvj
            rcases hvj with ⟨x, hxR, hxv⟩
            have : x = ⟨v, hvPi⟩ := Subtype.ext hxv
            exact hvR (this ▸ hxR)
        refine ⟨(deleteVerts G T).connectedComponentMk ⟨v, hvT⟩, ?_⟩
        change label ⟨v, hvT⟩ = _
        have hidx : P.indexOf v = i := P.indexOf_eq_of_mem hvPi'
        simp only [label, hidx, hi_not_conn, hi_not_one, ↓reduceDIte]
        congr 2
        apply Sigma.ext (Subtype.ext hidx)
        have hcast : ∀ (i₁ i₂ : Fin s) (h : i₁ = i₂) (hi₁ : i₁ ∈ J_big) (hi₂ : i₂ ∈ J_big)
            (x₁ : {z : (P.part i₁ : Set V) // z ∉ R_of i₁ (hBig_k2 i₁ hi₁)})
            (x₂ : {z : (P.part i₂ : Set V) // z ∉ R_of i₂ (hBig_k2 i₂ hi₂)}),
            x₁.1.1 = x₂.1.1 →
            HEq ((deleteVerts (G.induce (P.part i₁ : Set V)) (R_of i₁ (hBig_k2 i₁ hi₁))).connectedComponentMk x₁)
                ((deleteVerts (G.induce (P.part i₂ : Set V)) (R_of i₂ (hBig_k2 i₂ hi₂))).connectedComponentMk x₂) := by
          intro i₁ i₂ h; subst h; intro hi₁ hi₂ x₁ x₂ hval
          have : x₁ = x₂ := Subtype.ext (Subtype.ext hval)
          rw [this]
        exact hcast (P.indexOf v) i hidx (hidx.symm ▸ hi_big) hi_big _ _ rfl
    have hfin_dom : Finite (deleteVerts G T).ConnectedComponent :=
      Finite.of_surjective (deleteVerts G T).connectedComponentMk (fun c => c.exists_rep)
    have hcard_le : Nat.card LType ≤ Nat.card (deleteVerts G T).ConnectedComponent :=
      Nat.card_le_card_of_surjective ψ hψ_surj
    have hcard_L : Nat.card LType = ω_conn + J_one.card + ∑ i ∈ J_big.attach, ω_i i := by
      have : Finite Q_conn.ConnectedComponent :=
        Finite.of_surjective Q_conn.connectedComponentMk (fun c => c.exists_rep)
      let _instF1 : Fintype Q_conn.ConnectedComponent := Fintype.ofFinite _
      have : ∀ i : J_big, Finite (deleteVerts (G.induce (P.part i.1 : Set V)) (R_of i.1 (hBig_k2 i.1 i.2))).ConnectedComponent :=
        fun i => Finite.of_surjective _ (fun c => c.exists_rep)
      let _instF2 : ∀ i : J_big, Fintype (deleteVerts (G.induce (P.part i.1 : Set V)) (R_of i.1 (hBig_k2 i.1 i.2))).ConnectedComponent :=
        fun i => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_coe, Fintype.card_sigma, ← Nat.card_eq_fintype_card]
      have hsum_eq : ∑ i : J_big, Fintype.card
          (deleteVerts (G.induce (P.part i.1 : Set V)) (R_of i.1 (hBig_k2 i.1 i.2))).ConnectedComponent =
          ∑ i ∈ J_big.attach, ω_i i := by
        rw [Finset.univ_eq_attach]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (Nat.card_eq_fintype_card).symm
      rw [hsum_eq]
      dsimp only [ω_conn, numComponents]
      omega
    unfold numComponents
    omega
  -- STEP C: Combine Step A, Step B, and (τc * t)-toughness of G on T.
  have hSum_iso : ∑ i ∈ J_iso, m i = J_one.card + ∑ i ∈ J_big.attach, m i.1 := by
    rw [hJ_iso_split, Finset.sum_union hJ_big_one_disj, add_comm]
    congr 1
    · calc ∑ i ∈ J_one, m i = ∑ _i ∈ J_one, 1 :=
            Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2)
        _ = J_one.card := by simp
    · exact (Finset.sum_attach J_big m).symm
  have hT_ge2 : 2 ≤ numComponents (deleteVerts G T) := by
    by_cases hne : J_big.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hω2 : 2 ≤ ω_i ⟨i₀, hi₀⟩ := (hR_spec i₀ (hBig_k2 i₀ hi₀)).1
      have hle_sum : ω_i ⟨i₀, hi₀⟩ ≤ ∑ i ∈ J_big.attach, ω_i i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_attach J_big ⟨i₀, hi₀⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hsum0 : ∑ i ∈ J_big.attach, m i.1 = 0 := by simp [hne]
      omega
  have hGT := hG T hT_ge2
  -- Key per-module inequality for i ∈ J_big: t * m_i + |R_lift i| ≤ τc * t * ω_i.
  have hBig_term : ∀ i ∈ J_big.attach,
      t * (m i.1 : ℝ) + ((R_lift i.1).card : ℝ) ≤ (τc : ℝ) * t * (ω_i i : ℝ) := by
    intro i _
    have hspec := (hR_spec i.1 (hBig_k2 i.1 i.2)).2
    have hcard_eq := hR_lift_card i.1 i.2
    have hm_le : (m i.1 : ℝ) ≤ (k i.1 : ℝ) := by exact_mod_cast hm_le_k i.1
    have hspecR : ((R_lift i.1).card : ℝ) + (k i.1 : ℝ) ≤ (τc : ℝ) * (ω_i i : ℝ) := by
      rw [hcard_eq]; exact_mod_cast hspec
    have hR0 : (0 : ℝ) ≤ ((R_lift i.1).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hBig_sum :
      t * (∑ i ∈ J_big.attach, (m i.1 : ℝ)) + ∑ i ∈ J_big.attach, ((R_lift i.1).card : ℝ) ≤
      (τc : ℝ) * t * (∑ i ∈ J_big.attach, (ω_i i : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hBig_term
  have hR_sum_eq : ∑ i ∈ J_big.attach, ((R_lift i.1).card : ℝ) =
      ((∑ i ∈ J_big, (R_lift i).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_attach J_big (fun i => ((R_lift i).card : ℝ))
  have hUpR : (numComponents (deleteVerts Gstar S) : ℝ) ≤
      (ω_conn : ℝ) + (J_one.card : ℝ) + ∑ i ∈ J_big.attach, (m i.1 : ℝ) := by
    have h1 : numComponents (deleteVerts Gstar S) ≤
        ω_conn + J_one.card + ∑ i ∈ J_big.attach, m i.1 := by omega
    exact_mod_cast h1
  have hLoR : (ω_conn : ℝ) + (J_one.card : ℝ) + ∑ i ∈ J_big.attach, (ω_i i : ℝ) ≤
      (numComponents (deleteVerts G T) : ℝ) := by
    exact_mod_cast hLower
  have hTR : (T.card : ℝ) ≤ (S.card : ℝ) + ((∑ i ∈ J_big, (R_lift i).card : ℕ) : ℝ) := by
    exact_mod_cast hT_card
  have hτcR : (1 : ℝ) ≤ (τc : ℝ) := by exact_mod_cast hτc
  have hnonneg_c : (0 : ℝ) ≤ (ω_conn : ℝ) + (J_one.card : ℝ) := by positivity
  have h1 : t * ((ω_conn : ℝ) + (J_one.card : ℝ)) ≤
      (τc : ℝ) * t * ((ω_conn : ℝ) + (J_one.card : ℝ)) := by
    have hlt : t ≤ (τc : ℝ) * t := by nlinarith
    exact mul_le_mul_of_nonneg_right hlt hnonneg_c
  have h2 : (τc : ℝ) * t * ((ω_conn : ℝ) + (J_one.card : ℝ) + ∑ i ∈ J_big.attach, (ω_i i : ℝ)) ≤
      (τc : ℝ) * t * (numComponents (deleteVerts G T) : ℝ) :=
    mul_le_mul_of_nonneg_left hLoR (by nlinarith)
  have h3 : t * (numComponents (deleteVerts Gstar S) : ℝ) ≤
      t * ((ω_conn : ℝ) + (J_one.card : ℝ) + ∑ i ∈ J_big.attach, (m i.1 : ℝ)) :=
    mul_le_mul_of_nonneg_left hUpR (by linarith)
  linarith

/-! ### Run-Slicing Lifting Engine (Hamilton Cycles and Hamilton Paths) -/

/-- Split a list into maximal contiguous monochromatic runs under `blk`. -/
private def splitRuns {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) : List V → List (List V)
  | [] => []
  | x :: t =>
    match splitRuns blk t with
    | [] => [[x]]
    | r :: rs =>
      match r with
      | [] => [x] :: rs
      | y :: ys =>
        if blk x = blk y then (x :: y :: ys) :: rs
        else [x] :: (y :: ys) :: rs

private lemma splitRuns_ne_nil_mem {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) :
    ∀ (L : List V) (r : List V), r ∈ splitRuns blk L → r ≠ []
  | [], _, hr => by simp [splitRuns] at hr
  | x :: t, r, hr => by
    simp only [splitRuns] at hr
    cases hst : splitRuns blk t with
    | nil =>
      rw [hst] at hr
      simp only [List.mem_singleton] at hr
      subst hr; exact List.cons_ne_nil _ _
    | cons r0 rs =>
      rw [hst] at hr
      have hr0_ne : r0 ≠ [] := splitRuns_ne_nil_mem blk t r0 (hst ▸ List.mem_cons_self)
      cases r0 with
      | nil => exact absurd rfl hr0_ne
      | cons y ys =>
        dsimp only at hr
        split_ifs at hr with hxy
        · rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact splitRuns_ne_nil_mem blk t r (hst ▸ List.mem_cons_of_mem _ hmem)
        · rcases List.mem_cons.mp hr with rfl | hmem
          · exact List.cons_ne_nil _ _
          · exact splitRuns_ne_nil_mem blk t r (hst ▸ hmem)

private lemma splitRuns_flatten {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) :
    ∀ (L : List V), (splitRuns blk L).flatten = L
  | [] => rfl
  | x :: t => by
    have ih := splitRuns_flatten blk t
    simp only [splitRuns]
    cases hst : splitRuns blk t with
    | nil =>
      rw [hst] at ih
      simp [← ih]
    | cons r0 rs =>
      have hr0_ne : r0 ≠ [] := splitRuns_ne_nil_mem blk t r0 (hst ▸ List.mem_cons_self)
      cases r0 with
      | nil => exact absurd rfl hr0_ne
      | cons y ys =>
        rw [hst] at ih
        dsimp only
        split_ifs
        · simpa [List.flatten_cons] using ih
        · simpa [List.flatten_cons] using ih

private lemma splitRuns_mono {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) :
    ∀ (L : List V) (r : List V), r ∈ splitRuns blk L → ∀ a ∈ r, ∀ b ∈ r, blk a = blk b
  | [], _, hr => by simp [splitRuns] at hr
  | x :: t, r, hr => by
    simp only [splitRuns] at hr
    cases hst : splitRuns blk t with
    | nil =>
      rw [hst] at hr
      simp only [List.mem_singleton] at hr
      subst hr
      intro a ha b hb
      rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
    | cons r0 rs =>
      have hr0_ne : r0 ≠ [] := splitRuns_ne_nil_mem blk t r0 (hst ▸ List.mem_cons_self)
      cases r0 with
      | nil => exact absurd rfl hr0_ne
      | cons y ys =>
        rw [hst] at hr
        dsimp only at hr
        split_ifs at hr with hxy
        · rcases List.mem_cons.mp hr with rfl | hmem
          · have hmono0 := splitRuns_mono blk t (y :: ys) (hst ▸ List.mem_cons_self)
            intro a ha b hb
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact hxy.trans (hmono0 y List.mem_cons_self b hb')
            · exact (hmono0 a ha' y List.mem_cons_self).trans hxy.symm
            · exact hmono0 a ha' b hb'
          · exact splitRuns_mono blk t r (hst ▸ List.mem_cons_of_mem _ hmem)
        · rcases List.mem_cons.mp hr with rfl | hmem
          · intro a ha b hb
            rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb]
          · exact splitRuns_mono blk t r (hst ▸ hmem)

private lemma splitRuns_adj_ne_blk {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) :
    ∀ (L : List V), (splitRuns blk L).IsChain
      (fun r₁ r₂ => ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y)
  | [] => List.isChain_nil
  | x :: t => by
    have ih := splitRuns_adj_ne_blk blk t
    simp only [splitRuns]
    cases hst : splitRuns blk t with
    | nil => exact List.isChain_singleton _
    | cons r0 rs =>
      have hr0_ne : r0 ≠ [] := splitRuns_ne_nil_mem blk t r0 (hst ▸ List.mem_cons_self)
      cases r0 with
      | nil => exact absurd rfl hr0_ne
      | cons y ys =>
        rw [hst] at ih
        have hmono0 := splitRuns_mono blk t (y :: ys) (hst ▸ List.mem_cons_self)
        dsimp only
        split_ifs with hxy
        · cases rs with
          | nil => exact List.isChain_singleton _
          | cons r1 rs' =>
            rw [List.isChain_cons_cons] at ih ⊢
            refine ⟨?_, ih.2⟩
            intro a ha b hb
            rcases List.mem_cons.mp ha with rfl | ha'
            · rw [hxy]; exact ih.1 y List.mem_cons_self b hb
            · exact ih.1 a ha' b hb
        · rw [List.isChain_cons_cons]
          refine ⟨?_, ih⟩
          intro a ha b hb
          rw [List.mem_singleton.mp ha]
          rw [← hmono0 y List.mem_cons_self b hb]
          exact hxy

/-- Consecutive runs in a partition of an `R`-chain have `R`-adjacent boundary vertices. -/
private lemma isChain_boundary_of_flatten {R : V → V → Prop} :
    ∀ (runs : List (List V)), (∀ r ∈ runs, r ≠ []) → runs.flatten.IsChain R →
      runs.IsChain (fun r₁ r₂ => ∃ h₁ : r₁ ≠ [], ∃ h₂ : r₂ ≠ [], R (r₁.getLast h₁) (r₂.head h₂))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | r₁ :: r₂ :: rs, hne, hch => by
    rw [List.isChain_cons_cons]
    have hr₁ : r₁ ≠ [] := hne r₁ List.mem_cons_self
    have hr₂ : r₂ ≠ [] := hne r₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [List.flatten_cons] at hch
    have hsplit := List.isChain_append.mp hch
    have htail := isChain_boundary_of_flatten (r₂ :: rs)
      (fun r hr => hne r (List.mem_cons_of_mem _ hr)) hsplit.2.1
    refine ⟨⟨hr₁, hr₂, ?_⟩, htail⟩
    have hhd_rest : (r₂ :: rs).flatten.head? = some (r₂.head hr₂) := by
      rw [List.flatten_cons]
      cases r₂ with
      | nil => exact absurd rfl hr₂
      | cons z zs => rfl
    exact hsplit.2.2 (r₁.getLast hr₁) (by rw [List.getLast?_eq_some_getLast hr₁]; rfl)
      (r₂.head hr₂) hhd_rest

/-- Head of flattened nonempty runs equals head of the first run. -/
private lemma head_flatten_of_ne_nil :
    ∀ (runs : List (List V)) (hruns : runs ≠ []) (hne : ∀ r ∈ runs, r ≠ []),
      ∃ hflat : runs.flatten ≠ [],
        runs.flatten.head hflat = (runs.head hruns).head (hne _ (List.head_mem hruns))
  | [], hruns, _ => absurd rfl hruns
  | r :: rs, _, hne => by
    have hr : r ≠ [] := hne r List.mem_cons_self
    cases r with
    | nil => exact absurd rfl hr
    | cons x xs =>
      exact ⟨List.cons_ne_nil _ _, rfl⟩

/-- Last element of flattened nonempty runs equals last element of the last run. -/
private lemma getLast_flatten_of_ne_nil :
    ∀ (runs : List (List V)) (hruns : runs ≠ []) (hne : ∀ r ∈ runs, r ≠ []),
      ∃ hflat : runs.flatten ≠ [],
        runs.flatten.getLast hflat = (runs.getLast hruns).getLast (hne _ (List.getLast_mem hruns))
  | [], hruns, _ => absurd rfl hruns
  | [r], _, hne => by
    have hr : r ≠ [] := hne r List.mem_cons_self
    refine ⟨by simpa using hr, ?_⟩
    simp
  | r₁ :: r₂ :: rs, _, hne => by
    have hne_tail : ∀ r ∈ r₂ :: rs, r ≠ [] := fun r hr => hne r (List.mem_cons_of_mem _ hr)
    obtain ⟨hflat_t, hlast_t⟩ := getLast_flatten_of_ne_nil (r₂ :: rs) (List.cons_ne_nil _ _) hne_tail
    refine ⟨by rw [List.flatten_cons]; exact List.append_ne_nil_of_right_ne_nil r₁ hflat_t, ?_⟩
    have h1 : (r₁ :: r₂ :: rs).flatten.getLast
        (by rw [List.flatten_cons]; exact List.append_ne_nil_of_right_ne_nil r₁ hflat_t) =
        (r₂ :: rs).flatten.getLast hflat_t := by
      have hne_app : r₁ ++ (r₂ :: rs).flatten ≠ [] := List.append_ne_nil_of_right_ne_nil r₁ hflat_t
      have hgl_app := List.getLast_append_of_ne_nil (l := r₁) (l' := (r₂ :: rs).flatten) hne_app hflat_t
      simpa [List.flatten_cons] using hgl_app
    rw [h1, hlast_t]
    simp [List.getLast_cons (List.cons_ne_nil r₂ rs)]

/-- Total length demanded from block `b` by a list of monochromatic runs. -/
private def runDemand {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx)
    (runs : List (List V)) (b : BIdx) : ℕ :=
  match runs with
  | [] => 0
  | r :: rs =>
    match r with
    | [] => runDemand blk rs b
    | x :: _ => (if blk x = b then r.length else 0) + runDemand blk rs b

/-- Total length demanded from block `b` equals the count of block-`b` elements in `runs.flatten`. -/
private lemma runDemand_eq_count {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx) :
    ∀ (runs : List (List V)),
      (∀ r ∈ runs, ∀ a ∈ r, ∀ b ∈ r, blk a = blk b) →
      ∀ b : BIdx, runDemand blk runs b = (runs.flatten.filter (fun v => decide (blk v = b))).length
  | [], _, _ => rfl
  | r :: rs, hmono, b => by
    have ih := runDemand_eq_count blk rs (fun r' hr' => hmono r' (List.mem_cons_of_mem _ hr')) b
    cases r with
    | nil => simpa [runDemand] using ih
    | cons x xs =>
      have hmr := hmono (x :: xs) List.mem_cons_self
      simp only [runDemand, List.flatten_cons, List.filter_append, List.length_append]
      rw [ih]
      congr 1
      by_cases hxb : blk x = b
      · rw [if_pos hxb]
        have hall : ∀ v ∈ x :: xs, decide (blk v = b) = true := fun v hv => by
          rw [decide_eq_true_eq, ← hmr x List.mem_cons_self v hv]; exact hxb
        rw [List.filter_eq_self.mpr hall]
      · rw [if_neg hxb]
        have hnone : ∀ v ∈ x :: xs, decide (blk v = b) = false := fun v hv => by
          rw [decide_eq_false_iff_not, ← hmr x List.mem_cons_self v hv]; exact hxb
        have hemp : (x :: xs).filter (fun v => decide (blk v = b)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v hv; simp [hnone v hv]
        simp [hemp]

/-- Replace each monochromatic run of block `b` by the next contiguous slice of `rem b`. -/
private def replaceRuns {BIdx : Type*} [DecidableEq BIdx] (blk : V → BIdx)
    (rem : BIdx → List V) : List (List V) → List (List V)
  | [] => []
  | r :: rs =>
    match r with
    | [] => []
    | x :: _ =>
      let b := blk x
      (rem b).take r.length ::
        replaceRuns blk (Function.update rem b ((rem b).drop r.length)) rs

/-- Core invariant of `replaceRuns`: element multiplicities, chain validity, head, and last. -/
private lemma replaceRuns_spec {BIdx : Type*} [DecidableEq BIdx] [DecidableEq V]
    {G : SimpleGraph V} (blk : V → BIdx) :
    ∀ (runs : List (List V)) (rem : BIdx → List V)
      (hne : ∀ r ∈ runs, r ≠ []),
      (∀ r ∈ runs, ∀ a ∈ r, ∀ b ∈ r, blk a = blk b) →
      (∀ b : BIdx, (rem b).length = runDemand blk runs b) →
      (∀ b : BIdx, (rem b).IsChain G.Adj) →
      (∀ b : BIdx, ∀ v ∈ rem b, blk v = b) →
      runs.IsChain (fun r₁ r₂ =>
        ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y ∧ ∀ u v, blk u = blk x → blk v = blk y → G.Adj u v) →
      let out := replaceRuns blk rem runs
      (∀ r' ∈ out, r' ≠ []) ∧
      (∀ v : V, out.flatten.count v = (rem (blk v)).count v) ∧
      out.flatten.IsChain G.Adj ∧
      (∀ (hr : runs ≠ []),
        ∃ hflat : out.flatten ≠ [],
          ∃ hrem : rem (blk ((runs.head hr).head (hne _ (List.head_mem hr)))) ≠ [],
            out.flatten.head hflat = (rem (blk ((runs.head hr).head (hne _ (List.head_mem hr))))).head hrem ∧
            blk (out.flatten.head hflat) = blk ((runs.head hr).head (hne _ (List.head_mem hr)))) ∧
      (∀ (hr : runs ≠ []),
        ∃ hflat : out.flatten ≠ [],
          ∃ hrem : rem (blk ((runs.getLast hr).getLast (hne _ (List.getLast_mem hr)))) ≠ [],
            out.flatten.getLast hflat = (rem (blk ((runs.getLast hr).getLast (hne _ (List.getLast_mem hr))))).getLast hrem ∧
            blk (out.flatten.getLast hflat) = blk ((runs.getLast hr).getLast (hne _ (List.getLast_mem hr)))) := by
  intro runs
  induction runs with
  | nil =>
    intro rem _ _ hbal _ _ _
    refine ⟨by simp [replaceRuns], ?_, List.isChain_nil,
      fun hr => absurd rfl hr, fun hr => absurd rfl hr⟩
    intro v
    have h0 : (rem (blk v)).length = 0 := hbal (blk v)
    rw [List.length_eq_zero_iff.mp h0]
    rfl
  | cons r rs ih =>
    intro rem hne hmono hbal hch_rem hblk_rem hstep
    have hr_ne : r ≠ [] := hne r List.mem_cons_self
    rcases r with _ | ⟨x, xs⟩
    · exact absurd rfl hr_ne
    · let b := blk x
      let n := (x :: xs).length
      let seg := (rem b).take n
      let rem' := Function.update rem b ((rem b).drop n)
      have hn_pos : 0 < n := by simp [n]
      have hn_le : n ≤ (rem b).length := by
        have hb := hbal b
        simp only [runDemand, b, ↓reduceIte] at hb
        dsimp only [b, n] at hb ⊢
        omega
      have hseg_len : seg.length = n := List.length_take_of_le hn_le
      have hseg_ne : seg ≠ [] := fun h => by
        have := congrArg List.length h
        simp only [hseg_len, List.length_nil] at this
        omega
      have hrem_b_ne : rem b ≠ [] := fun h => by
        have := congrArg List.length h
        simp only [List.length_nil] at this
        omega
      have hseg_ch : seg.IsChain G.Adj := isChain_take (hch_rem b) n
      have hseg_blk : ∀ v ∈ seg, blk v = b := fun v hv => hblk_rem b v (List.mem_of_mem_take hv)
      have hbal' : ∀ c : BIdx, (rem' c).length = runDemand blk rs c := by
        intro c
        dsimp only [rem']
        by_cases hcb : c = b
        · subst hcb
          rw [Function.update_self, List.length_drop]
          have hb := hbal b
          simp only [runDemand, b, ↓reduceIte] at hb
          dsimp only [b, n] at hb ⊢
          omega
        · rw [Function.update_of_ne hcb]
          have hc := hbal c
          have hbc : b ≠ c := Ne.symm hcb
          simp only [runDemand, b, hbc, ↓reduceIte, zero_add] at hc
          exact hc
      have hch_rem' : ∀ c : BIdx, (rem' c).IsChain G.Adj := by
        intro c
        dsimp only [rem']
        by_cases hcb : c = b
        · subst hcb; rw [Function.update_self]; exact isChain_drop (hch_rem b) n
        · rw [Function.update_of_ne hcb]; exact hch_rem c
      have hblk_rem' : ∀ c : BIdx, ∀ v ∈ rem' c, blk v = c := by
        intro c v hv
        dsimp only [rem'] at hv
        by_cases hcb : c = b
        · subst hcb
          rw [Function.update_self] at hv
          exact hblk_rem b v (List.mem_of_mem_drop hv)
        · rw [Function.update_of_ne hcb] at hv
          exact hblk_rem c v hv
      have hne_rs : ∀ r' ∈ rs, r' ≠ [] := fun r' hr' => hne r' (List.mem_cons_of_mem _ hr')
      have hmono_rs : ∀ r' ∈ rs, ∀ a ∈ r', ∀ c ∈ r', blk a = blk c :=
        fun r' hr' => hmono r' (List.mem_cons_of_mem _ hr')
      have hstep_rs := hstep.suffix (List.suffix_cons _ rs)
      obtain ⟨hout_ne, hout_cnt, hout_ch, hout_hd, hout_gl⟩ :=
        ih rem' hne_rs hmono_rs hbal' hch_rem' hblk_rem' hstep_rs
      have hout_eq : replaceRuns blk rem ((x :: xs) :: rs) = seg :: replaceRuns blk rem' rs := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- All runs in output are nonempty.
        intro r' hr'
        rw [hout_eq] at hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact hseg_ne
        · exact hout_ne r' hmem
      · -- Element count invariant!
        intro v
        rw [hout_eq, List.flatten_cons, List.count_append, hout_cnt v]
        by_cases hvb : blk v = b
        · rw [hvb]
          dsimp only [rem', seg]
          rw [Function.update_self, ← List.count_append, List.take_append_drop]
        · have h0 : seg.count v = 0 := List.count_eq_zero.mpr (fun hv => hvb (hseg_blk v hv))
          dsimp only [rem']
          rw [h0, zero_add, Function.update_of_ne hvb]
      · -- Chain invariant!
        rw [hout_eq, List.flatten_cons]
        rcases rs with _ | ⟨r2, rs'⟩
        · simp only [replaceRuns, List.flatten_nil, List.append_nil]
          exact hseg_ch
        · obtain ⟨hflat2, _, _, hblk2⟩ := hout_hd (List.cons_ne_nil r2 rs')
          rw [List.isChain_append]
          refine ⟨hseg_ch, hout_ch, ?_⟩
          intro u hu w hw
          rw [List.getLast?_eq_some_getLast hseg_ne] at hu
          rw [List.head?_eq_some_head hflat2] at hw
          simp only [Option.mem_def, Option.some.injEq] at hu hw
          subst hu; subst hw
          have hr2_ne : r2 ≠ [] := hne_rs r2 List.mem_cons_self
          have hstep12 := (List.isChain_cons_cons.mp hstep).1
          have hpair := hstep12 x List.mem_cons_self (r2.head hr2_ne) (List.head_mem hr2_ne)
          exact hpair.2 (seg.getLast hseg_ne) ((replaceRuns blk rem' (r2 :: rs')).flatten.head hflat2)
            (hseg_blk _ (List.getLast_mem hseg_ne)) (by simpa using hblk2)
      · -- Head invariant!
        intro _
        rw [hout_eq, List.flatten_cons]
        have hflat_ne : seg ++ (replaceRuns blk rem' rs).flatten ≠ [] :=
          List.append_ne_nil_of_left_ne_nil hseg_ne _
        refine ⟨hflat_ne, hrem_b_ne, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hseg_ne]
          simp only [List.head_cons]
          have hhead_take : ∀ (M : List V) (m : ℕ) (h1 : M.take m ≠ []) (h2 : M ≠ []),
              (M.take m).head h1 = M.head h2 := by
            intro M m h1 h2
            cases M with
            | nil => exact absurd rfl h2
            | cons z zs =>
              cases m with
              | zero => exact absurd rfl h1
              | succ m' => rfl
          exact hhead_take (rem b) n hseg_ne hrem_b_ne
        · rw [List.head_append_of_ne_nil hseg_ne]
          exact hseg_blk _ (List.head_mem hseg_ne)
      · -- Last invariant!
        intro _
        rw [hout_eq, List.flatten_cons]
        rcases rs with _ | ⟨r2, rs'⟩
        · simp only [replaceRuns, List.flatten_nil, List.append_nil, List.getLast_singleton]
          have hmono_x : blk ((x :: xs).getLast (List.cons_ne_nil x xs)) = b :=
            (hmono (x :: xs) List.mem_cons_self x List.mem_cons_self _
              (List.getLast_mem (List.cons_ne_nil x xs))).symm
          have hlen_eq : (rem b).length = n := by
            have hb := hbal b
            simp only [runDemand, ↓reduceIte, add_zero, b] at hb
            exact hb
          have hseg_eq : seg = rem b := by
            dsimp only [seg]
            rw [← hlen_eq, List.take_length]
          refine ⟨hseg_ne, by rw [hmono_x]; exact hrem_b_ne, ?_, ?_⟩
          · simp only [hmono_x, hseg_eq]
          · rw [hmono_x]
            exact hseg_blk _ (List.getLast_mem hseg_ne)
        · obtain ⟨hflat2, hrem'2, hgl2, hblk2⟩ := hout_gl (List.cons_ne_nil r2 rs')
          have hflat_ne : seg ++ (replaceRuns blk rem' (r2 :: rs')).flatten ≠ [] :=
            List.append_ne_nil_of_right_ne_nil seg hflat2
          let b_last := blk (((r2 :: rs').getLast (List.cons_ne_nil r2 rs')).getLast
            (hne_rs _ (List.getLast_mem (List.cons_ne_nil r2 rs'))))
          have hrem_last_ne : rem b_last ≠ [] := by
            intro hemp
            by_cases hbl : b_last = b
            · exact hrem_b_ne (hbl ▸ hemp)
            · have : rem' b_last = rem b_last := Function.update_of_ne hbl _ _
              exact hrem'2 (by simpa [b_last, this] using hemp)
          refine ⟨hflat_ne, hrem_last_ne, ?_, ?_⟩
          · rw [List.getLast_append_of_ne_nil hflat_ne hflat2]
            have hgl2' : (replaceRuns blk rem' (r2 :: rs')).flatten.getLast hflat2 =
                (rem' b_last).getLast hrem'2 := hgl2
            rw [hgl2']
            by_cases hbl : b_last = b
            · have hdrop_ne : (rem b).drop n ≠ [] := by
                have : rem' b_last = (rem b).drop n := by simp [rem', hbl]
                exact fun h => hrem'2 (this.trans h)
              have hdrop_last : ((rem b).drop n).getLast hdrop_ne = (rem b).getLast hrem_b_ne := by
                have h1 := List.take_append_drop n (rem b)
                have h2 := List.getLast_append_of_ne_nil (l := (rem b).take n) (l' := (rem b).drop n)
                  (by rw [h1]; exact hrem_b_ne) hdrop_ne
                have h3 : (((rem b).take n) ++ ((rem b).drop n)).getLast (by rw [h1]; exact hrem_b_ne) =
                    (rem b).getLast hrem_b_ne := by congr 1
                exact h2.symm.trans h3
              have hEq1 : (rem' b_last).getLast hrem'2 = ((rem b).drop n).getLast hdrop_ne := by
                congr 1; simp [rem', hbl]
              have hEq2 : (rem b).getLast hrem_b_ne = (rem b_last).getLast hrem_last_ne := by
                congr 1; exact congrArg rem hbl.symm
              simpa [List.getLast_cons (List.cons_ne_nil r2 rs')] using hEq1.trans (hdrop_last.trans hEq2)
            · simp only [rem', Function.update_of_ne hbl, List.getLast_cons (List.cons_ne_nil r2 rs')]
              rfl
          · rw [List.getLast_append_of_ne_nil hflat_ne hflat2]
            simpa [List.getLast_cons (List.cons_ne_nil r2 rs')] using hblk2

/-- **Hamilton Cycle Lifting:** if `s ≥ 2`, `3 ≤ Fintype.card V`, and `clusterGraph P k C` is
Hamiltonian, then `G` itself is Hamiltonian. -/
private lemma lift_hamiltonian_of_clusterGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ} (hs : 2 ≤ s) (hcard3 : 3 ≤ Fintype.card V)
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    (hHam : (clusterGraph P k C).IsHamiltonian) :
    G.IsHamiltonian := by
  classical
  let Gstar := clusterGraph P k C
  let blk : V → ClusterBlockIdx k := clusterBlockOf P k C
  let rem : ClusterBlockIdx k → List V := clusterBlockPath P k C
  obtain ⟨L, hL3, hLnd, hLch, hLcl, hLcov⟩ := exists_cycleList_of_isHamiltonian hcard3 hHam
  -- Since s ≥ 2, L visits at least two different modules, hence two different blocks.
  have htwo_blk : ∃ u v : V, u ∈ L ∧ v ∈ L ∧ blk u ≠ blk v := by
    obtain ⟨u, hu⟩ := P.nonempty ⟨0, by omega⟩
    obtain ⟨v, hv⟩ := P.nonempty ⟨1, by omega⟩
    refine ⟨u, v, hLcov u, hLcov v, fun heq => ?_⟩
    have h1 := congrArg Sigma.fst heq
    rw [clusterBlockOf_fst, clusterBlockOf_fst, P.indexOf_eq_of_mem hu, P.indexOf_eq_of_mem hv] at h1
    have := congrArg Fin.val h1; dsimp only at this; omega
  -- Find a rotation of L whose head and last vertices have different blocks.
  have hex_rot : ∃ r : ℕ, ∃ hne : (L.rotate r) ≠ [],
      blk ((L.rotate r).head hne) ≠ blk ((L.rotate r).getLast hne) := by
    by_contra hno
    push Not at hno
    -- If every rotation has equal head and last blocks, all adjacent cyclic vertices have the same block.
    have hconst : ∀ idx (hidx : idx < L.length), blk L[idx] = blk L[0] := by
      intro idx
      induction idx with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        let Lr := L.rotate (m + 1)
        have hLr_ne : Lr ≠ [] := by
          intro h; have := congrArg List.length h; simp only [Lr, List.length_rotate, List.length_nil] at this; omega
        have hEq := hno (m + 1) hLr_ne
        have hhd : Lr.head hLr_ne = L[m + 1] := by
          have hpos : 0 < Lr.length := by simp only [Lr, List.length_rotate]; omega
          rw [← List.getElem_zero hpos]
          simp [Lr, List.getElem_rotate, Nat.mod_eq_of_lt hm]
        have hgl : Lr.getLast hLr_ne = L[m] := by
          have hpos : Lr.length - 1 < Lr.length := by simp only [Lr, List.length_rotate]; omega
          rw [List.getLast_eq_getElem]
          simp only [Lr, List.getElem_rotate, List.length_rotate]
          congr 1
          have hmod : (L.length - 1 + (m + 1)) % L.length = m := by
            have h1 : L.length - 1 + (m + 1) = m + L.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact hmod
        rw [hhd, hgl] at hEq
        exact hEq.trans (ih (by omega))
    obtain ⟨u, v, hu, hv, huv⟩ := htwo_blk
    obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem hv
    exact huv ((hconst iu hiu).trans (hconst iv hiv).symm)
  obtain ⟨r, hL'_ne, hhd_ne_gl⟩ := hex_rot
  let L' := L.rotate r
  have hL'_nd : L'.Nodup := List.nodup_rotate.mpr hLnd
  have hL'_cov : ∀ x : V, x ∈ L' := fun x => List.mem_rotate.mpr (hLcov x)
  have hrot_pres : ∀ (M : List V), M.IsChain Gstar.Adj →
      (∀ hne : M ≠ [], Gstar.Adj (M.getLast hne) (M.head hne)) →
      ∀ n, (M.rotate n).IsChain Gstar.Adj ∧
        (∀ hne : M.rotate n ≠ [], Gstar.Adj ((M.rotate n).getLast hne) ((M.rotate n).head hne)) := by
    intro M hMch hMcl n
    induction n with
    | zero => simpa using ⟨hMch, hMcl⟩
    | succ m ih =>
      obtain ⟨hch_m, hcl_m⟩ := ih
      rw [← List.rotate_rotate]
      cases hm : M.rotate m with
      | nil => simp
      | cons a t =>
        rw [hm] at hch_m hcl_m
        cases t with
        | nil =>
          simp only [List.rotate_singleton, List.isChain_singleton, true_and]
          intro hne; exact hcl_m hne
        | cons b ts =>
          have hne_m : a :: b :: ts ≠ [] := List.cons_ne_nil _ _
          have hcl_ab := hcl_m hne_m
          simp only [List.head_cons] at hcl_ab
          rw [List.rotate_cons_succ, List.rotate_zero]
          have hbt_ch : (b :: ts).IsChain Gstar.Adj := (List.isChain_cons_cons.mp hch_m).2
          have hab : Gstar.Adj a b := (List.isChain_cons_cons.mp hch_m).1
          constructor
          · rw [List.isChain_append]
            refine ⟨hbt_ch, List.isChain_singleton a, ?_⟩
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil b ts)] at hx
            simp only [Option.mem_def, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hx; subst hy
            simpa [List.getLast_cons (List.cons_ne_nil b ts)] using hcl_ab
          · intro hne'
            have hhd' : ((b :: ts) ++ [a]).head hne' = b := by simp
            have hgl' : ((b :: ts) ++ [a]).getLast hne' = a := by simp
            rw [hhd', hgl']
            exact hab
  obtain ⟨hL'_ch, hL'_cl⟩ := hrot_pres L hLch hLcl r
  -- Split L' into maximal same-block runs and apply replaceRuns!
  let runs := splitRuns blk L'
  have hruns_ne_mem : ∀ rr ∈ runs, rr ≠ [] := splitRuns_ne_nil_mem blk L'
  have hruns_flat : runs.flatten = L' := splitRuns_flatten blk L'
  have hruns_ne : runs ≠ [] := fun h => hL'_ne (by change L' = []; rw [← hruns_flat, h]; rfl)
  have hruns_mono : ∀ rr ∈ runs, ∀ a ∈ rr, ∀ b ∈ rr, blk a = blk b := splitRuns_mono blk L'
  have hbal : ∀ b : ClusterBlockIdx k, (rem b).length = runDemand blk runs b := by
    intro b
    rw [runDemand_eq_count blk runs hruns_mono b, hruns_flat]
    have hnd_b : (rem b).Nodup := (clusterBlockPath_isPath P k C b).2.1
    have hnd_f : (L'.filter (fun v => decide (blk v = b))).Nodup := hL'_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd_b, ← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hv
      exact ⟨hL'_cov v, clusterBlockOf_eq_of_mem P k C hv⟩
    · rintro ⟨_, rfl⟩
      exact mem_clusterBlockPath_self P k C v
  -- Inter-block edges in Gstar imply full adjacency between their blocks in G.
  have hGstar_cross : ∀ x y : V, blk x ≠ blk y → Gstar.Adj x y →
      ∀ u v : V, blk u = blk x → blk v = blk y → G.Adj u v := by
    intro x y hne hadj u v hu hv
    rcases hadj.2 with hblk | ⟨hidx, hGxy⟩
    · exact absurd hblk hne
    · have hux : P.indexOf u = P.indexOf x := congrArg Sigma.fst hu
      have hvy : P.indexOf v = P.indexOf y := congrArg Sigma.fst hv
      have hQ := (P.quotientGraph_adj_iff hidx (P.mem_part_indexOf x) (P.mem_part_indexOf y)).mpr hGxy
      exact (P.quotientGraph_adj_iff hidx (hux ▸ P.mem_part_indexOf u) (hvy ▸ P.mem_part_indexOf v)).mp hQ
  have hstep : runs.IsChain (fun r₁ r₂ =>
      ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y ∧ ∀ u v, blk u = blk x → blk v = blk y → G.Adj u v) := by
    have hne_blk : runs.IsChain (fun r₁ r₂ => ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y) :=
      splitRuns_adj_ne_blk blk L'
    have hflat_ch : runs.flatten.IsChain Gstar.Adj := by rw [hruns_flat]; exact hL'_ch
    have hbd := isChain_boundary_of_flatten runs hruns_ne_mem hflat_ch
    have hcomb : ∀ {R₁ R₂ R₃ : List V → List V → Prop} {M : List (List V)},
        M.IsChain R₁ → M.IsChain R₂ →
        (∀ a ∈ M, ∀ b ∈ M, R₁ a b → R₂ a b → R₃ a b) → M.IsChain R₃ := by
      intro R₁ R₂ R₃ M
      induction M with
      | nil => intros; exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => intros; exact List.isChain_singleton _
        | cons b ts =>
          intro h1 h2 h12
          rw [List.isChain_cons_cons] at h1 h2 ⊢
          refine ⟨h12 a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) h1.1 h2.1,
            ih h1.2 h2.2 (fun x hx y hy => h12 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    refine hcomb hne_blk hbd (fun r₁ hr₁ r₂ hr₂ h1 ⟨h1ne, h2ne, hadj⟩ => ?_)
    intro x hx y hy
    refine ⟨h1 x hx y hy, fun u v hu hv => ?_⟩
    have hgl_ne_hd := h1 (r₁.getLast h1ne) (List.getLast_mem h1ne) (r₂.head h2ne) (List.head_mem h2ne)
    have hbx : blk u = blk (r₁.getLast h1ne) := hu.trans (hruns_mono r₁ hr₁ x hx _ (List.getLast_mem h1ne))
    have hby : blk v = blk (r₂.head h2ne) := hv.trans (hruns_mono r₂ hr₂ y hy _ (List.head_mem h2ne))
    exact hGstar_cross (r₁.getLast h1ne) (r₂.head h2ne) hgl_ne_hd hadj u v hbx hby
  have hch_rem : ∀ b : ClusterBlockIdx k, (rem b).IsChain G.Adj :=
    fun b => (clusterBlockPath_isPath P k C b).2.2
  have hblk_rem : ∀ b : ClusterBlockIdx k, ∀ v ∈ rem b, blk v = b :=
    fun b v hv => clusterBlockOf_eq_of_mem P k C hv
  obtain ⟨_, hout_cnt, hout_ch, hout_hd, hout_gl⟩ :=
    replaceRuns_spec blk runs rem hruns_ne_mem hruns_mono hbal hch_rem hblk_rem hstep
  let LG := (replaceRuns blk rem runs).flatten
  have hcnt1 : ∀ v : V, LG.count v = 1 := by
    intro v
    rw [hout_cnt v]
    have hnd_b : (rem (blk v)).Nodup := (clusterBlockPath_isPath P k C (blk v)).2.1
    have hmem_b : v ∈ rem (blk v) := mem_clusterBlockPath_self P k C v
    exact List.count_eq_one_of_mem hnd_b hmem_b
  have hLG_nd : LG.Nodup := List.nodup_iff_count_le_one.mpr (fun v => by rw [hcnt1 v])
  have hLG_cov : ∀ v : V, v ∈ LG := fun v => List.count_pos_iff.mp (by rw [hcnt1 v]; omega)
  have hLG_len : 3 ≤ LG.length := by
    have hto : LG.toFinset = Finset.univ := by ext v; simp [hLG_cov v]
    have hlen : LG.length = Fintype.card V := by
      rw [← List.toFinset_card_of_nodup hLG_nd, hto, Finset.card_univ]
    omega
  obtain ⟨hflat_ne1, _, _, hblk_hd⟩ := hout_hd hruns_ne
  obtain ⟨hflat_ne2, _, _, hblk_gl⟩ := hout_gl hruns_ne
  obtain ⟨hflat_orig1, hhd_orig⟩ := head_flatten_of_ne_nil runs hruns_ne hruns_ne_mem
  obtain ⟨hflat_orig2, hgl_orig⟩ := getLast_flatten_of_ne_nil runs hruns_ne hruns_ne_mem
  have hhd_eq : (runs.head hruns_ne).head (hruns_ne_mem _ (List.head_mem hruns_ne)) = L'.head hL'_ne := by
    simpa [hruns_flat] using hhd_orig.symm
  have hgl_eq : (runs.getLast hruns_ne).getLast (hruns_ne_mem _ (List.getLast_mem hruns_ne)) = L'.getLast hL'_ne := by
    simpa [hruns_flat] using hgl_orig.symm
  refine isHamiltonian_of_cycleList hLG_len hLG_nd hout_ch ?_ hLG_cov
  intro hneLG
  have hblk_hd' : blk (LG.head hneLG) = blk (L'.head hL'_ne) := by
    rw [← hhd_eq]; exact hblk_hd
  have hblk_gl' : blk (LG.getLast hneLG) = blk (L'.getLast hL'_ne) := by
    rw [← hgl_eq]; exact hblk_gl
  exact hGstar_cross (L'.getLast hL'_ne) (L'.head hL'_ne) hhd_ne_gl.symm (hL'_cl hL'_ne)
    (LG.getLast hneLG) (LG.head hneLG) hblk_gl' hblk_hd'

/-- **Hamilton Path Lifting:** if `clusterGraph P k C` has a Hamiltonian walk from `u` to `v`,
and `u` is the head of its block path while `v` is the last vertex of its block path, then `G`
has a Hamiltonian walk from `u` to `v`. -/
private lemma lift_hamiltonPath_of_clusterGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {s : ℕ}
    (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {u v : V}
    (hu_hd : (clusterBlockPath P k C (clusterBlockOf P k C u)).head
      (clusterBlockPath_isPath P k C _).1 = u)
    (hv_gl : (clusterBlockPath P k C (clusterBlockOf P k C v)).getLast
      (clusterBlockPath_isPath P k C _).1 = v)
    (hWalk : ∃ w : (clusterGraph P k C).Walk u v, w.IsHamiltonian) :
    ∃ w : G.Walk u v, w.IsHamiltonian := by
  classical
  let Gstar := clusterGraph P k C
  let blk : V → ClusterBlockIdx k := clusterBlockOf P k C
  let rem : ClusterBlockIdx k → List V := clusterBlockPath P k C
  obtain ⟨w, hw⟩ := hWalk
  let L := w.support
  have hL_ne : L ≠ [] := w.support_ne_nil
  have hL_nd : L.Nodup := hw.isPath.support_nodup
  have hL_ch : L.IsChain Gstar.Adj := isChain_support_walk w
  have hL_cov : ∀ x : V, x ∈ L := fun x => hw.mem_support x
  have hL_hd : L.head hL_ne = u := Walk.head_support w
  have hL_gl : L.getLast hL_ne = v := Walk.getLast_support w
  let runs := splitRuns blk L
  have hruns_ne_mem : ∀ rr ∈ runs, rr ≠ [] := splitRuns_ne_nil_mem blk L
  have hruns_flat : runs.flatten = L := splitRuns_flatten blk L
  have hruns_ne : runs ≠ [] := fun h => hL_ne (by rw [← hruns_flat, h]; rfl)
  have hruns_mono : ∀ rr ∈ runs, ∀ a ∈ rr, ∀ b ∈ rr, blk a = blk b := splitRuns_mono blk L
  have hbal : ∀ b : ClusterBlockIdx k, (rem b).length = runDemand blk runs b := by
    intro b
    rw [runDemand_eq_count blk runs hruns_mono b, hruns_flat]
    have hnd_b : (rem b).Nodup := (clusterBlockPath_isPath P k C b).2.1
    have hnd_f : (L.filter (fun x => decide (blk x = b))).Nodup := hL_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd_b, ← List.toFinset_card_of_nodup hnd_f]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx; exact ⟨hL_cov x, clusterBlockOf_eq_of_mem P k C hx⟩
    · rintro ⟨_, rfl⟩; exact mem_clusterBlockPath_self P k C x
  have hGstar_cross : ∀ x y : V, blk x ≠ blk y → Gstar.Adj x y →
      ∀ a b : V, blk a = blk x → blk b = blk y → G.Adj a b := by
    intro x y hne hadj a b ha hb
    rcases hadj.2 with hblk | ⟨hidx, hGxy⟩
    · exact absurd hblk hne
    · have hax : P.indexOf a = P.indexOf x := congrArg Sigma.fst ha
      have hby : P.indexOf b = P.indexOf y := congrArg Sigma.fst hb
      have hQ := (P.quotientGraph_adj_iff hidx (P.mem_part_indexOf x) (P.mem_part_indexOf y)).mpr hGxy
      exact (P.quotientGraph_adj_iff hidx (hax ▸ P.mem_part_indexOf a) (hby ▸ P.mem_part_indexOf b)).mp hQ
  have hstep : runs.IsChain (fun r₁ r₂ =>
      ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y ∧ ∀ a b, blk a = blk x → blk b = blk y → G.Adj a b) := by
    have hne_blk : runs.IsChain (fun r₁ r₂ => ∀ x ∈ r₁, ∀ y ∈ r₂, blk x ≠ blk y) :=
      splitRuns_adj_ne_blk blk L
    have hflat_ch : runs.flatten.IsChain Gstar.Adj := by rw [hruns_flat]; exact hL_ch
    have hbd := isChain_boundary_of_flatten runs hruns_ne_mem hflat_ch
    have hcomb : ∀ {R₁ R₂ R₃ : List V → List V → Prop} {M : List (List V)},
        M.IsChain R₁ → M.IsChain R₂ →
        (∀ a ∈ M, ∀ b ∈ M, R₁ a b → R₂ a b → R₃ a b) → M.IsChain R₃ := by
      intro R₁ R₂ R₃ M
      induction M with
      | nil => intros; exact List.isChain_nil
      | cons a t ih =>
        cases t with
        | nil => intros; exact List.isChain_singleton _
        | cons b ts =>
          intro h1 h2 h12
          rw [List.isChain_cons_cons] at h1 h2 ⊢
          refine ⟨h12 a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self) h1.1 h2.1,
            ih h1.2 h2.2 (fun x hx y hy => h12 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    refine hcomb hne_blk hbd (fun r₁ hr₁ r₂ hr₂ h1 ⟨h1ne, h2ne, hadj⟩ => ?_)
    intro x hx y hy
    refine ⟨h1 x hx y hy, fun a b ha hb => ?_⟩
    have hgl_ne_hd := h1 (r₁.getLast h1ne) (List.getLast_mem h1ne) (r₂.head h2ne) (List.head_mem h2ne)
    have hbx : blk a = blk (r₁.getLast h1ne) := ha.trans (hruns_mono r₁ hr₁ x hx _ (List.getLast_mem h1ne))
    have hby : blk b = blk (r₂.head h2ne) := hb.trans (hruns_mono r₂ hr₂ y hy _ (List.head_mem h2ne))
    exact hGstar_cross (r₁.getLast h1ne) (r₂.head h2ne) hgl_ne_hd hadj a b hbx hby
  have hch_rem : ∀ b : ClusterBlockIdx k, (rem b).IsChain G.Adj :=
    fun b => (clusterBlockPath_isPath P k C b).2.2
  have hblk_rem : ∀ b : ClusterBlockIdx k, ∀ x ∈ rem b, blk x = b :=
    fun b x hx => clusterBlockOf_eq_of_mem P k C hx
  obtain ⟨_, hout_cnt, hout_ch, hout_hd, hout_gl⟩ :=
    replaceRuns_spec blk runs rem hruns_ne_mem hruns_mono hbal hch_rem hblk_rem hstep
  let LG := (replaceRuns blk rem runs).flatten
  have hcnt1 : ∀ x : V, LG.count x = 1 := by
    intro x
    rw [hout_cnt x]
    exact List.count_eq_one_of_mem (clusterBlockPath_isPath P k C (blk x)).2.1
      (mem_clusterBlockPath_self P k C x)
  have hLG_nd : LG.Nodup := List.nodup_iff_count_le_one.mpr (fun x => by rw [hcnt1 x])
  have hLG_cov : ∀ x : V, x ∈ LG := fun x => List.count_pos_iff.mp (by rw [hcnt1 x]; omega)
  obtain ⟨hflat_ne1, hrem1, hhd_LG, _⟩ := hout_hd hruns_ne
  obtain ⟨hflat_ne2, hrem2, hgl_LG, _⟩ := hout_gl hruns_ne
  obtain ⟨_, hhd_orig⟩ := head_flatten_of_ne_nil runs hruns_ne hruns_ne_mem
  obtain ⟨_, hgl_orig⟩ := getLast_flatten_of_ne_nil runs hruns_ne hruns_ne_mem
  have hhd_eq : (runs.head hruns_ne).head (hruns_ne_mem _ (List.head_mem hruns_ne)) = u := by
    calc (runs.head hruns_ne).head _ = L.head hL_ne := by simpa [hruns_flat] using hhd_orig.symm
      _ = u := hL_hd
  have hgl_eq : (runs.getLast hruns_ne).getLast (hruns_ne_mem _ (List.getLast_mem hruns_ne)) = v := by
    calc (runs.getLast hruns_ne).getLast _ = L.getLast hL_ne := by simpa [hruns_flat] using hgl_orig.symm
      _ = v := hL_gl
  have hLG_hd : LG.head hflat_ne1 = u := by
    rw [hhd_LG]
    simpa [hhd_eq, rem, blk] using hu_hd
  have hLG_gl : LG.getLast hflat_ne1 = v := by
    rw [hgl_LG]
    simpa [hgl_eq, rem, blk] using hv_gl
  exact exists_hamiltonian_walk_of_pathList ⟨hflat_ne1, hLG_nd, hout_ch⟩ hLG_hd hLG_gl hLG_cov

end ClusterCompression

/-! ## Section 5: Modular Cluster Replacement and Fork-Free Transfer Theorems -/

section TransferTheorems

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Cast the size index of a `PathCover` cleanly without `Eq.rec`. -/
private def PathCover.cast {W : Type u} {H : SimpleGraph W} {p q : ℕ}
    (h : p = q) (C : PathCover H p) : PathCover H q where
  paths i := C.paths (Fin.cast h.symm i)
  isPath i := C.isPath (Fin.cast h.symm i)
  disjoint i j hij := C.disjoint _ _ (fun heq => hij (Fin.cast_injective h.symm heq))
  cover x := by
    obtain ⟨i, hi⟩ := C.cover x
    exact ⟨Fin.cast h i, by simpa using hi⟩

private lemma head_eq_of_length_one {α : Type*}
    (L : List α) (hne : L ≠ []) {x : α} (hlen : L.length = 1) (hx : x ∈ L) : L.head hne = x := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases t with
    | nil => exact (List.mem_singleton.mp hx).symm
    | cons _ _ => simp at hlen

private lemma getLast_eq_of_length_one {α : Type*}
    (L : List α) (hne : L ≠ []) {x : α} (hlen : L.length = 1) (hx : x ∈ L) : L.getLast hne = x := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a t =>
    cases t with
    | nil => exact (List.mem_singleton.mp hx).symm
    | cons _ _ => simp at hlen

/-- Helper: extract a `PathCover` of `H` of size `p` from a single-element reversal of one path. -/
private def PathCover.reverseAt {W : Type u} {H : SimpleGraph W} {p : ℕ}
    (C : PathCover H p) (r₀ : Fin p) : PathCover H p where
  paths i := if i = r₀ then (C.paths i).reverse else C.paths i
  isPath i := by
    split_ifs
    · exact (C.isPath i).reverse
    · exact C.isPath i
  disjoint i j hij x hxi hxj := by
    have hxi' : x ∈ C.paths i := by split_ifs at hxi <;> simpa using hxi
    have hxj' : x ∈ C.paths j := by split_ifs at hxj <;> simpa using hxj
    exact C.disjoint i j hij x hxi' hxj'
  cover x := by
    obtain ⟨i, hi⟩ := C.cover x
    exact ⟨i, by split_ifs <;> simpa using hi⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper: `Fintype.card` of a `Finset` coerced through `Set`. -/
private lemma card_coe_set (s : Finset V) : Fintype.card (s : Set V) = s.card :=
  Fintype.card_coe s

omit [Fintype V] [DecidableEq V] in
/-- Helper: if `x ∈ C.paths r` and `(C.paths r).head _ = x`, then for the lifted `clusterBlockPath`
at `x`, its head is `x.1`. -/
private lemma clusterBlockPath_head_of_cover_head
    {G : SimpleGraph V} {s : ℕ} (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {u : V} {r : Fin (k (P.indexOf u))}
    (hu_hd : ((C (P.indexOf u)).paths r).head ((C (P.indexOf u)).isPath r).1 =
      ⟨u, Finset.mem_coe.mpr (P.mem_part_indexOf u)⟩) :
    (clusterBlockPath P k C (clusterBlockOf P k C u)).head
      (clusterBlockPath_isPath P k C _).1 = u := by
  have hu_mem : u ∈ clusterBlockPath P k C ⟨P.indexOf u, r⟩ := by
    refine List.mem_map.mpr ⟨⟨u, Finset.mem_coe.mpr (P.mem_part_indexOf u)⟩, ?_, rfl⟩
    rw [← hu_hd]
    exact List.head_mem _
  have hblk_eq : clusterBlockOf P k C u = ⟨P.indexOf u, r⟩ :=
    clusterBlockOf_eq_of_mem P k C hu_mem
  have h1 : (clusterBlockPath P k C (clusterBlockOf P k C u)).head
      (clusterBlockPath_isPath P k C _).1 =
      (clusterBlockPath P k C ⟨P.indexOf u, r⟩).head (clusterBlockPath_isPath P k C _).1 := by
    congr 1
    exact congrArg (clusterBlockPath P k C) hblk_eq
  rw [h1]
  simp only [clusterBlockPath, List.head_map, hu_hd]

omit [Fintype V] [DecidableEq V] in
/-- Helper: if `((C (P.indexOf v)).paths r).getLast _ = v`, then for the lifted `clusterBlockPath`
at `v`, its last vertex is `v`. -/
private lemma clusterBlockPath_getLast_of_cover_getLast
    {G : SimpleGraph V} {s : ℕ} (P : ModularPartition G s) (k : Fin s → ℕ)
    (C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i))
    {v : V} {r : Fin (k (P.indexOf v))}
    (hv_gl : ((C (P.indexOf v)).paths r).getLast ((C (P.indexOf v)).isPath r).1 =
      ⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩) :
    (clusterBlockPath P k C (clusterBlockOf P k C v)).getLast
      (clusterBlockPath_isPath P k C _).1 = v := by
  have hv_mem : v ∈ clusterBlockPath P k C ⟨P.indexOf v, r⟩ := by
    refine List.mem_map.mpr ⟨⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩, ?_, rfl⟩
    rw [← hv_gl]
    exact List.getLast_mem _
  have hblk_eq : clusterBlockOf P k C v = ⟨P.indexOf v, r⟩ :=
    clusterBlockOf_eq_of_mem P k C hv_mem
  have h1 : (clusterBlockPath P k C (clusterBlockOf P k C v)).getLast
      (clusterBlockPath_isPath P k C _).1 =
      (clusterBlockPath P k C ⟨P.indexOf v, r⟩).getLast (clusterBlockPath_isPath P k C _).1 := by
    congr 1
    exact congrArg (clusterBlockPath P k C) hblk_eq
  rw [h1]
  simp only [clusterBlockPath, List.getLast_map, hv_gl]

/-- **Ordinary Modular Cluster Replacement (`modular_cluster_replacement_hamiltonian`):**
given a graph `G` (`|V| ≥ 3`) with a modular partition into `s ≥ 2` claw-free blocks with a
`P_h`-free quotient (`h ≥ 4`), integer `c ≥ 1`, real `t ≥ 1`, if `G` is `(c * t)`-tough and
satisfies the claw-free clique-join and `P_h`-free Hamiltonicity hypotheses, then `G` is
Hamiltonian. -/
theorem modular_cluster_replacement_hamiltonian
    {G : SimpleGraph V} {s h c : ℕ} {t : ℝ}
    (hcard3 : 3 ≤ Fintype.card V) (hs : 2 ≤ s) (hh : 4 ≤ h) (hc : 1 ≤ c) (ht : 1 ≤ t)
    (P : ModularPartition G s)
    (hClawParts : ∀ i : Fin s, IsClawFree (G.induce (P.part i : Set V)))
    (hQPh : ¬ HasInducedPathLen P.quotientGraph h)
    (hTough : IsTough G ((c : ℝ) * t))
    (hClawJoin : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) (c : ℝ) →
        (joinClique (G.induce (M : Set V)) k).IsHamiltonian)
    (hPathFree : ∀ (H : SimpleGraph V),
      ¬ HasInducedPathLen H h → IsTough H t → H.IsHamiltonian) :
    G.IsHamiltonian := by
  classical
  -- For each module i, choose minimal k_i ≥ 1 with k_i = |M_i| or M_i ∨ K_{k_i} is c-tough.
  have hex_k : ∀ i : Fin s, ∃ m : ℕ, 1 ≤ m ∧
      (m = (P.part i).card ∨ IsTough (joinClique (G.induce (P.part i : Set V)) m) (c : ℝ)) := by
    intro i
    exact ⟨(P.part i).card, Finset.card_pos.mpr (P.nonempty i), Or.inl rfl⟩
  let k : Fin s → ℕ := fun i => Nat.find (hex_k i)
  have hk_spec : ∀ i : Fin s, 1 ≤ k i ∧
      (k i = (P.part i).card ∨ IsTough (joinClique (G.induce (P.part i : Set V)) (k i)) (c : ℝ)) :=
    fun i => Nat.find_spec (hex_k i)
  have hk_le : ∀ i : Fin s, k i ≤ (P.part i).card := fun i =>
    Nat.find_min' (hex_k i) ⟨Finset.card_pos.mpr (P.nonempty i), Or.inl rfl⟩
  -- Every module M_i admits a (k i)-path cover.
  have hCov : ∀ i : Fin s, HasPathCover (G.induce (P.part i : Set V)) (k i) := by
    intro i
    rcases (hk_spec i).2 with heq | htough_i
    · obtain ⟨C0, _⟩ := PathCover.singletons (G.induce (P.part i : Set V))
      have hcard_eq : Fintype.card (P.part i : Set V) = k i := by rw [card_coe_set, heq]
      exact ⟨hcard_eq ▸ C0⟩
    · by_cases hfull : k i = (P.part i).card
      · obtain ⟨C0, _⟩ := PathCover.singletons (G.induce (P.part i : Set V))
        have hcard_eq : Fintype.card (P.part i : Set V) = k i := by rw [card_coe_set, hfull]
        exact ⟨hcard_eq ▸ C0⟩
      · have hlt : k i < (P.part i).card := lt_of_le_of_ne (hk_le i) hfull
        have h3 : 3 ≤ (P.part i).card + k i := by have := (hk_spec i).1; omega
        have hHam := hClawJoin (P.part i) (hClawParts i) (k i) h3 htough_i
        exact hasPathCover_of_joinClique_hamiltonian (hk_spec i).1
          (by rw [card_coe_set]; exact hk_le i)
          (by rw [card_coe_set]; exact h3) hHam
  let C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i) :=
    fun i => Classical.choice (hCov i)
  -- Minimality cut witness whenever 2 ≤ k i.
  have hCut : ∀ i : Fin s, 2 ≤ k i →
      ∃ R : Finset (P.part i : Set V),
        2 ≤ numComponents (deleteVerts (G.induce (P.part i : Set V)) R) ∧
        R.card + k i ≤ c * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
    intro i h2
    have hnot : ¬ (1 ≤ k i - 1 ∧
        (k i - 1 = (P.part i).card ∨ IsTough (joinClique (G.induce (P.part i : Set V)) (k i - 1)) (c : ℝ))) :=
      Nat.find_min (hex_k i) (by dsimp only [k] at h2 ⊢; omega)
    have hnotTough : ¬ IsTough (joinClique (G.induce (P.part i : Set V)) (k i - 1)) (c : ℝ) := by
      intro hT
      exact hnot ⟨by omega, Or.inr hT⟩
    obtain ⟨R, hR2, hRlt⟩ := exists_cut_of_not_isTough_joinClique hnotTough
    have hRnat : R.card + (k i - 1) < c * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
      exact_mod_cast hRlt
    exact ⟨R, hR2, by omega⟩
  let Gstar := clusterGraph P k C
  have hPh : ¬ HasInducedPathLen Gstar h := clusterGraph_not_hasInducedPathLen hh P k C hQPh
  have hT : IsTough Gstar t := clusterGraph_isTough P k C hc ht hTough hCut
  have hHamStar : Gstar.IsHamiltonian := hPathFree Gstar hPh hT
  exact lift_hamiltonian_of_clusterGraph hs hcard3 P k C hHamStar

/-- **Fork-Free Hamiltonicity Transfer (`forkFree_transfer_hamiltonian`):**
assuming `DJMVPrimeForkFree`, every `(c * f)`-tough fork-free graph on `|V| ≥ 3` vertices
is Hamiltonian, given claw-free clique-join Hamiltonicity at `c` and `P_36`-free Hamiltonicity
at `f`. -/
theorem forkFree_transfer_hamiltonian
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} {c : ℕ} {f : ℝ}
    (hcard3 : 3 ≤ Fintype.card V) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hF : IsForkFree G) (hTough : IsTough G ((c : ℝ) * f))
    (hClawJoin : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) (c : ℝ) →
        (joinClique (G.induce (M : Set V)) k).IsHamiltonian)
    (hPathFree : ∀ (H : SimpleGraph V),
      ¬ HasInducedPathLen H 36 → IsTough H f → H.IsHamiltonian) :
    G.IsHamiltonian := by
  obtain ⟨s, hs1, P, hClawParts, hQPh⟩ :=
    forkFree_modular_partition_clawFree_P36Free hDJMV (by omega) hF
  by_cases hs2 : 2 ≤ s
  · exact modular_cluster_replacement_hamiltonian hcard3 hs2 (by omega) hc hf P
      hClawParts hQPh hTough hClawJoin hPathFree
  · -- 1-part case: s = 1, P.part 0 = Finset.univ, so G itself is claw-free!
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hpart0 : P.part 0 = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := P.cover v
      rwa [Subsingleton.elim i 0] at hi
    let iso : joinClique (G.induce (P.part 0 : Set V)) 0 ≃g G :=
      (joinCliqueZeroIso _).trans
        { toFun := fun x => x.1
          invFun := fun v => ⟨v, Finset.mem_coe.mpr (hpart0 ▸ Finset.mem_univ v)⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    have hc_le : (c : ℝ) ≤ (c : ℝ) * f := by
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    have hTc : IsTough (joinClique (G.induce (P.part 0 : Set V)) 0) (c : ℝ) :=
      isTough_of_iso iso (isTough_mono hTough hc_le)
    have hcard0 : 3 ≤ (P.part 0).card + 0 := by rw [hpart0, Finset.card_univ]; omega
    exact isHamiltonian_of_iso iso.symm (hClawJoin (P.part 0) (hClawParts 0) 0 hcard0 hTc)

/-- **Endpoint-Aware Modular Cluster Replacement (`modular_cluster_replacement_hamiltonConnected`):**
given a graph `G` (`|V| ≥ 3`) with a modular partition into `s ≥ 2` claw-free blocks with a
`P_h`-free quotient (`h ≥ 4`), integer `c ≥ 1`, real `t ≥ 1`, distinct `u ≠ v`, if `G` is
`(2 * (c + 1) * t)`-tough and satisfies the claw-free clique-join and `P_h`-free
Hamilton-connectedness hypotheses, then `G` has a Hamiltonian walk from `u` to `v`. -/
theorem modular_cluster_replacement_hamiltonConnected
    {G : SimpleGraph V} {s h c : ℕ} {t : ℝ}
    (_hcard3 : 3 ≤ Fintype.card V) (_hs : 2 ≤ s) (hh : 4 ≤ h) (hc : 1 ≤ c) (ht : 1 ≤ t)
    (P : ModularPartition G s)
    (hClawParts : ∀ i : Fin s, IsClawFree (G.induce (P.part i : Set V)))
    (hQPh : ¬ HasInducedPathLen P.quotientGraph h)
    (hTough : IsTough G (2 * ((c : ℝ) + 1) * t))
    (hClawJoinHC : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) ((c : ℝ) + 1) →
        IsHamiltonConnected (joinClique (G.induce (M : Set V)) k))
    (hPathFreeHC : ∀ (H : SimpleGraph V),
      ¬ HasInducedPathLen H h → IsTough H t → IsHamiltonConnected H)
    {u v : V} (huv : u ≠ v) :
    ∃ w : G.Walk u v, w.IsHamiltonian := by
  classical
  let τc : ℕ := 2 * (c + 1)
  have hτc_pos : 1 ≤ τc := by omega
  have hTough' : IsTough G ((τc : ℝ) * t) := by
    have heq : (τc : ℝ) * t = 2 * ((c : ℝ) + 1) * t := by push_cast [τc]; rfl
    rwa [heq]
  let iu := P.indexOf u
  let iv := P.indexOf v
  let u' : (P.part iu : Set V) := ⟨u, Finset.mem_coe.mpr (P.mem_part_indexOf u)⟩
  let v' : (P.part iv : Set V) := ⟨v, Finset.mem_coe.mpr (P.mem_part_indexOf v)⟩
  -- Standard minimal path-cover parameter k_std i for modules with at most one endpoint.
  have hex_std : ∀ i : Fin s, ∃ m : ℕ, 1 ≤ m ∧
      (m = (P.part i).card ∨ IsTough (joinClique (G.induce (P.part i : Set V)) m) ((c : ℝ) + 1)) :=
    fun i => ⟨(P.part i).card, Finset.card_pos.mpr (P.nonempty i), Or.inl rfl⟩
  let k_std : Fin s → ℕ := fun i => Nat.find (hex_std i)
  have hk_std_spec : ∀ i : Fin s, 1 ≤ k_std i ∧
      (k_std i = (P.part i).card ∨ IsTough (joinClique (G.induce (P.part i : Set V)) (k_std i)) ((c : ℝ) + 1)) :=
    fun i => Nat.find_spec (hex_std i)
  have hk_std_le : ∀ i : Fin s, k_std i ≤ (P.part i).card := fun i =>
    Nat.find_min' (hex_std i) ⟨Finset.card_pos.mpr (P.nonempty i), Or.inl rfl⟩
  have hCovEnd_std : ∀ (i : Fin s) (x : (P.part i : Set V)),
      HasPathCoverEnd (G.induce (P.part i : Set V)) (k_std i) x := by
    intro i x
    rcases (hk_std_spec i).2 with heq | htough_i
    · obtain ⟨C0, hlen1⟩ := PathCover.singletons (G.induce (P.part i : Set V))
      have hcard_eq : Fintype.card (P.part i : Set V) = k_std i := by rw [card_coe_set, heq]
      let C1 := C0.cast hcard_eq
      obtain ⟨r, hr⟩ := C1.cover x
      exact ⟨C1, r, head_eq_of_length_one (C1.paths r) (C1.isPath r).1 (hlen1 _) hr⟩
    · by_cases hfull : k_std i = (P.part i).card
      · obtain ⟨C0, hlen1⟩ := PathCover.singletons (G.induce (P.part i : Set V))
        have hcard_eq : Fintype.card (P.part i : Set V) = k_std i := by rw [card_coe_set, hfull]
        let C1 := C0.cast hcard_eq
        obtain ⟨r, hr⟩ := C1.cover x
        exact ⟨C1, r, head_eq_of_length_one (C1.paths r) (C1.isPath r).1 (hlen1 _) hr⟩
      · have hlt : k_std i < (P.part i).card := lt_of_le_of_ne (hk_std_le i) hfull
        have h3 : 3 ≤ (P.part i).card + k_std i := by have := (hk_std_spec i).1; omega
        have hHC := hClawJoinHC (P.part i) (hClawParts i) (k_std i) h3 htough_i
        exact hasPathCoverEnd_of_joinClique_hamiltonConnected (hk_std_spec i).1
          (by rw [card_coe_set]; exact hk_std_le i) hHC x
  have hCut_std : ∀ i : Fin s, 2 ≤ k_std i →
      ∃ R : Finset (P.part i : Set V),
        2 ≤ numComponents (deleteVerts (G.induce (P.part i : Set V)) R) ∧
        R.card + k_std i ≤ τc * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
    intro i h2
    have hnot := Nat.find_min (hex_std i) (by dsimp only [k_std] at h2 ⊢; omega : k_std i - 1 < k_std i)
    have hnotTough : ¬ IsTough (joinClique (G.induce (P.part i : Set V)) (k_std i - 1)) ((c : ℝ) + 1) :=
      fun hT => hnot ⟨by omega, Or.inr hT⟩
    obtain ⟨R, hR2, hRlt⟩ := exists_cut_of_not_isTough_joinClique hnotTough
    have hRnat : R.card + (k_std i - 1) < (c + 1) * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
      have hcast_l : ((R.card + (k_std i - 1) : ℕ) : ℝ) = (R.card : ℝ) + ((k_std i - 1 : ℕ) : ℝ) :=
        Nat.cast_add _ _
      have hcast_r : (((c + 1) * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) : ℕ) : ℝ) =
          ((c : ℝ) + 1) * (numComponents (deleteVerts (G.induce (P.part i : Set V)) R) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hlt' : ((R.card + (k_std i - 1) : ℕ) : ℝ) <
          (((c + 1) * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) : ℕ) : ℝ) := by
        rw [hcast_l, hcast_r]; exact hRlt
      exact_mod_cast hlt'
    refine ⟨R, hR2, ?_⟩
    have hle1 : R.card + k_std i ≤ (c + 1) * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
      omega
    have hle2 : (c + 1) * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) ≤
        τc * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) :=
      Nat.mul_le_mul_right _ (by dsimp only [τc]; omega)
    exact le_trans hle1 hle2
  -- Split on whether u and v lie in different modules or the same module.
  by_cases hdiff : iu ≠ iv
  · -- CASE 1: iu ≠ iv. Use k_std for all modules, putting u at head in iu and v at last in iv.
    have hex_Cu := hCovEnd_std iu u'
    let Cu : PathCover (G.induce (P.part iu : Set V)) (k_std iu) := Classical.choose hex_Cu
    let ru : Fin (k_std iu) := Classical.choose (Classical.choose_spec hex_Cu)
    have hru_hd : (Cu.paths ru).head (Cu.isPath ru).1 = u' :=
      Classical.choose_spec (Classical.choose_spec hex_Cu)
    have hex_Cv := hCovEnd_std iv v'
    let Cv0 : PathCover (G.induce (P.part iv : Set V)) (k_std iv) := Classical.choose hex_Cv
    let rv : Fin (k_std iv) := Classical.choose (Classical.choose_spec hex_Cv)
    have hrv_hd : (Cv0.paths rv).head (Cv0.isPath rv).1 = v' :=
      Classical.choose_spec (Classical.choose_spec hex_Cv)
    let Cv : PathCover (G.induce (P.part iv : Set V)) (k_std iv) := Cv0.reverseAt rv
    have hrv_gl : (Cv.paths rv).getLast (Cv.isPath rv).1 = v' := by
      have h1 : (Cv.paths rv).getLast (Cv.isPath rv).1 =
          (Cv0.paths rv).reverse.getLast (List.reverse_ne_nil_iff.mpr (Cv0.isPath rv).1) := by
        congr 1; simp [Cv, PathCover.reverseAt]
      rw [h1, List.getLast_reverse (List.reverse_ne_nil_iff.mpr (Cv0.isPath rv).1)]
      exact hrv_hd
    let C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k_std i) := fun i =>
      if hiu : i = iu then hiu ▸ Cu
      else if hiv : i = iv then hiv ▸ Cv
      else
        let x0 : (P.part i : Set V) := ⟨Classical.choose (P.nonempty i),
          Finset.mem_coe.mpr (Classical.choose_spec (P.nonempty i))⟩
        Classical.choose (hCovEnd_std i x0)
    have hC_iu : C iu = Cu := by simp [C]
    have hC_iv : C iv = Cv := by simp [C, hdiff.symm]
    let Gstar := clusterGraph P k_std C
    have hPh : ¬ HasInducedPathLen Gstar h := clusterGraph_not_hasInducedPathLen hh P k_std C hQPh
    have hT : IsTough Gstar t := clusterGraph_isTough P k_std C hτc_pos ht hTough' hCut_std
    have hWalkStar : ∃ w : Gstar.Walk u v, w.IsHamiltonian := hPathFreeHC Gstar hPh hT u v huv
    have hu_hd : (clusterBlockPath P k_std C (clusterBlockOf P k_std C u)).head
        (clusterBlockPath_isPath P k_std C _).1 = u :=
      clusterBlockPath_head_of_cover_head P k_std C (r := ru) (by simpa [iu, hC_iu] using hru_hd)
    have hv_gl : (clusterBlockPath P k_std C (clusterBlockOf P k_std C v)).getLast
        (clusterBlockPath_isPath P k_std C _).1 = v :=
      clusterBlockPath_getLast_of_cover_getLast P k_std C (r := rv) (by simpa [iv, hC_iv] using hrv_gl)
    exact lift_hamiltonPath_of_clusterGraph P k_std C hu_hd hv_gl hWalkStar
  · -- CASE 2: iu = iv =: i0. Both u and v lie in M_{i0} (hence |M_{i0}| ≥ 2).
    push Not at hdiff
    let i0 := iu
    have hv_mem_i0 : v ∈ P.part i0 := by dsimp only [i0]; rw [hdiff]; exact P.mem_part_indexOf v
    let v0 : (P.part i0 : Set V) := ⟨v, Finset.mem_coe.mpr hv_mem_i0⟩
    have huv0 : u' ≠ v0 := fun h => huv (congrArg Subtype.val h)
    have hcard_i0_ge2 : 2 ≤ (P.part i0).card := by
      have hsub : ({u, v} : Finset V) ⊆ P.part i0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxu | hxv
        · rw [hxu]; exact P.mem_part_indexOf u
        · rw [hxv]; exact hv_mem_i0
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
        _ ≤ (P.part i0).card := Finset.card_le_card hsub
    -- Choose minimal k0 ≥ 1 with k0 = |M_{i0}| or M_{i0} ∨ K_{k0 - 1} is (c + 1)-tough.
    have hex_k0 : ∃ m : ℕ, 1 ≤ m ∧
        (m = (P.part i0).card ∨ IsTough (joinClique (G.induce (P.part i0 : Set V)) (m - 1)) ((c : ℝ) + 1)) :=
      ⟨(P.part i0).card, by omega, Or.inl rfl⟩
    let k0 : ℕ := Nat.find hex_k0
    have hk0_spec : 1 ≤ k0 ∧
        (k0 = (P.part i0).card ∨ IsTough (joinClique (G.induce (P.part i0 : Set V)) (k0 - 1)) ((c : ℝ) + 1)) :=
      Nat.find_spec hex_k0
    have hk0_le : k0 ≤ (P.part i0).card := Nat.find_min' hex_k0 ⟨by omega, Or.inl rfl⟩
    -- Build a k0-path cover C0 of M_{i0} with u' at head of its path and v0 at getLast of its path.
    have hex_C0 : ∃ C0 : PathCover (G.induce (P.part i0 : Set V)) k0,
        (∃ ru : Fin k0, (C0.paths ru).head (C0.isPath ru).1 = u') ∧
        (∃ rv : Fin k0, (C0.paths rv).getLast (C0.isPath rv).1 = v0) := by
      by_cases hfull : k0 = (P.part i0).card
      · obtain ⟨Cs, hlen1⟩ := PathCover.singletons (G.induce (P.part i0 : Set V))
        have hcard_eq : Fintype.card (P.part i0 : Set V) = k0 := by rw [card_coe_set, hfull]
        let C1 := Cs.cast hcard_eq
        obtain ⟨ru, hru⟩ := C1.cover u'
        obtain ⟨rv, hrv⟩ := C1.cover v0
        exact ⟨C1,
          ⟨ru, head_eq_of_length_one (C1.paths ru) (C1.isPath ru).1 (hlen1 _) hru⟩,
          ⟨rv, getLast_eq_of_length_one (C1.paths rv) (C1.isPath rv).1 (hlen1 _) hrv⟩⟩
      · have hT0 : IsTough (joinClique (G.induce (P.part i0 : Set V)) (k0 - 1)) ((c : ℝ) + 1) :=
          hk0_spec.2.resolve_left hfull
        have hk0_lt : k0 < (P.part i0).card := lt_of_le_of_ne hk0_le hfull
        by_cases hk0_1 : k0 = 1
        · -- k0 = 1: M_{i0} ∨ K_0 is (c + 1)-tough.
          have hk0_sub : k0 - 1 = 0 := by omega
          have hT0_zero : IsTough (joinClique (G.induce (P.part i0 : Set V)) 0) ((c : ℝ) + 1) :=
            hk0_sub ▸ hT0
          by_cases hcard2 : (P.part i0).card = 2
          · -- |M_{i0}| = 2: M_{i0} = {u, v} must have edge u ~ v (otherwise disconnected, not (c+1)-tough).
            have hsub_eq : ({u, v} : Finset V) = P.part i0 :=
              Finset.eq_of_subset_of_card_le (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with hxu | hxv
                · rw [hxu]; exact P.mem_part_indexOf u
                · rw [hxv]; exact hv_mem_i0) (by rw [Finset.card_pair huv]; omega)
            have hT_ind : IsTough (G.induce (P.part i0 : Set V)) ((c : ℝ) + 1) :=
              isTough_of_iso (joinCliqueZeroIso _).symm hT0_zero
            have hadj_uv : (G.induce (P.part i0 : Set V)).Adj u' v0 := by
              by_contra hnab
              have hcomp2 : 2 ≤ numComponents (deleteVerts (G.induce (P.part i0 : Set V)) ∅) := by
                let u_del : {x : (P.part i0 : Set V) // x ∉ (∅ : Finset _)} := ⟨u', Finset.notMem_empty _⟩
                let v_del : {x : (P.part i0 : Set V) // x ∉ (∅ : Finset _)} := ⟨v0, Finset.notMem_empty _⟩
                have huv_del : u_del ≠ v_del := fun h => huv0 (congrArg Subtype.val h)
                have hne_comp : (deleteVerts (G.induce (P.part i0 : Set V)) ∅).connectedComponentMk u_del ≠
                    (deleteVerts (G.induce (P.part i0 : Set V)) ∅).connectedComponentMk v_del := by
                  intro heq
                  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
                  have hstep : ∀ {a b : {x : (P.part i0 : Set V) // x ∉ (∅ : Finset _)}},
                      (deleteVerts (G.induce (P.part i0 : Set V)) ∅).Walk a b → a ≠ b →
                      ∃ d, (deleteVerts (G.induce (P.part i0 : Set V)) ∅).Adj a d := by
                    intro a b w' hne'
                    cases w' with
                    | nil => exact absurd rfl hne'
                    | cons hadj' _ => exact ⟨_, hadj'⟩
                  obtain ⟨b, hab⟩ := hstep w huv_del
                  have hmem_pair : b.1 = u' ∨ b.1 = v0 := by
                    have hb_mem : b.1.1 ∈ ({u, v} : Finset V) := by
                      rw [hsub_eq]; exact Finset.mem_coe.mp b.1.2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
                    rcases hb_mem with hbu | hbv
                    · exact Or.inl (Subtype.ext hbu)
                    · exact Or.inr (Subtype.ext hbv)
                  have hab' : (G.induce (P.part i0 : Set V)).Adj u' b.1 := hab
                  rcases hmem_pair with hbu | hbv
                  · exact (G.induce _).loopless.irrefl u' (hbu ▸ hab')
                  · exact hnab (hbv ▸ hab')
                have h2 : 2 ≤ Nat.card (deleteVerts (G.induce (P.part i0 : Set V)) ∅).ConnectedComponent := by
                  have : Finite (deleteVerts (G.induce (P.part i0 : Set V)) ∅).ConnectedComponent :=
                    Finite.of_surjective _ (fun c => c.exists_rep)
                  let _instF : Fintype (deleteVerts (G.induce (P.part i0 : Set V)) ∅).ConnectedComponent :=
                    Fintype.ofFinite _
                  rw [Nat.card_eq_fintype_card]
                  exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne_comp⟩
                exact h2
              have hbad := hT_ind ∅ hcomp2
              have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
              have hc_pos : (2 : ℝ) ≤ ((c : ℝ) + 1) := by linarith
              have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts (G.induce (P.part i0 : Set V)) ∅) : ℝ) := by
                exact_mod_cast hcomp2
              simp only [Finset.card_empty, Nat.cast_zero] at hbad
              nlinarith
            let C1 : PathCover (G.induce (P.part i0 : Set V)) 1 :=
              { paths := fun _ => [u', v0]
                isPath := fun _ => ⟨List.cons_ne_nil _ _, by simp [huv0], by
                  rw [List.isChain_cons_cons]; exact ⟨hadj_uv, List.isChain_singleton _⟩⟩
                disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
                cover := fun x => ⟨0, by
                  have hx : x.1 ∈ ({u, v} : Finset V) := by rw [hsub_eq]; exact Finset.mem_coe.mp x.2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with hxu | hxv
                  · exact List.mem_cons.mpr (Or.inl (Subtype.ext hxu))
                  · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Subtype.ext hxv)))⟩ }
            exact ⟨C1.cast hk0_1.symm, ⟨Fin.cast hk0_1.symm 0, rfl⟩, ⟨Fin.cast hk0_1.symm 0, rfl⟩⟩
          · -- |M_{i0}| ≥ 3: hClawJoinHC at k = 0 gives Hamilton-connectedness of M_{i0}!
            have h3 : 3 ≤ (P.part i0).card + 0 := by omega
            have hHC0 := hClawJoinHC (P.part i0) (hClawParts i0) 0 h3 hT0_zero
            have hHC_ind : IsHamiltonConnected (G.induce (P.part i0 : Set V)) :=
              isHamiltonConnected_of_iso (joinCliqueZeroIso _).symm hHC0
            obtain ⟨C1, r, hhd, hgl⟩ := hasSamePathCover_one_of_hamiltonConnected hHC_ind huv0
            refine ⟨C1.cast hk0_1.symm, ⟨Fin.cast hk0_1.symm r, ?_⟩, ⟨Fin.cast hk0_1.symm r, ?_⟩⟩
            · simpa [PathCover.cast] using hhd
            · simpa [PathCover.cast] using hgl
        · -- 2 ≤ k0 < |M_{i0}|: hClawJoinHC at k0 - 1 gives HasSepPathCover; reverse v0's path!
          have hk0_ge2 : 2 ≤ k0 := by have := hk0_spec.1; omega
          have h3 : 3 ≤ (P.part i0).card + (k0 - 1) := by omega
          have hHC := hClawJoinHC (P.part i0) (hClawParts i0) (k0 - 1) h3 hT0
          obtain ⟨Cs, ru, rv, hne_rv, hru_hd, hrv_hd⟩ :=
            hasSepPathCover_of_joinClique_hamiltonConnected hk0_ge2
              (by rw [card_coe_set]; exact hk0_le) hHC huv0
          let C1 := Cs.reverseAt rv
          refine ⟨C1, ⟨ru, ?_⟩, ⟨rv, ?_⟩⟩
          · have h1 : C1.paths ru = Cs.paths ru := by simp [C1, PathCover.reverseAt, hne_rv]
            simpa [h1] using hru_hd
          · have h1 : (C1.paths rv).getLast (C1.isPath rv).1 =
                (Cs.paths rv).reverse.getLast (List.reverse_ne_nil_iff.mpr (Cs.isPath rv).1) := by
              congr 1; simp [C1, PathCover.reverseAt]
            rw [h1, List.getLast_reverse (List.reverse_ne_nil_iff.mpr (Cs.isPath rv).1)]
            exact hrv_hd
    -- Minimality cut witness for i0 when 2 ≤ k0.
    have hCut_i0 : 2 ≤ k0 →
        ∃ R : Finset (P.part i0 : Set V),
          2 ≤ numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) ∧
          R.card + k0 ≤ τc * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) := by
      intro h2
      have hnot := Nat.find_min hex_k0 (by dsimp only [k0] at h2 ⊢; omega : k0 - 1 < k0)
      have hnotTough : ¬ IsTough (joinClique (G.induce (P.part i0 : Set V)) (k0 - 1 - 1)) ((c : ℝ) + 1) :=
        fun hT => hnot ⟨by omega, Or.inr hT⟩
      obtain ⟨R, hR2, hRlt⟩ := exists_cut_of_not_isTough_joinClique hnotTough
      have hRnat : R.card + (k0 - 2) < (c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) := by
        have hcast_l : ((R.card + (k0 - 1 - 1) : ℕ) : ℝ) = (R.card : ℝ) + ((k0 - 1 - 1 : ℕ) : ℝ) :=
          Nat.cast_add _ _
        have hcast_r : (((c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) : ℕ) : ℝ) =
            ((c : ℝ) + 1) * (numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hlt' : ((R.card + (k0 - 1 - 1) : ℕ) : ℝ) <
            (((c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) : ℕ) : ℝ) := by
          rw [hcast_l, hcast_r]; exact hRlt
        have hnat' : R.card + (k0 - 1 - 1) < (c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) := by
          exact_mod_cast hlt'
        omega
      refine ⟨R, hR2, ?_⟩
      -- Since k0 ≥ 2, k0 ≤ 2 * (k0 - 1) and R.card + (k0 - 1) ≤ (c + 1) * ω, so R.card + k0 ≤ 2*(c+1)*ω!
      have hle1 : R.card + (k0 - 1) ≤ (c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R) := by
        omega
      have hle2 : R.card + k0 ≤ 2 * ((c + 1) * numComponents (deleteVerts (G.induce (P.part i0 : Set V)) R)) := by
        omega
      simpa only [τc, Nat.mul_assoc] using hle2
    -- Assemble k and C across all modules using PathCover.cast (no Eq.rec!).
    let C0 : PathCover (G.induce (P.part i0 : Set V)) k0 := Classical.choose hex_C0
    have hC0_spec := Classical.choose_spec hex_C0
    let ru : Fin k0 := Classical.choose hC0_spec.1
    have hru_hd : (C0.paths ru).head (C0.isPath ru).1 = u' := Classical.choose_spec hC0_spec.1
    let rv : Fin k0 := Classical.choose hC0_spec.2
    have hrv_gl : (C0.paths rv).getLast (C0.isPath rv).1 = v0 := Classical.choose_spec hC0_spec.2
    let k : Fin s → ℕ := fun i => if i = i0 then k0 else k_std i
    let C : ∀ i : Fin s, PathCover (G.induce (P.part i : Set V)) (k i) := fun i =>
      if hi : i = i0 then
        (hi ▸ C0).cast (by simp [k, hi])
      else
        let x0 : (P.part i : Set V) := ⟨Classical.choose (P.nonempty i),
          Finset.mem_coe.mpr (Classical.choose_spec (P.nonempty i))⟩
        (Classical.choose (hCovEnd_std i x0)).cast (by simp [k, hi])
    have hCut_all : ∀ i : Fin s, 2 ≤ k i →
        ∃ R : Finset (P.part i : Set V),
          2 ≤ numComponents (deleteVerts (G.induce (P.part i : Set V)) R) ∧
          R.card + k i ≤ τc * numComponents (deleteVerts (G.induce (P.part i : Set V)) R) := by
      intro i h2
      by_cases hi : i = i0
      · subst hi
        simp only [k, ↓reduceIte] at h2 ⊢
        exact hCut_i0 h2
      · simp only [k, hi, ↓reduceIte] at h2 ⊢
        exact hCut_std i h2
    let Gstar := clusterGraph P k C
    have hPh : ¬ HasInducedPathLen Gstar h := clusterGraph_not_hasInducedPathLen hh P k C hQPh
    have hT : IsTough Gstar t := clusterGraph_isTough P k C hτc_pos ht hTough' hCut_all
    have hWalkStar : ∃ w : Gstar.Walk u v, w.IsHamiltonian := hPathFreeHC Gstar hPh hT u v huv
    have hk_i0 : k0 = k i0 := by simp [k]
    have hCi0_path : ∀ r : Fin k0, (C i0).paths (Fin.cast hk_i0 r) = C0.paths r := by
      intro r
      simp [C, PathCover.cast]
    have hu_hd : (clusterBlockPath P k C (clusterBlockOf P k C u)).head
        (clusterBlockPath_isPath P k C _).1 = u := by
      apply clusterBlockPath_head_of_cover_head P k C (r := Fin.cast hk_i0 ru)
      simpa [i0, iu, hCi0_path ru] using hru_hd
    have hv_gl : (clusterBlockPath P k C (clusterBlockOf P k C v)).getLast
        (clusterBlockPath_isPath P k C _).1 = v := by
      have hiv_eq : P.indexOf v = i0 := hdiff.symm
      apply clusterBlockPath_getLast_of_cover_getLast P k C (r := hiv_eq.symm ▸ Fin.cast hk_i0 rv)
      have hcast2 : ∀ (j₁ j₂ : Fin s) (hj : j₁ = j₂) (r : Fin (k j₂))
          (z : (P.part j₂ : Set V)) (z' : (P.part j₁ : Set V)),
          z'.1 = z.1 →
          ((C j₂).paths r).getLast ((C j₂).isPath r).1 = z →
          ((C j₁).paths (hj.symm ▸ r)).getLast ((C j₁).isPath (hj.symm ▸ r)).1 = z' := by
        intro j₁ j₂ hj; subst hj; intro r z z' hz hgl; exact hgl.trans (Subtype.ext hz.symm)
      refine hcast2 (P.indexOf v) i0 hiv_eq (Fin.cast hk_i0 rv) v0 _ rfl ?_
      simpa [hCi0_path rv] using hrv_gl
    exact lift_hamiltonPath_of_clusterGraph P k C hu_hd hv_gl hWalkStar

/-- **Fork-Free Hamilton-Connectedness Transfer (`forkFree_transfer_hamiltonConnected`):**
assuming `DJMVPrimeForkFree`, every `2 * (c + 1) * (f + 1)`-tough fork-free graph on `|V| ≥ 3`
vertices is Hamilton-connected, given claw-free clique-join Hamilton-connectedness at `c + 1`
and `P_36`-free Hamilton-connectedness at `f + 1`. -/
theorem forkFree_transfer_hamiltonConnected
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} {c : ℕ} {f : ℝ}
    (hcard3 : 3 ≤ Fintype.card V) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hF : IsForkFree G) (hTough : IsTough G (2 * ((c : ℝ) + 1) * (f + 1)))
    (hClawJoinHC : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) ((c : ℝ) + 1) →
        IsHamiltonConnected (joinClique (G.induce (M : Set V)) k))
    (hPathFreeHC : ∀ (H : SimpleGraph V),
      ¬ HasInducedPathLen H 36 → IsTough H (f + 1) → IsHamiltonConnected H) :
    IsHamiltonConnected G := by
  obtain ⟨s, hs1, P, hClawParts, hQPh⟩ :=
    forkFree_modular_partition_clawFree_P36Free hDJMV (by omega) hF
  by_cases hs2 : 2 ≤ s
  · intro u v huv
    exact modular_cluster_replacement_hamiltonConnected hcard3 hs2 (by omega) hc (by linarith) P
      hClawParts hQPh hTough hClawJoinHC hPathFreeHC huv
  · -- 1-part case: s = 1, P.part 0 = Finset.univ.
    have hs_eq : s = 1 := by omega
    subst hs_eq
    have hpart0 : P.part 0 = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := P.cover v
      rwa [Subsingleton.elim i 0] at hi
    let iso : joinClique (G.induce (P.part 0 : Set V)) 0 ≃g G :=
      (joinCliqueZeroIso _).trans
        { toFun := fun x => x.1
          invFun := fun v => ⟨v, Finset.mem_coe.mpr (hpart0 ▸ Finset.mem_univ v)⟩
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    have hle : (c : ℝ) + 1 ≤ 2 * ((c : ℝ) + 1) * (f + 1) := by
      have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    have hTc : IsTough (joinClique (G.induce (P.part 0 : Set V)) 0) ((c : ℝ) + 1) :=
      isTough_of_iso iso (isTough_mono hTough hle)
    have hcard0 : 3 ≤ (P.part 0).card + 0 := by rw [hpart0, Finset.card_univ]; omega
    exact isHamiltonConnected_of_iso iso.symm (hClawJoinHC (P.part 0) (hClawParts 0) 0 hcard0 hTc)

/-- **Fork-Free `r`-Hamiltonicity Transfer from Hamiltonicity (`forkFree_transfer_rHamiltonian_of_hamiltonian`):**
at sharp toughness `c * f + r / 2` on `|V| ≥ r + 3` vertices. -/
theorem forkFree_transfer_rHamiltonian_of_hamiltonian
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} {c r : ℕ} {f : ℝ}
    (hcard : r + 3 ≤ Fintype.card V) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hF : IsForkFree G) (hTough : IsTough G ((c : ℝ) * f + (r : ℝ) / 2))
    (hClawJoin : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) (c : ℝ) →
        (joinClique (G.induce (M : Set V)) k).IsHamiltonian)
    (hPathFree : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      3 ≤ Fintype.card W → ¬ HasInducedPathLen H 36 → IsTough H f → H.IsHamiltonian) :
    IsRHamiltonian G r := by
  intro S hS
  let W := {v : V // v ∉ S}
  have hcardW : 3 ≤ Fintype.card W := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hFW : IsForkFree (deleteVerts G S) := hF.induce _
  have hTW : IsTough (deleteVerts G S) ((c : ℝ) * f) := by
    have hdel := hTough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact isTough_mono hdel (by linarith)
  refine forkFree_transfer_hamiltonian hDJMV hcardW hc hf hFW hTW ?_
    (fun H hPh hTH => hPathFree H hcardW hPh hTH)
  intro M hMclaw k hM3 hMT
  let M' : Finset V := M.image Subtype.val
  let eM : (deleteVerts G S).induce (M : Set W) ≃g G.induce (M' : Set V) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val (Finset.mem_coe.mp x.2))⟩
      invFun := fun y =>
        have hy_ex : ∃ x ∈ M, x.1 = y.1 := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
        have hy_notS : y.1 ∉ S := by obtain ⟨x, _, hxy⟩ := hy_ex; exact hxy ▸ x.2
        ⟨⟨y.1, hy_notS⟩,
          by obtain ⟨x, hxM, hxy⟩ := hy_ex
             have : (⟨y.1, hy_notS⟩ : W) = x := Subtype.ext hxy.symm
             exact Finset.mem_coe.mpr (this ▸ hxM)⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_rel_iff' := Iff.rfl }
  have hM'card : M'.card = M.card := Finset.card_image_of_injective M Subtype.val_injective
  have hM'claw : IsClawFree (G.induce (M' : Set V)) := hMclaw.of_iso eM.symm
  have hM'T : IsTough (joinClique (G.induce (M' : Set V)) k) (c : ℝ) :=
    isTough_of_iso (joinCliqueIso eM.symm k) hMT
  exact isHamiltonian_of_iso (joinCliqueIso eM k) (hClawJoin M' hM'claw k (by omega) hM'T)

/-- **Fork-Free `r`-Hamiltonicity Transfer (`forkFree_transfer_rHamiltonian`):**
assuming `DJMVPrimeForkFree`, every `(2 * (c + 1) * (f + 1) - 1 + r / 2)`-tough fork-free
graph on `|V| ≥ r + 3` vertices is `r`-Hamiltonian, given claw-free clique-join
Hamilton-connectedness at `c + 1` and `P_36`-free Hamilton-connectedness at `f + 1`. -/
theorem forkFree_transfer_rHamiltonian
    (hDJMV : DJMVPrimeForkFree.{u})
    {G : SimpleGraph V} {c r : ℕ} {f : ℝ}
    (hcard : r + 3 ≤ Fintype.card V) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hF : IsForkFree G)
    (hTough : IsTough G (2 * ((c : ℝ) + 1) * (f + 1) - 1 + (r : ℝ) / 2))
    (hClawJoinHC : ∀ (M : Finset V), IsClawFree (G.induce (M : Set V)) →
      ∀ (k : ℕ), 3 ≤ M.card + k →
        IsTough (joinClique (G.induce (M : Set V)) k) ((c : ℝ) + 1) →
        IsHamiltonConnected (joinClique (G.induce (M : Set V)) k))
    (hPathFreeHC : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      3 ≤ Fintype.card W → ¬ HasInducedPathLen H 36 → IsTough H (f + 1) → IsHamiltonConnected H) :
    IsRHamiltonian G r := by
  have hle : ((c + 1 : ℕ) : ℝ) * (f + 1) + (r : ℝ) / 2 ≤
      2 * ((c : ℝ) + 1) * (f + 1) - 1 + (r : ℝ) / 2 := by
    push_cast
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith
  refine forkFree_transfer_rHamiltonian_of_hamiltonian hDJMV hcard (by omega : 1 ≤ c + 1)
    (by linarith : 1 ≤ f + 1) hF (isTough_mono hTough hle) ?_ ?_
  · intro M hMclaw k hM3 hMT
    have hHC := hClawJoinHC M hMclaw k hM3 (by push_cast at hMT; exact hMT)
    have hcard_sum : 3 ≤ Fintype.card ((M : Set V) ⊕ Fin k) := by
      rw [Fintype.card_sum, card_coe_set, Fintype.card_fin]; exact hM3
    exact isHamiltonian_of_isHamiltonConnected hcard_sum hHC
  · intro W _ _ H hW3 hPh hTH
    exact isHamiltonian_of_isHamiltonConnected hW3 (hPathFreeHC H hW3 hPh hTH)

end TransferTheorems

end BoundedTreeAlphaToughness

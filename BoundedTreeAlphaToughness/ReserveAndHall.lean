import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Link 2: Small CDS Extraction, Double-Reserve Extraction, and Hall Neighbor Pools

Proves:
- `exists_small_cds`: every connected graph with independence number `≤ b` has a connected
  dominating set of size `≤ 2b - 1`.
- `IsKConnected.minDegree_ge`: every vertex in an `m`-connected graph has degree `≥ m`.
- `exists_double_reserve`: inside an `m`-connected graph with independence number `≤ b` and
  `m > B = (2b - 1) s (s + 1)` (`s = 2(2b + 4)`), extracts two disjoint families of `2b + 4`
  pairwise disjoint connected dominating sets of the whole graph, with total union size `≤ B`.
- `exists_hall_pools_disjoint_reserves`: given disjoint cores with double reserves, an exterior
  with acyclic ordering of in-degree `≤ w - 1` and `w`-colorability, and toughness
  `τ ≥ w - 1 + B w D`, extracts pairwise disjoint `D`-element out-neighbor pools `Q x` and a
  choice of reserve half `R i ∈ {R0 i, R1 i}` completely disjoint from every `Q x`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

section SmallCDS

variable {W : Type*} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- Along any walk from a vertex satisfying `P` to a vertex violating `P`, there is an edge
crossing from `P` to `¬ P`. -/
private lemma exists_adj_of_walk_crossing {H : SimpleGraph W} {P : W → Prop}
    {a b : W} (p : H.Walk a b) (ha : P a) (hb : ¬ P b) :
    ∃ y x : W, H.Adj y x ∧ P y ∧ ¬ P x := by
  classical
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w huv q ih =>
    by_cases hv : P v
    · exact ih hv hb
    · exact ⟨u, v, huv, ha, hv⟩

/-- Every connected graph with independence number `≤ b` (`b ≥ 1`) has a connected dominating
set of size at most `2b - 1`. -/
theorem exists_small_cds {H : SimpleGraph W} (hconn : H.Connected) {b : ℕ} (hb : 1 ≤ b)
    (hind : IndepNumLe H b) :
    ∃ D : Finset W, IsConnectedDominatingSet H D ∧ D.card ≤ 2 * b - 1 := by
  classical
  let valid : Finset W × Finset W → Prop := fun p =>
    p.1.Nonempty ∧
    (H.induce (p.1 : Set W)).Connected ∧
    p.2 ⊆ p.1 ∧
    H.IsIndepSet (p.2 : Set W) ∧
    p.1.card + 1 ≤ 2 * p.2.card
  let pairs : Finset (Finset W × Finset W) :=
    ((Finset.univ : Finset W).powerset ×ˢ (Finset.univ : Finset W).powerset).filter valid
  obtain ⟨v₀⟩ := hconn.nonempty
  have hsing_conn : (H.induce (({v₀} : Finset W) : Set W)).Connected := by
    have : Nonempty (({v₀} : Finset W) : Set W) := ⟨⟨v₀, by simp⟩⟩
    refine ⟨fun x y => ?_⟩
    have hx : x.1 = v₀ := by simpa using x.2
    have hy : y.1 = v₀ := by simpa using y.2
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    exact Reachable.refl _
  have hne : pairs.Nonempty := by
    refine ⟨({v₀}, {v₀}), Finset.mem_filter.mpr ⟨by simp, ?_⟩⟩
    refine ⟨Finset.singleton_nonempty v₀, hsing_conn, Subset.rfl, ?_, by simp⟩
    simp [SimpleGraph.IsIndepSet]
  obtain ⟨⟨D, I⟩, hmem, hmax⟩ :=
    Finset.exists_max_image pairs (fun p => p.2.card) hne
  obtain ⟨hDne, hDconn, hID, hIind, hDIcard⟩ := (Finset.mem_filter.mp hmem).2
  dsimp only at hDne hDconn hID hIind hDIcard
  -- Show `D` dominates all of `W` by maximality of `I.card`.
  have hdom : ∀ v : W, v ∈ D ∨ ∃ u ∈ D, H.Adj u v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hwD, hwnadj⟩ := hnot
    obtain ⟨d₀, hd₀⟩ := hDne
    let domP : W → Prop := fun v => v ∈ D ∨ ∃ u ∈ D, H.Adj u v
    obtain ⟨p⟩ := hconn d₀ w
    have hdom_d0 : domP d₀ := Or.inl hd₀
    have hndom_w : ¬ domP w := by
      rintro (h | ⟨u, hu, hadj⟩)
      · exact hwD h
      · exact hwnadj u hu hadj
    obtain ⟨y, x, hyx, hdomy, hndomx⟩ := exists_adj_of_walk_crossing p hdom_d0 hndom_w
    have hxD : x ∉ D := fun h => hndomx (Or.inl h)
    have hxnadj : ∀ u ∈ D, ¬ H.Adj u x := fun u hu hadj => hndomx (Or.inr ⟨u, hu, hadj⟩)
    have hyD : y ∉ D := fun hy => hxnadj y hy hyx
    have hyadj : ∃ u ∈ D, H.Adj u y := by
      rcases hdomy with h | h
      · exact absurd h hyD
      · exact h
    obtain ⟨u, huD, huy⟩ := hyadj
    let D' : Finset W := insert x (insert y D)
    let I' : Finset W := insert x I
    have hxI : x ∉ I := fun h => hxD (hID h)
    have hD'conn : (H.induce (D' : Set W)).Connected := by
      have huD' : u ∈ D' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huD)
      have hyD' : y ∈ D' := Finset.mem_insert_of_mem (Finset.mem_insert_self y D)
      have : Nonempty (D' : Set W) := ⟨⟨u, huD'⟩⟩
      -- Every vertex in `D'` is reachable from `u` inside `H.induce D'`.
      have hreach_u : ∀ z : (D' : Set W), (H.induce (D' : Set W)).Reachable ⟨u, huD'⟩ z := by
        intro z
        have hz : z.1 = x ∨ z.1 = y ∨ z.1 ∈ D := by
          simpa [D', Finset.mem_insert] using z.2
        rcases hz with hzx | hzy | hzD
        · have h1 : (H.induce (D' : Set W)).Adj ⟨u, huD'⟩ ⟨y, hyD'⟩ := huy
          have h2 : (H.induce (D' : Set W)).Adj ⟨y, hyD'⟩ z := by
            show H.Adj y z.1; rw [hzx]; exact hyx
          exact h1.reachable.trans h2.reachable
        · have h1 : (H.induce (D' : Set W)).Adj ⟨u, huD'⟩ z := by
            show H.Adj u z.1; rw [hzy]; exact huy
          exact h1.reachable
        · let hinc : H.induce (D : Set W) →g H.induce (D' : Set W) :=
            { toFun := fun a => ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem a.2)⟩
              map_rel' := fun h => h }
          have hr := (hDconn ⟨u, huD⟩ ⟨z.1, hzD⟩).map hinc
          have hzeq : hinc ⟨z.1, hzD⟩ = z := Subtype.ext rfl
          simpa [hinc, hzeq] using hr
      refine ⟨fun a b => (hreach_u a).symm.trans (hreach_u b)⟩
    have hI'D' : I' ⊆ D' := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzI
      · exact Finset.mem_insert_self z _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hID hzI))
    have hI'ind : H.IsIndepSet (I' : Set W) := by
      intro a ha b hb hab
      have ha' : a = x ∨ a ∈ I := by simpa [I'] using ha
      have hb' : b = x ∨ b ∈ I := by simpa [I'] using hb
      rcases ha' with rfl | haI <;> rcases hb' with rfl | hbI
      · exact absurd rfl hab
      · exact fun h => hxnadj b (hID hbI) h.symm
      · exact hxnadj a (hID haI)
      · exact hIind (Finset.mem_coe.mpr haI) (Finset.mem_coe.mpr hbI) hab
    have hD'I'card : D'.card + 1 ≤ 2 * I'.card := by
      have h1 : D'.card ≤ D.card + 2 := by
        calc D'.card ≤ (insert y D).card + 1 := Finset.card_insert_le _ _
          _ ≤ (D.card + 1) + 1 := by linarith [Finset.card_insert_le y D]
          _ = D.card + 2 := by ring
      have h2 : I'.card = I.card + 1 := Finset.card_insert_of_notMem hxI
      omega
    have hmem' : (D', I') ∈ pairs := by
      refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
      exact ⟨⟨x, Finset.mem_insert_self x _⟩, hD'conn, hI'D', hI'ind, hD'I'card⟩
    have hle := hmax (D', I') hmem'
    dsimp only at hle
    have hI'gt : I'.card = I.card + 1 := Finset.card_insert_of_notMem hxI
    omega
  have hIb : I.card ≤ b := hind I hIind
  refine ⟨D, ⟨hDne, hDconn, hdom⟩, ?_⟩
  omega

end SmallCDS

section DoubleReserve

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Every vertex in an `m`-connected graph has degree at least `m`. -/
theorem IsKConnected.minDegree_ge {P : SimpleGraph W} [DecidableRel P.Adj] {m : ℕ}
    (hconn : IsKConnected P m) (v : W) :
    m ≤ P.degree v := by
  by_contra hlt
  push Not at hlt
  let S : Finset W := P.neighborFinset v
  have hScard : S.card < m := by rwa [P.card_neighborFinset_eq_degree]
  have hSconn := hconn.2 S hScard
  have hvS : v ∉ S := P.notMem_neighborFinset_self v
  have hlt_univ : (insert v S).card < (Finset.univ : Finset W).card := by
    rw [Finset.card_insert_of_notMem hvS, Finset.card_univ]
    have := hconn.1
    omega
  have hne : ((Finset.univ : Finset W) \ insert v S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨w, hw⟩ := hne
  have hwne : w ≠ v := by
    intro h; exact (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self v S)
  have hwS : w ∉ S := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem h)
  have hreach := hSconn ⟨v, hvS⟩ ⟨w, hwS⟩
  have hne' : (⟨v, hvS⟩ : {x : W // x ∉ S}) ≠ ⟨w, hwS⟩ := fun h => hwne (congrArg Subtype.val h).symm
  obtain ⟨y, hy⟩ := hreach.nonempty_neighborSet_left hne'
  exact y.2 ((P.mem_neighborFinset v y.1).mpr hy)

/-- Helper: greedily pick `n` distinct fresh neighbors outside `U` for a sequence `g : Fin n → W`
when each vertex has degree `≥ |U| + n`. -/
private lemma exists_injective_fresh_neighbors {P : SimpleGraph W} [DecidableRel P.Adj]
    (U : Finset W) {n : ℕ} (g : Fin n → W)
    (hdeg : ∀ i : Fin n, U.card + n ≤ P.degree (g i)) :
    ∃ f : Fin n → W,
      Function.Injective f ∧
      (∀ i : Fin n, f i ∉ U) ∧
      (∀ i : Fin n, P.Adj (g i) (f i)) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hdeg' : ∀ i : Fin k, U.card + k ≤ P.degree (g i.castSucc) := fun i => by
      have := hdeg i.castSucc
      omega
    obtain ⟨f', hf'inj, hf'U, hf'adj⟩ := ih (fun i => g i.castSucc) hdeg'
    let forbid : Finset W := U ∪ Finset.univ.image f'
    have hforbid_card : forbid.card ≤ U.card + k := by
      calc forbid.card ≤ U.card + (Finset.univ.image f').card := Finset.card_union_le _ _
        _ ≤ U.card + (Finset.univ : Finset (Fin k)).card := by
            linarith [Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := f')]
        _ = U.card + k := by simp
    have hdeg_last : U.card + (k + 1) ≤ (P.neighborFinset (g (Fin.last k))).card := by
      rw [P.card_neighborFinset_eq_degree]
      exact hdeg (Fin.last k)
    have havail : (P.neighborFinset (g (Fin.last k)) \ forbid).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨w, hw⟩ := havail
    have hwN : P.Adj (g (Fin.last k)) w := (P.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hw).1
    have hw_not_forbid : w ∉ forbid := (Finset.mem_sdiff.mp hw).2
    have hwU : w ∉ U := fun h => hw_not_forbid (Finset.mem_union_left _ h)
    have hw_not_img : ∀ i : Fin k, f' i ≠ w := fun i h =>
      hw_not_forbid (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, mem_univ i, h⟩))
    let f : Fin (k + 1) → W := Fin.snoc f' w
    refine ⟨f, ?_, ?_, ?_⟩
    · intro i j
      revert j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
        simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd h.symm (hw_not_img j')
      · intro j
        refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
        · simp only [f, Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd h (hw_not_img i')
        · simp only [f, Fin.snoc_castSucc] at h
          exact congrArg Fin.castSucc (hf'inj h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [f] using hwU
      · simpa [f] using hf'U i'
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [f] using hwN
      · simpa [f] using hf'adj i'

/-- Double-reserve extraction: inside an `m`-connected graph `P` with independence number `≤ b`
(`b ≥ 1`) and `m > B = (2b - 1) s (s + 1)` where `s = 2(2b + 4)`, there exist two disjoint
families `D0, D1 : Fin (2b + 4) → Finset W` of pairwise disjoint connected dominating sets of
all of `P`, with `(⋃ D0 ∪ ⋃ D1).card ≤ B`. -/
theorem exists_double_reserve {P : SimpleGraph W} {b m : ℕ}
    (hb : 1 ≤ b) (hconn : IsKConnected P m) (hind : IndepNumLe P b)
    (hm : (2 * b - 1) * (2 * (2 * b + 4)) * (2 * (2 * b + 4) + 1) < m) :
    ∃ D0 D1 : Fin (2 * b + 4) → Finset W,
      Pairwise (fun j₁ j₂ => Disjoint (D0 j₁) (D0 j₂)) ∧
      Pairwise (fun j₁ j₂ => Disjoint (D1 j₁) (D1 j₂)) ∧
      (∀ j₁ j₂ : Fin (2 * b + 4), Disjoint (D0 j₁) (D1 j₂)) ∧
      (∀ j : Fin (2 * b + 4), IsConnectedDominatingSet P (D0 j)) ∧
      (∀ j : Fin (2 * b + 4), IsConnectedDominatingSet P (D1 j)) ∧
      Disjoint (Finset.univ.biUnion D0) (Finset.univ.biUnion D1) ∧
      (Finset.univ.biUnion D0 ∪ Finset.univ.biUnion D1).card ≤
        (2 * b - 1) * (2 * (2 * b + 4)) * (2 * (2 * b + 4) + 1) := by
  classical
  let k : ℕ := 2 * b + 4
  let s : ℕ := 2 * k
  let B : ℕ := (2 * b - 1) * s * (s + 1)
  have hmB : B < m := hm
  -- Step 1: Greedily extract `s` pairwise disjoint connected sets of size `≤ 2b - 1`,
  -- each dominating every vertex outside their union.
  have hstep1 : ∀ r : ℕ, r ≤ s →
      ∃ C : Fin r → Finset W,
        Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (∀ i : Fin r, (C i).Nonempty) ∧
        (∀ i : Fin r, (P.induce (C i : Set W)).Connected) ∧
        (∀ i : Fin r, (C i).card ≤ 2 * b - 1) ∧
        (∀ i : Fin r, ∀ v : W, v ∉ Finset.univ.biUnion C → ∃ u ∈ C i, P.Adj u v) := by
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
        have h1 : t * (2 * b - 1) ≤ (2 * b - 1) * s := by nlinarith
        have h2 : (2 * b - 1) * s ≤ B := by
          dsimp [B]
          nlinarith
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
      have hCnew_ne : Cnew.Nonempty := hD'ne.image _
      have hCnew_card : Cnew.card ≤ 2 * b - 1 := by
        rwa [Finset.card_image_of_injective _ Subtype.val_injective]
      have hCnew_conn : (P.induce (Cnew : Set W)).Connected := by
        let e : (D' : Set {v : W // v ∉ Ut}) ≃ (Cnew : Set W) :=
          { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
            invFun := fun y =>
              let h := Finset.mem_image.mp y.2
              ⟨h.choose, h.choose_spec.1⟩
            left_inv := fun x => by
              apply Subtype.ext
              apply Subtype.ext
              exact (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val x.2)).choose_spec.2
            right_inv := fun y => by
              apply Subtype.ext
              exact (Finset.mem_image.mp y.2).choose_spec.2 }
        let iso : (deleteVerts P Ut).induce (D' : Set _) ≃g P.induce (Cnew : Set W) :=
          { toEquiv := e
            map_rel_iff' := fun {_ _} => Iff.rfl }
        exact iso.connected_iff.mp hD'conn
      let C' : Fin (t + 1) → Finset W := Fin.snoc C Cnew
      have hU' : Finset.univ.biUnion C' = Ut ∪ Cnew := by
        ext v
        simp only [mem_biUnion, mem_univ, true_and, mem_union, Ut]
        constructor
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ (fun i' => ?_) i hi
          · intro h; exact Or.inr (by simpa [C'] using h)
          · intro h; exact Or.inl ⟨i', by simpa [C'] using h⟩
        · rintro (⟨i', hi'⟩ | hnew)
          · exact ⟨i'.castSucc, by simpa [C'] using hi'⟩
          · exact ⟨Fin.last t, by simpa [C'] using hnew⟩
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
        refine Fin.lastCases (by simpa [C'] using hCnew_ne) (fun i' => by simpa [C'] using hCne i') i
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · dsimp only [C']; rw [Fin.snoc_last]; exact hCnew_conn
        · dsimp only [C']; rw [Fin.snoc_castSucc]; exact hCconn i'
      · intro i
        refine Fin.lastCases (by simpa [C'] using hCnew_card) (fun i' => by simpa [C'] using hCcard i') i
      · intro i v hv
        rw [hU'] at hv
        have hvUt : v ∉ Ut := fun h => hv (Finset.mem_union_left _ h)
        have hvCnew : v ∉ Cnew := fun h => hv (Finset.mem_union_right _ h)
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [C', Fin.snoc_last]
          rcases hD'dom ⟨v, hvUt⟩ with hvD' | ⟨u, huD', huv⟩
          · exact absurd (Finset.mem_image_of_mem Subtype.val hvD') hvCnew
          · exact ⟨u.1, Finset.mem_image_of_mem Subtype.val huD', huv⟩
        · simp only [C', Fin.snoc_castSucc]
          exact hCdom i' v hvUt
  obtain ⟨C, hCdisj, hCne, hCconn, hCcard, hCdom⟩ := hstep1 s le_rfl
  let U : Finset W := Finset.univ.biUnion C
  have hU_card : U.card ≤ s * (2 * b - 1) := by
    calc U.card ≤ ∑ i : Fin s, (C i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin s, (2 * b - 1) := Finset.sum_le_sum (fun i _ => hCcard i)
      _ = s * (2 * b - 1) := by simp
  -- Step 2: Repair every pair `(j, u) ∈ Fin s × U` with a fresh neighbor outside `U`.
  let idx := Fin s × {u : W // u ∈ U}
  let eIdx : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  have hcard_idx : Fintype.card idx = s * U.card := by
    simp [idx, Fintype.card_prod]
  let g : Fin (Fintype.card idx) → W := fun t => (eIdx.symm t).2.1
  have hdeg_g : ∀ t : Fin (Fintype.card idx), U.card + Fintype.card idx ≤ P.degree (g t) := by
    intro t
    have hm_deg : m ≤ P.degree (g t) := hconn.minDegree_ge (g t)
    have hleB : U.card + Fintype.card idx ≤ B := by
      rw [hcard_idx]
      have h1 : U.card + s * U.card = U.card * (s + 1) := by ring
      rw [h1]
      dsimp [B]
      nlinarith
    omega
  obtain ⟨f', hf'inj, hf'U, hf'adj⟩ := exists_injective_fresh_neighbors U g hdeg_g
  let rep : idx → W := fun p => f' (eIdx p)
  have hrep_inj : Function.Injective rep := hf'inj.comp eIdx.injective
  have hrep_notU : ∀ p : idx, rep p ∉ U := fun p => hf'U (eIdx p)
  have hrep_adj : ∀ p : idx, P.Adj p.2.1 (rep p) := fun p => by
    have := hf'adj (eIdx p)
    simpa [g, rep] using this
  -- Form the `s` repaired CDSs `D j := C j ∪ {rep (j, u) | u ∈ U}`.
  let F : Fin s → Finset W := fun j =>
    (Finset.univ : Finset {u : W // u ∈ U}).image (fun u => rep (j, u))
  let D : Fin s → Finset W := fun j => C j ∪ F j
  have hD_disj : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_union.mp hvi with hCi | hFi <;>
    rcases Finset.mem_union.mp hvj with hCj | hFj
    · exact Finset.disjoint_left.mp (hCdisj hij) hCi hCj
    · rcases Finset.mem_image.mp hFj with ⟨u, _, rfl⟩
      exact hrep_notU (j, u) (Finset.mem_biUnion.mpr ⟨i, mem_univ i, hCi⟩)
    · rcases Finset.mem_image.mp hFi with ⟨u, _, rfl⟩
      exact hrep_notU (i, u) (Finset.mem_biUnion.mpr ⟨j, mem_univ j, hCj⟩)
    · rcases Finset.mem_image.mp hFi with ⟨ui, _, rfl⟩
      rcases Finset.mem_image.mp hFj with ⟨uj, _, heq⟩
      have hpair := hrep_inj heq
      exact hij (congrArg Prod.fst hpair).symm
  have hD_cds : ∀ j : Fin s, IsConnectedDominatingSet P (D j) := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · exact (hCne j).mono Finset.subset_union_left
    · -- `D j` is connected because `C j` is connected and every `w ∈ F j` lies outside `U`,
      -- hence is adjacent to `C j`.
      obtain ⟨c₀, hc₀⟩ := hCne j
      have hc₀D : c₀ ∈ D j := Finset.mem_union_left _ hc₀
      have : Nonempty (D j : Set W) := ⟨⟨c₀, hc₀D⟩⟩
      have hreach_c0 : ∀ z : (D j : Set W), (P.induce (D j : Set W)).Reachable ⟨c₀, hc₀D⟩ z := by
        intro z
        rcases Finset.mem_union.mp z.2 with hzC | hzF
        · let inc : P.induce (C j : Set W) →g P.induce (D j : Set W) :=
            { toFun := fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩
              map_rel' := fun h => h }
          exact (hCconn j ⟨c₀, hc₀⟩ ⟨z.1, hzC⟩).map inc
        · rcases Finset.mem_image.mp hzF with ⟨u, _, hzu⟩
          have hzU : z.1 ∉ U := hzu ▸ hrep_notU (j, u)
          obtain ⟨c, hcC, hcz⟩ := hCdom j z.1 hzU
          let inc : P.induce (C j : Set W) →g P.induce (D j : Set W) :=
            { toFun := fun a => ⟨a.1, Finset.mem_union_left _ a.2⟩
              map_rel' := fun h => h }
          have hr1 : (P.induce (D j : Set W)).Reachable ⟨c₀, hc₀D⟩
              ⟨c, Finset.mem_union_left _ hcC⟩ :=
            (hCconn j ⟨c₀, hc₀⟩ ⟨c, hcC⟩).map inc
          have hstep : (P.induce (D j : Set W)).Adj ⟨c, Finset.mem_union_left _ hcC⟩ z := hcz
          exact hr1.trans hstep.reachable
      refine ⟨fun a b => (hreach_c0 a).symm.trans (hreach_c0 b)⟩
    · intro v
      by_cases hvU : v ∈ U
      · refine Or.inr ⟨rep (j, ⟨v, hvU⟩), ?_, (hrep_adj (j, ⟨v, hvU⟩)).symm⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ _))
      · obtain ⟨c, hcC, hcv⟩ := hCdom j v hvU
        exact Or.inr ⟨c, Finset.mem_union_left _ hcC, hcv⟩
  have hD_total_card : (Finset.univ.biUnion D).card ≤ B := by
    have hsub : Finset.univ.biUnion D ⊆ U ∪ Finset.univ.image rep := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvD⟩
      rcases Finset.mem_union.mp hvD with hvC | hvF
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, mem_univ j, hvC⟩)
      · rcases Finset.mem_image.mp hvF with ⟨u, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem rep (mem_univ (j, u)))
    calc (Finset.univ.biUnion D).card
        ≤ (U ∪ Finset.univ.image rep).card := Finset.card_le_card hsub
      _ ≤ U.card + (Finset.univ.image rep).card := Finset.card_union_le _ _
      _ ≤ U.card + (Finset.univ : Finset idx).card := by linarith [Finset.card_image_le (s := (Finset.univ : Finset idx)) (f := rep)]
      _ = U.card + Fintype.card idx := by simp
      _ = U.card + s * U.card := by rw [hcard_idx]
      _ = U.card * (s + 1) := by ring
      _ ≤ (s * (2 * b - 1)) * (s + 1) := Nat.mul_le_mul_right _ hU_card
      _ = B := by dsimp [B]; ring
  -- Step 3: Split `D : Fin (2 * k) → Finset W` into two halves `D0, D1 : Fin k → Finset W`.
  let D0 : Fin k → Finset W := fun j => D ⟨j.1, by omega⟩
  let D1 : Fin k → Finset W := fun j => D ⟨j.1 + k, by omega⟩
  have hD0_D1 : ∀ j₁ j₂ : Fin k, Disjoint (D0 j₁) (D1 j₂) := fun j₁ j₂ =>
    hD_disj (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  refine ⟨D0, D1, ?_, ?_, hD0_D1, fun j => hD_cds _, fun j => hD_cds _, ?_, ?_⟩
  · intro j₁ j₂ hne
    exact hD_disj (fun h => hne (Fin.ext (show j₁.1 = j₂.1 from congrArg (Fin.val (n := s)) h)))
  · intro j₁ j₂ hne
    exact hD_disj (fun h => hne (Fin.ext (by
      have hv : j₁.1 + k = j₂.1 + k := congrArg Fin.val h
      omega)))
  · rw [Finset.disjoint_biUnion_left]
    intro j₁ _
    rw [Finset.disjoint_biUnion_right]
    intro j₂ _
    exact hD0_D1 j₁ j₂
  · have hsub : Finset.univ.biUnion D0 ∪ Finset.univ.biUnion D1 ⊆ Finset.univ.biUnion D := by
      intro v hv
      rcases Finset.mem_union.mp hv with h0 | h1
      · rcases Finset.mem_biUnion.mp h0 with ⟨j, _, hvj⟩
        exact Finset.mem_biUnion.mpr ⟨⟨j.1, by omega⟩, mem_univ _, hvj⟩
      · rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hvj⟩
        exact Finset.mem_biUnion.mpr ⟨⟨j.1 + k, by omega⟩, mem_univ _, hvj⟩
    exact le_trans (Finset.card_le_card hsub) hD_total_card

end DoubleReserve

section HallPools

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma eq_of_reachable_deleteVerts_aux {G : SimpleGraph V}
    {S : Finset V} {x : {v : V // v ∉ S}}
    (hN : ∀ y : V, G.Adj x.1 y → y ∈ S)
    {z : {v : V // v ∉ S}} (hr : (deleteVerts G S).Reachable x z) :
    z = x := by
  by_contra hne
  obtain ⟨y, hy⟩ := hr.nonempty_neighborSet_left (Ne.symm hne)
  exact y.2 (hN y.1 hy)

/-- Private toughness-on-independent-sets bound (keeps `ReserveAndHall` independent of
`CorePacking`). -/
private lemma card_neighbor_indep_ge_aux {G : SimpleGraph V} [DecidableRel G.Adj] {τ : ℝ}
    (hτ : IsTough G τ) (hτ0 : 0 ≤ τ) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    {I : Finset V} (hIne : I.Nonempty) (hI : G.IsIndepSet (I : Set V)) :
    τ * (I.card : ℝ) ≤ ((I.biUnion (fun x => G.neighborFinset x)).card : ℝ) := by
  by_cases h1 : I.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.singleton_biUnion, G.card_neighborFinset_eq_degree]
    simp only [card_singleton, Nat.cast_one]
    by_cases hnon : ∃ w : V, w ≠ v ∧ ¬ G.Adj v w
    · obtain ⟨w, hwne, hwnadj⟩ := hnon
      let S : Finset V := G.neighborFinset v
      have hvS : v ∉ S := G.notMem_neighborFinset_self v
      have hwS : w ∉ S := by simpa [S, SimpleGraph.mem_neighborFinset] using hwnadj
      have hne : (deleteVerts G S).connectedComponentMk ⟨v, hvS⟩ ≠
          (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩ := by
        intro heq
        have hzw := eq_of_reachable_deleteVerts_aux
          (fun y hy => (G.mem_neighborFinset v y).mpr hy) (ConnectedComponent.exact heq)
        exact hwne (congrArg Subtype.val hzw)
      have h2 : 2 ≤ numComponents (deleteVerts G S) := by
        let f : Fin 2 → (deleteVerts G S).ConnectedComponent :=
          ![(deleteVerts G S).connectedComponentMk ⟨v, hvS⟩,
            (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩]
        have hf : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · rfl
        simpa [numComponents] using Nat.card_le_card_of_injective f hf
      have hG := hτ S h2
      have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast h2
      rw [G.card_neighborFinset_eq_degree (v := v)] at hG
      nlinarith
    · push Not at hnon
      obtain ⟨u, w, huwne, huwnadj⟩ := hnc
      let S : Finset V := Finset.univ \ {u, w}
      have huS : u ∉ S := by simp [S]
      have hwS : w ∉ S := by simp [S]
      have hNu : ∀ y : V, G.Adj u y → y ∈ S := by
        intro y hy
        simp only [S, mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and, not_or]
        exact ⟨fun h => G.ne_of_adj hy h.symm, fun h => huwnadj (h ▸ hy)⟩
      have hne : (deleteVerts G S).connectedComponentMk ⟨u, huS⟩ ≠
          (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩ := by
        intro heq
        have hzw := eq_of_reachable_deleteVerts_aux hNu (ConnectedComponent.exact heq)
        exact huwne (congrArg Subtype.val hzw).symm
      have h2 : 2 ≤ numComponents (deleteVerts G S) := by
        let f : Fin 2 → (deleteVerts G S).ConnectedComponent :=
          ![(deleteVerts G S).connectedComponentMk ⟨u, huS⟩,
            (deleteVerts G S).connectedComponentMk ⟨w, hwS⟩]
        have hf : Function.Injective f := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hne
          · exact absurd hab.symm hne
          · rfl
        simpa [numComponents] using Nat.card_le_card_of_injective f hf
      have hG := hτ S h2
      have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast h2
      have hNv : G.neighborFinset v = Finset.univ.erase v := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
        exact ⟨fun h => (G.ne_of_adj h).symm, fun h => hnon y h⟩
      have hdeg : G.degree v = Fintype.card V - 1 := by
        rw [← G.card_neighborFinset_eq_degree, hNv, card_erase_of_mem (mem_univ v), card_univ]
      have hScard : S.card = Fintype.card V - 2 := by
        rw [Finset.card_sdiff_of_subset (subset_univ _), card_univ, card_pair huwne]
      have hSdegr : (S.card : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast (show S.card ≤ G.degree v by omega)
      nlinarith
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
      have hNa : ∀ y : V, G.Adj a.1 y → y ∈ S := fun y hy =>
        Finset.mem_biUnion.mpr ⟨a.1, a.2, (G.mem_neighborFinset a.1 y).mpr hy⟩
      have hba := eq_of_reachable_deleteVerts_aux hNa (ConnectedComponent.exact hab)
      exact Subtype.ext (congrArg Subtype.val hba).symm
    have hIcard : I.card ≤ numComponents (deleteVerts G S) := by
      simpa [numComponents] using Nat.card_le_card_of_injective f hf
    have h2 : 2 ≤ numComponents (deleteVerts G S) := le_trans hI2 hIcard
    have hG := hτ S h2
    have hIr : (I.card : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by exact_mod_cast hIcard
    nlinarith

/-- Hall `D`-neighbor pool extraction avoiding one reserve half in every core.

Given pairwise disjoint cores `P : Fin N → Finset V` with double reserves `R0, R1` of combined
size `≤ B` (`B ≥ 1`), an acyclic ordering `ord` of the exterior `E = V \ ⋃ P` with max in-degree
`≤ w - 1` (`w ≥ 1`) and `w`-colorability, and noncomplete toughness `τ ≥ w - 1 + B * w * D`,
constructs pairwise disjoint `D`-element out-neighbor pools `Q : E → Finset V` and a choice
`choice : Fin N → Bool` such that every `Q x` is disjoint from every chosen reserve half
`if choice i then R0 i else R1 i`. -/
theorem exists_hall_pools_disjoint_reserves {G : SimpleGraph V} [DecidableRel G.Adj]
    {N B w D n : ℕ} {τ : ℝ}
    (hB : 1 ≤ B) (hw : 1 ≤ w)
    {P R0 R1 : Fin N → Finset V}
    (hPdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hR0sub : ∀ i : Fin N, R0 i ⊆ P i)
    (hR1sub : ∀ i : Fin N, R1 i ⊆ P i)
    (hRdisj : ∀ i : Fin N, Disjoint (R0 i) (R1 i))
    (hRcard : ∀ i : Fin N, (R0 i ∪ R1 i).card ≤ B)
    (ord : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V) ≃ Fin n)
    (hin : ∀ v : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
      (Finset.univ.filter (fun u : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V) =>
        (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).Adj u v ∧
          ord u < ord v)).card ≤ w - 1)
    (hcol : ∀ X : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
      X.Nonempty →
      ∃ I : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
        I ⊆ X ∧
        (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).IsIndepSet
          (I : Set _) ∧
        X.card ≤ w * I.card)
    (hτ : IsTough G τ)
    (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hτge : (w - 1 + B * w * D : ℝ) ≤ τ) :
    ∃ (Q : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V) → Finset V)
      (choice : Fin N → Bool),
      Pairwise (fun x y => Disjoint (Q x) (Q y)) ∧
      (∀ x, (Q x).card = D) ∧
      (∀ x, ∀ y ∈ Q x, G.Adj x.1 y ∧
        (y ∈ Finset.univ.biUnion P ∨
          ∃ hy : y ∈ (Finset.univ \ Finset.univ.biUnion P : Finset V),
            ord x < ord ⟨y, hy⟩)) ∧
      (∀ x (i : Fin N), Disjoint (Q x) (if choice i then R0 i else R1 i)) := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  let EType := ↥(E : Set V)
  let Rboth : Fin N → Finset V := fun i => R0 i ∪ R1 i
  have hRboth_sub : ∀ i : Fin N, Rboth i ⊆ P i := fun i =>
    Finset.union_subset (hR0sub i) (hR1sub i)
  have hRboth_disj : Pairwise (fun i j => Disjoint (Rboth i) (Rboth j)) := fun i j hij =>
    (hPdisj hij).mono (hRboth_sub i) (hRboth_sub j)
  let Rall : Finset V := Finset.univ.biUnion Rboth
  -- Slots: one slot per combined double reserve `R0 i ∪ R1 i`, plus singletons outside `Rall`.
  let Slot := Sum (Fin N) {v : V // v ∉ Rall}
  let slotOf : V → Slot := fun v =>
    if hv : v ∈ Rall then
      Sum.inl (Finset.mem_biUnion.mp hv).choose
    else
      Sum.inr ⟨v, hv⟩
  let slotVerts : Slot → Finset V := fun s =>
    match s with
    | Sum.inl i => Rboth i
    | Sum.inr u => {u.1}
  have hslot_iff : ∀ (v : V) (s : Slot), slotOf v = s ↔ v ∈ slotVerts s := by
    intro v s
    cases s with
    | inl i =>
      constructor
      · intro h
        by_cases hv : v ∈ Rall
        · simp only [slotOf, hv, ↓reduceDIte] at h
          cases h
          exact (Finset.mem_biUnion.mp hv).choose_spec.2
        · simp [slotOf, hv] at h
      · intro hvRi
        have hv : v ∈ Rall := Finset.mem_biUnion.mpr ⟨i, mem_univ i, hvRi⟩
        simp only [slotOf, hv, ↓reduceDIte]
        apply congrArg Sum.inl
        have hspec := (Finset.mem_biUnion.mp hv).choose_spec.2
        by_contra hne
        exact Finset.disjoint_left.mp (hRboth_disj hne) hspec hvRi
    | inr u =>
      constructor
      · intro h
        by_cases hv : v ∈ Rall
        · simp [slotOf, hv] at h
        · simp only [slotOf, hv, ↓reduceDIte] at h
          cases h
          simp [slotVerts]
      · intro hv
        have hvu : v = u.1 := Finset.mem_singleton.mp hv
        subst hvu
        simp [slotOf, u.2]
  have hslot_card : ∀ s : Slot, (slotVerts s).card ≤ B := by
    intro s
    cases s with
    | inl i => exact hRcard i
    | inr u => simpa [slotVerts] using hB
  have hfiber_bound : ∀ Y : Finset V, Y.card ≤ B * (Y.image slotOf).card := by
    intro Y
    have hsub : Y ⊆ (Y.image slotOf).biUnion slotVerts := by
      intro v hv
      exact Finset.mem_biUnion.mpr
        ⟨slotOf v, Finset.mem_image_of_mem slotOf hv, (hslot_iff v (slotOf v)).mp rfl⟩
    calc Y.card ≤ ((Y.image slotOf).biUnion slotVerts).card := Finset.card_le_card hsub
      _ ≤ ∑ s ∈ Y.image slotOf, (slotVerts s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Y.image slotOf, B := Finset.sum_le_sum (fun s _ => hslot_card s)
      _ = (Y.image slotOf).card * B := by simp
      _ = B * (Y.image slotOf).card := by ring
  -- Out-neighborhood of `x ∈ E`: neighbors in `C`, or neighbors `y ∈ E` with `ord x < ord y`.
  let outNbrs : EType → Finset V := fun x =>
    (G.neighborFinset x.1).filter (fun y => y ∈ C ∨ ∃ hy : y ∈ E, ord x < ord ⟨y, hy⟩)
  have hin_sdiff : ∀ x : EType, (G.neighborFinset x.1 \ outNbrs x).card ≤ w - 1 := by
    intro x
    let inSet := Finset.univ.filter (fun u : EType =>
      (G.induce (E : Set V)).Adj u x ∧ ord u < ord x)
    have hsub : G.neighborFinset x.1 \ outNbrs x ⊆ inSet.image Subtype.val := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hadj : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy.1
      have hnotout : ¬ (y ∈ C ∨ ∃ hyE : y ∈ E, ord x < ord ⟨y, hyE⟩) := by
        intro h
        exact hy.2 (Finset.mem_filter.mpr ⟨hy.1, h⟩)
      push Not at hnotout
      have hyE : y ∈ E := Finset.mem_sdiff.mpr ⟨mem_univ y, hnotout.1⟩
      have hne : (⟨y, hyE⟩ : EType) ≠ x := fun h =>
        G.ne_of_adj hadj (congrArg Subtype.val h).symm
      have hord_ne : ord ⟨y, hyE⟩ ≠ ord x := fun h => hne (ord.injective h)
      have hlt : ord ⟨y, hyE⟩ < ord x := lt_of_le_of_ne (hnotout.2 hyE) hord_ne
      refine Finset.mem_image.mpr ⟨⟨y, hyE⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_univ _, hadj.symm, hlt⟩
    calc (G.neighborFinset x.1 \ outNbrs x).card
        ≤ (inSet.image Subtype.val).card := Finset.card_le_card hsub
      _ = inSet.card := Finset.card_image_of_injective _ Subtype.val_injective
      _ ≤ w - 1 := hin x
  -- Apply Hall's Marriage Theorem to `t : (EType × Fin D) → Finset Slot`.
  let t : (EType × Fin D) → Finset Slot := fun p => (outNbrs p.1).image slotOf
  have hhall : ∀ S : Finset (EType × Fin D), S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · let X : Finset EType := S.image Prod.fst
      have hXne : X.Nonempty := hS.image Prod.fst
      have hSX : S.card ≤ X.card * D := by
        have hsub : S ⊆ X ×ˢ (Finset.univ : Finset (Fin D)) := by
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, mem_univ _⟩
        calc S.card ≤ (X ×ˢ (Finset.univ : Finset (Fin D))).card := Finset.card_le_card hsub
          _ = X.card * D := by simp
      obtain ⟨I, hIX, hIind, hXI⟩ := hcol X hXne
      have hIne : I.Nonempty := by
        rw [← Finset.card_pos]
        have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
        by_contra h0
        have hI0 : I.card = 0 := by omega
        rw [hI0, mul_zero] at hXI
        omega
      let IV : Finset V := I.image Subtype.val
      have hIV_card : IV.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hIV_ne : IV.Nonempty := hIne.image Subtype.val
      have hIV_ind : G.IsIndepSet (IV : Set V) := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
        exact hIind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
          (fun h => huv (congrArg Subtype.val h))
      have hτ0 : 0 ≤ τ := by
        have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have hBWD : (0 : ℝ) ≤ (B : ℝ) * (w : ℝ) * (D : ℝ) := by positivity
        linarith
      let NG : Finset V := IV.biUnion (fun x => G.neighborFinset x)
      let Nout : Finset V := I.biUnion outNbrs
      have hNG_ge : τ * (I.card : ℝ) ≤ (NG.card : ℝ) := by
        rw [← hIV_card]
        exact card_neighbor_indep_ge_aux hτ hτ0 hnc hIV_ne hIV_ind
      have hNG_le : NG.card ≤ Nout.card + I.card * (w - 1) := by
        have hsub : NG ⊆ Nout ∪ I.biUnion (fun x => G.neighborFinset x.1 \ outNbrs x) := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨v, hvIV, hvy⟩
          rcases Finset.mem_image.mp hvIV with ⟨x, hxI, rfl⟩
          by_cases hyout : y ∈ outNbrs x
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxI, hyout⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_sdiff.mpr ⟨hvy, hyout⟩⟩)
        calc NG.card
            ≤ (Nout ∪ I.biUnion (fun x => G.neighborFinset x.1 \ outNbrs x)).card :=
                Finset.card_le_card hsub
          _ ≤ Nout.card + (I.biUnion (fun x => G.neighborFinset x.1 \ outNbrs x)).card :=
                Finset.card_union_le _ _
          _ ≤ Nout.card + ∑ x ∈ I, (G.neighborFinset x.1 \ outNbrs x).card := by
                linarith [Finset.card_biUnion_le (s := I) (t := fun x => G.neighborFinset x.1 \ outNbrs x)]
          _ ≤ Nout.card + ∑ _x ∈ I, (w - 1) := by
                linarith [Finset.sum_le_sum (s := I) (fun x _ => hin_sdiff x)]
          _ = Nout.card + I.card * (w - 1) := by simp
      have hNout_ge_nat : B * w * D * I.card ≤ Nout.card := by
        have hNG_le_r : (NG.card : ℝ) ≤ (Nout.card : ℝ) + (I.card : ℝ) * ((w : ℝ) - 1) := by
          have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw]; simp
          have h1 : (NG.card : ℝ) ≤ (Nout.card : ℝ) + (I.card : ℝ) * ((w - 1 : ℕ) : ℝ) := by
            exact_mod_cast hNG_le
          rwa [hcast] at h1
        have hIr0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have hBWD_r : ((B * w * D * I.card : ℕ) : ℝ) ≤ (Nout.card : ℝ) := by
          push_cast
          nlinarith
        exact_mod_cast hBWD_r
      have hslots_sub : Nout.image slotOf ⊆ S.biUnion t := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨y, hyNout, rfl⟩
        rcases Finset.mem_biUnion.mp hyNout with ⟨x, hxI, hyx⟩
        have hxX : x ∈ X := hIX hxI
        rcases Finset.mem_image.mp hxX with ⟨p, hpS, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_image_of_mem slotOf hyx⟩
      have hB_le : B * S.card ≤ B * (S.biUnion t).card := by
        calc B * S.card
            ≤ B * (X.card * D) := Nat.mul_le_mul_left B hSX
          _ ≤ B * ((w * I.card) * D) := Nat.mul_le_mul_left B (Nat.mul_le_mul_right D hXI)
          _ = B * w * D * I.card := by ring
          _ ≤ Nout.card := hNout_ge_nat
          _ ≤ B * (Nout.image slotOf).card := hfiber_bound Nout
          _ ≤ B * (S.biUnion t).card := Nat.mul_le_mul_left B (Finset.card_le_card hslots_sub)
      exact Nat.le_of_mul_le_mul_left hB_le (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  -- Lift each slot `f p ∈ (outNbrs p.1).image slotOf` back to a concrete out-neighbor `g p`.
  let g : (EType × Fin D) → V := fun p => (Finset.mem_image.mp (hfmem p)).choose
  have hg_mem : ∀ p, g p ∈ outNbrs p.1 := fun p => (Finset.mem_image.mp (hfmem p)).choose_spec.1
  have hg_slot : ∀ p, slotOf (g p) = f p := fun p => (Finset.mem_image.mp (hfmem p)).choose_spec.2
  have hg_inj : Function.Injective g := by
    intro p₁ p₂ heq
    apply hfinj
    rw [← hg_slot p₁, ← hg_slot p₂, heq]
  let Q : EType → Finset V := fun x =>
    (Finset.univ : Finset (Fin D)).image (fun d => g (x, d))
  -- Any combined reserve `R0 i ∪ R1 i` is hit by at most one element across all pools `Q x`.
  have hhit_unique : ∀ (i : Fin N) (x₁ x₂ : EType) (v₁ v₂ : V),
      v₁ ∈ Q x₁ → v₁ ∈ Rboth i → v₂ ∈ Q x₂ → v₂ ∈ Rboth i → v₁ = v₂ := by
    intro i x₁ x₂ v₁ v₂ hv₁Q hv₁R hv₂Q hv₂R
    rcases Finset.mem_image.mp hv₁Q with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂Q with ⟨d₂, _, rfl⟩
    have hs₁ : f (x₁, d₁) = Sum.inl i := by
      rw [← hg_slot]
      exact (hslot_iff _ (Sum.inl i)).mpr hv₁R
    have hs₂ : f (x₂, d₂) = Sum.inl i := by
      rw [← hg_slot]
      exact (hslot_iff _ (Sum.inl i)).mpr hv₂R
    have hp : (x₁, d₁) = (x₂, d₂) := hfinj (hs₁.trans hs₂.symm)
    rw [hp]
  let choice : Fin N → Bool := fun i =>
    if ∃ x : EType, ∃ v ∈ Q x, v ∈ R0 i then false else true
  refine ⟨Q, choice, ?_, ?_, ?_, ?_⟩
  · -- Pairwise disjointness of `Q`.
    intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨d₂, _, heq⟩
    exact hne (congrArg Prod.fst (hg_inj heq)).symm
  · -- Each pool `Q x` has size `D`.
    intro x
    have hinj_x : Function.Injective (fun d : Fin D => g (x, d)) := fun d₁ d₂ h =>
      congrArg Prod.snd (hg_inj h)
    rw [Finset.card_image_of_injective _ hinj_x, Finset.card_univ, Fintype.card_fin]
  · -- Every `y ∈ Q x` is an out-neighbor of `x`.
    intro x y hy
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
    have hmem := hg_mem (x, d)
    have hfilt := Finset.mem_filter.mp hmem
    exact ⟨(G.mem_neighborFinset x.1 _).mp hfilt.1, hfilt.2⟩
  · -- Every `Q x` is disjoint from the chosen reserve half of every core `i`.
    intro x i
    by_cases hhit0 : ∃ x₀ : EType, ∃ v₀ ∈ Q x₀, v₀ ∈ R0 i
    · have hc : choice i = false := by simp [choice, hhit0]
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨x₀, v₀, hv₀Q, hv₀R0⟩ := hhit0
      rw [Finset.disjoint_left]
      intro v hvQ hvR1
      have hv_eq : v = v₀ :=
        hhit_unique i x x₀ v v₀ hvQ (Finset.mem_union_right _ hvR1)
          hv₀Q (Finset.mem_union_left _ hv₀R0)
      subst hv_eq
      exact Finset.disjoint_left.mp (hRdisj i) hv₀R0 hvR1
    · have hc : choice i = true := by simp [choice, hhit0]
      rw [hc]
      simp only [↓reduceIte]
      rw [Finset.disjoint_left]
      intro v hvQ hvR0
      exact hhit0 ⟨x, v, hvQ, hvR0⟩

end HallPools

end BoundedTreeAlphaToughness

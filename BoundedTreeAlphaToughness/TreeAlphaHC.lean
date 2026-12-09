import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.Params
import BoundedTreeAlphaToughness.ChvatalErdos
import BoundedTreeAlphaToughness.CorePacking
import BoundedTreeAlphaToughness.ReserveAndHall
import BoundedTreeAlphaToughness.ShortcutAndMatroid
import BoundedTreeAlphaToughness.AlternatingComb
import BoundedTreeAlphaToughness.FlexibleAbsorption
import BoundedTreeAlphaToughness.Corollaries
import BoundedTreeAlphaToughness.MainTheorem
import BoundedTreeAlphaToughness.CyclicBinaryCover
import BoundedTreeAlphaToughness.StarFree

/-!
# Bounded Tree-Independence Toughness Implies Hamilton-Connectedness

This module upgrades the bounded tree-independence Hamiltonicity pipeline (`MainTheorem.lean`)
to full Hamilton-connectedness, `r`-Hamilton-connectedness, and the induced-tree
Chvátal–Erdős Hamilton-connectedness corollary without altering `toughThreshold`:

- `bounded_treeAlpha_tough_hamiltonConnected`: Every `(toughThreshold c_conn d_conn b + 1)`-tough
  graph on at least `3` vertices with `tree-α(G) ≤ b` (`b ≥ 1`) is Hamilton-connected.
- `bounded_treeAlpha_tough_rHamiltonConnected`: `r`-Hamilton-connectedness corollary at
  `toughThreshold c_conn d_conn b + r / 2 + 1`.
- `inducedTree_chvatal_erdos_hamiltonConnected`: Chvátal–Erdős-type Hamilton-connectedness
  corollary for graphs whose induced trees have order at most `t` (`t ≥ 2`).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

/-! ## Section 1: Parameter Inequalities -/

section ParamBoundsHC

lemma BParam_ge_72 {b : ℕ} (hb : 1 ≤ b) : 72 ≤ BParam b := by
  unfold BParam sParam
  have h1 : 1 ≤ 2 * b - 1 := by omega
  have h2 : 8 ≤ 2 * (2 * b + 4) := by omega
  have h3 : 9 ≤ 2 * (2 * b + 4) + 1 := by omega
  calc 72 = 1 * 8 * 9 := by norm_num
    _ ≤ (2 * b - 1) * (2 * (2 * b + 4)) * (2 * (2 * b + 4) + 1) := by gcongr

/-- The anchored Hall toughness threshold `w - 1 + B * w * (D + 2)` already lies below
`toughThreshold c_conn d_conn b`. -/
lemma anchored_hall_threshold_le_toughThreshold {c_conn d_conn b : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    ((wParam c_conn d_conn b : ℝ) - 1 +
      (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b + 2 : ℕ) : ℝ)) ≤
      toughThreshold c_conn d_conn b := by
  set B := BParam b
  set m := mParam c_conn d_conn b
  set w := wParam c_conn d_conn b
  set D := DParam c_conn d_conn b
  set J := JParam c_conn d_conn b
  set K := KParam c_conn d_conn b
  set MK := MKParam c_conn d_conn b
  have hB_lt_m : B < m := BParam_lt_mParam hc hb
  have hm_le_w : m ≤ w := by
    show m ≤ 2 * b * m
    calc m = 1 * 1 * m := by ring
      _ ≤ 2 * b * m := by gcongr; omega
  have hB_le_w : B ≤ w := by omega
  have hw_pos : 1 ≤ w := wParam_pos hb
  have hD_ge : 100 ≤ D := DParam_ge c_conn d_conn b
  have hBw_le_D : B * w ≤ D := by
    have h1 : B * w ≤ w * w := Nat.mul_le_mul_right w hB_le_w
    have h2 : w * w ≤ 100 * w ^ 2 + 100 := by nlinarith
    exact le_trans h1 h2
  have hw_le_D : w ≤ D := by
    have h1 : w ≤ w ^ 2 := by nlinarith
    have h2 : w ^ 2 ≤ 100 * w ^ 2 + 100 := by nlinarith
    exact le_trans h1 h2
  have hD_le_J : D ≤ J := by
    have hMq := MqParam_ge (d_conn := d_conn) hc
    show DParam c_conn d_conn b ≤ JParam c_conn d_conn b
    unfold JParam
    nlinarith
  have h32_le_K : 32 * D * (D + 1) ≤ K := by
    have hJK : 32 * J * (D + 1) ≤ K := by
      show 32 * JParam c_conn d_conn b * (DParam c_conn d_conn b + 1) ≤ KParam c_conn d_conn b
      unfold KParam
      omega
    have h1 : 32 * D * (D + 1) ≤ 32 * J * (D + 1) := by gcongr
    exact le_trans h1 hJK
  have hK_le_MK : 6 * K ≤ MK := by
    show 6 * K ≤ MKParam c_conn d_conn b
    unfold MKParam
    nlinarith
  have hnat : w + B * w * (D + 2) ≤ 4 * MK := by
    have h1 : B * w * (D + 2) ≤ D * (D + 2) := Nat.mul_le_mul_right _ hBw_le_D
    nlinarith
  have hR : ((w + B * w * (D + 2) : ℕ) : ℝ) ≤ 4 * (MK : ℝ) := by exact_mod_cast hnat
  have hcast :
      (w : ℝ) - 1 + (B : ℝ) * (w : ℝ) * ((D + 2 : ℕ) : ℝ) ≤ ((w + B * w * (D + 2) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact le_trans hcast (le_trans hR (four_MK_le_toughThreshold c_conn d_conn b))

/-- Minimum degree margin in a noncomplete `(toughThreshold + 1)`-tough graph leaves at least
`max 2 (2 * B)` neighbors for each endpoint inside `G - {u, v}`. -/
lemma two_B_le_two_toughThreshold_add_one {c_conn d_conn b : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    ((max 2 (2 * BParam b) : ℕ) : ℝ) ≤ 2 * (toughThreshold c_conn d_conn b + 1) - 1 := by
  have hB72 : 72 ≤ BParam b := BParam_ge_72 hb
  have hmax : max 2 (2 * BParam b) = 2 * BParam b := Nat.max_eq_right (by omega)
  rw [hmax]
  have hB_lt_m : (BParam b : ℝ) ≤ (mParam c_conn d_conn b : ℝ) := by
    exact_mod_cast le_of_lt (BParam_lt_mParam (d_conn := d_conn) hc hb)
  have hm_le_τ : (mParam c_conn d_conn b : ℝ) ≤ toughThreshold c_conn d_conn b :=
    mParam_le_toughThreshold hb
  push_cast
  linarith

/-- Combined Stage 1 exterior footprint + Stage 2 core-child usage over `14` anchor-avoiding trees
leaves at least `2` unused children in `Q x` for every exterior vertex `x`. -/
lemma stage1_stage2_children_margin_14 {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    (((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
        (DParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
      5 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4) +
    (((2 : ℝ) / (14 : ℝ)) * (DParam c_conn d_conn b : ℝ) + 4) + 2 ≤
      (DParam c_conn d_conn b : ℝ) := by
  set w := wParam c_conn d_conn b
  set D := DParam c_conn d_conn b
  set J := JParam c_conn d_conn b
  set K := KParam c_conn d_conn b
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (by have := KParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < K)
  have hJK_nat : 32 * J * (D + 1) ≤ K := by
    show 32 * JParam c_conn d_conn b * (DParam c_conn d_conn b + 1) ≤ KParam c_conn d_conn b
    unfold KParam
    omega
  have hJK_R : 32 * (J : ℝ) * ((D : ℝ) + 1) ≤ (K : ℝ) := by
    exact_mod_cast hJK_nat
  have hterm1 : ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) ≤ (D : ℝ) / 32 := by
    rw [show ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) =
        ((J : ℝ) * (D : ℝ) * ((D : ℝ) + 1)) / (K : ℝ) by ring]
    rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 32)]
    have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hDeq : (D : ℝ) = 100 * (w : ℝ) ^ 2 + 100 := by
    show (DParam c_conn d_conn b : ℝ) = _
    unfold DParam
    push_cast
    ring
  have h8w : ((8 * w : ℕ) : ℝ) = 8 * (w : ℝ) := by push_cast; ring
  rw [h8w]
  nlinarith

end ParamBoundsHC

/-! ## Section 2: Anchored Hall Pools Avoiding Double Reserves -/

section AnchoredHall

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Anchored Hall `D`-neighbor pool extraction avoiding one reserve half in every core.

Extends `ReserveAndHall.exists_hall_pools_disjoint_reserves` with two anchor candidate sets
`A_u, A_v` of size `≥ 2 * B`, extracting pairwise disjoint `D`-element out-neighbor pools `Q x`,
distinct anchors `c_u ∈ A_u`, `c_v ∈ A_v` disjoint from every `Q x`, and a reserve-half choice
`choice : Fin N → Bool` avoiding every `Q x` as well as both anchors `c_u, c_v`. -/
theorem exists_anchored_hall_pools_disjoint_reserves {H : SimpleGraph W} [DecidableRel H.Adj]
    {N B w D n : ℕ} {τ : ℝ}
    (hB : 1 ≤ B) (hw : 1 ≤ w)
    {P R0 R1 : Fin N → Finset W}
    (hPdisj : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hR0sub : ∀ i : Fin N, R0 i ⊆ P i)
    (hR1sub : ∀ i : Fin N, R1 i ⊆ P i)
    (hRdisj : ∀ i : Fin N, Disjoint (R0 i) (R1 i))
    (hRcard : ∀ i : Fin N, (R0 i ∪ R1 i).card ≤ B)
    (ord : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W) ≃ Fin n)
    (hin : ∀ v : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W),
      (Finset.univ.filter (fun u : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W) =>
        (H.induce ((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W)).Adj u v ∧
          ord u < ord v)).card ≤ w - 1)
    (hcol : ∀ X : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W),
      X.Nonempty →
      ∃ I : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W),
        I ⊆ X ∧
        (H.induce ((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W)).IsIndepSet
          (I : Set _) ∧
        X.card ≤ w * I.card)
    (hτ : IsTough H τ)
    (hnc : ∃ x y : W, x ≠ y ∧ ¬ H.Adj x y)
    (hτge : ((w : ℝ) - 1 + (B : ℝ) * (w : ℝ) * ((D + 2 : ℕ) : ℝ)) ≤ τ)
    (A_u A_v : Finset W)
    (hAu : 2 * B ≤ A_u.card)
    (hAv : 2 * B ≤ A_v.card) :
    ∃ (Q : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W) → Finset W)
      (choice : Fin N → Bool)
      (c_u c_v : W),
      c_u ∈ A_u ∧ c_v ∈ A_v ∧ c_u ≠ c_v ∧
      Pairwise (fun x y => Disjoint (Q x) (Q y)) ∧
      (∀ x, (Q x).card = D) ∧
      (∀ x, ∀ y ∈ Q x, H.Adj x.1 y ∧
        (y ∈ Finset.univ.biUnion P ∨
          ∃ hy : y ∈ (Finset.univ \ Finset.univ.biUnion P : Finset W),
            ord x < ord ⟨y, hy⟩)) ∧
      (∀ x, c_u ∉ Q x ∧ c_v ∉ Q x) ∧
      (∀ x (i : Fin N), Disjoint (Q x) (if choice i then R0 i else R1 i)) ∧
      (∀ i : Fin N, c_u ∉ (if choice i then R0 i else R1 i) ∧
                    c_v ∉ (if choice i then R0 i else R1 i)) := by
  classical
  let C : Finset W := Finset.univ.biUnion P
  let E : Finset W := Finset.univ \ C
  let EType := ↥(E : Set W)
  let Rboth : Fin N → Finset W := fun i => R0 i ∪ R1 i
  have hRboth_sub : ∀ i : Fin N, Rboth i ⊆ P i := fun i =>
    Finset.union_subset (hR0sub i) (hR1sub i)
  have hRboth_disj : Pairwise (fun i j => Disjoint (Rboth i) (Rboth j)) := fun i j hij =>
    (hPdisj hij).mono (hRboth_sub i) (hRboth_sub j)
  let Rall : Finset W := Finset.univ.biUnion Rboth
  let Slot := Sum (Fin N) {v : W // v ∉ Rall}
  let slotOf : W → Slot := fun v =>
    if hv : v ∈ Rall then
      Sum.inl (Finset.mem_biUnion.mp hv).choose
    else
      Sum.inr ⟨v, hv⟩
  let slotVerts : Slot → Finset W := fun s =>
    match s with
    | Sum.inl i => Rboth i
    | Sum.inr u => {u.1}
  have hslot_iff : ∀ (v : W) (s : Slot), slotOf v = s ↔ v ∈ slotVerts s := by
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
  have hfiber_bound : ∀ Y : Finset W, Y.card ≤ B * (Y.image slotOf).card := by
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
  let outNbrs : EType → Finset W := fun x =>
    (H.neighborFinset x.1).filter (fun y => y ∈ C ∨ ∃ hy : y ∈ E, ord x < ord ⟨y, hy⟩)
  have hin_sdiff : ∀ x : EType, (H.neighborFinset x.1 \ outNbrs x).card ≤ w - 1 := by
    intro x
    let inSet := Finset.univ.filter (fun u : EType =>
      (H.induce (E : Set W)).Adj u x ∧ ord u < ord x)
    have hsub : H.neighborFinset x.1 \ outNbrs x ⊆ inSet.image Subtype.val := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      have hadj : H.Adj x.1 y := (H.mem_neighborFinset x.1 y).mp hy.1
      have hnotout : ¬ (y ∈ C ∨ ∃ hyE : y ∈ E, ord x < ord ⟨y, hyE⟩) := by
        intro h
        exact hy.2 (Finset.mem_filter.mpr ⟨hy.1, h⟩)
      push Not at hnotout
      have hyE : y ∈ E := Finset.mem_sdiff.mpr ⟨mem_univ y, hnotout.1⟩
      have hne : (⟨y, hyE⟩ : EType) ≠ x := fun h =>
        H.ne_of_adj hadj (congrArg Subtype.val h).symm
      have hord_ne : ord ⟨y, hyE⟩ ≠ ord x := fun h => hne (ord.injective h)
      have hlt : ord ⟨y, hyE⟩ < ord x := lt_of_le_of_ne (hnotout.2 hyE) hord_ne
      refine Finset.mem_image.mpr ⟨⟨y, hyE⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨mem_univ _, hadj.symm, hlt⟩
    calc (H.neighborFinset x.1 \ outNbrs x).card
        ≤ (inSet.image Subtype.val).card := Finset.card_le_card hsub
      _ = inSet.card := Finset.card_image_of_injective _ Subtype.val_injective
      _ ≤ w - 1 := hin x
  let Idx := (EType × Fin D) ⊕ Fin 2
  let cand : Idx → Finset W := fun idx =>
    match idx with
    | Sum.inl p => outNbrs p.1
    | Sum.inr j => if j = 0 then A_u else A_v
  let t : Idx → Finset Slot := fun idx => (cand idx).image slotOf
  have hhall : ∀ S : Finset Idx, S.card ≤ (S.biUnion t).card := by
    intro S
    let S_L : Finset (EType × Fin D) := Finset.univ.filter (fun p => Sum.inl p ∈ S)
    let S_R : Finset (Fin 2) := Finset.univ.filter (fun j => Sum.inr j ∈ S)
    have hS_eq : S = S_L.image Sum.inl ∪ S_R.image Sum.inr := by
      ext idx
      simp only [S_L, S_R, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases idx with
      | inl p =>
        refine ⟨fun h => Or.inl ⟨p, h, rfl⟩, ?_⟩
        rintro (⟨q, hq, heq⟩ | ⟨_, _, h⟩)
        · exact Sum.inl.inj heq ▸ hq
        · cases h
      | inr j =>
        refine ⟨fun h => Or.inr ⟨j, h, rfl⟩, ?_⟩
        rintro (⟨_, _, h⟩ | ⟨k, hk, heq⟩)
        · cases h
        · exact Sum.inr.inj heq ▸ hk
    have hS_disj : Disjoint (S_L.image Sum.inl) (S_R.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro idx h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
      cases h
    have hS_card : S.card = S_L.card + S_R.card := by
      rw [hS_eq, Finset.card_union_of_disjoint hS_disj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
    have hSR_le : S_R.card ≤ 2 := le_trans (Finset.card_le_univ S_R) (by simp)
    by_cases hSL : S_L.Nonempty
    · let X : Finset EType := S_L.image Prod.fst
      have hXne : X.Nonempty := hSL.image Prod.fst
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
      have hSL_le : S_L.card ≤ X.card * D := by
        have hsub : S_L ⊆ X ×ˢ (Finset.univ : Finset (Fin D)) := by
          intro p hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, mem_univ _⟩
        calc S_L.card ≤ (X ×ˢ (Finset.univ : Finset (Fin D))).card := Finset.card_le_card hsub
          _ = X.card * D := by simp
      have hSX : S.card ≤ X.card * (D + 2) := by nlinarith
      obtain ⟨I, hIX, hIind, hXI⟩ := hcol X hXne
      have hIne : I.Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have hI0 : I.card = 0 := by omega
        rw [hI0, mul_zero] at hXI
        omega
      let IV : Finset W := I.image Subtype.val
      have hIV_card : IV.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hIV_ne : IV.Nonempty := hIne.image Subtype.val
      have hIV_ind : H.IsIndepSet (IV : Set W) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
        exact hIind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb')
          (fun h => hxy (congrArg Subtype.val h))
      have hτ0 : 0 ≤ τ := by
        have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
        have hBWD : (0 : ℝ) ≤ (B : ℝ) * (w : ℝ) * ((D + 2 : ℕ) : ℝ) := by positivity
        linarith
      let NG : Finset W := IV.biUnion (fun x => H.neighborFinset x)
      let Nout : Finset W := I.biUnion outNbrs
      have hNG_ge : τ * (I.card : ℝ) ≤ (NG.card : ℝ) := by
        rw [← hIV_card]
        exact hτ.card_neighbor_indep_ge hτ0 hnc hIV_ne hIV_ind
      have hNG_le : NG.card ≤ Nout.card + I.card * (w - 1) := by
        have hsub : NG ⊆ Nout ∪ I.biUnion (fun x => H.neighborFinset x.1 \ outNbrs x) := by
          intro y hy
          rcases Finset.mem_biUnion.mp hy with ⟨v, hvIV, hvy⟩
          rcases Finset.mem_image.mp hvIV with ⟨x, hxI, rfl⟩
          by_cases hyout : y ∈ outNbrs x
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x, hxI, hyout⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨x, hxI, Finset.mem_sdiff.mpr ⟨hvy, hyout⟩⟩)
        calc NG.card
            ≤ (Nout ∪ I.biUnion (fun x => H.neighborFinset x.1 \ outNbrs x)).card :=
                Finset.card_le_card hsub
          _ ≤ Nout.card + (I.biUnion (fun x => H.neighborFinset x.1 \ outNbrs x)).card :=
                Finset.card_union_le _ _
          _ ≤ Nout.card + ∑ x ∈ I, (H.neighborFinset x.1 \ outNbrs x).card := by
                linarith [Finset.card_biUnion_le (s := I) (t := fun x => H.neighborFinset x.1 \ outNbrs x)]
          _ ≤ Nout.card + ∑ _x ∈ I, (w - 1) := by
                linarith [Finset.sum_le_sum (s := I) (fun x _ => hin_sdiff x)]
          _ = Nout.card + I.card * (w - 1) := by simp
      have hNout_ge_nat : B * w * (D + 2) * I.card ≤ Nout.card := by
        have hNG_le_r : (NG.card : ℝ) ≤ (Nout.card : ℝ) + (I.card : ℝ) * ((w : ℝ) - 1) := by
          have hcast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw]; simp
          have h1 : (NG.card : ℝ) ≤ (Nout.card : ℝ) + (I.card : ℝ) * ((w - 1 : ℕ) : ℝ) := by
            exact_mod_cast hNG_le
          rwa [hcast] at h1
        have hIr0 : (0 : ℝ) ≤ (I.card : ℝ) := Nat.cast_nonneg _
        have hBWD_r : ((B * w * (D + 2) * I.card : ℕ) : ℝ) ≤ (Nout.card : ℝ) := by
          have hmul : ((B * w * (D + 2) * I.card : ℕ) : ℝ) =
              ((B : ℝ) * (w : ℝ) * ((D + 2 : ℕ) : ℝ)) * (I.card : ℝ) := by
            push_cast; ring
          rw [hmul]
          nlinarith
        exact_mod_cast hBWD_r
      have hslots_sub : Nout.image slotOf ⊆ S.biUnion t := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨y, hyNout, rfl⟩
        rcases Finset.mem_biUnion.mp hyNout with ⟨x, hxI, hyx⟩
        have hxX : x ∈ X := hIX hxI
        rcases Finset.mem_image.mp hxX with ⟨p, hpSL, rfl⟩
        have hpS : Sum.inl p ∈ S := (Finset.mem_filter.mp hpSL).2
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, hpS, Finset.mem_image_of_mem slotOf hyx⟩
      have hB_le : B * S.card ≤ B * (S.biUnion t).card := by
        calc B * S.card
            ≤ B * (X.card * (D + 2)) := Nat.mul_le_mul_left B hSX
          _ ≤ B * ((w * I.card) * (D + 2)) := Nat.mul_le_mul_left B (Nat.mul_le_mul_right (D + 2) hXI)
          _ = B * w * (D + 2) * I.card := by ring
          _ ≤ Nout.card := hNout_ge_nat
          _ ≤ B * (Nout.image slotOf).card := hfiber_bound Nout
          _ ≤ B * (S.biUnion t).card := Nat.mul_le_mul_left B (Finset.card_le_card hslots_sub)
      exact Nat.le_of_mul_le_mul_left hB_le (by omega)
    · have hSL0 : S_L.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hSL, Finset.card_empty]
      by_cases hSR : S_R.Nonempty
      · obtain ⟨j, hj⟩ := hSR
        have hjS : Sum.inr j ∈ S := (Finset.mem_filter.mp hj).2
        have hcand_ge : 2 * B ≤ (cand (Sum.inr j)).card := by
          dsimp only [cand]
          split_ifs
          · exact hAu
          · exact hAv
        have hslot_ge : 2 ≤ (t (Sum.inr j)).card := by
          have hfb := hfiber_bound (cand (Sum.inr j))
          have hmul : B * 2 ≤ B * (t (Sum.inr j)).card := by
            change B * 2 ≤ B * ((cand (Sum.inr j)).image slotOf).card
            linarith
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
        have hsub : t (Sum.inr j) ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hjS
        have hle := Finset.card_le_card hsub
        omega
      · have hSR0 : S_R.card = 0 := by rw [Finset.not_nonempty_iff_eq_empty.mp hSR, Finset.card_empty]
        omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hex_g : ∃ g : Idx → W, (∀ idx, g idx ∈ cand idx) ∧ (∀ idx, slotOf (g idx) = f idx) := by
    have h1 : ∀ idx : Idx, ∃ y : W, y ∈ cand idx ∧ slotOf y = f idx := fun idx =>
      Finset.mem_image.mp (hfmem idx)
    choose g hg1 hg2 using h1
    exact ⟨g, hg1, hg2⟩
  obtain ⟨g, hg_mem, hg_slot⟩ := hex_g
  have hg_inj : Function.Injective g := by
    intro idx₁ idx₂ heq
    apply hfinj
    rw [← hg_slot idx₁, ← hg_slot idx₂, heq]
  let Q : EType → Finset W := fun x =>
    (Finset.univ : Finset (Fin D)).image (fun d => g (Sum.inl (x, d)))
  let c_u : W := g (Sum.inr 0)
  let c_v : W := g (Sum.inr 1)
  have hg_unique : ∀ (i : Fin N) (idx₁ idx₂ : Idx),
      g idx₁ ∈ Rboth i → g idx₂ ∈ Rboth i → idx₁ = idx₂ := by
    intro i idx₁ idx₂ h1 h2
    have hs₁ : f idx₁ = Sum.inl i := by
      rw [← hg_slot]
      exact (hslot_iff _ (Sum.inl i)).mpr h1
    have hs₂ : f idx₂ = Sum.inl i := by
      rw [← hg_slot]
      exact (hslot_iff _ (Sum.inl i)).mpr h2
    exact hfinj (hs₁.trans hs₂.symm)
  let choice : Fin N → Bool := fun i =>
    if ∃ idx : Idx, g idx ∈ R0 i then false else true
  have hg_disj_choice : ∀ (idx : Idx) (i : Fin N),
      g idx ∉ (if choice i then R0 i else R1 i) := by
    intro idx i
    by_cases hhit0 : ∃ idx₀ : Idx, g idx₀ ∈ R0 i
    · have hc : choice i = false := by simp [choice, hhit0]
      rw [hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨idx₀, hidx₀⟩ := hhit0
      intro hR1
      have heq := hg_unique i idx idx₀ (Finset.mem_union_right _ hR1) (Finset.mem_union_left _ hidx₀)
      subst heq
      exact Finset.disjoint_left.mp (hRdisj i) hidx₀ hR1
    · have hc : choice i = true := by simp [choice, hhit0]
      rw [hc]
      simp only [↓reduceIte]
      intro hR0
      exact hhit0 ⟨idx, hR0⟩
  refine ⟨Q, choice, c_u, c_v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [c_u, cand] using hg_mem (Sum.inr 0)
  · simpa [c_v, cand] using hg_mem (Sum.inr 1)
  · intro heq
    have h01 := Sum.inr.inj (hg_inj heq)
    exact absurd h01 (by decide)
  · intro x₁ x₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨d₂, _, heq⟩
    have hpair := Sum.inl.inj (hg_inj heq)
    exact hne (congrArg Prod.fst hpair).symm
  · intro x
    have hinj_x : Function.Injective (fun d : Fin D => g (Sum.inl (x, d))) := fun d₁ d₂ h =>
      congrArg Prod.snd (Sum.inl.inj (hg_inj h))
    rw [Finset.card_image_of_injective _ hinj_x, Finset.card_univ, Fintype.card_fin]
  · intro x y hy
    rcases Finset.mem_image.mp hy with ⟨d, _, rfl⟩
    have hfilt := Finset.mem_filter.mp (hg_mem (Sum.inl (x, d)))
    exact ⟨(H.mem_neighborFinset x.1 _).mp hfilt.1, hfilt.2⟩
  · intro x
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨d, _, heq⟩
      have hbad := hg_inj heq
      cases hbad
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨d, _, heq⟩
      have hbad := hg_inj heq
      cases hbad
  · intro x i
    rw [Finset.disjoint_left]
    intro v hvQ hvR
    rcases Finset.mem_image.mp hvQ with ⟨d, _, rfl⟩
    exact hg_disj_choice (Sum.inl (x, d)) i hvR
  · intro i
    exact ⟨hg_disj_choice (Sum.inr 0) i, hg_disj_choice (Sum.inr 1) i⟩

end AnchoredHall

/-! ## Section 3: Stage 2 Anchor-Avoiding Selection and `optionBridgeGraph` Absorption Finale -/

section Stage2AndAbsorptionHC

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- From `16` globally vertex-disjoint spanning trees `T16` in `H₀ ≤ H`, discard the at most two
trees hitting `{c_u, c_v}` and run `stage2_select_two_trees` with `q = 14` to obtain two
vertex-disjoint core-spanning path families `T1, T2` avoiding `{c_u, c_v}`, hitting each reserve
`R i` in at most one vertex, and leaving at least `2` unused vertices in every pool `Q x`. -/
private lemma stage2_select_two_trees_avoiding_anchors
    {W : Type u} [Fintype W] [DecidableEq W]
    {H H₀ : SimpleGraph W} {V_H₀ : Finset W} {b c_conn d_conn N : ℕ}
    (hc : 1 ≤ c_conn) (hN : 1 ≤ N)
    (hH₀_le : H₀ ≤ H)
    (hH₀_verts : ∀ x y : W, H₀.Adj x y → x ∈ V_H₀ ∧ y ∈ V_H₀)
    (P : Fin N → Finset W)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (R : Fin N → Finset W)
    (Q : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W) → Finset W)
    (hQ_card : ∀ x, (Q x).card = DParam c_conn d_conn b)
    (hQ_disj : Pairwise (fun x y => Disjoint (Q x) (Q y)))
    (hH₀_ext_Q : ∀ x : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W),
      ((V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card : ℝ) ≤
        ((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
          (DParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
        5 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4)
    (T16 : Fin 16 → List (List W))
    (hT16_tree : ∀ j : Fin 16,
      (∀ p ∈ T16 j, IsSimpleCorePath H₀ P p) ∧
      (T16 j).length = N - 1 ∧
      (coreEndpointGraph P (T16 j)).IsTree)
    (hT16_vdisj : ∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
      (j1, i1.1) ≠ (j2, i2.1) → ∀ z : W, z ∈ (T16 j1)[i1] → z ∉ (T16 j2)[i2])
    (hT16_R : ∀ i : Fin N, ∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
      ∀ u1 u2 : W, u1 ∈ R i → u2 ∈ R i →
        u1 ∈ (T16 j1)[i1] → u2 ∈ (T16 j2)[i2] → u1 = u2)
    (c_u c_v : W) :
    ∃ T1 T2 : List (CorePath H (Finset.univ.biUnion P)),
      T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1) (pathListVerts T2) ∧
      (coreGraph hN P T1).Connected ∧
      (coreGraph hN P T2).Connected ∧
      (∀ i : Fin N, (pathListVerts (T1 ++ T2) ∩ R i).card ≤ 1) ∧
      c_u ∉ pathListVerts (T1 ++ T2) ∧
      c_v ∉ pathListVerts (T1 ++ T2) ∧
      ∀ x : ↥((Finset.univ \ Finset.univ.biUnion P : Finset W) : Set W),
        2 ≤ (Q x \ pathListVerts (T1 ++ T2)).card := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let E : Finset W := Finset.univ \ Finset.univ.biUnion P
  set D : ℕ := DParam c_conn d_conn b
  set w : ℕ := wParam c_conn d_conn b
  set J : ℕ := JParam c_conn d_conn b
  set K : ℕ := KParam c_conn d_conn b
  -- At most one tree of `T16` hits `c_u` and at most one hits `c_v`, leaving ≥ 14 anchor-free trees.
  let bad_u : Finset (Fin 16) := Finset.univ.filter (fun j => ∃ p ∈ T16 j, c_u ∈ p)
  let bad_v : Finset (Fin 16) := Finset.univ.filter (fun j => ∃ p ∈ T16 j, c_v ∈ p)
  let goodTrees : Finset (Fin 16) := Finset.univ.filter (fun j => ∀ p ∈ T16 j, c_u ∉ p ∧ c_v ∉ p)
  have hbad_u_le : bad_u.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
    obtain ⟨p1, hp1, hcu1⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨p2, hp2, hcu2⟩ := (Finset.mem_filter.mp hj2).2
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hp1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hp2
    by_contra hne
    have hpair_ne : (j1, i1) ≠ (j2, i2) := fun h => hne (congrArg Prod.fst h)
    exact hT16_vdisj j1 j2 ⟨i1, hi1⟩ ⟨i2, hi2⟩ hpair_ne c_u hcu1 hcu2
  have hbad_v_le : bad_v.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j1 hj1 j2 hj2 => ?_
    obtain ⟨p1, hp1, hcv1⟩ := (Finset.mem_filter.mp hj1).2
    obtain ⟨p2, hp2, hcv2⟩ := (Finset.mem_filter.mp hj2).2
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hp1
    obtain ⟨i2, hi2, rfl⟩ := List.getElem_of_mem hp2
    by_contra hne
    have hpair_ne : (j1, i1) ≠ (j2, i2) := fun h => hne (congrArg Prod.fst h)
    exact hT16_vdisj j1 j2 ⟨i1, hi1⟩ ⟨i2, hi2⟩ hpair_ne c_v hcv1 hcv2
  have hgood_ge : 14 ≤ goodTrees.card := by
    have hcompl : Finset.univ \ goodTrees ⊆ bad_u ∪ bad_v := by
      intro j hj
      have hnot : ¬ (∀ p ∈ T16 j, c_u ∉ p ∧ c_v ∉ p) := by
        intro h
        exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      push Not at hnot
      obtain ⟨p, hp, hhit⟩ := hnot
      by_cases hcu : c_u ∈ p
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hcu⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, p, hp, hhit hcu⟩)
    have hle1 : (Finset.univ \ goodTrees).card ≤ (bad_u ∪ bad_v).card := Finset.card_le_card hcompl
    have hle2 : (bad_u ∪ bad_v).card ≤ bad_u.card + bad_v.card := Finset.card_union_le _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodTrees)
    have huniv : (Finset.univ : Finset (Fin 16)).card = 16 := by simp
    omega
  obtain ⟨G14, hG14_sub, hG14_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let e14 : Fin 14 ≃ {j : Fin 16 // j ∈ G14} := (G14.equivFin.trans (finCongr hG14_card)).symm
  let ι : Fin 14 → Fin 16 := fun k => (e14 k).1
  have hι_inj : Function.Injective ι := fun k1 k2 h => e14.injective (Subtype.ext h)
  have hι_good : ∀ k : Fin 14, ∀ p ∈ T16 (ι k), c_u ∉ p ∧ c_v ∉ p := fun k =>
    (Finset.mem_filter.mp (hG14_sub (e14 k).2)).2
  let T14 : Fin 14 → List (List W) := fun k => T16 (ι k)
  let α₂ := (k : Fin 14) × Fin (T14 k).length
  let paths₂ : α₂ → List W := fun e => (T14 e.1)[e.2]
  have hpaths₂_H₀ : ∀ e : α₂, IsSimpleCorePath H₀ P (paths₂ e) := fun e =>
    (hT16_tree (ι e.1)).1 (paths₂ e) (List.getElem_mem e.2.2)
  have hpaths₂_H : ∀ e : α₂, IsSimpleCorePath H P (paths₂ e) := fun e =>
    isSimpleCorePath_mono hH₀_le (hpaths₂_H₀ e)
  have hpaths₂_ext : ∀ e : α₂, IsExteriorPath H E (paths₂ e) := fun e =>
    isExteriorPath_of_isSimpleCorePath (hpaths₂_H e)
  let src₂ : α₂ → Fin N := fun e => coreOf hN P ((paths₂ e).head (isExteriorPath_ne_nil (hpaths₂_ext e)))
  let dst₂ : α₂ → Fin N := fun e => coreOf hN P ((paths₂ e).getLast (isExteriorPath_ne_nil (hpaths₂_ext e)))
  let T_sets₂ : Fin 14 → Finset α₂ := fun k => Finset.univ.filter (fun e : α₂ => e.1 = k)
  have hT_sets₂_disj : Pairwise (fun k₁ k₂ => Disjoint (T_sets₂ k₁) (T_sets₂ k₂)) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hT_sets₂_cover : Finset.univ.biUnion T_sets₂ = Finset.univ := by
    ext e; simp [T_sets₂]
  have hT_sets₂_tree : ∀ k : Fin 14, IsSpanningTree src₂ dst₂ (T_sets₂ k) := fun k =>
    sigma_trees_isSpanningTree hN hP_disj T14
      (fun t => ⟨fun p hp => isSimpleCorePath_mono hH₀_le ((hT16_tree (ι t)).1 p hp),
        (hT16_tree (ι t)).2⟩) k
  have hpath₂_vdisj : Pairwise (fun e₁ e₂ : α₂ => Disjoint (paths₂ e₁).toFinset (paths₂ e₂).toFinset) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hpair_ne : (ι e₁.1, e₁.2.1) ≠ (ι e₂.1, e₂.2.1) := by
      intro heq
      apply hne
      cases e₁ with | mk k₁ i₁ =>
      cases e₂ with | mk k₂ i₂ =>
      simp only [Prod.mk.injEq] at heq
      have hk : k₁ = k₂ := hι_inj heq.1
      subst hk
      congr 1
      exact Fin.ext heq.2
    exact hT16_vdisj (ι e₁.1) (ι e₂.1) e₁.2 e₂.2 hpair_ne v
      (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
  obtain ⟨T₁, T₂, hT₁₂_disj, hT₁_tree, hT₂_tree, hStage2_core⟩ :=
    stage2_select_two_trees (by omega : 2 ≤ 14) Q (fun x => le_of_eq (hQ_card x)) hQ_disj
      src₂ dst₂ T_sets₂ hT_sets₂_disj hT_sets₂_cover hT_sets₂_tree
      paths₂ hpaths₂_ext hpath₂_vdisj
  let mkCP : α₂ → CorePath H (Finset.univ.biUnion P) := fun e =>
    toCombCorePath (paths₂ e) (hpaths₂_H e)
  let T1_list : List (CorePath H (Finset.univ.biUnion P)) := T₁.toList.map mkCP
  let T2_list : List (CorePath H (Finset.univ.biUnion P)) := T₂.toList.map mkCP
  have hT1_pw : T1_list.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (T₁.nodup_toList.imp fun hne => hpath₂_vdisj hne)
  have hT2_pw : T2_list.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (T₂.nodup_toList.imp fun hne => hpath₂_vdisj hne)
  have hverts_eq : ∀ (F : Finset α₂),
      pathListVerts (F.toList.map mkCP) = F.biUnion (fun e => (paths₂ e).toFinset) := by
    intro F
    ext v
    simp only [mem_pathListVerts, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, ⟨e, heF, rfl⟩, hv⟩; exact ⟨e, heF, hv⟩
    · rintro ⟨e, heF, hv⟩; exact ⟨mkCP e, ⟨e, heF, rfl⟩, hv⟩
  have hT12_verts : pathListVerts (T1_list ++ T2_list) =
      (T₁ ∪ T₂).biUnion (fun e => (paths₂ e).toFinset) := by
    rw [pathListVerts_append, hverts_eq T₁, hverts_eq T₂, ← Finset.union_biUnion]
  have hT12_disj : Disjoint (pathListVerts T1_list) (pathListVerts T2_list) := by
    rw [hverts_eq T₁, hverts_eq T₂, Finset.disjoint_biUnion_left]
    intro e₁ he₁
    rw [Finset.disjoint_biUnion_right]
    intro e₂ he₂
    exact hpath₂_vdisj (fun heq => Finset.disjoint_left.mp hT₁₂_disj he₁ (heq ▸ he₂))
  have hcoreGraph_eq : ∀ (F : Finset α₂),
      edgeGraph src₂ dst₂ F = coreGraph hN P (F.toList.map mkCP) := by
    intro F
    ext x y
    simp only [edgeGraph, coreGraph, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨hne, e, heF, hdir⟩
      exact ⟨hne, mkCP e, ⟨e, heF, rfl⟩, hdir⟩
    · rintro ⟨hne, _, ⟨e, heF, rfl⟩, hdir⟩
      exact ⟨hne, e, heF, hdir⟩
  have hT1_conn : (coreGraph hN P T1_list).Connected := by
    rw [← hcoreGraph_eq T₁]; exact hT₁_tree.2
  have hT2_conn : (coreGraph hN P T2_list).Connected := by
    rw [← hcoreGraph_eq T₂]; exact hT₂_tree.2
  have hT12_R : ∀ i : Fin N, (pathListVerts (T1_list ++ T2_list) ∩ R i).card ≤ 1 := by
    intro i
    rw [hT12_verts]
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_inter.mp hv₁ with ⟨hv₁U, hv₁R⟩
    rcases Finset.mem_inter.mp hv₂ with ⟨hv₂U, hv₂R⟩
    rcases Finset.mem_biUnion.mp hv₁U with ⟨e₁, _, hv₁p⟩
    rcases Finset.mem_biUnion.mp hv₂U with ⟨e₂, _, hv₂p⟩
    exact hT16_R i (ι e₁.1) (ι e₂.1) e₁.2 e₂.2 v₁ v₂ hv₁R hv₂R
      (List.mem_toFinset.mp hv₁p) (List.mem_toFinset.mp hv₂p)
  have hcu_notW : c_u ∉ pathListVerts (T1_list ++ T2_list) := by
    rw [hT12_verts, Finset.mem_biUnion]
    rintro ⟨e, _, hcu⟩
    exact (hι_good e.1 (paths₂ e) (List.getElem_mem e.2.2)).1 (List.mem_toFinset.mp hcu)
  have hcv_notW : c_v ∉ pathListVerts (T1_list ++ T2_list) := by
    rw [hT12_verts, Finset.mem_biUnion]
    rintro ⟨e, _, hcv⟩
    exact (hι_good e.1 (paths₂ e) (List.getElem_mem e.2.2)).2 (List.mem_toFinset.mp hcv)
  refine ⟨T1_list, T2_list, hT1_pw, hT2_pw, hT12_disj, hT1_conn, hT2_conn, hT12_R,
    hcu_notW, hcv_notW, ?_⟩
  intro xE
  let W_used : Finset W := pathListVerts (T1_list ++ T2_list)
  have hext_hit : ((W_used ∩ (Q xE ∩ E)).card : ℝ) ≤
      ((J : ℝ) / (K : ℝ)) * (D : ℝ) * ((D : ℝ) + 1) + 5 * (w : ℝ) * ((8 * w : ℕ) : ℝ) + 4 := by
    have hsub : W_used ∩ (Q xE ∩ E) ⊆ V_H₀ ∩ (Q xE ∩ E) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvW, hvQE⟩
      rw [show W_used = (T₁ ∪ T₂).biUnion (fun e => (paths₂ e).toFinset) from hT12_verts] at hvW
      rcases Finset.mem_biUnion.mp hvW with ⟨e, _, hve⟩
      have hpH := hpaths₂_H₀ e
      obtain ⟨w', hadj⟩ := exists_adj_of_mem_isChain hpH.2.2.1 hpH.2.1 (List.mem_toFinset.mp hve)
      exact Finset.mem_inter.mpr ⟨(hH₀_verts v w' hadj).1, hvQE⟩
    have hR : ((W_used ∩ (Q xE ∩ E)).card : ℝ) ≤ ((V_H₀ ∩ (Q xE ∩ E)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans hR (hH₀_ext_Q xE)
  have hcore_hit : ((W_used ∩ (Q xE \ E)).card : ℝ) ≤ ((2 : ℝ) / (14 : ℝ)) * (D : ℝ) + 4 := by
    rw [show W_used = (T₁ ∪ T₂).biUnion (fun e => (paths₂ e).toFinset) from hT12_verts]
    simpa using hStage2_core xE
  have hsplit_hit : (Q xE ∩ W_used).card ≤ (W_used ∩ (Q xE ∩ E)).card + (W_used ∩ (Q xE \ E)).card := by
    have hsub : Q xE ∩ W_used ⊆ (W_used ∩ (Q xE ∩ E)) ∪ (W_used ∩ (Q xE \ E)) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvQ, hvW⟩
      by_cases hvE : v ∈ E
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvW, Finset.mem_inter.mpr ⟨hvQ, hvE⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvW, Finset.mem_sdiff.mpr ⟨hvQ, hvE⟩⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hhit_R : ((Q xE ∩ W_used).card : ℝ) + 2 ≤ (D : ℝ) := by
    have hsplit_R : ((Q xE ∩ W_used).card : ℝ) ≤
        ((W_used ∩ (Q xE ∩ E)).card : ℝ) + ((W_used ∩ (Q xE \ E)).card : ℝ) := by
      exact_mod_cast hsplit_hit
    linarith [stage1_stage2_children_margin_14 (c_conn := c_conn) (d_conn := d_conn) (b := b) hc]
  have hhit_nat : (Q xE ∩ W_used).card + 2 ≤ D := by exact_mod_cast hhit_R
  have hcard_sdiff : (Q xE \ W_used).card + (Q xE ∩ W_used).card = (Q xE).card :=
    Finset.card_sdiff_add_card_inter (Q xE) W_used
  have hQeq : (Q xE).card = D := hQ_card xE
  change 2 ≤ (Q xE \ W_used).card
  omega

omit [Fintype V] in
/-- Extend a Hamiltonian walk in `deleteVerts G {u, v}` between distinct neighbors `c_u, c_v` of
`u, v` to a Hamiltonian `u`-`v` walk in `G`. -/
private lemma extend_hamiltonWalk_delete_pair_hc {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {c_u c_v : {z : V // z ∉ ({u, v} : Finset V)}}
    (hu_adj : G.Adj u c_u.1) (hv_adj : G.Adj c_v.1 v)
    (wH : (deleteVerts G {u, v}).Walk c_u c_v) (hwH : wH.IsHamiltonian) :
    ∃ w : G.Walk u v, w.IsHamiltonian := by
  let emb : deleteVerts G {u, v} →g G :=
    { toFun := Subtype.val
      map_rel' := fun h => h }
  let wMid : G.Walk c_u.1 c_v.1 := wH.map emb
  let w : G.Walk u v := SimpleGraph.Walk.cons hu_adj (wMid.concat hv_adj)
  have hsupp : w.support = u :: (wH.support.map Subtype.val ++ [v]) := by
    simp only [w, wMid, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_concat,
      SimpleGraph.Walk.support_map]
    rfl
  have hnd_mid : (wH.support.map Subtype.val).Nodup :=
    hwH.isPath.support_nodup.map Subtype.val_injective
  have hv_not_mid : v ∉ wH.support.map Subtype.val := by
    intro hm; rcases List.mem_map.mp hm with ⟨x, _, hx⟩
    exact x.2 (by rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hnd : w.support.Nodup := by
    rw [hsupp, List.nodup_cons]
    refine ⟨by simp [huv], ?_⟩
    rw [List.nodup_append]
    refine ⟨hnd_mid, List.nodup_singleton v, fun x hx y hy hxy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy hxy
    exact hv_not_mid hx
  refine ⟨w, ((SimpleGraph.Walk.isPath_def w).mpr hnd).isHamiltonian_of_mem fun z => ?_⟩
  rw [hsupp]
  by_cases hzu : z = u
  · subst hzu; simp
  · by_cases hzv : z = v
    · subst hzv; simp
    · have hznot : z ∉ ({u, v} : Finset V) := by simp [hzu, hzv]
      have hmem : (⟨z, hznot⟩ : {x : V // x ∉ ({u, v} : Finset V)}) ∈ wH.support :=
        hwH.mem_support ⟨z, hznot⟩
      exact List.mem_cons_of_mem u (List.mem_append_left [v] (List.mem_map.mpr ⟨⟨z, hznot⟩, hmem, rfl⟩))

/-- Lift a `CorePath` from `deleteVerts G R` to `G` along `Subtype.val`. -/
private def liftCorePathFromDeleteHC {G : SimpleGraph V} {R : Finset V}
    {C_H : Finset {v : V // v ∉ R}} (p : CorePath (deleteVerts G R) C_H) :
    CorePath G (C_H.image Subtype.val) where
  verts := p.verts.map Subtype.val
  nodup := p.nodup.map Subtype.val_injective
  chain := (List.isChain_map Subtype.val).mpr p.chain
  two_le_length := by simpa using p.two_le_length
  head_mem := by
    rw [List.head_map]
    exact Finset.mem_image_of_mem Subtype.val p.head_mem
  last_mem := by
    rw [List.getLast_map]
    exact Finset.mem_image_of_mem Subtype.val p.last_mem
  internal_not_mem := by
    intro v hv hmem
    have hmap_td : (p.verts.map Subtype.val).tail.dropLast = p.verts.tail.dropLast.map Subtype.val := by
      rw [← List.map_tail, ← List.map_dropLast]
    rw [hmap_td] at hv
    rcases List.mem_map.mp hv with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    exact p.internal_not_mem x hx (Subtype.ext hyx.symm ▸ hy)

/-- **`optionBridgeGraph` Absorption Finale:** given the output of `cyclic_binary_endpoint_assembly`
for distinct endpoints `u ≠ v` and `2 * b + 4` pairwise disjoint CDSs per core hitting `𝒲` in at
most one vertex per core, subdivides the artificial edge `u–v` by `none` inside
`optionBridgeGraph G u v`, invokes `flexible_absorption_hamiltonian`, and applies
`hamiltonian_optionBridge_to_path` to obtain a Hamiltonian `u`–`v` walk in `G`. -/
private lemma optionBridge_absorption_hamiltonPath
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (D_chosen : Fin N → Fin (2 * b + 4) → Finset V)
    (hD_pw : ∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_chosen i j₁) (D_chosen i j₂)))
    (hD_cds : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D_chosen i j))
    (p_uv : CorePath (addEdge G u v) (Finset.univ.biUnion P))
    (𝒲_rest : List (CorePath G (Finset.univ.biUnion P)))
    (h𝒲_pw : (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))).Pairwise
      (fun p q => Disjoint p.vertSet q.vertSet))
    (h𝒲_int : pathListInternals (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))) =
      Finset.univ \ Finset.univ.biUnion P)
    (h𝒲_conn : (coreGraph hN P (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v)))).Connected)
    (h𝒲_even : ∀ i : Fin N,
      Even (coreDeg P (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))) i))
    (h𝒲_R : ∀ i : Fin N,
      (pathListVerts (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))) ∩
        Finset.univ.biUnion (D_chosen i)).card ≤ 1)
    (pre suf : List V) (hpre : pre ≠ []) (hsuf : suf ≠ [])
    (hpuv_eq : p_uv.verts = pre ++ u :: v :: suf)
    (hpre_ch : (pre ++ [u]).IsChain G.Adj)
    (hsuf_ch : (v :: suf).IsChain G.Adj) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  refine hamiltonian_optionBridge_to_path huv ?_
  let G' : SimpleGraph (Option V) := optionBridgeGraph G u v
  let C : Finset V := Finset.univ.biUnion P
  let P' : Fin N → Finset (Option V) := fun i => (P i).image Option.some
  let C' : Finset (Option V) := Finset.univ.biUnion P'
  have hC'_eq : C' = C.image Option.some := by
    ext x
    simp only [C', C, P', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨i, y, hy, hx⟩ => ⟨y, ⟨i, hy⟩, hx⟩, fun ⟨y, ⟨i, hy⟩, hx⟩ => ⟨i, y, hy, hx⟩⟩
  have hP'_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P' i) (P' j) := fun i j hij =>
    disjoint_image_of_inj (Option.some_injective V) (hP_disj i j hij)
  have hP'_ind : ∀ i : Fin N, IndepNumLe (G'.induce (P' i : Set (Option V))) b := by
    intro i s hs
    let f : {x : Option V // x ∈ (P' i : Set (Option V))} → {y : V // y ∈ (P i : Set V)} :=
      fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
    have hf_val : ∀ x, some (f x).1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
    have hfinj : Function.Injective f := fun a b' h => Subtype.ext (by rw [← hf_val a, ← hf_val b', h])
    have hs'ind : (G.induce (P i : Set V)).IsIndepSet ((s.image f : Finset _) : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      have hab : a ≠ b' := fun h => hxy (congrArg f h)
      have hadj' : G'.Adj a.1 b'.1 := by rw [← hf_val a, ← hf_val b']; exact hadj
      exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hab hadj'
    have hle := hP_ind i (s.image f) hs'ind
    rwa [Finset.card_image_of_injective _ hfinj] at hle
  have hCE : ∀ U : Finset (Option V), IsKConnected (G'.induce (U : Set (Option V))) (b + 1) →
      IndepNumLe (G'.induce (U : Set (Option V))) b →
      IsHamiltonConnected (G'.induce (U : Set (Option V))) := by
    intro U hUconn hUind
    have hcardU : 3 ≤ Fintype.card (U : Set (Option V)) := by
      have := hUconn.1
      omega
    exact chvatal_erdos_hamiltonConnected hcardU hUconn hUind
  -- Subdivide the `u–v` edge of `p_uv` with `none`.
  let p_uv' : List (Option V) := pre.map Option.some ++ [some u, none, some v] ++ suf.map Option.some
  let 𝒲_orig : List (CorePath (addEdge G u v) C) :=
    p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))
  let 𝒲' : List (List (Option V)) := p_uv' :: 𝒲_rest.map (fun q => q.verts.map Option.some)
  have hpuv_decomp : p_uv.verts =
      pre.head hpre :: (pre.tail ++ u :: v :: suf.dropLast) ++ [suf.getLast hsuf] := by
    rw [hpuv_eq]
    conv_lhs => rw [← List.cons_head_tail hpre, ← List.dropLast_append_getLast hsuf]
    simp only [List.cons_append, List.append_assoc]
  have hpuv'_decomp : p_uv' =
      some (pre.head hpre) ::
        (pre.tail.map Option.some ++ [some u, none, some v] ++ suf.dropLast.map Option.some) ++
        [some (suf.getLast hsuf)] := by
    dsimp only [p_uv']
    conv_lhs => rw [← List.cons_head_tail hpre, ← List.dropLast_append_getLast hsuf]
    simp only [List.map_cons, List.map_append, List.map_nil, List.cons_append,
      List.append_assoc, List.nil_append]
  have hpuv'_ne : p_uv' ≠ [] := by rw [hpuv'_decomp]; simp
  have hpuv'_len : 2 ≤ p_uv'.length := by
    simp only [p_uv', List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have hpuv'_head : p_uv'.head hpuv'_ne = some (p_uv.verts.head p_uv.ne_nil) := by
    have h1 : p_uv'.head hpuv'_ne = some (pre.head hpre) := by
      simp [hpuv'_decomp]
    have h2 : p_uv.verts.head p_uv.ne_nil = pre.head hpre := by
      simp [hpuv_decomp]
    rw [h1, h2]
  have hpuv'_last : p_uv'.getLast hpuv'_ne = some (p_uv.verts.getLast p_uv.ne_nil) := by
    have h1 : p_uv'.getLast hpuv'_ne = some (suf.getLast hsuf) := by
      simp [hpuv'_decomp]
    have h2 : p_uv.verts.getLast p_uv.ne_nil = suf.getLast hsuf := by
      simp [hpuv_decomp]
    rw [h1, h2]
  have hpuv'_nd : p_uv'.Nodup := by
    have horig_nd : ((pre ++ [u]).map Option.some ++ (v :: suf).map Option.some).Nodup := by
      have h := p_uv.nodup.map (Option.some_injective V)
      rw [hpuv_eq] at h
      simpa [List.map_append, List.append_assoc] using h
    have hsplit := List.nodup_append.mp horig_nd
    have hrew : p_uv' = (pre ++ [u]).map Option.some ++ (none :: (v :: suf).map Option.some) := by
      simp [p_uv', List.map_append, List.append_assoc]
    rw [hrew, List.nodup_append]
    refine ⟨hsplit.1, List.nodup_cons.mpr ⟨by simp, hsplit.2.1⟩, fun a ha b' hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb''
    · intro ha_eq
      subst ha_eq
      rcases List.mem_map.mp ha with ⟨_, _, h⟩
      exact Option.some_ne_none _ h
    · exact hsplit.2.2 a ha b' hb''
  have hpuv'_ch : p_uv'.IsChain G'.Adj := by
    have hrew : p_uv' = (pre ++ [u]).map Option.some ++ (none :: (v :: suf).map Option.some) := by
      simp [p_uv', List.map_append, List.append_assoc]
    rw [hrew]
    have h1 : ((pre ++ [u]).map Option.some).IsChain G'.Adj :=
      (List.isChain_map Option.some).mpr hpre_ch
    have h2 : (none :: (v :: suf).map Option.some).IsChain G'.Adj := by
      have hsuf' : ((v :: suf).map Option.some).IsChain G'.Adj :=
        (List.isChain_map Option.some).mpr hsuf_ch
      rw [List.map_cons] at hsuf' ⊢
      exact List.isChain_cons_cons.mpr ⟨Or.inr rfl, hsuf'⟩
    refine h1.append h2 fun x hx y hy => ?_
    have hx_eq : x = some u := by
      rw [List.map_append, List.map_singleton, List.getLast?_concat] at hx
      exact Option.some.inj hx.symm
    have hy_eq : y = none := Option.some.inj hy.symm
    rw [hx_eq, hy_eq]
    exact Or.inl rfl
  have hpuv'_toFinset : p_uv'.toFinset = insert none (p_uv.vertSet.image Option.some) := by
    ext x
    simp only [p_uv', CorePath.vertSet, hpuv_eq, List.mem_toFinset, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ((⟨a, ha, rfl⟩ | rfl | rfl | rfl) | ⟨a, ha, rfl⟩)
      · exact Or.inr ⟨a, Or.inl ha, rfl⟩
      · exact Or.inr ⟨u, Or.inr (Or.inl rfl), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨v, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact Or.inr ⟨a, Or.inr (Or.inr (Or.inr ha)), rfl⟩
    · rintro (rfl | ⟨a, ha | rfl | rfl | ha, rfl⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr ⟨a, ha, rfl⟩
  have hrest_verts_gen : ∀ L : List (CorePath G C),
      listPathVerts (L.map (fun q => q.verts.map Option.some)) =
        (pathListVerts L).image Option.some := fun L => by
    induction L with
    | nil => simp [listPathVerts, pathListVerts]
    | cons q L ih =>
      simp only [List.map_cons, listPathVerts, List.foldr_cons, pathListVerts_cons, Finset.image_union]
      rw [← ih]
      congr 1
      ext x
      simp [CorePath.vertSet]
  have hrest_verts := hrest_verts_gen 𝒲_rest
  have h𝒲'_verts : listPathVerts 𝒲' = insert none ((pathListVerts 𝒲_orig).image Option.some) := by
    have h1 : listPathVerts 𝒲' =
        p_uv'.toFinset ∪ listPathVerts (𝒲_rest.map (fun q => q.verts.map Option.some)) := rfl
    rw [h1, hpuv'_toFinset, hrest_verts, Finset.insert_union, ← Finset.image_union]
    congr 2
    simp [𝒲_orig, pathListVerts_cons, pathListVerts_map_mono]
  have h𝒲'_pw : 𝒲'.Pairwise (fun p q => Disjoint p.toFinset q.toFinset) := by
    have hpw_c := List.pairwise_cons.mp h𝒲_pw
    rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro q' hq'
      rcases List.mem_map.mp hq' with ⟨q, hq, rfl⟩
      have hdisj := hpw_c.1 (CorePath.mono (le_addEdge G u v) q) (List.mem_map_of_mem hq)
      have hq_set : (q.verts.map Option.some).toFinset = q.vertSet.image Option.some := by
        ext x; simp [CorePath.vertSet]
      rw [hpuv'_toFinset, hq_set, Finset.disjoint_insert_left]
      exact ⟨by simp, disjoint_image_of_inj (Option.some_injective V) hdisj⟩
    · rw [List.pairwise_map] at hpw_c ⊢
      refine hpw_c.2.imp fun hdisj => ?_
      have hset : ∀ r : CorePath G C, (r.verts.map Option.some).toFinset = r.vertSet.image Option.some :=
        fun r => by ext x; simp [CorePath.vertSet]
      rw [hset, hset]
      exact disjoint_image_of_inj (Option.some_injective V) hdisj
  have h𝒲'_conn : (pathCoreGraph P' 𝒲').Connected := by
    have hle : coreGraph hN P 𝒲_orig ≤ pathCoreGraph P' 𝒲' := by
      intro i j ⟨hne, q, hq, hdir⟩
      have hmem_core : ∀ (r : CorePath (addEdge G u v) C) (k : Fin N),
          coreOf hN P r.startVert = k → r.startVert ∈ P k := fun r k hk =>
        hk ▸ mem_core_coreOf hN r.startVert_mem_C
      have hmem_core_end : ∀ (r : CorePath (addEdge G u v) C) (k : Fin N),
          coreOf hN P r.endVert = k → r.endVert ∈ P k := fun r k hk =>
        hk ▸ mem_core_coreOf hN r.endVert_mem_C
      rcases List.mem_cons.mp hq with hqp | hq_rest
      · subst hqp
        refine ⟨hne, p_uv', List.mem_cons_self, hpuv'_ne, ?_⟩
        rw [hpuv'_head, hpuv'_last]
        rcases hdir with ⟨hs, he⟩ | ⟨hs, he⟩
        · exact Or.inl ⟨Finset.mem_image_of_mem Option.some (hmem_core _ i hs),
            Finset.mem_image_of_mem Option.some (hmem_core_end _ j he)⟩
        · exact Or.inr ⟨Finset.mem_image_of_mem Option.some (hmem_core _ j hs),
            Finset.mem_image_of_mem Option.some (hmem_core_end _ i he)⟩
      · rcases List.mem_map.mp hq_rest with ⟨r, hr, rfl⟩
        have hr_ne : r.verts.map Option.some ≠ [] := by simp [r.ne_nil]
        refine ⟨hne, r.verts.map Option.some, List.mem_cons_of_mem _ (List.mem_map_of_mem hr), hr_ne, ?_⟩
        rw [List.head_map, List.getLast_map]
        rcases hdir with ⟨hs, he⟩ | ⟨hs, he⟩
        · exact Or.inl ⟨Finset.mem_image_of_mem Option.some (hmem_core _ i hs),
            Finset.mem_image_of_mem Option.some (hmem_core_end _ j he)⟩
        · exact Or.inr ⟨Finset.mem_image_of_mem Option.some (hmem_core _ j hs),
            Finset.mem_image_of_mem Option.some (hmem_core_end _ i he)⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun a b' => (h𝒲_conn a b').mono hle
  have h𝒲'_even : ∀ i : Fin N,
      Even ((𝒲'.map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P' i then 1 else 0) + (if p.getLast hne ∈ P' i then 1 else 0)
        else 0)).sum) := by
    intro i
    have hmem_P' : ∀ x : V, some x ∈ P' i ↔ x ∈ P i := fun x => by
      simp [P']
    have hsum_eq :
        (𝒲'.map (fun p =>
          if hne : p ≠ [] then
            (if p.head hne ∈ P' i then 1 else 0) + (if p.getLast hne ∈ P' i then 1 else 0)
          else 0)).sum =
        ((𝒲_orig.map (fun p => p.verts)).map (fun p =>
          if hne : p ≠ [] then
            (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
          else 0)).sum := by
      simp only [𝒲', 𝒲_orig, List.map_cons, List.sum_cons, dif_pos hpuv'_ne, dif_pos p_uv.ne_nil,
        hpuv'_head, hpuv'_last, hmem_P']
      congr 1
      rw [List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      have hq_ne : q.verts.map Option.some ≠ [] := by simp [q.ne_nil]
      simp only [Function.comp_apply, dif_pos hq_ne, dif_pos q.ne_nil, List.head_map,
        List.getLast_map, hmem_P', CorePath.mono]
    rw [hsum_eq, ← coreDeg_eq_sum_endpoints P 𝒲_orig h𝒲_pw i]
    exact h𝒲_even i
  let D_chosen' : Fin N → Fin (2 * b + 4) → Finset (Option V) :=
    fun i j => (D_chosen i j).image Option.some
  have hD'_cds : ∀ i j, IsCoreCDS G' (P' i) (D_chosen' i j) := by
    intro i j
    rcases hD_cds i j with ⟨hsub, hne, hconn, hdom⟩
    refine ⟨Finset.image_subset_image hsub, hne.image Option.some, ?_, ?_⟩
    · let e : (D_chosen i j : Set V) ≃ (D_chosen' i j : Set (Option V)) :=
        { toFun := fun z => ⟨some z.1, Finset.mem_image_of_mem Option.some z.2⟩
          invFun := fun x =>
            ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
          left_inv := fun z => Subtype.ext (Option.some.inj
            (Finset.mem_image.mp (Finset.mem_image_of_mem Option.some z.2)).choose_spec.2)
          right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
      let iso : G.induce (D_chosen i j : Set V) ≃g G'.induce (D_chosen' i j : Set (Option V)) :=
        { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
      exact iso.connected_iff.mp hconn
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases hdom z hz with hmem | ⟨d, hd, hdz⟩
      · exact Or.inl (Finset.mem_image_of_mem Option.some hmem)
      · exact Or.inr ⟨some d, Finset.mem_image_of_mem Option.some hd, hdz⟩
  refine flexible_absorption_hamiltonian G' N hN b P' hP'_disj hP'_ind hCE 𝒲'
    ?_ ?_ ?_ ?_ ?_ h𝒲'_pw ?_ h𝒲'_conn h𝒲'_even ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpuv'_len
    · rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
      simpa using q.two_le_length
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpuv'_nd
    · rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
      exact q.nodup.map (Option.some_injective V)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hpuv'_ch
    · rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
      exact (List.isChain_map Option.some).mpr q.chain
  · intro p hp hne
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hpuv'_head, hpuv'_last, show Finset.univ.biUnion P' = C.image Option.some from hC'_eq]
      exact ⟨Finset.mem_image_of_mem Option.some p_uv.head_mem,
        Finset.mem_image_of_mem Option.some p_uv.last_mem⟩
    · rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
      rw [List.head_map, List.getLast_map,
        show Finset.univ.biUnion P' = C.image Option.some from hC'_eq]
      exact ⟨Finset.mem_image_of_mem Option.some q.head_mem,
        Finset.mem_image_of_mem Option.some q.last_mem⟩
  · intro p hp x hx hxC'
    rw [show Finset.univ.biUnion P' = C.image Option.some from hC'_eq] at hxC'
    rcases List.mem_cons.mp hp with rfl | hp'
    · have htd' : p_uv'.tail.dropLast =
          pre.tail.map Option.some ++ [some u, none, some v] ++ suf.dropLast.map Option.some := by
        rw [hpuv'_decomp, List.cons_append, List.tail_cons, List.dropLast_concat]
      have htd : p_uv.verts.tail.dropLast = pre.tail ++ u :: v :: suf.dropLast := by
        rw [hpuv_decomp, List.cons_append, List.tail_cons, List.dropLast_concat]
      rw [htd'] at hx
      rcases Finset.mem_image.mp hxC' with ⟨y, hyC, rfl⟩
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
        Option.some.injEq, reduceCtorEq, false_or] at hx
      have hy_td : y ∈ p_uv.verts.tail.dropLast := by
        rw [htd]
        rcases hx with ((⟨a, ha, rfl⟩ | rfl | rfl) | ⟨a, ha, rfl⟩)
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
      exact p_uv.internal_not_mem y hy_td hyC
    · rcases List.mem_map.mp hp' with ⟨q, _, rfl⟩
      rw [← List.map_tail, ← List.map_dropLast] at hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_image.mp hxC' with ⟨z, hzC, hzy⟩
      exact q.internal_not_mem y hy (Option.some.inj hzy ▸ hzC)
  · intro x hx
    rw [h𝒲'_verts]
    cases x with
    | none => exact Finset.mem_insert_self none _
    | some y =>
      have hyC : y ∉ C := fun hy => hx (by
        rw [show Finset.univ.biUnion P' = C.image Option.some from hC'_eq]
        exact Finset.mem_image_of_mem Option.some hy)
      have hyE : y ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩
      rw [← h𝒲_int] at hyE
      have hyW : y ∈ pathListVerts 𝒲_orig := by
        rw [← pathListVerts_sdiff_C] at hyE
        exact (Finset.mem_sdiff.mp hyE).1
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem Option.some hyW)
  · intro i
    let R' : Finset (Option V) := (Finset.univ.biUnion (D_chosen i)).image Option.some
    have hR'_eq : Finset.univ.biUnion (D_chosen' i) = R' := by
      ext x
      simp only [R', D_chosen', Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨j, y, hy, hx⟩ => ⟨y, ⟨j, hy⟩, hx⟩, fun ⟨y, ⟨j, hy⟩, hx⟩ => ⟨j, y, hy, hx⟩⟩
    have h𝒲'_R : (listPathVerts 𝒲' ∩ R').card ≤ 1 := by
      have hinter : listPathVerts 𝒲' ∩ R' =
          (pathListVerts 𝒲_orig ∩ Finset.univ.biUnion (D_chosen i)).image Option.some := by
        rw [h𝒲'_verts]
        ext x
        simp only [R', Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨rfl | ⟨y, hyW, rfl⟩, ⟨z, hzR, hxz⟩⟩
          · cases hxz
          · exact ⟨y, ⟨hyW, Option.some.inj hxz ▸ hzR⟩, rfl⟩
        · rintro ⟨y, ⟨hyW, hyR⟩, rfl⟩
          exact ⟨Or.inr ⟨y, hyW, rfl⟩, ⟨y, hyR, rfl⟩⟩
      rw [hinter, Finset.card_image_of_injective _ (Option.some_injective V)]
      exact h𝒲_R i
    let good : Finset (Fin (2 * b + 4)) :=
      Finset.univ.filter (fun j => Disjoint (D_chosen' i j) (listPathVerts 𝒲'))
    let bad : Finset (Fin (2 * b + 4)) :=
      Finset.univ.filter (fun j => ¬ Disjoint (D_chosen' i j) (listPathVerts 𝒲'))
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj₁).2 with ⟨x₁, hx₁D, hx₁W⟩
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hj₂).2 with ⟨x₂, hx₂D, hx₂W⟩
      have hx₁R : x₁ ∈ listPathVerts 𝒲' ∩ R' := Finset.mem_inter.mpr
        ⟨hx₁W, hR'_eq ▸ Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hx₁D⟩⟩
      have hx₂R : x₂ ∈ listPathVerts 𝒲' ∩ R' := Finset.mem_inter.mpr
        ⟨hx₂W, hR'_eq ▸ Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, hx₂D⟩⟩
      have hx_eq : x₁ = x₂ := Finset.card_le_one.mp h𝒲'_R x₁ hx₁R x₂ hx₂R
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_image_of_inj (Option.some_injective V) (hD_pw i hne))
        hx₁D (hx_eq ▸ hx₂D)
    have hsum_card : good.card + bad.card = 2 * b + 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * b + 4))))
        (p := fun j => Disjoint (D_chosen' i j) (listPathVerts 𝒲'))
      simpa [good, bad] using h
    refine ⟨good.toList.map (D_chosen' i), ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList]; omega
    · exact List.pairwise_map.mpr
        (good.nodup_toList.imp fun hne => disjoint_image_of_inj (Option.some_injective V) (hD_pw i hne))
    · intro D hD
      rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
      exact hD'_cds i j
    · intro D hD
      rcases List.mem_map.mp hD with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2

end Stage2AndAbsorptionHC

/-! ## Section 4: Main Hamilton-Connectedness Theorems -/

section MainTheoremsHC

/-- **Main Theorem (Bounded Tree-Independence Toughness Implies Hamilton-Connectedness):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `1 ≤ b`, every
`(toughThreshold c_conn d_conn b + 1)`-tough graph on at least `3` vertices with
tree-independence number at most `b` is Hamilton-connected. -/
theorem bounded_treeAlpha_tough_hamiltonConnected
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b + 1)) :
    IsHamiltonConnected G := by
  classical
  -- Case 1: `G` is complete.
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonConnected_of_complete hcomp hcard
  push Not at hcomp
  intro u v huv
  set B : ℕ := BParam b
  set m : ℕ := mParam c_conn d_conn b
  set w : ℕ := wParam c_conn d_conn b
  set D : ℕ := DParam c_conn d_conn b
  have hB_pos : 1 ≤ B := BParam_pos hb
  have hB72 : 72 ≤ B := BParam_ge_72 hb
  have hm_pos : 1 ≤ m := mParam_pos c_conn d_conn b
  have hBm : B < m := BParam_lt_mParam hc hb
  have hw_pos : 1 ≤ w := wParam_pos hb
  have hD_ge : 100 ≤ D := DParam_ge c_conn d_conn b
  let W := {z : V // z ∉ ({u, v} : Finset V)}
  let H : SimpleGraph W := deleteVerts G {u, v}
  have htoughH : IsTough H (toughThreshold c_conn d_conn b) := by
    have hdel := htough.of_deleteVerts {u, v}
    rw [Finset.card_pair huv] at hdel
    have heq : (toughThreshold c_conn d_conn b + 1) - (2 : ℕ) / 2 =
        toughThreshold c_conn d_conn b := by norm_num
    rwa [heq] at hdel
  have htreeH : HasTreeAlphaLe H b := htree.induce {z : V | z ∉ ({u, v} : Finset V)}
  let A_u : Finset W := Finset.univ.filter (fun z : W => G.Adj u z.1)
  let A_v : Finset W := Finset.univ.filter (fun z : W => G.Adj v z.1)
  have hAu_ge : 2 * B ≤ A_u.card := by
    have hdegR : 2 * (toughThreshold c_conn d_conn b + 1) ≤ (G.degree u : ℝ) :=
      htough.minDegree_ge hcomp u
    have h2B := two_B_le_two_toughThreshold_add_one (c_conn := c_conn) (d_conn := d_conn) hc hb
    have hmax_le : ((2 * B : ℕ) : ℝ) ≤ ((max 2 (2 * BParam b) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 2 (2 * BParam b)
    have hdeg_ge : 2 * B + 1 ≤ G.degree u := by
      have hR : ((2 * B + 1 : ℕ) : ℝ) ≤ (G.degree u : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast hR
    have hsub : (G.neighborFinset u).erase v ⊆ A_u.image Subtype.val := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxv, hxuN⟩
      have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hxuN
      have hxnot : x ∉ ({u, v} : Finset V) := by simp [hadj.ne.symm, hxv]
      exact Finset.mem_image.mpr ⟨⟨x, hxnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have hle1 : ((G.neighborFinset u).erase v).card ≤ A_u.card := by
      rw [← Finset.card_image_of_injective A_u Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hle2 : G.degree u - 1 ≤ ((G.neighborFinset u).erase v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.pred_card_le_card_erase
    omega
  have hAv_ge : 2 * B ≤ A_v.card := by
    have hdegR : 2 * (toughThreshold c_conn d_conn b + 1) ≤ (G.degree v : ℝ) :=
      htough.minDegree_ge hcomp v
    have h2B := two_B_le_two_toughThreshold_add_one (c_conn := c_conn) (d_conn := d_conn) hc hb
    have hmax_le : ((2 * B : ℕ) : ℝ) ≤ ((max 2 (2 * BParam b) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 2 (2 * BParam b)
    have hdeg_ge : 2 * B + 1 ≤ G.degree v := by
      have hR : ((2 * B + 1 : ℕ) : ℝ) ≤ (G.degree v : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        linarith
      exact_mod_cast hR
    have hsub : (G.neighborFinset v).erase u ⊆ A_v.image Subtype.val := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hxu, hxvN⟩
      have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hxvN
      have hxnot : x ∉ ({u, v} : Finset V) := by simp [hxu, hadj.ne.symm]
      exact Finset.mem_image.mpr ⟨⟨x, hxnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have hle1 : ((G.neighborFinset v).erase u).card ≤ A_v.card := by
      rw [← Finset.card_image_of_injective A_v Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hle2 : G.degree v - 1 ≤ ((G.neighborFinset v).erase u).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.pred_card_le_card_erase
    omega
  -- Case 2: `H = G - {u, v}` is complete.
  by_cases hH_comp : ∀ x y : W, x ≠ y → H.Adj x y
  · have hW_card3 : 3 ≤ Fintype.card W := by
      have hle : A_u.card ≤ Fintype.card W := Finset.card_le_univ A_u
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A_u.card)
    have hAv_er : 0 < (A_v.erase x).card := by
      have := Finset.pred_card_le_card_erase (s := A_v) (a := x)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hAv_er
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hy' : y ∈ A_v := Finset.mem_of_mem_erase hy
    obtain ⟨wH, hwH⟩ := isHamiltonConnected_of_complete hH_comp hW_card3 x y hxy
    exact extend_hamiltonWalk_delete_pair_hc huv
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy').2.symm wH hwH
  -- Case 3: `H = G - {u, v}` is noncomplete.
  push Not at hH_comp
  -- Step 1: Maximal `m`-connected core packing in `H` with exterior treewidth `< w = 2bm`.
  obtain ⟨N, P_H, hN, hP_pw, hP_ind, hP_conn, hE_tw⟩ :=
    exists_core_packing_of_tough hb hm_pos htreeH htoughH hH_comp (wParam_le_two_toughThreshold hb)
  have hP_disjH : ∀ i j : Fin N, i ≠ j → Disjoint (P_H i) (P_H j) := fun i j hij => hP_pw hij
  -- Step 2: Double-reserve extraction inside every core `P_H i`.
  have hdouble : ∀ i : Fin N,
      ∃ D0 D1 : Fin (2 * b + 4) → Finset W,
        Pairwise (fun j₁ j₂ => Disjoint (D0 j₁) (D0 j₂)) ∧
        Pairwise (fun j₁ j₂ => Disjoint (D1 j₁) (D1 j₂)) ∧
        (∀ j : Fin (2 * b + 4), IsCoreCDS H (P_H i) (D0 j)) ∧
        (∀ j : Fin (2 * b + 4), IsCoreCDS H (P_H i) (D1 j)) ∧
        Disjoint (Finset.univ.biUnion D0) (Finset.univ.biUnion D1) ∧
        (Finset.univ.biUnion D0 ∪ Finset.univ.biUnion D1).card ≤ B := by
    intro i
    obtain ⟨D0', D1', hD0_pw, hD1_pw, _, hD0_cds, hD1_cds, hU_disj, hU_card⟩ :=
      exists_double_reserve hb (hP_conn i) (hP_ind i) hBm
    let D0 : Fin (2 * b + 4) → Finset W := fun j => (D0' j).image Subtype.val
    let D1 : Fin (2 * b + 4) → Finset W := fun j => (D1' j).image Subtype.val
    have hbi0 : Finset.univ.biUnion D0 = (Finset.univ.biUnion D0').image Subtype.val := by
      ext z; simp only [D0, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact exists_comm
    have hbi1 : Finset.univ.biUnion D1 = (Finset.univ.biUnion D1').image Subtype.val := by
      ext z; simp only [D1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact exists_comm
    refine ⟨D0, D1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ hne; exact disjoint_image_of_inj Subtype.val_injective (hD0_pw hne)
    · intro j₁ j₂ hne; exact disjoint_image_of_inj Subtype.val_injective (hD1_pw hne)
    · intro j; exact isCoreCDS_of_isConnectedDominatingSet (hD0_cds j)
    · intro j; exact isCoreCDS_of_isConnectedDominatingSet (hD1_cds j)
    · rw [hbi0, hbi1]; exact disjoint_image_of_inj Subtype.val_injective hU_disj
    · rw [hbi0, hbi1, ← Finset.image_union, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hU_card
  choose D0_H D1_H hD0_pw hD1_pw hD0_cds hD1_cds hR_disj hR_card using hdouble
  let R0_H : Fin N → Finset W := fun i => Finset.univ.biUnion (D0_H i)
  let R1_H : Fin N → Finset W := fun i => Finset.univ.biUnion (D1_H i)
  have hR0_sub : ∀ i : Fin N, R0_H i ⊆ P_H i := fun i z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
    exact (hD0_cds i j).1 hzj
  have hR1_sub : ∀ i : Fin N, R1_H i ⊆ P_H i := fun i z hz => by
    rcases Finset.mem_biUnion.mp hz with ⟨j, _, hzj⟩
    exact (hD1_cds i j).1 hzj
  -- Step 3: Anchored Hall pools + reserve choice + distinct anchors `c_u ∈ A_u`, `c_v ∈ A_v`.
  obtain ⟨ord, hin, _, hcol_raw⟩ := hasTreewidthLt_exists_acyclic_orient hE_tw hw_pos
  have hcol : ∀ X : Finset ↥((Finset.univ \ Finset.univ.biUnion P_H : Finset W) : Set W), X.Nonempty →
      ∃ I : Finset ↥((Finset.univ \ Finset.univ.biUnion P_H : Finset W) : Set W), I ⊆ X ∧
        (H.induce ((Finset.univ \ Finset.univ.biUnion P_H : Finset W) : Set W)).IsIndepSet (I : Set _) ∧
        X.card ≤ w * I.card := by
    intro X hX
    obtain ⟨I, hIX, _, hIind, hIcard⟩ := hcol_raw X hX
    exact ⟨I, hIX, hIind, hIcard⟩
  obtain ⟨Q_H, choice, c_u, c_v, hcu_Au, hcv_Av, hcu_ne_cv, hQH_disj, hQH_card, hQH_adj_ord,
      hc_not_QH, hQH_disj_R, hc_not_R⟩ :=
    exists_anchored_hall_pools_disjoint_reserves (D := D) hB_pos hw_pos hP_pw hR0_sub hR1_sub
      hR_disj hR_card ord hin hcol htoughH hH_comp
      (anchored_hall_threshold_le_toughThreshold hc hb) A_u A_v hAu_ge hAv_ge
  let D_chosen_H : Fin N → Fin (2 * b + 4) → Finset W :=
    fun i => if choice i then D0_H i else D1_H i
  let R_H : Fin N → Finset W := fun i => Finset.univ.biUnion (D_chosen_H i)
  have hR_eq_choice : ∀ i : Fin N, R_H i = if choice i then R0_H i else R1_H i := by
    intro i; cases hc_i : choice i <;> simp [R_H, D_chosen_H, R0_H, R1_H, hc_i]
  have hD_chosen_pw_H : ∀ i : Fin N,
      Pairwise (fun j₁ j₂ => Disjoint (D_chosen_H i j₁) (D_chosen_H i j₂)) := by
    intro i; cases hc_i : choice i <;> simp [D_chosen_H, hc_i, hD0_pw i, hD1_pw i]
  have hD_chosen_cds_H : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS H (P_H i) (D_chosen_H i j) := by
    intro i j; cases hc_i : choice i <;> simp [D_chosen_H, hc_i, hD0_cds i j, hD1_cds i j]
  have hR_sub_H : ∀ i : Fin N, R_H i ⊆ P_H i := by
    intro i; rw [hR_eq_choice i]; cases choice i <;> simp [hR0_sub i, hR1_sub i]
  have hR_card_H : ∀ i : Fin N, (R_H i).card ≤ B := by
    intro i; rw [hR_eq_choice i]; cases choice i
    · exact le_trans (Finset.card_le_card Finset.subset_union_right) (hR_card i)
    · exact le_trans (Finset.card_le_card Finset.subset_union_left) (hR_card i)
  have hQH_disj_R' : ∀ x, ∀ i : Fin N, Disjoint (Q_H x) (R_H i) := by
    intro x i; rw [hR_eq_choice i]; exact hQH_disj_R x i
  have hc_not_R' : ∀ i : Fin N, c_u ∉ R_H i ∧ c_v ∉ R_H i := by
    intro i; rw [hR_eq_choice i]; exact hc_not_R i
  -- Step 4: Two vertex-disjoint core-spanning trees `T1_H, T2_H` in `H` avoiding `{c_u, c_v}`.
  have htwo_trees :
      ∃ T1_H T2_H : List (CorePath H (Finset.univ.biUnion P_H)),
        T1_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
        T2_H.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
        Disjoint (pathListVerts T1_H) (pathListVerts T2_H) ∧
        (coreGraph hN P_H T1_H).Connected ∧
        (coreGraph hN P_H T2_H).Connected ∧
        (∀ i : Fin N, (pathListVerts (T1_H ++ T2_H) ∩ R_H i).card ≤ 1) ∧
        c_u ∉ pathListVerts (T1_H ++ T2_H) ∧
        c_v ∉ pathListVerts (T1_H ++ T2_H) ∧
        ∀ x : ↥((Finset.univ \ Finset.univ.biUnion P_H : Finset W) : Set W),
          2 ≤ (Q_H x \ pathListVerts (T1_H ++ T2_H)).card := by
    by_cases hN1 : N = 1
    · have hconn_empty : (coreGraph (G := H) hN P_H []).Connected := by
        have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
        refine SimpleGraph.Connected.mk fun i j => ?_
        have hij : i = j := by ext; omega
        rw [hij]
      refine ⟨[], [], List.Pairwise.nil, List.Pairwise.nil, by simp, hconn_empty, hconn_empty,
        fun i => by simp, by simp, by simp, fun x => ?_⟩
      simp only [List.append_nil, pathListVerts_nil, Finset.sdiff_empty, hQH_card x]
      omega
    · have hN2 : 2 ≤ N := by omega
      obtain ⟨D_E, hDE_bag⟩ := hE_tw
      obtain ⟨H₀, V_H₀, T16, hH₀_le, hH₀_verts, hH₀_ext_Q, hT16_tree, hT16_vdisj, hT16_R⟩ :=
        stage1_extract_16_trees hc hb hN2 hPack htoughH P_H R_H hP_disjH hP_conn hR_sub_H
          hR_card_H D_E hDE_bag Q_H hQH_card (fun x y hy => (hQH_adj_ord x y hy).1) hQH_disj
      exact stage2_select_two_trees_avoiding_anchors hc hN hH₀_le hH₀_verts P_H hP_disjH R_H
        Q_H hQH_card hQH_disj hH₀_ext_Q T16 hT16_tree hT16_vdisj hT16_R c_u c_v
  obtain ⟨T1_H, T2_H, hT1H_pw, hT2H_pw, hT12H_disj, hT1H_conn, hT2H_conn, hT12H_R,
    hcu_notW_H, hcv_notW_H, hQH_free⟩ := htwo_trees
  -- Step 5: Lift `P_H`, `D_chosen_H`, `T1_H`, `T2_H`, `Q_H`, `c_u`, `c_v` from `W` to `V`.
  let P : Fin N → Finset V := fun i => (P_H i).image Subtype.val
  let C_H : Finset W := Finset.univ.biUnion P_H
  let C : Finset V := Finset.univ.biUnion P
  have hC_eq : C = C_H.image Subtype.val := by
    ext z
    simp only [C, C_H, P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, x, hxi, rfl⟩; exact ⟨x, ⟨i, hxi⟩, rfl⟩
    · rintro ⟨x, ⟨i, hxi⟩, rfl⟩; exact ⟨i, x, hxi, rfl⟩
  have hP_disjV : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j) := fun i j hij =>
    disjoint_image_of_inj Subtype.val_injective (hP_disjH i j hij)
  have hP_indV : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b := by
    intro i s hs
    let f : {x : V // x ∈ (P i : Set V)} → {z : W // z ∈ (P_H i : Set W)} :=
      fun x => ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
    have hf_val : ∀ x, (f x).1.1 = x.1 := fun x => (Finset.mem_image.mp x.2).choose_spec.2
    have hfinj : Function.Injective f := fun a b' h => Subtype.ext (by rw [← hf_val a, ← hf_val b', h])
    have hs'ind : (H.induce (P_H i : Set W)).IsIndepSet ((s.image f : Finset _) : Set _) := by
      intro x hx y hy hxy hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b', hb', rfl⟩
      have hab : a ≠ b' := fun h => hxy (congrArg f h)
      have hadj' : G.Adj a.1 b'.1 := by rw [← hf_val a, ← hf_val b']; exact hadj
      exact hs (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb') hab hadj'
    have hle := hP_ind i (s.image f) hs'ind
    rwa [Finset.card_image_of_injective _ hfinj] at hle
  let D_chosen : Fin N → Fin (2 * b + 4) → Finset V :=
    fun i j => (D_chosen_H i j).image Subtype.val
  let R : Fin N → Finset V := fun i => Finset.univ.biUnion (D_chosen i)
  have hR_eq_img : ∀ i : Fin N, R i = (R_H i).image Subtype.val := by
    intro i; ext z
    simp only [R, R_H, D_chosen, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨j, x, hx, rfl⟩; exact ⟨x, ⟨j, hx⟩, rfl⟩
    · rintro ⟨x, ⟨j, hx⟩, rfl⟩; exact ⟨j, x, hx, rfl⟩
  have hD_chosen_pw : ∀ i : Fin N,
      Pairwise (fun j₁ j₂ => Disjoint (D_chosen i j₁) (D_chosen i j₂)) := fun i j₁ j₂ hne =>
    disjoint_image_of_inj Subtype.val_injective (hD_chosen_pw_H i hne)
  have hD_chosen_cds : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D_chosen i j) := by
    intro i j
    rcases hD_chosen_cds_H i j with ⟨hsub, hne, hconn, hdom⟩
    refine ⟨Finset.image_subset_image hsub, hne.image Subtype.val, ?_, ?_⟩
    · let e : (D_chosen_H i j : Set W) ≃ (D_chosen i j : Set V) :=
        { toFun := fun z => ⟨z.1.1, Finset.mem_image_of_mem Subtype.val z.2⟩
          invFun := fun x =>
            ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩
          left_inv := fun z => Subtype.ext (Subtype.val_injective
            (Finset.mem_image.mp (Finset.mem_image_of_mem Subtype.val z.2)).choose_spec.2)
          right_inv := fun x => Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2 }
      let iso : H.induce (D_chosen_H i j : Set W) ≃g G.induce (D_chosen i j : Set V) :=
        { toEquiv := e, map_rel_iff' := fun {_ _} => Iff.rfl }
      exact iso.connected_iff.mp hconn
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
      rcases hdom z hz with hmem | ⟨d, hd, hdz⟩
      · exact Or.inl (Finset.mem_image_of_mem Subtype.val hmem)
      · exact Or.inr ⟨d.1, Finset.mem_image_of_mem Subtype.val hd, hdz⟩
  have huv_not_C : u ∉ C ∧ v ∉ C := by
    rw [hC_eq]
    constructor <;> intro h <;> rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_self u {v})
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  let liftCP : CorePath H C_H → CorePath G C := fun p =>
    (liftCorePathFromDeleteHC p).castGraphCore (le_refl G) (by rw [hC_eq])
      (by rw [hC_eq]; exact (liftCorePathFromDeleteHC p).internalSet_disj_C)
  have hlift_vertSet : ∀ p : CorePath H C_H, (liftCP p).vertSet = p.vertSet.image Subtype.val := by
    intro p; ext z
    simp only [liftCP, liftCorePathFromDeleteHC, CorePath.castGraphCore, CorePath.vertSet,
      List.mem_toFinset, List.mem_map, Finset.mem_image]
  have hlift_listVerts : ∀ L : List (CorePath H C_H),
      pathListVerts (L.map liftCP) = (pathListVerts L).image Subtype.val := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih => simp [pathListVerts_cons, hlift_vertSet, ih, Finset.image_union]
  let T1 : List (CorePath G C) := T1_H.map liftCP
  let T2 : List (CorePath G C) := T2_H.map liftCP
  have hT12_verts : pathListVerts (T1 ++ T2) = (pathListVerts (T1_H ++ T2_H)).image Subtype.val := by
    rw [pathListVerts_append, pathListVerts_append, hlift_listVerts, hlift_listVerts, Finset.image_union]
  have hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_map]
    exact hT1H_pw.imp fun h => by
      rw [hlift_vertSet, hlift_vertSet]
      exact disjoint_image_of_inj Subtype.val_injective h
  have hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_map]
    exact hT2H_pw.imp fun h => by
      rw [hlift_vertSet, hlift_vertSet]
      exact disjoint_image_of_inj Subtype.val_injective h
  have hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2) := by
    rw [hlift_listVerts, hlift_listVerts]
    exact disjoint_image_of_inj Subtype.val_injective hT12H_disj
  have hcore_lift : ∀ L : List (CorePath H C_H),
      coreGraph hN P_H L ≤ coreGraph hN P (L.map liftCP) := by
    intro L i j ⟨hne, p, hp, hdir⟩
    refine ⟨hne, liftCP p, List.mem_map_of_mem hp, ?_⟩
    have hstart : coreOf hN P (liftCP p).startVert = coreOf hN P_H p.startVert := by
      have hm : p.startVert ∈ P_H (coreOf hN P_H p.startVert) := mem_core_coreOf hN p.startVert_mem_C
      have hs : (liftCP p).startVert = p.startVert.1 := by
        simp only [liftCP, liftCorePathFromDeleteHC, CorePath.castGraphCore, CorePath.startVert,
          List.head_map]
      rw [hs]
      exact coreOf_eq_of_mem hN hP_disjV (Finset.mem_image_of_mem Subtype.val hm)
    have hend : coreOf hN P (liftCP p).endVert = coreOf hN P_H p.endVert := by
      have hm : p.endVert ∈ P_H (coreOf hN P_H p.endVert) := mem_core_coreOf hN p.endVert_mem_C
      have he : (liftCP p).endVert = p.endVert.1 := by
        simp only [liftCP, liftCorePathFromDeleteHC, CorePath.castGraphCore, CorePath.endVert,
          List.getLast_map]
      rw [he]
      exact coreOf_eq_of_mem hN hP_disjV (Finset.mem_image_of_mem Subtype.val hm)
    rw [hstart, hend]
    exact hdir
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hT1_conn : (coreGraph hN P T1).Connected :=
    SimpleGraph.Connected.mk fun a b' => (hT1H_conn a b').mono (hcore_lift T1_H)
  have hT2_conn : (coreGraph hN P T2).Connected :=
    SimpleGraph.Connected.mk fun a b' => (hT2H_conn a b').mono (hcore_lift T2_H)
  have huv_not_W : u ∉ pathListVerts (T1 ++ T2) ∧ v ∉ pathListVerts (T1 ++ T2) := by
    rw [hT12_verts]
    constructor <;> intro h <;> rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_self u {v})
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hmem_EH_iff : ∀ (x : V) (hx : x ∉ ({u, v} : Finset V)),
      x ∈ (Finset.univ \ C) \ {u, v} ↔ (⟨x, hx⟩ : W) ∈ Finset.univ \ C_H := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hx, not_false_eq_true, and_true, hC_eq,
      Finset.mem_image, not_exists, not_and]
    constructor
    · intro h hmem; exact h ⟨x, hx⟩ hmem rfl
    · intro h y hy hyx; exact h (Subtype.ext (show y.1 = (⟨x, hx⟩ : W).1 from hyx) ▸ hy)
  let Q : V → Finset V := fun x =>
    if hx : x ∈ (Finset.univ \ Finset.univ.biUnion P) \ {u, v} then
      let hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
      (Q_H ⟨⟨x, hxuv⟩, (hmem_EH_iff x hxuv).mp hx⟩).image Subtype.val
    else ∅
  -- Step 6: Cyclic binary endpoint assembly in `G`!
  obtain ⟨p_uv, 𝒲_rest, h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_even, h𝒲_prov,
      pre, suf, hpre, hsuf, hpuv_eq, hpre_ch, hsuf_ch, _, _⟩ :=
    cyclic_binary_endpoint_assembly G N hN P hP_disjV u v huv huv_not_C.1 huv_not_C.2
      T1 T2 hT1_pw hT2_pw hT12_disj hT1_conn hT2_conn huv_not_W.1 huv_not_W.2
      Q
      (fun x hx y hy => by
        simp only [Q, dif_pos hx, Finset.mem_image] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact (hQH_adj_ord _ z hz).1)
      (fun x hx => by
        simp only [Q, dif_pos hx, Finset.mem_image, not_exists, not_and]
        exact ⟨fun z _ hz => z.2 (by rw [hz]; exact Finset.mem_insert_self u {v}),
          fun z _ hz => z.2 (by rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩)
      (fun x hx y hy hxy => by
        simp only [Q, dif_pos hx, dif_pos hy]
        exact disjoint_image_of_inj Subtype.val_injective
          (hQH_disj (fun heq => hxy (congrArg (fun z => z.1.1) heq))))
      (fun x hx => by
        simp only [Q, dif_pos hx, hT12_verts]
        have hsdiff :
            (Q_H ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, (hmem_EH_iff x (Finset.mem_sdiff.mp hx).2).mp hx⟩ \
              pathListVerts (T1_H ++ T2_H)).image Subtype.val ⊆
            (Q_H ⟨⟨x, (Finset.mem_sdiff.mp hx).2⟩, (hmem_EH_iff x (Finset.mem_sdiff.mp hx).2).mp hx⟩).image
              Subtype.val \ (pathListVerts (T1_H ++ T2_H)).image Subtype.val := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          rcases Finset.mem_sdiff.mp ha with ⟨haQ, haW⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem Subtype.val haQ, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨b', hb'W, hb'a⟩
          exact haW (Subtype.ext hb'a ▸ hb'W)
        have hle := Finset.card_le_card hsdiff
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        exact le_trans (hQH_free _) hle)
      c_u.1 c_v.1 (fun h => hcu_ne_cv (Subtype.ext h))
      (by have h := c_u.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
      (by have h := c_v.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
      (Finset.mem_filter.mp hcu_Au).2
      (Finset.mem_filter.mp hcv_Av).2
      (by
        rw [hT12_verts, Finset.mem_image]; rintro ⟨z, hz, hzc⟩
        exact hcu_notW_H (Subtype.ext hzc ▸ hz))
      (by
        rw [hT12_verts, Finset.mem_image]; rintro ⟨z, hz, hzc⟩
        exact hcv_notW_H (Subtype.ext hzc ▸ hz))
      (fun x hx hcu => by
        simp only [Q, dif_pos hx, Finset.mem_image] at hcu
        rcases hcu with ⟨z, hz, hzc⟩
        exact (hc_not_QH _).1 (Subtype.ext hzc ▸ hz))
      (fun x hx hcv => by
        simp only [Q, dif_pos hx, Finset.mem_image] at hcv
        rcases hcv with ⟨z, hz, hzc⟩
        exact (hc_not_QH _).2 (Subtype.ext hzc ▸ hz))
  -- Core provenance: every vertex of `𝒲 ∩ R i` lies in `pathListVerts (T1 ++ T2) ∩ R i`, hence ≤ 1.
  have h𝒲_R : ∀ i : Fin N,
      (pathListVerts (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))) ∩ R i).card ≤ 1 := by
    intro i
    have hsub :
        pathListVerts (p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))) ∩ R i ⊆
        pathListVerts (T1 ++ T2) ∩ R i := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzW, hzR⟩
      have hzC : z ∈ C := by
        rw [hR_eq_img i] at hzR
        rcases Finset.mem_image.mp hzR with ⟨w', hw'R, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image_of_mem Subtype.val (hR_sub_H i hw'R)⟩
      have hprov := h𝒲_prov (Finset.mem_inter.mpr ⟨hzW, hzC⟩)
      rw [hR_eq_img i] at hzR
      rcases Finset.mem_image.mp hzR with ⟨w', hw'R, rfl⟩
      rcases Finset.mem_union.mp hprov with h12 | huv_c
      · rcases Finset.mem_union.mp h12 with hT | hQ
        · exact Finset.mem_inter.mpr ⟨hT, by rw [hR_eq_img i]; exact Finset.mem_image_of_mem _ hw'R⟩
        · rcases Finset.mem_biUnion.mp hQ with ⟨x, hx, hw'Qx⟩
          simp only [Q, dif_pos hx, Finset.mem_image] at hw'Qx
          rcases hw'Qx with ⟨z', hz'Q, hz'eq⟩
          exact absurd hw'R (Finset.disjoint_left.mp (hQH_disj_R' _ i) (Subtype.ext hz'eq ▸ hz'Q))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at huv_c
        rcases huv_c with h1 | h2
        · exact absurd (Subtype.ext h1 ▸ hw'R) (hc_not_R' i).1
        · exact absurd (Subtype.ext h2 ▸ hw'R) (hc_not_R' i).2
    have hcard_T : (pathListVerts (T1 ++ T2) ∩ R i).card ≤ 1 := by
      have hinter_eq :
          pathListVerts (T1 ++ T2) ∩ R i =
            (pathListVerts (T1_H ++ T2_H) ∩ R_H i).image Subtype.val := by
        rw [hT12_verts, hR_eq_img i]
        ext z
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b', hb', hba⟩⟩
          exact ⟨a, ⟨ha, Subtype.ext hba ▸ hb'⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb'⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, ⟨a, hb', rfl⟩⟩
      rw [hinter_eq, Finset.card_image_of_injective _ Subtype.val_injective]
      exact hT12H_R i
    exact le_trans (Finset.card_le_card hsub) hcard_T
  -- Step 7: `optionBridgeGraph` flexible absorption finale!
  exact optionBridge_absorption_hamiltonPath huv hN hb P hP_disjV hP_indV D_chosen
    hD_chosen_pw hD_chosen_cds p_uv 𝒲_rest h𝒲_pw h𝒲_int h𝒲_conn h𝒲_even h𝒲_R
    pre suf hpre hsuf hpuv_eq hpre_ch hsuf_ch

/-- **Corollary (`r`-Hamilton-Connectedness for Bounded Tree-Independence):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `1 ≤ b`, every
`(toughThreshold c_conn d_conn b + r / 2 + 1)`-tough graph on at least `r + 3` vertices with
`tree-α(G) ≤ b` is `r`-Hamilton-connected. -/
theorem bounded_treeAlpha_tough_rHamiltonConnected
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {b r c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have htreeS : HasTreeAlphaLe (deleteVerts G S) b := htree.induce {v : V | v ∉ S}
  have htoughS : IsTough (deleteVerts G S) (toughThreshold c_conn d_conn b + 1) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact bounded_treeAlpha_tough_hamiltonConnected hc hb hPack hcardS htreeS htoughS

/-- **Corollary (Induced-Tree Chvátal–Erdős Hamilton-Connectedness):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `2 ≤ t`, every `k`-connected graph
on at least `3` vertices whose induced trees have order at most `t` and whose connectivity
satisfies `(t - 1) * (toughThreshold c_conn d_conn (t.choose 2) + 1) ≤ k` is Hamilton-connected. -/
theorem inducedTree_chvatal_erdos_hamiltonConnected
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t k c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (ht : 2 ≤ t)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hTree : MaxInducedTreeLe G t)
    (hConn : IsKConnected G k)
    (hk : ((t - 1 : ℕ) : ℝ) * (toughThreshold c_conn d_conn (t.choose 2) + 1) ≤ (k : ℝ)) :
    IsHamiltonConnected G := by
  have htree : HasTreeAlphaLe G (t.choose 2) := maxInducedTreeLe_hasTreeAlphaLe ht hTree
  have htough_div : IsTough G ((k : ℝ) / ((t - 1 : ℕ) : ℝ)) :=
    maxInducedTreeLe_isTough ht hTree hConn
  have htpos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < t - 1)
  have hle : toughThreshold c_conn d_conn (t.choose 2) + 1 ≤ (k : ℝ) / ((t - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ htpos]
    linarith
  exact bounded_treeAlpha_tough_hamiltonConnected hc (Nat.choose_pos ht) hPack hcard htree
    (htough_div.mono hle)

end MainTheoremsHC

end BoundedTreeAlphaToughness

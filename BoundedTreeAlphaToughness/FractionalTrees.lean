import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Universal Fractional Core-Tree Packing (Theorem 1.42(2))

This file formalizes:
1. Finite-dimensional Farkas' lemma (`farkas_system_le`, `farkas_nonneg`) via Fourier–Motzkin
   elimination.
2. The Edmonds–Kruskal step-function MST inequality (`kruskal_mst_ineq`) using finite threshold
   graphs and exact Abel summation (no measure theory).
3. Kruskal open ball-growing and toughness transfer (`exists_fractional_core_tree_packing`),
   yielding a universal fractional packing of arbitrary-length simple core-to-core paths in any
   `τ`-tough graph.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u v w

/-! ### Part 1: Finite-Dimensional Farkas' Lemma -/

section Farkas

/-- Finite-dimensional Farkas' lemma for linear inequality systems `C x ≤ d`, proved via
elementary Fourier–Motzkin elimination on `n`. -/
theorem farkas_system_le :
    ∀ {n : ℕ} {M : Type u} [Fintype M] (C : M → Fin n → ℝ) (d : M → ℝ),
      (∃ x : Fin n → ℝ, ∀ m, ∑ i, C m i * x i ≤ d m) ↔
      (∀ w : M → ℝ, (∀ m, 0 ≤ w m) → (∀ i, ∑ m, w m * C m i = 0) → 0 ≤ ∑ m, w m * d m) := by
  intro n
  induction n with
  | zero =>
    intro M _ C d
    constructor
    · rintro ⟨x, hx⟩ w hw _
      exact Finset.sum_nonneg fun m _ =>
        mul_nonneg (hw m) (by simpa using hx m)
    · intro h
      refine ⟨Fin.elim0, fun m₀ => ?_⟩
      classical
      have h0 := h (fun m => if m = m₀ then 1 else 0)
        (fun m => by split_ifs <;> norm_num)
        (fun i => Fin.elim0 i)
      simpa using h0
  | succ n ih =>
    intro M _ C d
    constructor
    · rintro ⟨x, hx⟩ w hw hcol
      have h1 : ∑ m : M, w m * (∑ i, C m i * x i) ≤ ∑ m : M, w m * d m :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hx m) (hw m)
      have h2 : ∑ m : M, w m * (∑ i, C m i * x i) = 0 := by
        calc ∑ m : M, w m * (∑ i, C m i * x i)
            = ∑ m : M, ∑ i, (w m * C m i) * x i := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i, (∑ m : M, w m * C m i) * x i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
          _ = 0 := by simp [hcol]
      linarith
    · intro h
      classical
      let M0 := {m : M // C m 0 = 0}
      let Mp := {m : M // 0 < C m 0}
      let Mm := {m : M // C m 0 < 0}
      let M' := M0 ⊕ (Mp × Mm)
      let C' : M' → Fin n → ℝ := fun m' i =>
        match m' with
        | .inl m => C m.1 i.succ
        | .inr (p, q) => (-C q.1 0) * C p.1 i.succ + C p.1 0 * C q.1 i.succ
      let d' : M' → ℝ := fun m' =>
        match m' with
        | .inl m => d m.1
        | .inr (p, q) => (-C q.1 0) * d p.1 + C p.1 0 * d q.1
      have hdual' : ∀ w' : M' → ℝ, (∀ m', 0 ≤ w' m') →
          (∀ i : Fin n, ∑ m', w' m' * C' m' i = 0) → 0 ≤ ∑ m', w' m' * d' m' := by
        intro w' hw' hcol'
        let w : M → ℝ := fun m =>
          if h0 : C m 0 = 0 then w' (.inl ⟨m, h0⟩)
          else if hp : 0 < C m 0 then ∑ q : Mm, w' (.inr (⟨m, hp⟩, q)) * (-C q.1 0)
          else if hq : C m 0 < 0 then ∑ p : Mp, w' (.inr (p, ⟨m, hq⟩)) * C p.1 0
          else 0
        have hw_nonneg : ∀ m : M, 0 ≤ w m := by
          intro m
          dsimp only [w]
          split_ifs with h0 hp hq
          · exact hw' _
          · exact Finset.sum_nonneg fun q _ =>
              mul_nonneg (hw' _) (by linarith [q.2])
          · exact Finset.sum_nonneg fun p _ =>
              mul_nonneg (hw' _) (le_of_lt p.2)
          · exact le_refl 0
        -- Express `∑ m, w m * f m` as a sum over `M'`.
        have hsum_eq : ∀ f : M → ℝ,
            ∑ m : M, w m * f m =
              (∑ m : M0, w' (.inl m) * f m.1) +
              ∑ pq : Mp × Mm,
                w' (.inr pq) * ((-C pq.2.1 0) * f pq.1.1 + C pq.1.1 0 * f pq.2.1) := by
          intro f
          let s0 : Finset M := Finset.univ.filter (fun m => C m 0 = 0)
          let sp : Finset M := Finset.univ.filter (fun m => 0 < C m 0)
          let sm : Finset M := Finset.univ.filter (fun m => C m 0 < 0)
          have hdisj0p : Disjoint s0 sp := by
            rw [Finset.disjoint_left]
            intro m hm0 hmp
            simp only [s0, sp, Finset.mem_filter, Finset.mem_univ, true_and] at hm0 hmp
            linarith
          have hdisj0pm : Disjoint (s0 ∪ sp) sm := by
            rw [Finset.disjoint_left]
            intro m hm0p hmm
            simp only [s0, sp, sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at hm0p hmm
            rcases hm0p with h0 | hp <;> linarith
          have hunion : s0 ∪ sp ∪ sm = Finset.univ := by
            ext m
            simp only [s0, sp, sm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            rcases lt_trichotomy (C m 0) 0 with hlt | heq | hgt
            · exact Or.inr hlt
            · exact Or.inl (Or.inl heq)
            · exact Or.inl (Or.inr hgt)
          rw [← hunion, Finset.sum_union hdisj0pm, Finset.sum_union hdisj0p]
          have hpart0 : ∑ m ∈ s0, w m * f m = ∑ m : M0, w' (.inl m) * f m.1 := by
            rw [Finset.sum_subtype s0 (p := fun m => C m 0 = 0) (fun m => by simp [s0])
              (fun m => w m * f m)]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp [w, m.2]
          have hpartp : ∑ m ∈ sp, w m * f m =
              ∑ p : Mp, ∑ q : Mm, w' (.inr (p, q)) * ((-C q.1 0) * f p.1) := by
            rw [Finset.sum_subtype sp (p := fun m => 0 < C m 0) (fun m => by simp [sp])
              (fun m => w m * f m)]
            refine Finset.sum_congr rfl fun p _ => ?_
            have hne : C p.1 0 ≠ 0 := ne_of_gt p.2
            simp only [w, hne, ↓reduceDIte, p.2]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => by ring
          have hpartm : ∑ m ∈ sm, w m * f m =
              ∑ q : Mm, ∑ p : Mp, w' (.inr (p, q)) * (C p.1 0 * f q.1) := by
            rw [Finset.sum_subtype sm (p := fun m => C m 0 < 0) (fun m => by simp [sm])
              (fun m => w m * f m)]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hne : C q.1 0 ≠ 0 := ne_of_lt q.2
            have hnp : ¬ (0 < C q.1 0) := not_lt.mpr (le_of_lt q.2)
            simp only [w, hne, hnp, ↓reduceDIte, q.2]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
          rw [hpart0, hpartp, hpartm, add_assoc]
          congr 1
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun q p => w' (.inr (p, q)) * (C p.1 0 * f q.1))]
          rw [← Finset.sum_add_distrib]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
        have hcol_w : ∀ i : Fin (n + 1), ∑ m : M, w m * C m i = 0 := by
          intro i
          refine Fin.cases ?_ ?_ i
          · rw [hsum_eq (fun m => C m 0)]
            have h1 : ∑ m : M0, w' (.inl m) * C m.1 0 = 0 :=
              Finset.sum_eq_zero fun m _ => by rw [m.2, mul_zero]
            have h2 : ∑ pq : Mp × Mm,
                w' (.inr pq) * ((-C pq.2.1 0) * C pq.1.1 0 + C pq.1.1 0 * C pq.2.1 0) = 0 :=
              Finset.sum_eq_zero fun pq _ => by ring
            rw [h1, h2, add_zero]
          · intro j
            rw [hsum_eq (fun m => C m j.succ)]
            have h' := hcol' j
            rw [Fintype.sum_sum_type] at h'
            simpa [C'] using h'
        have hd_eq : ∑ m : M, w m * d m = ∑ m' : M', w' m' * d' m' := by
          rw [hsum_eq d, Fintype.sum_sum_type]
        rw [← hd_eq]
        exact h w hw_nonneg hcol_w
      obtain ⟨x', hx'⟩ := (ih C' d').mpr hdual'
      let rem : M → ℝ := fun m => d m - ∑ i : Fin n, C m i.succ * x' i
      have hpq_le : ∀ (p : Mp) (q : Mm), rem q.1 / C q.1 0 ≤ rem p.1 / C p.1 0 := by
        intro p q
        have hle := hx' (.inr (p, q))
        simp only [C', d'] at hle
        have hcomb : 0 ≤ (-C q.1 0) * rem p.1 + C p.1 0 * rem q.1 := by
          have hexp : ∑ i : Fin n, ((-C q.1 0) * C p.1 i.succ + C p.1 0 * C q.1 i.succ) * x' i =
              (-C q.1 0) * (∑ i : Fin n, C p.1 i.succ * x' i) +
              C p.1 0 * (∑ i : Fin n, C q.1 i.succ * x' i) := by
            simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
          dsimp only [rem]
          linarith
        have hcp : 0 < C p.1 0 := p.2
        have hcq : 0 < -C q.1 0 := by linarith [q.2]
        have hneg : (-rem q.1) / (-C q.1 0) ≤ rem p.1 / C p.1 0 := by
          rw [div_le_div_iff₀ hcq hcp]
          linarith
        have heq : (-rem q.1) / (-C q.1 0) = rem q.1 / C q.1 0 := by
          rw [neg_div_neg_eq]
        linarith
      let U : Finset ℝ := Finset.univ.image (fun p : Mp => rem p.1 / C p.1 0)
      let L : Finset ℝ := Finset.univ.image (fun q : Mm => rem q.1 / C q.1 0)
      let x0 : ℝ :=
        if hU : U.Nonempty then U.min' hU
        else if hL : L.Nonempty then L.max' hL
        else 0
      refine ⟨Fin.cons x0 x', fun m => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases lt_trichotomy (C m 0) 0 with hq | h0 | hp
      · -- `C m 0 < 0`: need `rem m / C m 0 ≤ x0`
        let q : Mm := ⟨m, hq⟩
        have hqx0 : rem q.1 / C q.1 0 ≤ x0 := by
          dsimp only [x0]
          split_ifs with hU hL
          · obtain ⟨p, _, hp_eq⟩ := Finset.mem_image.mp (Finset.min'_mem U hU)
            rw [← hp_eq]
            exact hpq_le p q
          · exact Finset.le_max' L _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
          · exfalso
            exact hL ⟨rem q.1 / C q.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
        have hmul : C q.1 0 * x0 ≤ rem q.1 := by
          have hneg : 0 < -C q.1 0 := by linarith [q.2]
          have h1 : (-C q.1 0) * (rem q.1 / C q.1 0) ≤ (-C q.1 0) * x0 :=
            mul_le_mul_of_nonneg_left hqx0 (le_of_lt hneg)
          have h2 : (-C q.1 0) * (rem q.1 / C q.1 0) = -rem q.1 := by
            have hne : C q.1 0 ≠ 0 := ne_of_lt q.2
            field_simp [hne]
          linarith
        dsimp only [q, rem] at hmul
        linarith
      · -- `C m 0 = 0`
        have hle := hx' (.inl ⟨m, h0⟩)
        simp only [C', d'] at hle
        rw [h0, zero_mul, zero_add]
        exact hle
      · -- `0 < C m 0`: need `x0 ≤ rem m / C m 0`
        let p : Mp := ⟨m, hp⟩
        have hU : U.Nonempty := ⟨rem p.1 / C p.1 0, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
        have hx0p : x0 ≤ rem p.1 / C p.1 0 := by
          simp only [x0, hU, ↓reduceDIte]
          exact Finset.min'_le U _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
        have hmul : C p.1 0 * x0 ≤ rem p.1 := by
          have h1 : C p.1 0 * x0 ≤ C p.1 0 * (rem p.1 / C p.1 0) :=
            mul_le_mul_of_nonneg_left hx0p (le_of_lt p.2)
          have h2 : C p.1 0 * (rem p.1 / C p.1 0) = rem p.1 :=
            mul_div_cancel₀ _ (ne_of_gt p.2)
          linarith
        dsimp only [p, rem] at hmul
        linarith

/-- Nonnegative LP feasibility form of Farkas' lemma:
There exists `y ≥ 0` satisfying lower bounds `∑ i, A j i * y i ≥ c j` and upper bounds
`∑ i, B r i * y i ≤ u r` if and only if for all dual weights `α ≥ 0, μ ≥ 0` with
`∀ i, ∑ j, α j * A j i ≤ ∑ r, μ r * B r i`, we have `∑ j, α j * c j ≤ ∑ r, μ r * u r`. -/
theorem farkas_nonneg {ι : Type u} {J : Type v} {R : Type w}
    [Fintype ι] [Fintype J] [Fintype R]
    (A : J → ι → ℝ) (c : J → ℝ) (B : R → ι → ℝ) (u : R → ℝ) :
    (∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ ∑ i, A j i * y i) ∧
      (∀ r, ∑ i, B r i * y i ≤ u r)) ↔
    (∀ (α : J → ℝ) (μ : R → ℝ), (∀ j, 0 ≤ α j) → (∀ r, 0 ≤ μ r) →
      (∀ i, ∑ j, α j * A j i ≤ ∑ r, μ r * B r i) →
      ∑ j, α j * c j ≤ ∑ r, μ r * u r) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let M := ι ⊕ (J ⊕ R)
  let C : M → Fin (Fintype.card ι) → ℝ := fun m k =>
    match m with
    | .inl i => if e i = k then -1 else 0
    | .inr (.inl j) => -A j (e.symm k)
    | .inr (.inr r) => B r (e.symm k)
  let d : M → ℝ := fun m =>
    match m with
    | .inl _ => 0
    | .inr (.inl j) => -c j
    | .inr (.inr r) => u r
  have hprimal :
      (∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ ∑ i, A j i * y i) ∧
        (∀ r, ∑ i, B r i * y i ≤ u r)) ↔
      (∃ x : Fin (Fintype.card ι) → ℝ, ∀ m : M, ∑ k, C m k * x k ≤ d m) := by
    constructor
    · rintro ⟨y, hy0, hyA, hyB⟩
      refine ⟨fun k => y (e.symm k), fun m => ?_⟩
      rcases m with i | (j | r)
      · simp only [C, d, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply]
        linarith [hy0 i]
      · simp only [C, d, neg_mul, Finset.sum_neg_distrib]
        have hsum : ∑ k : Fin (Fintype.card ι), A j (e.symm k) * y (e.symm k) =
            ∑ i : ι, A j i * y i :=
          Equiv.sum_comp e.symm (fun i => A j i * y i)
        linarith [hyA j]
      · simp only [C, d]
        have hsum : ∑ k : Fin (Fintype.card ι), B r (e.symm k) * y (e.symm k) =
            ∑ i : ι, B r i * y i :=
          Equiv.sum_comp e.symm (fun i => B r i * y i)
        linarith [hyB r]
    · rintro ⟨x, hx⟩
      refine ⟨fun i => x (e i), fun i => ?_, fun j => ?_, fun r => ?_⟩
      · have h := hx (.inl i)
        simp only [C, d, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at h
        linarith
      · have h := hx (.inr (.inl j))
        simp only [C, d, neg_mul, Finset.sum_neg_distrib] at h
        have hsum : ∑ i : ι, A j i * x (e i) =
            ∑ k : Fin (Fintype.card ι), A j (e.symm k) * x k := by
          simpa using (Equiv.sum_comp e.symm (fun i => A j i * x (e i))).symm
        linarith
      · have h := hx (.inr (.inr r))
        simp only [C, d] at h
        have hsum : ∑ i : ι, B r i * x (e i) =
            ∑ k : Fin (Fintype.card ι), B r (e.symm k) * x k := by
          simpa using (Equiv.sum_comp e.symm (fun i => B r i * x (e i))).symm
        linarith
  rw [hprimal, farkas_system_le C d]
  constructor
  · intro h α μ hα hμ hdom
    let γ : ι → ℝ := fun i => (∑ r, μ r * B r i) - (∑ j, α j * A j i)
    let w : M → ℝ := fun m =>
      match m with
      | .inl i => γ i
      | .inr (.inl j) => α j
      | .inr (.inr r) => μ r
    have hw : ∀ m : M, 0 ≤ w m := by
      rintro (i | j | r)
      · exact sub_nonneg.mpr (hdom i)
      · exact hα j
      · exact hμ r
    have hcol : ∀ k : Fin (Fintype.card ι), ∑ m : M, w m * C m k = 0 := by
      intro k
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [w, C]
      have h1 : ∑ i : ι, γ i * (if e i = k then (-1 : ℝ) else 0) = -γ (e.symm k) := by
        have : ∀ i : ι, γ i * (if e i = k then (-1 : ℝ) else 0) =
            if i = e.symm k then -γ i else 0 := by
          intro i
          by_cases hik : e i = k
          · have h2 : i = e.symm k := by rw [← hik, Equiv.symm_apply_apply]
            simp [h2]
          · have h2 : i ≠ e.symm k := fun h => hik (by simp [h])
            simp [hik, h2]
        simp [this]
      rw [h1]
      simp only [mul_neg, Finset.sum_neg_distrib, γ]
      ring
    have hres := h w hw hcol
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hres
    simp only [w, d, mul_zero, Finset.sum_const_zero, zero_add, mul_neg,
      Finset.sum_neg_distrib] at hres
    linarith
  · intro h w hw hcol
    let α : J → ℝ := fun j => w (.inr (.inl j))
    let μ : R → ℝ := fun r => w (.inr (.inr r))
    have hdom : ∀ i : ι, ∑ j, α j * A j i ≤ ∑ r, μ r * B r i := by
      intro i
      have hk := hcol (e i)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hk
      simp only [C, Equiv.symm_apply_apply] at hk
      have h1 : ∑ i' : ι, w (.inl i') * (if e i' = e i then (-1 : ℝ) else 0) = -w (.inl i) := by
        simp [e.injective.eq_iff]
      rw [h1] at hk
      simp only [mul_neg, Finset.sum_neg_distrib] at hk
      have hwi : 0 ≤ w (.inl i) := hw (.inl i)
      dsimp only [α, μ]
      linarith
    have hres := h α μ (fun j => hw (.inr (.inl j))) (fun r => hw (.inr (.inr r))) hdom
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [d, mul_zero, Finset.sum_const_zero, zero_add, mul_neg, Finset.sum_neg_distrib]
    dsimp only [α, μ] at hres
    linarith

end Farkas

/-! ### Part 2: Edmonds–Kruskal Step-Function MST Inequality -/

section KruskalMST

/-- The simple graph formed by adding all undirected edges in a list `E`. -/
def graphOfList {α : Type*} : List (α × α) → SimpleGraph α
  | [] => ⊥
  | e :: es => graphOfList es ⊔ SimpleGraph.fromEdgeSet {s(e.1, e.2)}

lemma graphOfList_append {α : Type*} (E₁ E₂ : List (α × α)) :
    graphOfList (E₁ ++ E₂) = graphOfList E₁ ⊔ graphOfList E₂ := by
  induction E₁ with
  | nil => simp [graphOfList]
  | cons e es ih =>
    simp only [List.cons_append, graphOfList, ih]
    ac_rfl

lemma graphOfList_le {α : Type*} {H : SimpleGraph α} {E : List (α × α)}
    (hE : ∀ e ∈ E, H.Adj e.1 e.2) : graphOfList E ≤ H := by
  induction E with
  | nil => exact bot_le
  | cons e es ih =>
    simp only [graphOfList, sup_le_iff]
    refine ⟨ih fun e' he' => hE e' (List.mem_cons_of_mem e he'), ?_⟩
    intro u v huv
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
      Prod.mk.injEq] at huv
    rcases huv with ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact hE e (List.mem_cons_self ..)
    · exact (hE e (List.mem_cons_self ..)).symm

/-- Walk characterization of reachability after adding a single edge `{a, b}` to `H`. -/
lemma reachable_sup_edge_iff {α : Type*} (H : SimpleGraph α) (a b u v : α) :
    (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}).Reachable u v ↔
      H.Reachable u v ∨ (H.Reachable u a ∧ H.Reachable b v) ∨
        (H.Reachable u b ∧ H.Reachable a v) := by
  let H₁ := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hadj w ih =>
      rcases hadj with hH | hE
      · have hxy : H.Reachable x y := SimpleGraph.Adj.reachable hH
        rcases ih with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
        · exact Or.inl (hxy.trans h1)
        · exact Or.inr (Or.inl ⟨hxy.trans h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨hxy.trans h3a, h3b⟩)
      · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq] at hE
        rcases hE with ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
        · rcases ih with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2b⟩)
          · exact Or.inl h3b
        · rcases ih with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inl h2b
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h3b⟩)
  · have hle : H ≤ H₁ := le_sup_left
    have hab : H₁.Reachable a b := by
      by_cases h : a = b
      · subst h; exact SimpleGraph.Reachable.refl _
      · refine SimpleGraph.Adj.reachable (Or.inr ?_)
        simp [SimpleGraph.fromEdgeSet_adj, h]
    rintro (h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩)
    · exact h1.mono hle
    · exact (h2a.mono hle).trans (hab.trans (h2b.mono hle))
    · exact (h3a.mono hle).trans (hab.symm.trans (h3b.mono hle))

/-- If `H` and `H'` have the same reachability relation, they have the same number of components. -/
lemma numComponents_eq_of_reachable_iff {α : Type*} [Fintype α] {H H' : SimpleGraph α}
    (h : ∀ u v, H.Reachable u v ↔ H'.Reachable u v) :
    numComponents H = numComponents H' := by
  classical
  unfold numComponents
  refine Nat.card_congr ?_
  refine Equiv.ofBijective
    (Quot.lift (fun v => H'.connectedComponentMk v)
      (fun u v huv => SimpleGraph.ConnectedComponent.eq.mpr ((h u v).mp huv)))
    ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ u =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ v =>
    exact SimpleGraph.ConnectedComponent.eq.mpr
      ((h u v).mpr (SimpleGraph.ConnectedComponent.eq.mp heq))
  · intro c'
    induction c' using SimpleGraph.ConnectedComponent.ind with | _ v =>
    exact ⟨H.connectedComponentMk v, rfl⟩

/-- Adding an edge between vertices already in the same component does not change `numComponents`. -/
lemma numComponents_sup_edge_of_reachable {α : Type*} [Fintype α] (H : SimpleGraph α)
    {a b : α} (hab : H.Reachable a b) :
    numComponents (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) = numComponents H := by
  refine numComponents_eq_of_reachable_iff fun u v => ?_
  rw [reachable_sup_edge_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h
    · exact h1.trans (hab.trans h2)
    · exact h1.trans (hab.symm.trans h2)
  · exact Or.inl

/-- A connected graph has exactly 1 connected component. -/
lemma numComponents_eq_one_of_connected {α : Type*} [Fintype α] {H : SimpleGraph α}
    (hconn : H.Connected) : numComponents H = 1 := by
  unfold numComponents
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun c₁ c₂ => ?_⟩, ⟨H.connectedComponentMk (Classical.choice hconn.nonempty)⟩⟩
  induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ u =>
  induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ v =>
  exact SimpleGraph.ConnectedComponent.eq.mpr (hconn u v)

/-- Adding an edge between vertices in distinct components decreases `numComponents` by exactly 1. -/
lemma numComponents_sup_edge_of_not_reachable {α : Type*} [Fintype α] (H : SimpleGraph α)
    {a b : α} (hab : ¬ H.Reachable a b) :
    numComponents (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) + 1 = numComponents H := by
  classical
  let H₁ := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Fintype H₁.ConnectedComponent := Fintype.ofFinite _
  let ca : H.ConnectedComponent := H.connectedComponentMk a
  let cb : H.ConnectedComponent := H.connectedComponentMk b
  have hcab : ca ≠ cb := fun h => hab (SimpleGraph.ConnectedComponent.eq.mp h)
  let f : H.ConnectedComponent → H₁.ConnectedComponent :=
    Quot.lift (fun v => H₁.connectedComponentMk v)
      (fun u v huv => SimpleGraph.ConnectedComponent.eq.mpr (huv.mono le_sup_left))
  have hf_eq : ∀ c₁ c₂ : H.ConnectedComponent,
      f c₁ = f c₂ ↔ c₁ = c₂ ∨ (c₁ = ca ∧ c₂ = cb) ∨ (c₁ = cb ∧ c₂ = ca) := by
    intro c₁ c₂
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ u =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ v =>
    change H₁.connectedComponentMk u = H₁.connectedComponentMk v ↔ _
    rw [SimpleGraph.ConnectedComponent.eq, reachable_sup_edge_iff]
    simp only [ca, cb, SimpleGraph.ConnectedComponent.eq]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
  have hcard : (Finset.univ.erase cb).card = (Finset.univ : Finset H₁.ConnectedComponent).card := by
    refine Finset.card_bij (fun c _ => f c) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc₁ hc₂
      rcases (hf_eq c₁ c₂).mp heq with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h
      · exact (hc₂ h2).elim
      · exact (hc₁ h1).elim
    · intro c' _
      induction c' using SimpleGraph.ConnectedComponent.ind with | _ v =>
      by_cases hv : H.connectedComponentMk v = cb
      · refine ⟨ca, ?_, ?_⟩
        · simp [hcab]
        · exact ((hf_eq ca cb).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans (by rw [← hv]; rfl)
      · exact ⟨H.connectedComponentMk v, by simp [hv], rfl⟩
  rw [Finset.card_univ] at hcard
  have herase : (Finset.univ.erase cb).card + 1 = Fintype.card H.ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ cb), Finset.card_univ]
    have hpos : 0 < Fintype.card H.ConnectedComponent := Fintype.card_pos_iff.mpr ⟨cb⟩
    omega
  unfold numComponents
  change Nat.card H₁.ConnectedComponent + 1 = Nat.card H.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- Adding a single edge reduces `numComponents` by at most 1. -/
lemma numComponents_le_sup_edge_add_one {α : Type*} [Fintype α] (H : SimpleGraph α) (a b : α) :
    numComponents H ≤ numComponents (H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}) + 1 := by
  by_cases hab : H.Reachable a b
  · rw [numComponents_sup_edge_of_reachable H hab]; omega
  · rw [numComponents_sup_edge_of_not_reachable H hab]

/-- Monotonicity of `numComponents`: adding edges cannot increase the number of components. -/
lemma numComponents_anti {α : Type*} [Fintype α] {H H' : SimpleGraph α} (hle : H ≤ H') :
    numComponents H' ≤ numComponents H := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  unfold numComponents
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : H.ConnectedComponent → H'.ConnectedComponent :=
    Quot.lift (fun v => H'.connectedComponentMk v)
      (fun u v huv => SimpleGraph.ConnectedComponent.eq.mpr (huv.mono hle))
  have hsurj : Function.Surjective f := by
    intro c'
    induction c' using SimpleGraph.ConnectedComponent.ind with | _ v =>
    exact ⟨H.connectedComponentMk v, rfl⟩
  exact Fintype.card_le_of_surjective f hsurj

/-- Given `H ≤ H'`, there exists a list of `numComponents H - numComponents H'` edges of `H'`
whose addition to `H` yields the exact same reachability relation as `H'`. -/
lemma exists_bridging_edges {α : Type*} [Fintype α] :
    ∀ (k : ℕ) {H H' : SimpleGraph α}, H ≤ H' → numComponents H = k →
      ∃ E : List (α × α),
        E.length + numComponents H' = numComponents H ∧
        (∀ e ∈ E, H'.Adj e.1 e.2) ∧
        (∀ u v, (H ⊔ graphOfList E).Reachable u v ↔ H'.Reachable u v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro H H' hle hk
    classical
    by_cases hall : ∀ u v, H'.Adj u v → H.Reachable u v
    · have hreach : ∀ u v, H.Reachable u v ↔ H'.Reachable u v := by
        intro u v
        constructor
        · exact fun h => h.mono hle
        · rintro ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hadj _ ihw => exact (hall _ _ hadj).trans ihw
      refine ⟨[], ?_, by simp, ?_⟩
      · simp [numComponents_eq_of_reachable_iff hreach]
      · simpa [graphOfList] using hreach
    · push Not at hall
      obtain ⟨a, b, hadj, hnot⟩ := hall
      let H₁ := H ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
      have hle₁ : H₁ ≤ H' := by
        refine sup_le hle ?_
        intro u v huv
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq] at huv
        rcases huv with ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
        · exact hadj
        · exact hadj.symm
      have hdrop : numComponents H₁ + 1 = numComponents H :=
        numComponents_sup_edge_of_not_reachable H hnot
      have hlt : numComponents H₁ < k := by omega
      obtain ⟨E', hlen', hE', hreach'⟩ := ih (numComponents H₁) hlt hle₁ rfl
      refine ⟨(a, b) :: E', ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hadj
        · exact hE' e he'
      · intro u v
        have hgraph : H ⊔ graphOfList ((a, b) :: E') = H₁ ⊔ graphOfList E' := by
          simp only [graphOfList, H₁]
          ac_rfl
        rw [hgraph]
        exact hreach' u v

/-- A graph formed by `E.length` edges on `α` satisfies `|α| ≤ numComponents + E.length`. -/
lemma card_le_numComponents_add_length {α : Type*} [Fintype α] (E : List (α × α)) :
    Fintype.card α ≤ numComponents (graphOfList E) + E.length := by
  induction E with
  | nil =>
    simp only [graphOfList, List.length_nil, add_zero]
    have hbot : numComponents (⊥ : SimpleGraph α) = Fintype.card α := by
      classical
      unfold numComponents
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      refine Equiv.ofBijective (fun c : (⊥ : SimpleGraph α).ConnectedComponent =>
        Quot.lift id (fun u v (huv : (⊥ : SimpleGraph α).Reachable u v) => by
          obtain ⟨w⟩ := huv
          cases w with
          | nil => rfl
          | cons hadj _ => exact False.elim hadj) c) ⟨?_, ?_⟩
      · intro c₁ c₂ heq
        induction c₁ using SimpleGraph.ConnectedComponent.ind with | _ u =>
        induction c₂ using SimpleGraph.ConnectedComponent.ind with | _ v =>
        change u = v at heq
        subst heq; rfl
      · intro v
        exact ⟨(⊥ : SimpleGraph α).connectedComponentMk v, rfl⟩
    omega
  | cons e es ih =>
    simp only [graphOfList, List.length_cons]
    have hstep := numComponents_le_sup_edge_add_one (graphOfList es) e.1 e.2
    omega

/-- Any edge list forming a connected graph on `Fin N` has at least `π.parts.card - 1` edges
crossing every partition `π` of `Fin N`. -/
lemma parts_sub_one_le_crossing_length {N : ℕ} (hN : 1 ≤ N)
    (E : List (Fin N × Fin N)) (hconn : (graphOfList E).Connected)
    (π : Finpartition (Finset.univ : Finset (Fin N))) :
    π.parts.card ≤ (E.filter (fun e => decide (π.part e.1 ≠ π.part e.2))).length + 1 := by
  classical
  let E_cross := E.filter (fun e => decide (π.part e.1 ≠ π.part e.2))
  let toPart : Fin N → π.parts := fun a => ⟨π.part a, π.part_mem.mpr (Finset.mem_univ a)⟩
  let E' : List (π.parts × π.parts) := E_cross.map (fun e => (toPart e.1, toPart e.2))
  have hconn' : (graphOfList E').Connected := by
    have hne : Nonempty π.parts := by
      have ha : Fin N := ⟨0, by omega⟩
      exact ⟨toPart ha⟩
    refine SimpleGraph.Connected.mk fun p₁ p₂ => ?_
    obtain ⟨a₁, ha₁⟩ := π.nonempty_of_mem_parts p₁.2
    obtain ⟨a₂, ha₂⟩ := π.nonempty_of_mem_parts p₂.2
    have hp₁ : toPart a₁ = p₁ := Subtype.ext (π.part_eq_of_mem p₁.2 ha₁)
    have hp₂ : toPart a₂ = p₂ := Subtype.ext (π.part_eq_of_mem p₂.2 ha₂)
    rw [← hp₁, ← hp₂]
    clear ha₁ ha₂ hp₁ hp₂ p₁ p₂
    obtain ⟨w⟩ := hconn a₁ a₂
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hadj w ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases hxy : toPart x = toPart y
      · rw [hxy]
      · refine SimpleGraph.Adj.reachable ?_
        have hex : ∃ e ∈ E, (e.1 = x ∧ e.2 = y) ∨ (e.1 = y ∧ e.2 = x) := by
          clear ih w hconn
          induction E with
          | nil => exact False.elim hadj
          | cons e es ihe =>
            simp only [graphOfList] at hadj
            rcases hadj with hes | he
            · obtain ⟨e', he', hxy'⟩ := ihe hes
              exact ⟨e', List.mem_cons_of_mem e he', hxy'⟩
            · simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq,
                Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
              rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨e, List.mem_cons_self .., Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨e, List.mem_cons_self .., Or.inr ⟨rfl, rfl⟩⟩
        obtain ⟨e, heE, hxy_e⟩ := hex
        have hpart_ne : π.part e.1 ≠ π.part e.2 := by
          rcases hxy_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · intro heq; exact hxy (Subtype.ext heq)
          · intro heq; exact hxy (Subtype.ext heq.symm)
        have he_cross : e ∈ E_cross :=
          List.mem_filter.mpr ⟨heE, decide_eq_true hpart_ne⟩
        have he'_mem : (toPart e.1, toPart e.2) ∈ E' :=
          List.mem_map.mpr ⟨e, he_cross, rfl⟩
        have hmem_adj : ∀ {L : List (π.parts × π.parts)} {p q : π.parts},
            p ≠ q → ((p, q) ∈ L ∨ (q, p) ∈ L) → (graphOfList L).Adj p q := by
          intro L p q hpq hmem
          induction L with
          | nil => simp at hmem
          | cons f fs ihf =>
            simp only [graphOfList]
            rcases hmem with h1 | h2
            · rcases List.mem_cons.mp h1 with hfeq | hfs
              · right; rw [← hfeq]; simp [SimpleGraph.fromEdgeSet_adj, hpq]
              · exact Or.inl (ihf (Or.inl hfs))
            · rcases List.mem_cons.mp h2 with hfeq | hfs
              · right; rw [← hfeq]; simp [SimpleGraph.fromEdgeSet_adj, hpq]
              · exact Or.inl (ihf (Or.inr hfs))
        refine hmem_adj hxy ?_
        rcases hxy_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl he'_mem
        · exact Or.inr he'_mem
  have hnc : numComponents (graphOfList E') = 1 :=
    numComponents_eq_one_of_connected hconn'
  have hcard := card_le_numComponents_add_length E'
  rw [hnc, Fintype.card_coe, List.length_map] at hcard
  simpa [E_cross, add_comm] using hcard

/-- Threshold graph `H_le d r`: vertices `a ≠ b` are adjacent iff `d a b ≤ r`. -/
def thresholdGraphLe {N : ℕ} (d : Fin N → Fin N → ℝ)
    (hsym : ∀ a b, d a b = d b a) (r : ℝ) : SimpleGraph (Fin N) where
  Adj a b := a ≠ b ∧ d a b ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Exact Abel summation for a sequence `a : Fin (M + 1) → ℝ` with `a last = 0` and `t 0 = 0`. -/
lemma abel_summation {M : ℕ} (t a : Fin (M + 1) → ℝ)
    (ht0 : t 0 = 0) (haM : a (Fin.last M) = 0) :
    ∑ j : Fin M, (a j.castSucc - a j.succ) * t j.succ =
      ∑ j : Fin M, a j.castSucc * (t j.succ - t j.castSucc) := by
  have h1 : ∑ j : Fin M, (a j.castSucc - a j.succ) * t j.succ =
      (∑ j : Fin M, a j.castSucc * t j.succ) - ∑ j : Fin M, a j.succ * t j.succ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j : Fin M, a j.castSucc * (t j.succ - t j.castSucc) =
      (∑ j : Fin M, a j.castSucc * t j.succ) - ∑ j : Fin M, a j.castSucc * t j.castSucc := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  congr 1
  have hleft : ∑ j : Fin M, a j.succ * t j.succ = ∑ k : Fin (M + 1), a k * t k := by
    rw [Fin.sum_univ_succ, ht0, mul_zero, zero_add]
  have hright : ∑ j : Fin M, a j.castSucc * t j.castSucc = ∑ k : Fin (M + 1), a k * t k := by
    rw [Fin.sum_univ_castSucc, haM, zero_mul, add_zero]
  rw [hleft, hright]

/-- **Edmonds–Kruskal Step-Function MST Inequality (measure-free, pure finite algebra).**
Given symmetric nonnegative weights `d` on `Fin N` (`1 ≤ N`), nonnegative partition weights `α`
with `∑_{π crossing (a, b)} α π ≤ d a b`, and a grid `0 = t 0 ≤ t 1 ≤ ... ≤ t M` covering all
`d a b / 2`, we have:
`∑ π, α π * (π.parts.card - 1) ≤ ∑ j : Fin M, 2 * (t j.succ - t j.castSucc) * (c(t j) - 1)`,
where `c(t j)` is the number of connected components of `{a ≠ b | d a b ≤ 2 * t j}`. -/
theorem kruskal_mst_ineq {N M : ℕ} (hN : 1 ≤ N)
    (d : Fin N → Fin N → ℝ)
    (hd_sym : ∀ a b, d a b = d b a)
    (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (α : Finpartition (Finset.univ : Finset (Fin N)) → ℝ)
    (hα_nonneg : ∀ π, 0 ≤ α π)
    (hα_dom : ∀ a b : Fin N,
      ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
        π.part a ≠ π.part b), α π ≤ d a b)
    (t : Fin (M + 1) → ℝ)
    (ht0 : t 0 = 0)
    (ht_mono : Monotone t)
    (ht_top : ∀ a b : Fin N, d a b ≤ 2 * t (Fin.last M)) :
    ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * ((π.parts.card : ℝ) - 1) ≤
      ∑ j : Fin M,
        2 * (t j.succ - t j.castSucc) *
          ((numComponents (thresholdGraphLe d hd_sym (2 * t j.castSucc)) : ℝ) - 1) := by
  classical
  let G_step : Fin (M + 1) → SimpleGraph (Fin N) :=
    fun k => thresholdGraphLe d hd_sym (2 * t k)
  have hG_mono : ∀ j : Fin M, G_step j.castSucc ≤ G_step j.succ := by
    intro j a b hab
    exact ⟨hab.1, hab.2.trans (by linarith [ht_mono (Fin.castSucc_le_succ j)])⟩
  have hstep0 := exists_bridging_edges (numComponents (⊥ : SimpleGraph (Fin N)))
    (bot_le : (⊥ : SimpleGraph (Fin N)) ≤ G_step 0) rfl
  obtain ⟨E0, _, hE0_adj, hE0_reach⟩ := hstep0
  have hstep : ∀ j : Fin M, ∃ Ej : List (Fin N × Fin N),
      Ej.length + numComponents (G_step j.succ) = numComponents (G_step j.castSucc) ∧
      (∀ e ∈ Ej, (G_step j.succ).Adj e.1 e.2) ∧
      (∀ u v, (G_step j.castSucc ⊔ graphOfList Ej).Reachable u v ↔ (G_step j.succ).Reachable u v) :=
    fun j => exists_bridging_edges (numComponents (G_step j.castSucc)) (hG_mono j) rfl
  choose E_step hE_len hE_adj hE_reach using hstep
  let pref : Fin (M + 1) → List (Fin N × Fin N) :=
    Fin.induction E0 (fun j acc => acc ++ E_step j)
  have hpref_reach : ∀ k : Fin (M + 1), ∀ u v : Fin N,
      (graphOfList (pref k)).Reachable u v ↔ (G_step k).Reachable u v := by
    intro k
    refine Fin.induction ?_ ?_ k
    · intro u v
      simpa [pref] using hE0_reach u v
    · intro j ih u v
      change (graphOfList (pref j.castSucc ++ E_step j)).Reachable u v ↔ _
      rw [graphOfList_append]
      have hsup_eq : ∀ {A B C : SimpleGraph (Fin N)},
          (∀ x y, A.Reachable x y ↔ B.Reachable x y) →
          ∀ x y, (A ⊔ C).Reachable x y ↔ (B ⊔ C).Reachable x y := by
        intro A B C hAB
        have hdir : ∀ {X Y Z : SimpleGraph (Fin N)},
            (∀ x y, X.Reachable x y → Y.Reachable x y) →
            ∀ x y, (X ⊔ Z).Reachable x y → (Y ⊔ Z).Reachable x y := by
          intro X Y Z hXY x y ⟨w⟩
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons hadj _ ihw =>
            rcases hadj with hX | hZ
            · exact ((hXY _ _ hX.reachable).mono le_sup_left).trans ihw
            · exact ((hZ.reachable).mono le_sup_right).trans ihw
        exact fun x y => ⟨hdir (fun a b h => (hAB a b).mp h) x y,
          hdir (fun a b h => (hAB a b).mpr h) x y⟩
      rw [hsup_eq ih u v]
      exact hE_reach j u v
  let E_all : List (Fin N × Fin N) := pref (Fin.last M)
  have hG_top_conn : (G_step (Fin.last M)).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hab, ht_top a b⟩
  have hE_all_conn : (graphOfList E_all).Connected := by
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun a b => (hpref_reach (Fin.last M) a b).mpr (hG_top_conn a b)
  let listWeight : List (Fin N × Fin N) → ℝ := fun L => (L.map (fun e => d e.1 e.2)).sum
  have hbound_Eall :
      ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * ((π.parts.card : ℝ) - 1) ≤
        listWeight E_all := by
    calc ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * ((π.parts.card : ℝ) - 1)
        ≤ ∑ π : Finpartition (Finset.univ : Finset (Fin N)),
            α π * ((E_all.filter (fun e => decide (π.part e.1 ≠ π.part e.2))).length : ℝ) := by
          refine Finset.sum_le_sum fun π _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg π)
          have hnat := parts_sub_one_le_crossing_length hN E_all hE_all_conn π
          have hreal : (π.parts.card : ℝ) ≤
              ((E_all.filter (fun e => decide (π.part e.1 ≠ π.part e.2))).length : ℝ) + 1 := by
            exact_mod_cast hnat
          linarith
      _ = (E_all.map (fun e =>
            ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
              π.part e.1 ≠ π.part e.2), α π)).sum := by
          have hswap : ∀ L : List (Fin N × Fin N),
              ∑ π : Finpartition (Finset.univ : Finset (Fin N)),
                α π * ((L.filter (fun e => decide (π.part e.1 ≠ π.part e.2))).length : ℝ) =
              (L.map (fun e =>
                ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
                  π.part e.1 ≠ π.part e.2), α π)).sum := by
            intro L
            induction L with
            | nil => simp
            | cons e es ihL =>
              simp only [List.map_cons, List.sum_cons, ← ihL]
              have hfilter : ∀ π : Finpartition (Finset.univ : Finset (Fin N)),
                  (((e :: es).filter (fun e' => decide (π.part e'.1 ≠ π.part e'.2))).length : ℝ) =
                  (if π.part e.1 ≠ π.part e.2 then (1 : ℝ) else 0) +
                    ((es.filter (fun e' => decide (π.part e'.1 ≠ π.part e'.2))).length : ℝ) := by
                intro π
                by_cases hne : π.part e.1 ≠ π.part e.2
                · simp [hne]; ring
                · simp [hne]
              simp_rw [hfilter, mul_add, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun π _ => ?_
              split_ifs <;> ring
          exact hswap E_all
      _ ≤ listWeight E_all := by
          dsimp only [listWeight]
          have hlist_le : ∀ L : List (Fin N × Fin N),
              (L.map (fun e =>
                ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
                  π.part e.1 ≠ π.part e.2), α π)).sum ≤
              (L.map (fun e => d e.1 e.2)).sum := by
            intro L
            induction L with
            | nil => simp
            | cons e es ihL =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hα_dom e.1 e.2) ihL
          exact hlist_le E_all
  -- Step B: bound `listWeight E_all` by `∑ j : Fin M, (c j - c (j+1)) * (2 * t (j+1))`
  have hweight_pref : ∀ k : Fin (M + 1),
      listWeight (pref k) ≤
        ∑ j : Fin M, if j.castSucc < k then
          ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
            (2 * t j.succ)
        else 0 := by
    intro k
    refine Fin.induction ?_ ?_ k
    · -- k = 0: `listWeight E0 = 0`
      have hE0_zero : listWeight E0 = 0 := by
        dsimp only [listWeight]
        have hzero : ∀ e ∈ E0, d e.1 e.2 = 0 := by
          intro e he
          have hadj := hE0_adj e he
          have hle0 : d e.1 e.2 ≤ 0 := by
            have := hadj.2
            rw [ht0, mul_zero] at this
            exact this
          linarith [hd_nonneg e.1 e.2]
        have : E0.map (fun e => d e.1 e.2) = E0.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun e he => hzero e he
        rw [this, List.sum_eq_zero (by simp)]
      simp [pref, hE0_zero]
    · intro j ih
      change listWeight (pref j.castSucc ++ E_step j) ≤ _
      have happ : listWeight (pref j.castSucc ++ E_step j) =
          listWeight (pref j.castSucc) + listWeight (E_step j) := by
        simp [listWeight]
      rw [happ]
      have hEj_le : listWeight (E_step j) ≤
          ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
            (2 * t j.succ) := by
        have h1 : listWeight (E_step j) ≤ ((E_step j).length : ℝ) * (2 * t j.succ) := by
          dsimp only [listWeight]
          have : ∀ L : List (Fin N × Fin N), (∀ e ∈ L, d e.1 e.2 ≤ 2 * t j.succ) →
              (L.map (fun e => d e.1 e.2)).sum ≤ (L.length : ℝ) * (2 * t j.succ) := by
            intro L hL
            induction L with
            | nil => simp
            | cons e es ihL =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              have he := hL e (List.mem_cons_self ..)
              have hes := ihL fun e' he' => hL e' (List.mem_cons_of_mem e he')
              linarith
          exact this (E_step j) (fun e he => (hE_adj j e he).2)
        have hlen_real : ((E_step j).length : ℝ) =
            (numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ) := by
          have hnat := hE_len j
          have hcast : ((E_step j).length : ℝ) + (numComponents (G_step j.succ) : ℝ) =
              (numComponents (G_step j.castSucc) : ℝ) := by exact_mod_cast hnat
          linarith
        rw [hlen_real] at h1
        exact h1
      have hsum_step :
          (∑ i : Fin M, if i.castSucc < j.succ then
            ((numComponents (G_step i.castSucc) : ℝ) - (numComponents (G_step i.succ) : ℝ)) *
              (2 * t i.succ) else 0) =
          (∑ i : Fin M, if i.castSucc < j.castSucc then
            ((numComponents (G_step i.castSucc) : ℝ) - (numComponents (G_step i.succ) : ℝ)) *
              (2 * t i.succ) else 0) +
          ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
            (2 * t j.succ) := by
        have hdiff : ∀ i : Fin M,
            (if i.castSucc < j.succ then
              ((numComponents (G_step i.castSucc) : ℝ) - (numComponents (G_step i.succ) : ℝ)) *
                (2 * t i.succ) else 0) =
            (if i.castSucc < j.castSucc then
              ((numComponents (G_step i.castSucc) : ℝ) - (numComponents (G_step i.succ) : ℝ)) *
                (2 * t i.succ) else 0) +
            (if i = j then
              ((numComponents (G_step i.castSucc) : ℝ) - (numComponents (G_step i.succ) : ℝ)) *
                (2 * t i.succ) else 0) := by
          intro i
          by_cases hij : i = j
          · subst hij
            have h1 : i.castSucc < i.succ := Fin.castSucc_lt_succ
            simp [h1]
          · have hequiv : i.castSucc < j.succ ↔ i.castSucc < j.castSucc := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
              have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
              omega
            simp [hij, hequiv]
        simp_rw [hdiff, Finset.sum_add_distrib]
        simp
      rw [hsum_step]
      linarith
  have hweight_all : listWeight E_all ≤
      ∑ j : Fin M,
        ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
          (2 * t j.succ) := by
    have hlast := hweight_pref (Fin.last M)
    have hlt_all : ∀ j : Fin M, j.castSucc < Fin.last M := Fin.castSucc_lt_last
    simpa [E_all, hlt_all] using hlast
  -- Step C: Abel summation!
  have hnc_top : numComponents (G_step (Fin.last M)) = 1 :=
    numComponents_eq_one_of_connected hG_top_conn
  have habel := abel_summation t (fun k => (numComponents (G_step k) : ℝ) - 1) ht0
    (by simp [hnc_top])
  have hrewrite :
      ∑ j : Fin M,
        ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
          (2 * t j.succ) =
      ∑ j : Fin M,
        2 * (t j.succ - t j.castSucc) * ((numComponents (G_step j.castSucc) : ℝ) - 1) := by
    calc ∑ j : Fin M,
          ((numComponents (G_step j.castSucc) : ℝ) - (numComponents (G_step j.succ) : ℝ)) *
            (2 * t j.succ)
        = 2 * ∑ j : Fin M,
            (((numComponents (G_step j.castSucc) : ℝ) - 1) -
              ((numComponents (G_step j.succ) : ℝ) - 1)) * t j.succ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * ∑ j : Fin M,
            ((numComponents (G_step j.castSucc) : ℝ) - 1) * (t j.succ - t j.castSucc) := by
          rw [habel]
      _ = ∑ j : Fin M,
            2 * (t j.succ - t j.castSucc) * ((numComponents (G_step j.castSucc) : ℝ) - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  linarith

end KruskalMST

/-! ### Part 3: Kruskal Open Ball-Growing & Universal Fractional Core-Tree Packing -/

section CoreTreePacking

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A simple core-to-core path in `G`: endpoints lie in distinct cores `P startCore` and
`P endCore`, and all internal vertices lie outside `C = ⋃ i, P i`. -/
structure FracCorePath (G : SimpleGraph V) {N : ℕ} (P : Fin N → Finset V) where
  startCore : Fin N
  endCore : Fin N
  cores_ne : startCore ≠ endCore
  startVert : V
  endVert : V
  startVert_mem : startVert ∈ P startCore
  endVert_mem : endVert ∈ P endCore
  path : G.Path startVert endVert
  interior_disjoint : ∀ v ∈ path.1.support, v ∈ Finset.univ.biUnion P →
    v = startVert ∨ v = endVert

/-- The finite set of vertices visited by a `FracCorePath`. -/
def FracCorePath.verts {G : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
    (p : FracCorePath G P) : Finset V :=
  p.path.1.support.toFinset

omit [Fintype V] in
lemma FracCorePath.mem_verts_iff {G : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
    (p : FracCorePath G P) (v : V) :
    v ∈ p.verts ↔ v ∈ p.path.1.support := by
  simp [FracCorePath.verts]

noncomputable instance FracCorePath.instFintype (G : SimpleGraph V) {N : ℕ} (P : Fin N → Finset V) :
    Fintype (FracCorePath G P) := by
  classical
  let f : FracCorePath G P → Σ (_ : Fin N) (_ : Fin N) (u : V) (v : V), G.Path u v :=
    fun p => ⟨p.startCore, p.endCore, p.startVert, p.endVert, p.path⟩
  have hf : Function.Injective f := by
    rintro ⟨a₁, b₁, _, u₁, v₁, _, _, p₁, _⟩ ⟨a₂, b₂, _, u₂, v₂, _, _, p₂, _⟩ h
    cases h
    rfl
  have : Finite (FracCorePath G P) := Finite.of_injective f hf
  exact Fintype.ofFinite _

/-- Every `τ`-tough graph with `τ > 0` on a nonempty vertex set is connected. -/
lemma connected_of_isTough {G : SimpleGraph V} {τ : ℝ} (hτ : IsTough G τ)
    (hτpos : 0 < τ) (hne : Nonempty V) : G.Connected := by
  classical
  by_contra hnc
  have hex : ∃ u v : V, ¬ G.Reachable u v := by
    by_contra hall
    push Not at hall
    exact hnc (SimpleGraph.Connected.mk hall)
  obtain ⟨u, v, huv⟩ := hex
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hcu_ne : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
    fun h => huv (SimpleGraph.ConnectedComponent.eq.mp h)
  have hcardG : 2 ≤ numComponents G := by
    unfold numComponents
    rw [Nat.card_eq_fintype_card]
    have hsub : ({G.connectedComponentMk u, G.connectedComponentMk v} :
        Finset G.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ({G.connectedComponentMk u, G.connectedComponentMk v} :
        Finset G.ConnectedComponent).card = 2 := Finset.card_pair hcu_ne
    calc 2 = ({G.connectedComponentMk u, G.connectedComponentMk v} :
            Finset G.ConnectedComponent).card := h2.symm
      _ ≤ (Finset.univ : Finset G.ConnectedComponent).card := Finset.card_le_card hsub
      _ = Fintype.card G.ConnectedComponent := Finset.card_univ
  let iso : deleteVerts G (∅ : Finset V) ≃g G :=
    { toEquiv := Equiv.subtypeUnivEquiv (fun _ => Finset.notMem_empty _)
      map_rel_iff' := fun {_ _} => Iff.rfl }
  have hc : numComponents (deleteVerts G (∅ : Finset V)) = numComponents G := by
    unfold numComponents
    exact Nat.card_congr iso.connectedComponentEquiv
  have h2 : 2 ≤ numComponents (deleteVerts G (∅ : Finset V)) := by omega
  have hineq := hτ ∅ h2
  simp only [Finset.card_empty, Nat.cast_zero] at hineq
  have h2r : (2 : ℝ) ≤ (numComponents (deleteVerts G (∅ : Finset V)) : ℝ) := by exact_mod_cast h2
  nlinarith

/-! #### Vertex-Weighted Walk Distances -/

/-- Total vertex weight along a walk (counting multiplicities along `support`). -/
def walkWeight {G : SimpleGraph V} (w : V → ℝ) {x y : V} (p : G.Walk x y) : ℝ :=
  (p.support.map w).sum

omit [Fintype V] [DecidableEq V] in
lemma walkWeight_nil {G : SimpleGraph V} (w : V → ℝ) (x : V) :
    walkWeight w (SimpleGraph.Walk.nil : G.Walk x x) = w x := by
  simp [walkWeight]

omit [Fintype V] [DecidableEq V] in
lemma walkWeight_cons {G : SimpleGraph V} (w : V → ℝ) {x y z : V}
    (h : G.Adj x y) (p : G.Walk y z) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w x + walkWeight w p := by
  simp [walkWeight]

omit [Fintype V] [DecidableEq V] in
lemma walkWeight_append {G : SimpleGraph V} (w : V → ℝ) {x y z : V}
    (p : G.Walk x y) (q : G.Walk y z) :
    walkWeight w (p.append q) + w y = walkWeight w p + walkWeight w q := by
  induction p with
  | nil =>
    simp [walkWeight]
    ring
  | cons hadj p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkWeight_cons]
    linarith [ih q]

omit [Fintype V] [DecidableEq V] in
lemma walkWeight_reverse {G : SimpleGraph V} (w : V → ℝ) {x y : V} (p : G.Walk x y) :
    walkWeight w p.reverse = walkWeight w p := by
  simp [walkWeight, SimpleGraph.Walk.support_reverse, List.map_reverse, List.sum_reverse]

omit [Fintype V] [DecidableEq V] in
lemma mem_support_le_walkWeight {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) {x y z : V} (p : G.Walk x y) (hz : z ∈ p.support) :
    w z ≤ walkWeight w p := by
  dsimp only [walkWeight]
  have hlist : ∀ l : List V, z ∈ l → w z ≤ (l.map w).sum := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have hnonneg_sum : 0 ≤ (as.map w).sum :=
        List.sum_nonneg fun r hr => by
          rcases List.mem_map.mp hr with ⟨b, _, rfl⟩
          exact hw b
      rcases List.mem_cons.mp hl with rfl | hmem
      · linarith
      · linarith [hw a, ih hmem]
  exact hlist p.support hz

omit [Fintype V] [DecidableEq V] in
lemma sublist_sum_map_le {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) {l₁ l₂ : List V}
    (hsub : List.Sublist l₁ l₂) : (l₁.map w).sum ≤ (l₂.map w).sum := by
  induction hsub with
  | slnil => simp
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [hw a]
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

omit [Fintype V] in
lemma walkWeight_toPath_le {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {x y : V} (p : G.Walk x y) :
    walkWeight w p.toPath.1 ≤ walkWeight w p :=
  sublist_sum_map_le hw p.support_bypass_sublist_support

omit [Fintype V] in
lemma walkWeight_eq_sum_toFinset {G : SimpleGraph V} (w : V → ℝ) {x y : V}
    {p : G.Walk x y} (hp : p.IsPath) :
    walkWeight w p = ∑ z ∈ p.support.toFinset, w z := by
  dsimp only [walkWeight]
  have hnodup : p.support.Nodup := hp.support_nodup
  rw [← List.sum_toFinset w hnodup]

/-- Minimum vertex-weighted distance between two vertices in a connected finite graph. -/
noncomputable def wdist (G : SimpleGraph V) (hconn : G.Connected)
    (w : V → ℝ) (x y : V) : ℝ :=
  letI := Classical.decRel G.Adj
  (Finset.univ : Finset (G.Path x y)).inf'
    (by
      obtain ⟨p⟩ := hconn x y
      exact ⟨p.toPath, Finset.mem_univ _⟩)
    (fun p => walkWeight w p.1)

lemma wdist_le_walkWeight {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) {x y : V} (p : G.Walk x y) :
    wdist G hconn w x y ≤ walkWeight w p := by
  classical
  have h1 : wdist G hconn w x y ≤ walkWeight w p.toPath.1 := by
    unfold wdist
    exact Finset.inf'_le (f := fun q : G.Path x y => walkWeight w q.1) (Finset.mem_univ p.toPath)
  exact h1.trans (walkWeight_toPath_le hw p)

lemma exists_path_wdist {G : SimpleGraph V} (hconn : G.Connected)
    (w : V → ℝ) (x y : V) :
    ∃ p : G.Path x y, walkWeight w p.1 = wdist G hconn w x y := by
  classical
  unfold wdist
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (G.Path x y)))
    (by obtain ⟨q⟩ := hconn x y; exact ⟨q.toPath, Finset.mem_univ _⟩)
    (fun q => walkWeight w q.1)
  exact ⟨p, hp.symm⟩

lemma le_wdist_right {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (x y : V) :
    w y ≤ wdist G hconn w x y := by
  obtain ⟨p, hp⟩ := exists_path_wdist hconn w x y
  rw [← hp]
  exact mem_support_le_walkWeight hw p.1 p.1.end_mem_support

lemma wdist_self {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (x : V) :
    wdist G hconn w x x = w x := by
  apply le_antisymm
  · have h := wdist_le_walkWeight hconn hw (SimpleGraph.Walk.nil : G.Walk x x)
    rwa [walkWeight_nil] at h
  · exact le_wdist_right hconn hw x x

lemma wdist_symm {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (x y : V) :
    wdist G hconn w x y = wdist G hconn w y x := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_path_wdist hconn w y x
    have h := wdist_le_walkWeight hconn hw p.1.reverse
    rw [walkWeight_reverse, hp] at h
    exact h
  · obtain ⟨p, hp⟩ := exists_path_wdist hconn w x y
    have h := wdist_le_walkWeight hconn hw p.1.reverse
    rw [walkWeight_reverse, hp] at h
    exact h

lemma wdist_triangle {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) (x y z : V) :
    wdist G hconn w x z ≤ wdist G hconn w x y + wdist G hconn w y z - w y := by
  obtain ⟨p₁, hp₁⟩ := exists_path_wdist hconn w x y
  obtain ⟨p₂, hp₂⟩ := exists_path_wdist hconn w y z
  have h := wdist_le_walkWeight hconn hw (p₁.1.append p₂.1)
  have happ := walkWeight_append w p₁.1 p₂.1
  linarith

lemma wdist_adj_le {G : SimpleGraph V} (hconn : G.Connected)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) {x y z : V} (hyz : G.Adj y z) :
    wdist G hconn w x z ≤ wdist G hconn w x y + w z := by
  have htri := wdist_triangle hconn hw x y z
  have hstep : wdist G hconn w y z ≤ w y + w z := by
    have h := wdist_le_walkWeight hconn hw (SimpleGraph.Walk.cons hyz SimpleGraph.Walk.nil)
    rwa [walkWeight_cons, walkWeight_nil] at h
  linarith

/-- Strict threshold graph `H_lt d r`: vertices `a ≠ b` are adjacent iff `d a b < r`. -/
def thresholdGraphLt {N : ℕ} (d : Fin N → Fin N → ℝ)
    (hsym : ∀ a b, d a b = d b a) (r : ℝ) : SimpleGraph (Fin N) where
  Adj a b := a ≠ b ∧ d a b < r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Exact telescoping sum over a half-open index interval `[i₁, i₂)` in `Fin (M + 1)`. -/
lemma sum_sub_Ico {M : ℕ} (f : Fin (M + 1) → ℝ) :
    ∀ i₂ i₁ : Fin (M + 1), i₁ ≤ i₂ →
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => i₁ ≤ j.castSucc ∧ j.castSucc < i₂),
        (f j.succ - f j.castSucc) = f i₂ - f i₁ := by
  intro i₂
  refine Fin.induction ?_ ?_ i₂
  · intro i₁ hi₁
    have h0 : i₁ = 0 := le_antisymm hi₁ (Fin.zero_le i₁)
    subst h0
    have hempty : Finset.univ.filter (fun j : Fin M =>
        (0 : Fin (M + 1)) ≤ j.castSucc ∧ j.castSucc < (0 : Fin (M + 1))) = ∅ := by
      ext j
      simp
    rw [hempty, Finset.sum_empty, sub_self]
  · intro k ih i₁ hi₁
    by_cases heq : i₁ = k.succ
    · subst heq
      have hempty : Finset.univ.filter (fun j : Fin M =>
          k.succ ≤ j.castSucc ∧ j.castSucc < k.succ) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and, not_lt]
        exact fun h => h
      rw [hempty, Finset.sum_empty, sub_self]
    · have hle : i₁ ≤ k.castSucc := by
        have hlt : i₁ < k.succ := lt_of_le_of_ne hi₁ heq
        exact Fin.le_castSucc_iff.mpr hlt
      have hset :
          Finset.univ.filter (fun j : Fin M => i₁ ≤ j.castSucc ∧ j.castSucc < k.succ) =
          insert k (Finset.univ.filter (fun j : Fin M =>
            i₁ ≤ j.castSucc ∧ j.castSucc < k.castSucc)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hjk : j = k
          · exact Or.inl hjk
          · right
            refine ⟨h1, ?_⟩
            have hle_j : j.castSucc ≤ k.castSucc := Fin.le_castSucc_iff.mpr h2
            have hne_j : j.castSucc ≠ k.castSucc := fun h => hjk (Fin.castSucc_injective M h)
            exact lt_of_le_of_ne hle_j hne_j
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨hle, Fin.castSucc_lt_succ⟩
          · exact ⟨h1, h2.trans Fin.castSucc_lt_succ⟩
      have hnotmem : k ∉ Finset.univ.filter (fun j : Fin M =>
          i₁ ≤ j.castSucc ∧ j.castSucc < k.castSucc) := by
        simp
      rw [hset, Finset.sum_insert hnotmem, ih i₁ hle]
      ring

omit [Fintype V] in
/-- **Dual Decomposition Lemma (Referee Stress-Point 2):**
Given dual weights `α ≥ 0, μ ≥ 0` dominating every elementary `FracCorePath`, the doubled-core
weight `μ̃` (equal to `2 * μ` on `C` and `μ` on `E`) satisfies
`∑_{π : π.part a ≠ π.part b} α π ≤ walkWeight μ̃ p - μ u - μ v`
for EVERY simple path `p` between `u ∈ P a` and `v ∈ P b` (even passing through intermediate cores). -/
lemma dual_le_innerWeight {G : SimpleGraph V} {N : ℕ}
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (α : Finpartition (Finset.univ : Finset (Fin N)) → ℝ)
    (hα_nonneg : ∀ π, 0 ≤ α π)
    (μ : V → ℝ)
    (hμ_nonneg : ∀ v, 0 ≤ μ v)
    (hdual : ∀ p : FracCorePath G P,
      ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
        π.part p.startCore ≠ π.part p.endCore), α π ≤
      ∑ v ∈ p.verts, μ v) :
    let C := Finset.univ.biUnion P
    let μt : V → ℝ := fun v => if v ∈ C then 2 * μ v else μ v
    ∀ (len : ℕ) {a b : Fin N} {u v : V}, u ∈ P a → v ∈ P b →
      ∀ (p : G.Walk u v), p.IsPath → p.length = len →
      ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
        π.part a ≠ π.part b), α π ≤ walkWeight μt p - μ u - μ v := by
  intro C μt len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro a b u v hu hv p hp hlen
    have huC : u ∈ C := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩
    have hvC : v ∈ C := Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩
    have hμt_nonneg : ∀ x, 0 ≤ μt x := fun x => by
      dsimp only [μt]; split_ifs <;> linarith [hμ_nonneg x]
    by_cases hint : ∃ z ∈ p.support, z ∈ C ∧ z ≠ u ∧ z ≠ v
    · obtain ⟨z, hz_supp, hzC, hzu, hzv⟩ := hint
      obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp hzC
      let p₁ : G.Walk u z := p.takeUntil z hz_supp
      let p₂ : G.Walk z v := p.dropUntil z hz_supp
      have hp₁ : p₁.IsPath := hp.takeUntil hz_supp
      have hp₂ : p₂.IsPath := hp.dropUntil hz_supp
      have hspec : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hz_supp
      have hlen_sum : p₁.length + p₂.length = len := by
        rw [← hlen, ← hspec, SimpleGraph.Walk.length_append]
      have hlen₁_pos : 0 < p₁.length := by
        by_contra h0
        have hzero : p₁.length = 0 := by omega
        have hnil : p₁.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hzero
        exact hzu hnil.eq.symm
      have hlen₂_pos : 0 < p₂.length := by
        by_contra h0
        have hzero : p₂.length = 0 := by omega
        have hnil : p₂.Nil := SimpleGraph.Walk.length_eq_zero_iff.mp hzero
        exact hzv hnil.eq
      have h1 := ih p₁.length (by omega) hu hzc p₁ hp₁ rfl
      have h2 := ih p₂.length (by omega) hzc hv p₂ hp₂ rfl
      have happ := walkWeight_append μt p₁ p₂
      rw [hspec] at happ
      have hμtz : μt z = 2 * μ z := if_pos hzC
      have htri_α :
          ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
            π.part a ≠ π.part b), α π ≤
          (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
            π.part a ≠ π.part c), α π) +
          (∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
            π.part c ≠ π.part b), α π) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun π _ => ?_
        by_cases hab : π.part a ≠ π.part b
        · by_cases hac : π.part a ≠ π.part c
          · by_cases hcb : π.part c ≠ π.part b
            · simp [hab, hac, hcb, hα_nonneg π]
            · simp [hab, hac, hcb]
          · have hcb : π.part c ≠ π.part b := by
              push Not at hac
              rwa [← hac]
            simp [hab, hac, hcb]
        · split_ifs <;> linarith [hα_nonneg π]
      linarith
    · push Not at hint
      have hno_int : ∀ z ∈ p.support, z ∈ C → z = u ∨ z = v := by
        intro z hz hzC
        by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr (hint z hz hzC hzu)
      by_cases hab : a = b
      · subst hab
        have hempty : Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
            π.part a ≠ π.part a) = ∅ := by
          ext π; simp
        rw [hempty, Finset.sum_empty]
        by_cases huv : u = v
        · subst huv
          have hge := mem_support_le_walkWeight hμt_nonneg p p.start_mem_support
          have hμtu : μt u = 2 * μ u := if_pos huC
          linarith
        · rw [walkWeight_eq_sum_toFinset μt hp]
          have hsub : ({u, v} : Finset V) ⊆ p.support.toFinset := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxv
            · exact List.mem_toFinset.mpr p.start_mem_support
            · rw [Finset.mem_singleton.mp hxv]
              exact List.mem_toFinset.mpr p.end_mem_support
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hμt_nonneg x)
          rw [Finset.sum_pair huv] at hle
          have hμtu : μt u = 2 * μ u := if_pos huC
          have hμtv : μt v = 2 * μ v := if_pos hvC
          linarith [hμ_nonneg u, hμ_nonneg v]
      · have huv : u ≠ v := by
          intro heq
          subst heq
          exact Finset.disjoint_left.mp (hP_disj a b hab) hu hv
        let cp : FracCorePath G P :=
          { startCore := a
            endCore := b
            cores_ne := hab
            startVert := u
            endVert := v
            startVert_mem := hu
            endVert_mem := hv
            path := ⟨p, hp⟩
            interior_disjoint := hno_int }
        have hcp := hdual cp
        have hdiff : walkWeight μt p - walkWeight μ p = μ u + μ v := by
          rw [walkWeight_eq_sum_toFinset μt hp, walkWeight_eq_sum_toFinset μ hp,
            ← Finset.sum_sub_distrib]
          have hpt : ∀ x ∈ p.support.toFinset,
              μt x - μ x = (if x = u then μ u else 0) + (if x = v then μ v else 0) := by
            intro x hx
            have hx_supp : x ∈ p.support := List.mem_toFinset.mp hx
            by_cases hxu : x = u
            · subst hxu
              simp [μt, huC, huv]
              ring
            · by_cases hxv : x = v
              · subst hxv
                simp [μt, hvC, Ne.symm huv]
                ring
              · have hxC : x ∉ C := fun h => (hno_int x hx_supp h).elim hxu hxv
                simp [μt, hxC, hxu, hxv]
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
          have hu_mem : u ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
          have hv_mem : v ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
          simp [hu_mem, hv_mem]
        have hverts : ∑ x ∈ cp.verts, μ x = walkWeight μ p :=
          (walkWeight_eq_sum_toFinset μ hp).symm
        dsimp only [cp] at hcp hverts
        linarith

/-- **Kruskal Open Ball-Growing Slice Lemma:**
At any open threshold `r > 0`, for the strict threshold graph `H = thresholdGraphLt d (2 * r)`,
there exists a vertex separator `S : Finset V` such that:
1. Every `v ∈ S` satisfies `dStar v - μt v < r ≤ dStar v`;
2. `2 * (numComponents H - 1) ≤ (4 / m) * |S ∩ C| + (4 / τ) * |S ∩ E|`. -/
lemma kruskal_ball_growing_slice
    {G : SimpleGraph V} (hconn : G.Connected) {τ : ℝ} (hτ : IsTough G τ)
    {m : ℕ} (hm : 1 ≤ m) (hmτ : (m : ℝ) ≤ τ)
    {N : ℕ} (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, m ≤ (P i).card)
    (μt : V → ℝ) (hμt_nonneg : ∀ v, 0 ≤ μt v)
    (cdist : Fin N → V → ℝ)
    (hexists_cdist : ∀ a v, ∃ u ∈ P a, wdist G hconn μt u v = cdist a v)
    (hcdist_mem : ∀ a {v}, v ∈ P a → cdist a v = μt v)
    (hcdist_adj : ∀ a {x y}, G.Adj x y → cdist a y ≤ cdist a x + μt y)
    (d : Fin N → Fin N → ℝ)
    (hd_sym : ∀ a b, d a b = d b a)
    (hd_le_wdist : ∀ {a b}, a ≠ b → ∀ {u v}, u ∈ P a → v ∈ P b →
      d a b ≤ wdist G hconn μt u v)
    (dStar : V → ℝ)
    (hdStar_le : ∀ a v, dStar v ≤ cdist a v)
    (hexists_dStar : ∀ v, ∃ a, cdist a v = dStar v)
    {r : ℝ} (hr : 0 < r) :
    let C : Finset V := Finset.univ.biUnion P
    let E : Finset V := Finset.univ \ C
    ∃ S : Finset V,
      (∀ v ∈ S, dStar v - μt v < r ∧ r ≤ dStar v) ∧
      2 * ((numComponents (thresholdGraphLt d hd_sym (2 * r)) : ℝ) - 1) ≤
        (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) + (4 / τ) * ((S ∩ E).card : ℝ) := by
  classical
  intro C E
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hm_pos hmτ
  let H : SimpleGraph (Fin N) := thresholdGraphLt d hd_sym (2 * r)
  let compDist : H.ConnectedComponent → V → ℝ := fun q v =>
    (Finset.univ.filter (fun a : Fin N => H.connectedComponentMk a = q)).inf'
      (by
        induction q using SimpleGraph.ConnectedComponent.ind with | _ a =>
        exact ⟨a, by simp⟩)
      (fun a => cdist a v)
  let ball : H.ConnectedComponent → Finset V :=
    fun q => Finset.univ.filter (fun v => compDist q v < r)
  let sepComp : H.ConnectedComponent → Finset V :=
    fun q => Finset.univ.filter (fun v => r ≤ compDist q v ∧ compDist q v - μt v < r)
  let S : Finset V := Finset.univ.filter (fun v => ∃ q : H.ConnectedComponent, v ∈ sepComp q)
  have hmem_S : ∀ {v : V} {q : H.ConnectedComponent}, v ∈ sepComp q → v ∈ S :=
    fun {v} {q} h => Finset.mem_filter.mpr ⟨Finset.mem_univ v, q, h⟩
  have hcompDist_le : ∀ (a : Fin N) (v : V), compDist (H.connectedComponentMk a) v ≤ cdist a v :=
    fun a v => Finset.inf'_le (f := fun a' => cdist a' v) (by simp)
  have hexists_compDist : ∀ (q : H.ConnectedComponent) (v : V),
      ∃ a : Fin N, H.connectedComponentMk a = q ∧ cdist a v = compDist q v := by
    intro q v
    obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf'
      (s := Finset.univ.filter (fun a : Fin N => H.connectedComponentMk a = q))
      (by
        induction q using SimpleGraph.ConnectedComponent.ind with | _ a =>
        exact ⟨a, by simp⟩)
      (fun a => cdist a v)
    exact ⟨a, (Finset.mem_filter.mp ha_mem).2, ha_eq.symm⟩
  have hdStar_le_compDist : ∀ (q : H.ConnectedComponent) (v : V), dStar v ≤ compDist q v := by
    intro q v
    obtain ⟨a, _, ha⟩ := hexists_compDist q v
    rw [← ha]
    exact hdStar_le a v
  have hball_not_sepComp : ∀ (q₁ q₂ : H.ConnectedComponent) (v : V),
      v ∈ ball q₁ → v ∉ sepComp q₂ := by
    intro q₁ q₂ v hv1 hv2
    have h1 : compDist q₁ v < r := (Finset.mem_filter.mp hv1).2
    have h2 : r ≤ compDist q₂ v ∧ compDist q₂ v - μt v < r := (Finset.mem_filter.mp hv2).2
    by_cases hq : q₁ = q₂
    · subst hq; linarith
    · obtain ⟨a₁, ha₁_q, ha₁_eq⟩ := hexists_compDist q₁ v
      obtain ⟨a₂, ha₂_q, ha₂_eq⟩ := hexists_compDist q₂ v
      have ha_ne : a₁ ≠ a₂ := fun heq => hq (by rw [← ha₁_q, ← ha₂_q, heq])
      obtain ⟨u₁, hu₁, hu₁_eq⟩ := hexists_cdist a₁ v
      obtain ⟨u₂, hu₂, hu₂_eq⟩ := hexists_cdist a₂ v
      have htri := wdist_triangle hconn hμt_nonneg u₁ v u₂
      have hsym_v : wdist G hconn μt v u₂ = wdist G hconn μt u₂ v :=
        wdist_symm hconn hμt_nonneg v u₂
      have hd_lt : d a₁ a₂ < 2 * r := by
        have hle := hd_le_wdist ha_ne hu₁ hu₂
        linarith
      have hadj : H.Adj a₁ a₂ := ⟨ha_ne, hd_lt⟩
      exact hq (by rw [← ha₁_q, ← ha₂_q]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  have hball_not_S : ∀ (q : H.ConnectedComponent) (v : V), v ∈ ball q → v ∉ S := by
    intro q v hv hvs
    obtain ⟨q₂, hq₂⟩ := (Finset.mem_filter.mp hvs).2
    exact hball_not_sepComp q q₂ v hv hq₂
  have hball_disj : ∀ (q₁ q₂ : H.ConnectedComponent), q₁ ≠ q₂ → Disjoint (ball q₁) (ball q₂) := by
    intro q₁ q₂ hq
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 : compDist q₁ v < r := (Finset.mem_filter.mp hv1).2
    have h2 : compDist q₂ v < r := (Finset.mem_filter.mp hv2).2
    obtain ⟨a₁, ha₁_q, ha₁_eq⟩ := hexists_compDist q₁ v
    obtain ⟨a₂, ha₂_q, ha₂_eq⟩ := hexists_compDist q₂ v
    have ha_ne : a₁ ≠ a₂ := fun heq => hq (by rw [← ha₁_q, ← ha₂_q, heq])
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := hexists_cdist a₁ v
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := hexists_cdist a₂ v
    have htri := wdist_triangle hconn hμt_nonneg u₁ v u₂
    have hsym_v : wdist G hconn μt v u₂ = wdist G hconn μt u₂ v :=
      wdist_symm hconn hμt_nonneg v u₂
    have hd_lt : d a₁ a₂ < 2 * r := by
      have hle := hd_le_wdist ha_ne hu₁ hu₂
      linarith [hμt_nonneg v]
    have hadj : H.Adj a₁ a₂ := ⟨ha_ne, hd_lt⟩
    exact hq (by rw [← ha₁_q, ← ha₂_q]; exact SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)
  have hball_adj : ∀ (q : H.ConnectedComponent) {x y : V},
      x ∈ ball q → G.Adj x y → y ∈ ball q ∨ y ∈ sepComp q := by
    intro q x y hx hxy
    have hlt : compDist q x < r := (Finset.mem_filter.mp hx).2
    obtain ⟨a, ha_q, ha_eq⟩ := hexists_compDist q x
    have hy_le : compDist q y ≤ compDist q x + μt y := by
      calc compDist q y ≤ cdist a y := by rw [← ha_q]; exact hcompDist_le a y
        _ ≤ cdist a x + μt y := hcdist_adj a hxy
        _ = compDist q x + μt y := by rw [ha_eq]
    by_cases hylt : compDist q y < r
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hylt⟩)
    · push Not at hylt
      exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hylt, by linarith⟩)
  refine ⟨S, ?_, ?_⟩
  · -- Interval containment: `v ∈ S → dStar v - μt v < r ∧ r ≤ dStar v`.
    intro v hv
    obtain ⟨q, hqv⟩ := (Finset.mem_filter.mp hv).2
    have hq_prop := (Finset.mem_filter.mp hqv).2
    refine ⟨?_, ?_⟩
    · linarith [hdStar_le_compDist q v]
    · by_contra hlt
      push Not at hlt
      obtain ⟨a, ha⟩ := hexists_dStar v
      let qStar := H.connectedComponentMk a
      have hcd_lt : compDist qStar v < r := by linarith [hcompDist_le a v]
      have hmem_ball : v ∈ ball qStar := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcd_lt⟩
      exact hball_not_S qStar v hmem_ball hv
  · -- Toughness + empty-ball slice inequality.
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    let Q_live : Finset H.ConnectedComponent := Finset.univ.filter (fun q => (ball q).Nonempty)
    let Q_empty : Finset H.ConnectedComponent := Finset.univ.filter (fun q => ¬ (ball q).Nonempty)
    have hQ_disj : Disjoint Q_live Q_empty := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hQ_union : Q_live ∪ Q_empty = Finset.univ := by
      ext q
      simp only [Q_live, Q_empty, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact em _
    have hQ_sum : Q_live.card + Q_empty.card = numComponents H := by
      rw [← Finset.card_union_of_disjoint hQ_disj, hQ_union, Finset.card_univ]
      unfold numComponents
      rw [Nat.card_eq_fintype_card]
    have hempty_bound : m * Q_empty.card ≤ (S ∩ C).card := by
      have hex_rep : ∀ q : H.ConnectedComponent, ∃ a : Fin N, H.connectedComponentMk a = q := by
        intro q
        induction q using SimpleGraph.ConnectedComponent.ind with | _ a => exact ⟨a, rfl⟩
      choose rep hrep using hex_rep
      have hrep_inj : Function.Injective rep := by
        intro q₁ q₂ heq
        rw [← hrep q₁, ← hrep q₂, heq]
      have hpair_disj : Set.PairwiseDisjoint (Q_empty : Set H.ConnectedComponent)
          (fun q => P (rep q)) := by
        intro q₁ _ q₂ _ hne
        exact hP_disj (rep q₁) (rep q₂) (fun h => hne (hrep_inj h))
      have hsub_SC : Q_empty.biUnion (fun q => P (rep q)) ⊆ S ∩ C := by
        intro v hv
        obtain ⟨q, hq_empty, hvP⟩ := Finset.mem_biUnion.mp hv
        have hvC : v ∈ C := Finset.mem_biUnion.mpr ⟨rep q, Finset.mem_univ _, hvP⟩
        have hnotball : ¬ (ball q).Nonempty := (Finset.mem_filter.mp hq_empty).2
        have hge : r ≤ compDist q v := by
          by_contra hlt
          push Not at hlt
          exact hnotball ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩⟩
        have hle : compDist q v ≤ μt v := by
          rw [← hrep q]
          exact (hcompDist_le (rep q) v).trans (le_of_eq (hcdist_mem (rep q) hvP))
        have hv_sepComp : v ∈ sepComp q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hge, by linarith⟩
        have hv_S : v ∈ S := hmem_S hv_sepComp
        exact Finset.mem_inter.mpr ⟨hv_S, hvC⟩
      calc m * Q_empty.card
          = ∑ _q ∈ Q_empty, m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ Q_empty, (P (rep q)).card := Finset.sum_le_sum fun q _ => hP_card (rep q)
        _ = (Q_empty.biUnion (fun q => P (rep q))).card :=
            (Finset.card_biUnion hpair_disj).symm
        _ ≤ (S ∩ C).card := Finset.card_le_card hsub_SC
    have hlive_bound : Q_live.card ≤ numComponents (deleteVerts G S) := by
      have : Fintype (deleteVerts G S).ConnectedComponent := Fintype.ofFinite _
      have hwalk_closed : ∀ (q : H.ConnectedComponent) {x y : {v : V // v ∉ S}},
          (deleteVerts G S).Reachable x y → x.1 ∈ ball q → y.1 ∈ ball q := by
        intro q x y ⟨w⟩ hx
        induction w with
        | nil => exact hx
        | @cons a b c hadj w ih =>
          apply ih
          rcases hball_adj q hx hadj with hb | hs
          · exact hb
          · exact False.elim (b.2 (hmem_S hs))
      have hpick : ∀ q : Q_live, ∃ v : {v : V // v ∉ S}, v.1 ∈ ball q.1 := by
        intro q
        obtain ⟨v, hv⟩ := (Finset.mem_filter.mp q.2).2
        exact ⟨⟨v, hball_not_S q.1 v hv⟩, hv⟩
      choose vpick hvpick using hpick
      let g : Q_live → (deleteVerts G S).ConnectedComponent :=
        fun q => (deleteVerts G S).connectedComponentMk (vpick q)
      have hg_inj : Function.Injective g := by
        intro q₁ q₂ heq
        have hreach : (deleteVerts G S).Reachable (vpick q₁) (vpick q₂) :=
          SimpleGraph.ConnectedComponent.eq.mp heq
        have hv2_in_1 : (vpick q₂).1 ∈ ball q₁.1 := hwalk_closed q₁.1 hreach (hvpick q₁)
        have hv2_in_2 : (vpick q₂).1 ∈ ball q₂.1 := hvpick q₂
        by_contra hne
        exact Finset.disjoint_left.mp (hball_disj q₁.1 q₂.1 (fun h => hne (Subtype.ext h)))
          hv2_in_1 hv2_in_2
      unfold numComponents
      rw [Nat.card_eq_fintype_card]
      calc Q_live.card = Fintype.card Q_live := (Fintype.card_coe Q_live).symm
        _ ≤ Fintype.card (deleteVerts G S).ConnectedComponent :=
            Fintype.card_le_of_injective g hg_inj
    have hsep_split : S.card = (S ∩ C).card + (S ∩ E).card := by
      have hdisj : Disjoint (S ∩ C) (S ∩ E) := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      have hunion : (S ∩ C) ∪ (S ∩ E) = S := by
        ext v
        simp only [Finset.mem_union, Finset.mem_inter, E, Finset.mem_sdiff, Finset.mem_univ,
          true_and]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hRHS_ge_empty : 4 * (Q_empty.card : ℝ) ≤
        (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) + (4 / τ) * ((S ∩ E).card : ℝ) := by
      have h1 : (m : ℝ) * (Q_empty.card : ℝ) ≤ ((S ∩ C).card : ℝ) := by exact_mod_cast hempty_bound
      have h2 : 4 * (Q_empty.card : ℝ) ≤ (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) := by
        have hmul : (4 / (m : ℝ)) * ((m : ℝ) * (Q_empty.card : ℝ)) ≤
            (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hsimp : (4 / (m : ℝ)) * ((m : ℝ) * (Q_empty.card : ℝ)) = 4 * (Q_empty.card : ℝ) := by
          field_simp [ne_of_gt hm_pos]
        linarith
      have h3 : 0 ≤ (4 / τ) * ((S ∩ E).card : ℝ) := by positivity
      linarith
    have hQ_sum_r : (Q_live.card : ℝ) + (Q_empty.card : ℝ) = (numComponents H : ℝ) := by
      rw [← hQ_sum, Nat.cast_add]
    by_cases hlive2 : 2 ≤ Q_live.card
    · have hc2 : 2 ≤ numComponents (deleteVerts G S) := le_trans hlive2 hlive_bound
      have htough := hτ S hc2
      have hlive_r : (Q_live.card : ℝ) ≤ (numComponents (deleteVerts G S) : ℝ) := by
        exact_mod_cast hlive_bound
      have hS_ge_live : τ * (Q_live.card : ℝ) ≤ (S.card : ℝ) :=
        (mul_le_mul_of_nonneg_left hlive_r (le_of_lt hτ_pos)).trans htough
      have hdiv_mono : 4 / τ ≤ 4 / (m : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hm_pos hmτ
      have hRHS_ge_live : 4 * (Q_live.card : ℝ) ≤
          (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) + (4 / τ) * ((S ∩ E).card : ℝ) := by
        have h1 : (4 / τ) * (S.card : ℝ) ≤
            (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) + (4 / τ) * ((S ∩ E).card : ℝ) := by
          rw [hsep_split, Nat.cast_add, mul_add]
          have hC_le : (4 / τ) * ((S ∩ C).card : ℝ) ≤ (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_mono (Nat.cast_nonneg _)
          linarith
        have h2 : 4 * (Q_live.card : ℝ) ≤ (4 / τ) * (S.card : ℝ) := by
          have hmul : (4 / τ) * (τ * (Q_live.card : ℝ)) ≤ (4 / τ) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hS_ge_live (by positivity)
          have hsimp : (4 / τ) * (τ * (Q_live.card : ℝ)) = 4 * (Q_live.card : ℝ) := by
            field_simp [ne_of_gt hτ_pos]
          linarith
        linarith
      linarith
    · have hlive_le1 : (Q_live.card : ℝ) ≤ 1 := by
        have : Q_live.card ≤ 1 := by omega
        exact_mod_cast this
      have hQe_nonneg : (0 : ℝ) ≤ (Q_empty.card : ℝ) := Nat.cast_nonneg _
      linarith

/-- **Theorem 1.42(2) — Universal Fractional Core-Tree Packing of Arbitrary-Length Paths.**
In any `τ`-tough graph `G` with pairwise disjoint cores `P : Fin N → Finset V` (`N ≥ 1`,
`|P i| ≥ m ≥ 1`, `m ≤ τ`), for every `k : ℕ`, there exists a nonnegative fractional assignment
`y : FracCorePath G P → ℝ` such that:
1. Every partition `π` of `Fin N` has crossing weight at least `k * (π.parts.card - 1)`;
2. Every core vertex `v ∈ ⋃ i, P i` has total load at most `8k / m`;
3. Every exterior vertex `v ∉ ⋃ i, P i` has total load at most `4k / τ`. -/
theorem exists_fractional_core_tree_packing
    {G : SimpleGraph V} {τ : ℝ} (hτ : IsTough G τ)
    {m : ℕ} (hm : 1 ≤ m) (hmτ : (m : ℝ) ≤ τ)
    {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, m ≤ (P i).card)
    (k : ℕ) :
    ∃ y : FracCorePath G P → ℝ,
      (∀ p, 0 ≤ y p) ∧
      (∀ π : Finpartition (Finset.univ : Finset (Fin N)),
        (k : ℝ) * ((π.parts.card : ℝ) - 1) ≤
          ∑ p ∈ Finset.univ.filter (fun p : FracCorePath G P =>
            π.part p.startCore ≠ π.part p.endCore), y p) ∧
      (∀ v ∈ Finset.univ.biUnion P,
        ∑ p ∈ Finset.univ.filter (fun p : FracCorePath G P => v ∈ p.verts), y p ≤
          (8 * (k : ℝ)) / (m : ℝ)) ∧
      (∀ v ∈ (Finset.univ : Finset V) \ Finset.univ.biUnion P,
        ∑ p ∈ Finset.univ.filter (fun p : FracCorePath G P => v ∈ p.verts), y p ≤
          (4 * (k : ℝ)) / τ) := by
  classical
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hτ_pos : 0 < τ := lt_of_lt_of_le hm_pos hmτ
  have hP_nonempty : ∀ i : Fin N, (P i).Nonempty :=
    fun i => Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < m) (hP_card i))
  have hV_nonempty : Nonempty V := by
    obtain ⟨v0, _⟩ := hP_nonempty ⟨0, by omega⟩
    exact ⟨v0⟩
  have hconn : G.Connected := connected_of_isTough hτ hτ_pos hV_nonempty
  -- Set up the LP matrices for `farkas_nonneg`.
  let A : Finpartition (Finset.univ : Finset (Fin N)) → FracCorePath G P → ℝ :=
    fun π p => if π.part p.startCore ≠ π.part p.endCore then 1 else 0
  let c_rhs : Finpartition (Finset.univ : Finset (Fin N)) → ℝ :=
    fun π => (k : ℝ) * ((π.parts.card : ℝ) - 1)
  let B : V → FracCorePath G P → ℝ :=
    fun v p => if v ∈ p.verts then 1 else 0
  let u_cap : V → ℝ :=
    fun v => if v ∈ C then (8 * (k : ℝ)) / (m : ℝ) else (4 * (k : ℝ)) / τ
  -- Apply Farkas' lemma (`farkas_nonneg`).
  suffices hlp :
      ∃ y : FracCorePath G P → ℝ,
        (∀ p, 0 ≤ y p) ∧
        (∀ π, c_rhs π ≤ ∑ p : FracCorePath G P, A π p * y p) ∧
        (∀ v, ∑ p : FracCorePath G P, B v p * y p ≤ u_cap v) by
    obtain ⟨y, hy0, hyA, hyB⟩ := hlp
    refine ⟨y, hy0, fun π => ?_, fun v hvC => ?_, fun v hvE => ?_⟩
    · have h := hyA π
      simpa [A, c_rhs, Finset.sum_filter] using h
    · have hvC' : v ∈ C := hvC
      have h := hyB v
      simpa [B, u_cap, hvC', Finset.sum_filter] using h
    · have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hvE).2
      have h := hyB v
      simpa [B, u_cap, hvNotC, Finset.sum_filter] using h
  rw [farkas_nonneg A c_rhs B u_cap]
  intro α μ hα_nonneg hμ_nonneg hdom_raw
  -- Rewrite dual feasibility on each `FracCorePath`.
  have hdual : ∀ p : FracCorePath G P,
      ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
        π.part p.startCore ≠ π.part p.endCore), α π ≤
      ∑ v ∈ p.verts, μ v := by
    intro p
    have h := hdom_raw p
    have hlhs : ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * A π p =
        ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
          π.part p.startCore ≠ π.part p.endCore), α π := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      dsimp only [A]; split_ifs <;> ring
    have hrhs : ∑ v : V, μ v * B v p = ∑ v ∈ p.verts, μ v := by
      have h1 : ∑ v ∈ p.verts, μ v =
          ∑ v ∈ Finset.univ.filter (fun v : V => v ∈ p.verts), μ v := by
        congr 1; ext v; simp
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [B]; split_ifs <;> ring
    linarith
  -- Factor out `k`: it suffices to prove the `k = 1` dual inequality.
  suffices hmain :
      ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * ((π.parts.card : ℝ) - 1) ≤
      (4 / (m : ℝ)) * (∑ v ∈ C, 2 * μ v) + (4 / τ) * (∑ v ∈ E, μ v) by
    have hlhs : ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * c_rhs π =
        (k : ℝ) * ∑ π : Finpartition (Finset.univ : Finset (Fin N)),
          α π * ((π.parts.card : ℝ) - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => by dsimp only [c_rhs]; ring
    have hrhs : ∑ v : V, μ v * u_cap v =
        (k : ℝ) * ((4 / (m : ℝ)) * (∑ v ∈ C, 2 * μ v) + (4 / τ) * (∑ v ∈ E, μ v)) := by
      have hdisj : Disjoint C E := Finset.disjoint_sdiff
      have hunion : C ∪ E = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ C)
      rw [← hunion, Finset.sum_union hdisj]
      have hC : ∑ v ∈ C, μ v * u_cap v = (k : ℝ) * ((4 / (m : ℝ)) * (∑ v ∈ C, 2 * μ v)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        simp only [u_cap, hv, ↓reduceIte]
        ring
      have hE : ∑ v ∈ E, μ v * u_cap v = (k : ℝ) * ((4 / τ) * (∑ v ∈ E, μ v)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
        simp only [u_cap, hvC, ↓reduceIte]
        ring
      rw [hC, hE, mul_add]
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg k)
  -- Define doubled-core weights `μt`, core-to-vertex distance `cdist`, and core-to-core metric `d`.
  let μt : V → ℝ := fun v => if v ∈ C then 2 * μ v else μ v
  have hμt_nonneg : ∀ v : V, 0 ≤ μt v := fun v => by
    dsimp only [μt]; split_ifs <;> linarith [hμ_nonneg v]
  let cdist : Fin N → V → ℝ :=
    fun a v => (P a).inf' (hP_nonempty a) (fun u => wdist G hconn μt u v)
  have hcdist_le : ∀ (a : Fin N) {u : V}, u ∈ P a → ∀ v : V, cdist a v ≤ wdist G hconn μt u v :=
    fun a _ hu v => Finset.inf'_le _ hu
  have hexists_cdist : ∀ (a : Fin N) (v : V), ∃ u ∈ P a, wdist G hconn μt u v = cdist a v := by
    intro a v
    obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' (hP_nonempty a)
      (fun u => wdist G hconn μt u v)
    exact ⟨u, hu, heq.symm⟩
  have hcdist_ge_μt : ∀ (a : Fin N) (v : V), μt v ≤ cdist a v := by
    intro a v
    obtain ⟨u, _, hu⟩ := hexists_cdist a v
    rw [← hu]
    exact le_wdist_right hconn hμt_nonneg u v
  have hcdist_mem : ∀ (a : Fin N) {v : V}, v ∈ P a → cdist a v = μt v := by
    intro a v hv
    apply le_antisymm
    · exact (hcdist_le a hv v).trans (le_of_eq (wdist_self hconn hμt_nonneg v))
    · exact hcdist_ge_μt a v
  have hcdist_adj : ∀ (a : Fin N) {x y : V}, G.Adj x y → cdist a y ≤ cdist a x + μt y := by
    intro a x y hxy
    obtain ⟨u, hu, heq⟩ := hexists_cdist a x
    calc cdist a y ≤ wdist G hconn μt u y := hcdist_le a hu y
      _ ≤ wdist G hconn μt u x + μt y := wdist_adj_le hconn hμt_nonneg hxy
      _ = cdist a x + μt y := by rw [heq]
  -- Core-to-core distance `d a b`
  let d : Fin N → Fin N → ℝ :=
    fun a b => if a = b then 0 else (P b).inf' (hP_nonempty b) (fun v => cdist a v)
  have hd_le_wdist : ∀ {a b : Fin N}, a ≠ b → ∀ {u v : V}, u ∈ P a → v ∈ P b →
      d a b ≤ wdist G hconn μt u v := by
    intro a b hab u v hu hv
    simp only [d, hab, ↓reduceIte]
    exact (Finset.inf'_le (f := fun v => cdist a v) hv).trans (hcdist_le a hu v)
  have hexists_d : ∀ {a b : Fin N}, a ≠ b →
      ∃ u ∈ P a, ∃ v ∈ P b, wdist G hconn μt u v = d a b := by
    intro a b hab
    simp only [d, hab, ↓reduceIte]
    obtain ⟨v, hv, hveq⟩ := Finset.exists_mem_eq_inf' (hP_nonempty b) (fun v => cdist a v)
    obtain ⟨u, hu, hueq⟩ := hexists_cdist a v
    exact ⟨u, hu, v, hv, hueq.trans hveq.symm⟩
  have hd_sym : ∀ a b : Fin N, d a b = d b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · apply le_antisymm
      · obtain ⟨u, hu, v, hv, heq⟩ := hexists_d (Ne.symm hab)
        rw [← heq, wdist_symm hconn hμt_nonneg]
        exact hd_le_wdist hab hv hu
      · obtain ⟨u, hu, v, hv, heq⟩ := hexists_d hab
        rw [← heq, wdist_symm hconn hμt_nonneg]
        exact hd_le_wdist (Ne.symm hab) hv hu
  have hd_nonneg : ∀ a b : Fin N, 0 ≤ d a b := by
    intro a b
    by_cases hab : a = b
    · simp [d, hab]
    · obtain ⟨u, _, v, _, heq⟩ := hexists_d hab
      rw [← heq]
      exact (hμt_nonneg v).trans (le_wdist_right hconn hμt_nonneg u v)
  -- Verify `∑_{π crossing (a, b)} α π ≤ d a b` via `dual_le_innerWeight`.
  have hα_dom : ∀ a b : Fin N,
      ∑ π ∈ Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
        π.part a ≠ π.part b), α π ≤ d a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have hempty : Finset.univ.filter (fun π : Finpartition (Finset.univ : Finset (Fin N)) =>
          π.part a ≠ π.part a) = ∅ := by ext π; simp
      rw [hempty, Finset.sum_empty]
      exact hd_nonneg a a
    · obtain ⟨u, hu, v, hv, hdeq⟩ := hexists_d hab
      obtain ⟨p, hpeq⟩ := exists_path_wdist hconn μt u v
      have hinner := dual_le_innerWeight P hP_disj α hα_nonneg μ hμ_nonneg hdual
        p.1.length hu hv p.1 p.2 rfl
      linarith [hμ_nonneg u, hμ_nonneg v]
  -- Nearest-core distance `dStar v`
  have hN_nonempty : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let dStar : V → ℝ := fun v => (Finset.univ : Finset (Fin N)).inf' hN_nonempty (fun a => cdist a v)
  have hdStar_le : ∀ (a : Fin N) (v : V), dStar v ≤ cdist a v :=
    fun a v => Finset.inf'_le _ (Finset.mem_univ a)
  have hexists_dStar : ∀ v : V, ∃ a : Fin N, cdist a v = dStar v := by
    intro v
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' hN_nonempty (fun a => cdist a v)
    exact ⟨a, ha.symm⟩
  have hdStar_ge_μt : ∀ v : V, μt v ≤ dStar v := by
    intro v
    obtain ⟨a, ha⟩ := hexists_dStar v
    rw [← ha]
    exact hcdist_ge_μt a v
  -- Open ball-growing slice at each positive threshold `r > 0`.
  have hball_slice : ∀ r : ℝ, 0 < r →
      ∃ S : Finset V,
        (∀ v ∈ S, dStar v - μt v < r ∧ r ≤ dStar v) ∧
        2 * ((numComponents (thresholdGraphLt d hd_sym (2 * r)) : ℝ) - 1) ≤
          (4 / (m : ℝ)) * ((S ∩ C).card : ℝ) + (4 / τ) * ((S ∩ E).card : ℝ) :=
    fun _ hr =>
      kruskal_ball_growing_slice hconn hτ hm hmτ P hP_disj hP_card μt hμt_nonneg
        cdist hexists_cdist hcdist_mem hcdist_adj d hd_sym hd_le_wdist
        dStar hdStar_le hexists_dStar hr
  -- Construct the refined finite grid containing `0`, all `d a b / 2`, all `dStar v`, and `dStar v - μt v`.
  let T_set : Finset ℝ :=
    insert 0
      (((Finset.univ.product Finset.univ).image (fun p : Fin N × Fin N => d p.1 p.2 / 2)) ∪
       (Finset.univ.image dStar) ∪
       (Finset.univ.image (fun v : V => dStar v - μt v)))
  have h0_mem : (0 : ℝ) ∈ T_set := Finset.mem_insert_self 0 _
  have hT_nonempty : T_set.Nonempty := ⟨0, h0_mem⟩
  have hT_nonneg : ∀ x ∈ T_set, 0 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact le_refl 0
    · rcases Finset.mem_union.mp hx1 with hx2 | hx3
      · rcases Finset.mem_union.mp hx2 with hxd | hxs
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hxd
          linarith [hd_nonneg p.1 p.2]
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxs
          linarith [hμt_nonneg v, hdStar_ge_μt v]
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx3
        linarith [hdStar_ge_μt v]
  let M : ℕ := T_set.card - 1
  have hT_card : T_set.card = M + 1 := by
    have hpos : 0 < T_set.card := Finset.card_pos.mpr hT_nonempty
    omega
  let t_emb : Fin (M + 1) ↪o ℝ := T_set.orderEmbOfFin hT_card
  let t : Fin (M + 1) → ℝ := fun i => t_emb i
  have ht_strict : StrictMono t := t_emb.strictMono
  have ht_mono : Monotone t := ht_strict.monotone
  have ht_range : ∀ x : ℝ, x ∈ T_set ↔ ∃ i : Fin (M + 1), t i = x := by
    intro x
    have h := Finset.range_orderEmbOfFin T_set hT_card
    constructor
    · intro hx
      have hx' : x ∈ Set.range t_emb := by rw [h]; exact hx
      exact hx'
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem T_set hT_card i
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · obtain ⟨i0, hi0⟩ := (ht_range 0).mp h0_mem
      rw [← hi0]
      exact ht_mono (Fin.zero_le i0)
    · exact hT_nonneg (t 0) (Finset.orderEmbOfFin_mem T_set hT_card 0)
  have ht_top : ∀ a b : Fin N, d a b ≤ 2 * t (Fin.last M) := by
    intro a b
    have hmem : d a b / 2 ∈ T_set := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
    obtain ⟨k, hk⟩ := (ht_range (d a b / 2)).mp hmem
    have hle : t k ≤ t (Fin.last M) := ht_mono (Fin.le_last k)
    linarith
  -- Midpoints of consecutive grid points.
  let mid : Fin M → ℝ := fun j => (t j.castSucc + t j.succ) / 2
  have hmid_gt : ∀ j : Fin M, t j.castSucc < mid j := fun j => by
    have hlt := ht_strict (Fin.castSucc_lt_succ (i := j))
    dsimp only [mid]; linarith
  have hmid_lt : ∀ j : Fin M, mid j < t j.succ := fun j => by
    have hlt := ht_strict (Fin.castSucc_lt_succ (i := j))
    dsimp only [mid]; linarith
  have hmid_pos : ∀ j : Fin M, 0 < mid j := fun j => by
    have h0 : 0 ≤ t j.castSucc := by rw [← ht0]; exact ht_mono (Fin.zero_le _)
    linarith [hmid_gt j]
  -- Choose the open ball-growing separator `sep j` at each midpoint `mid j`.
  choose sep hsep_interval hslice using fun j : Fin M => hball_slice (mid j) (hmid_pos j)
  -- On each interval `(t j.castSucc, t j.succ)`, `thresholdGraphLt (2 * mid j)` equals `thresholdGraphLe (2 * t j.castSucc)`.
  have hH_eq : ∀ j : Fin M,
      thresholdGraphLt d hd_sym (2 * mid j) = thresholdGraphLe d hd_sym (2 * t j.castSucc) := by
    intro j
    ext a b
    simp only [thresholdGraphLt, thresholdGraphLe]
    refine and_congr_right fun _ => ?_
    have hmem : d a b / 2 ∈ T_set := by
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
    obtain ⟨idx, hidx⟩ := (ht_range (d a b / 2)).mp hmem
    constructor
    · intro hlt
      have hidx_lt : t idx < t j.succ := by linarith [hmid_lt j]
      have hidx_fin : idx < j.succ := ht_strict.lt_iff_lt.mp hidx_lt
      have hidx_le : idx ≤ j.castSucc := Fin.le_castSucc_iff.mpr hidx_fin
      have htle : t idx ≤ t j.castSucc := ht_mono hidx_le
      linarith
    · intro hle
      linarith [hmid_gt j]
  -- For every vertex `v`, total length of grid intervals where `v ∈ sep j` is `≤ μt v`.
  have hvertex_sum : ∀ v : V,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => v ∈ sep j),
        (t j.succ - t j.castSucc) ≤ μt v := by
    intro v
    have hmem1 : dStar v - μt v ∈ T_set :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩))
    have hmem2 : dStar v ∈ T_set :=
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)))
    obtain ⟨i₁, hi₁⟩ := (ht_range (dStar v - μt v)).mp hmem1
    obtain ⟨i₂, hi₂⟩ := (ht_range (dStar v)).mp hmem2
    have hi_le : i₁ ≤ i₂ := ht_strict.le_iff_le.mp (by linarith [hμt_nonneg v])
    have hsub : Finset.univ.filter (fun j : Fin M => v ∈ sep j) ⊆
        Finset.univ.filter (fun j : Fin M => i₁ ≤ j.castSucc ∧ j.castSucc < i₂) := by
      intro j hj
      have hvsep : v ∈ sep j := (Finset.mem_filter.mp hj).2
      obtain ⟨hlow, hhigh⟩ := hsep_interval j v hvsep
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
      · have hlt : t i₁ < t j.succ := by linarith [hmid_lt j]
        exact Fin.le_castSucc_iff.mpr (ht_strict.lt_iff_lt.mp hlt)
      · have hlt : t j.castSucc < t i₂ := by linarith [hmid_gt j]
        exact ht_strict.lt_iff_lt.mp hlt
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin M => v ∈ sep j), (t j.succ - t j.castSucc)
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => i₁ ≤ j.castSucc ∧ j.castSucc < i₂),
            (t j.succ - t j.castSucc) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
            sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ j))
      _ = t i₂ - t i₁ := sum_sub_Ico t i₂ i₁ hi_le
      _ = μt v := by linarith
  -- Final assembly: Kruskal MST inequality → pointwise slice bound → double-sum swap → `hvertex_sum`.
  calc ∑ π : Finpartition (Finset.univ : Finset (Fin N)), α π * ((π.parts.card : ℝ) - 1)
      ≤ ∑ j : Fin M,
          2 * (t j.succ - t j.castSucc) *
            ((numComponents (thresholdGraphLe d hd_sym (2 * t j.castSucc)) : ℝ) - 1) :=
        kruskal_mst_ineq hN d hd_sym hd_nonneg α hα_nonneg hα_dom t ht0 ht_mono ht_top
    _ = ∑ j : Fin M,
          (t j.succ - t j.castSucc) *
            (2 * ((numComponents (thresholdGraphLt d hd_sym (2 * mid j)) : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hH_eq j]; ring
    _ ≤ ∑ j : Fin M,
          (t j.succ - t j.castSucc) *
            ((4 / (m : ℝ)) * ((sep j ∩ C).card : ℝ) +
             (4 / τ) * ((sep j ∩ E).card : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (hslice j)
          (sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ j)))
    _ = (4 / (m : ℝ)) *
          (∑ v ∈ C, ∑ j ∈ Finset.univ.filter (fun j : Fin M => v ∈ sep j),
            (t j.succ - t j.castSucc)) +
        (4 / τ) *
          (∑ v ∈ E, ∑ j ∈ Finset.univ.filter (fun j : Fin M => v ∈ sep j),
            (t j.succ - t j.castSucc)) := by
        have hswap : ∀ S : Finset V,
            ∑ j : Fin M, (t j.succ - t j.castSucc) * ((sep j ∩ S).card : ℝ) =
            ∑ v ∈ S, ∑ j ∈ Finset.univ.filter (fun j : Fin M => v ∈ sep j),
              (t j.succ - t j.castSucc) := by
          intro S
          have hcard_eq : ∀ j : Fin M,
              ((sep j ∩ S).card : ℝ) =
              ∑ v ∈ S, if v ∈ sep j then (1 : ℝ) else 0 := by
            intro j
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have heq_set : sep j ∩ S = S.filter (fun v => v ∈ sep j) := by
              ext v; simp [and_comm]
            rw [heq_set]
          simp_rw [hcard_eq, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hexp :
            ∑ j : Fin M, (t j.succ - t j.castSucc) *
              ((4 / (m : ℝ)) * ((sep j ∩ C).card : ℝ) +
               (4 / τ) * ((sep j ∩ E).card : ℝ)) =
            (4 / (m : ℝ)) * (∑ j : Fin M, (t j.succ - t j.castSucc) * ((sep j ∩ C).card : ℝ)) +
            (4 / τ) * (∑ j : Fin M, (t j.succ - t j.castSucc) * ((sep j ∩ E).card : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hswap C, hswap E]
    _ ≤ (4 / (m : ℝ)) * (∑ v ∈ C, 2 * μ v) + (4 / τ) * (∑ v ∈ E, μ v) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun v hvC => ?_
          have hv := hvertex_sum v
          simp only [μt, hvC, ↓reduceIte] at hv
          exact hv
        · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun v hvE => ?_
          have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hvE).2
          have hv := hvertex_sum v
          simp only [μt, hvNotC, ↓reduceIte] at hv
          exact hv

end CoreTreePacking

end BoundedTreeAlphaToughness

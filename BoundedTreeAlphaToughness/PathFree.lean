import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.ChvatalErdos
import BoundedTreeAlphaToughness.CorePacking
import BoundedTreeAlphaToughness.FractionalTrees
import BoundedTreeAlphaToughness.SubcubicRounding
import BoundedTreeAlphaToughness.ShortcutAndMatroid
import BoundedTreeAlphaToughness.CyclicBinaryCover
import BoundedTreeAlphaToughness.MultipartiteAbsorption
import BoundedTreeAlphaToughness.Corollaries
import BoundedTreeAlphaToughness.StarFree
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Linear Single-Core Theorem, Mixed-Pool Criterion, and `P_h`-Free / Linear-Forest-Free Toughness

This module formalizes:
1. Induced paths (`HasInducedPath`, `IsPathFree`), induced linear forests
   (`HasInducedLinearForest`, `IsLinearForestFree`), and the linear-forest-to-path embedding
   (`isPathFree_of_isLinearForestFree`).
2. **Linear Single-Core Theorem** (`linearSingleCore_hall_pools`,
   `linearSingleCore_prescribedMatching`, `linearSingleCore_hamiltonian`,
   `linearSingleCore_hamiltonConnected`).
3. **Mixed-Pool Criterion** (`mixedPoolCoreOrder`, `mixedPoolThreshold`, `mixedPool_hamiltonian`,
   `mixedPool_endpoint_hamiltonPath`), parameterized by `TConnectorPacker c_conn d_conn`.
4. **Gravier–Hoàng–Maffray Chromatic Bound** (`gravier_hoang_maffray_chi`) and full
   Hamiltonicity, Hamilton-connectedness, and `r`-deletion theorems for all `P_h`-free and
   linear-forest-free graphs (`pathFree_tough_hamiltonian`, `pathFree_tough_hamiltonConnected`,
   `pathFree_tough_rHamiltonian`, `pathFree_tough_rHamiltonConnected`, and their
   `linearForestFree_tough_*` counterparts).
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

/-! ## Section 1: Induced Paths, Linear Forests, and Coloring Helpers -/

section InducedPathsAndForests

variable {V : Type*}

/-- `G` contains an induced path on `h` vertices (`P_h`). -/
def HasInducedPath (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ f : Fin h → V, Function.Injective f ∧
    ∀ i j : Fin h, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- `G` is `P_h`-free (contains no induced path on `h` vertices). -/
def IsPathFree (G : SimpleGraph V) (h : ℕ) : Prop :=
  ¬ HasInducedPath G h

/-- `G` contains an induced linear forest whose connected components are paths of orders
listed in `L`. -/
def HasInducedLinearForest (G : SimpleGraph V) (L : List ℕ) : Prop :=
  ∃ f : ((k : Fin L.length) × Fin L[k]) → V, Function.Injective f ∧
    ∀ p q : (k : Fin L.length) × Fin L[k],
      G.Adj (f p) (f q) ↔ p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)

/-- `G` is `L`-free for the linear forest of path orders `L`. -/
def IsLinearForestFree (G : SimpleGraph V) (L : List ℕ) : Prop :=
  ¬ HasInducedLinearForest G L

lemma isPathFree_mono {G : SimpleGraph V} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) (h : IsPathFree G h₁) :
    IsPathFree G h₂ := by
  rintro ⟨f, hinj, hadj⟩
  apply h
  refine ⟨fun i => f (Fin.castLE hle i), fun i j hij => Fin.ext (by
    have := congrArg Fin.val (hinj hij); simpa using this), fun i j => ?_⟩
  simpa using hadj (Fin.castLE hle i) (Fin.castLE hle j)

lemma IsPathFree.induce {G : SimpleGraph V} {h : ℕ} (hfree : IsPathFree G h) (S : Set V) :
    IsPathFree (G.induce S) h := by
  rintro ⟨f, hinj, hadj⟩
  exact hfree ⟨fun i => (f i).1, fun i j hij => hinj (Subtype.ext hij), fun i j => hadj i j⟩

lemma IsPathFree.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {h : ℕ}
    (e : G ≃g H) (hH : IsPathFree H h) : IsPathFree G h := by
  rintro ⟨f, hinj, hadj⟩
  refine hH ⟨fun i => e (f i), e.injective.comp hinj, fun i j => ?_⟩
  rw [e.map_rel_iff]
  exact hadj i j

private lemma take_sum_mono (L : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (L.take a).sum ≤ (L.take b).sum := by
  induction L generalizing a b with
  | nil => simp
  | cons x xs ih =>
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.sum_cons]
        exact Nat.add_le_add_left (ih (by omega)) x

private lemma take_sum_le_sum (L : List ℕ) (a : ℕ) :
    (L.take a).sum ≤ L.sum := by
  have h := take_sum_mono L (le_max_left a L.length)
  rwa [List.take_of_length_le (le_max_right a L.length)] at h

private lemma take_succ_sum (L : List ℕ) {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).sum = (L.take k).sum + L[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]

/-- Every linear-forest-free graph (`L`-free) is `P_{L.sum + L.length - 1}`-free. -/
theorem isPathFree_of_isLinearForestFree {G : SimpleGraph V} {L : List ℕ}
    (hL : IsLinearForestFree G L) :
    IsPathFree G (L.sum + L.length - 1) := by
  rintro ⟨f, hinj, hadj⟩
  apply hL
  let pos : ((k : Fin L.length) × Fin L[k]) → ℕ := fun p => (L.take p.1.1).sum + p.1.1 + p.2.1
  have hpos_lt : ∀ p : (k : Fin L.length) × Fin L[k], pos p < L.sum + L.length - 1 := by
    rintro ⟨k, i⟩
    have h1 := take_succ_sum L k.2
    have h2 := take_sum_le_sum L (k.1 + 1)
    have h3 : 1 ≤ L.length := by have := k.2; omega
    have h4 : i.1 < L[k.1] := i.2
    dsimp only [pos]
    omega
  have hpos_gap : ∀ p q : (k : Fin L.length) × Fin L[k], p.1.1 < q.1.1 → pos p + 1 < pos q := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hlt
    dsimp only at hlt
    have h1 := take_succ_sum L k₁.2
    have h2 := take_sum_mono L (show k₁.1 + 1 ≤ k₂.1 by omega)
    have h3 : i₁.1 < L[k₁.1] := i₁.2
    dsimp only [pos]
    omega
  let emb : ((k : Fin L.length) × Fin L[k]) → Fin (L.sum + L.length - 1) :=
    fun p => ⟨pos p, hpos_lt p⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
    have hval : pos ⟨k₁, i₁⟩ = pos ⟨k₂, i₂⟩ := congrArg Fin.val heq
    by_cases hk : k₁ = k₂
    · subst hk
      have hi : i₁.1 = i₂.1 := by dsimp [pos] at hval; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
      · have := hpos_gap ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hlt; omega
      · have := hpos_gap ⟨k₂, i₂⟩ ⟨k₁, i₁⟩ hgt; omega
  refine ⟨f ∘ emb, hinj.comp hemb_inj, fun p q => ?_⟩
  simp only [Function.comp_apply, hadj, emb]
  by_cases hk : p.1 = q.1
  · rcases p with ⟨k₁, i₁⟩
    rcases q with ⟨k₂, i₂⟩
    dsimp only at hk
    subst hk
    simp only [true_and, pos]
    omega
  · simp only [hk, false_and, iff_false]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
    · have := hpos_gap p q hlt; omega
    · have := hpos_gap q p hgt; omega

/-- A `q`-colorable induced subgraph contains an independent subset of size at least `|X| / q`. -/
lemma exists_large_indep_of_colorable [DecidableEq V] {G : SimpleGraph V} {E : Finset V} {q : ℕ}
    (hcol : (G.induce (E : Set V)).Colorable q) {X : Finset V} (hXE : X ⊆ E) :
    ∃ I : Finset V, I ⊆ X ∧ G.IsIndepSet (I : Set V) ∧ X.card ≤ q * I.card := by
  classical
  obtain ⟨c⟩ := hcol
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    let k₀ : Fin q := c ⟨x₀, hXE hx₀⟩
    let fiber : Fin q → Finset V := fun k =>
      X.filter (fun v => if hv : v ∈ E then c ⟨v, hv⟩ = k else False)
    obtain ⟨kmax, _, hmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun k => (fiber k).card)
        ⟨k₀, Finset.mem_univ k₀⟩
    refine ⟨fiber kmax, Finset.filter_subset _ X, ?_, ?_⟩
    · intro u hu v hv huv hadj
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hu) with ⟨huX, huc⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hv) with ⟨hvX, hvc⟩
      simp only [hXE huX, ↓reduceDIte] at huc
      simp only [hXE hvX, ↓reduceDIte] at hvc
      exact c.valid (show (G.induce (E : Set V)).Adj ⟨u, hXE huX⟩ ⟨v, hXE hvX⟩ from hadj)
        (huc.trans hvc.symm)
    · have hpart : ∑ k : Fin q, (fiber k).card = X.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
          constructor
          · rintro ⟨_, hvX, _⟩; exact hvX
          · intro hvX
            exact ⟨c ⟨v, hXE hvX⟩, hvX, by simp [hXE hvX]⟩
        · intro k₁ _ k₂ _ hne
          change Disjoint (fiber k₁) (fiber k₂)
          rw [Finset.disjoint_left]
          intro v hv₁ hv₂
          rcases Finset.mem_filter.mp hv₁ with ⟨hvX, h1⟩
          rcases Finset.mem_filter.mp hv₂ with ⟨_, h2⟩
          simp only [hXE hvX, ↓reduceDIte] at h1 h2
          exact hne (h1.symm.trans h2)
      calc X.card = ∑ k : Fin q, (fiber k).card := hpart.symm
        _ ≤ ∑ _k : Fin q, (fiber kmax).card := Finset.sum_le_sum fun k _ => hmax k (Finset.mem_univ k)
        _ = q * (fiber kmax).card := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨∅, Subset.rfl, by simp [SimpleGraph.IsIndepSet], by simp⟩

end InducedPathsAndForests

/-! ## Section 2: Linear Single-Core Theorem -/

section LinearSingleCore

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Graph obtained by adding all edges of a matching `M : Fin r → V × V` to `G`. -/
def addMatching (G : SimpleGraph V) {r : ℕ} (M : Fin r → V × V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet (Set.range (fun j : Fin r => s((M j).1, (M j).2)))

omit [Fintype V] [DecidableEq V] in
lemma le_addMatching (G : SimpleGraph V) {r : ℕ} (M : Fin r → V × V) :
    G ≤ addMatching G M :=
  le_sup_left

omit [Fintype V] [DecidableEq V] in
lemma addMatching_adj_of_mem (G : SimpleGraph V) {r : ℕ} (M : Fin r → V × V)
    (j : Fin r) (hne : (M j).1 ≠ (M j).2) :
    (addMatching G M).Adj (M j).1 (M j).2 :=
  Or.inr ⟨⟨j, rfl⟩, hne⟩

omit [Fintype V] [DecidableEq V] in
lemma addMatching_zero (G : SimpleGraph V) (M : Fin 0 → V × V) :
    addMatching G M = G := by
  ext u v
  simp [addMatching]

omit [Fintype V] [DecidableEq V] in
lemma addMatching_one (G : SimpleGraph V) (u v : V) :
    addMatching G (fun _ : Fin 1 => (u, v)) = addEdge G u v := by
  ext a b
  simp [addMatching, addEdge, SimpleGraph.fromEdgeSet_adj]

/-- **Lemma (Chromatic exterior pools avoiding a forbidden set):**
In a noncomplete `(max 2 (2q - 1) + r)`-tough graph `G` (`q ≥ 1`), any `q`-colorable vertex set `E`
admits pairwise disjoint `2`-element neighbor pools `Q x ⊆ N_G(x) \ R` avoiding any forbidden set
`R` of size at most `2r`. -/
theorem linearSingleCore_hall_pools {G : SimpleGraph V} {q r : ℕ} (hq : 1 ≤ q)
    (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hτ : IsTough G ((max 2 (2 * q - 1) + r : ℕ) : ℝ))
    {E R : Finset V} (hcol : (G.induce (E : Set V)).Colorable q)
    (hR : R.card ≤ 2 * r) :
    ∃ Q : V → Finset V,
      (∀ x ∈ E, (Q x).card = 2) ∧
      (∀ x ∈ E, ∀ y ∈ Q x, G.Adj x y ∧ y ∉ R) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (Q x) (Q y)) := by
  classical
  let EType := ↥(E : Set V)
  let L : V → Finset V := fun x => G.neighborFinset x \ R
  let t : (EType × Fin 2) → Finset V := fun p => L p.1.1
  have hhall : ∀ S : Finset (EType × Fin 2), S.card ≤ (S.biUnion t).card := by
    intro S
    by_cases hS : S.Nonempty
    · let X : Finset V := (S.image Prod.fst).image Subtype.val
      have hXE : X ⊆ E := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
        exact x'.2
      have hXne : X.Nonempty := (hS.image Prod.fst).image Subtype.val
      have hSX : S.card ≤ 2 * X.card := by
        have hsub : S ⊆ (S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 2)) := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
        have hXcard : X.card = (S.image Prod.fst).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        calc S.card ≤ ((S.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin 2))).card :=
              Finset.card_le_card hsub
          _ = (S.image Prod.fst).card * 2 := by simp
          _ = 2 * X.card := by rw [hXcard]; ring
      let ΓX : Finset V := X.biUnion (fun x => G.neighborFinset x)
      have hΓX_sub : ΓX \ R ⊆ S.biUnion t := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyΓ, hyR⟩
        rcases Finset.mem_biUnion.mp hyΓ with ⟨x, hxX, hyx⟩
        rcases Finset.mem_image.mp hxX with ⟨x', hx'im, rfl⟩
        rcases Finset.mem_image.mp hx'im with ⟨p, hpS, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_sdiff.mpr ⟨hyx, hyR⟩⟩
      have hcard_main : 2 * X.card + 2 * r ≤ ΓX.card := by
        let Z : Finset V := X.filter (fun x => ∀ y ∈ X, ¬ G.Adj x y)
        let indepSets : Finset (Finset V) := X.powerset.filter (fun s => G.IsIndepSet (s : Set V))
        have hind_ne : indepSets.Nonempty :=
          ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset X, by simp [SimpleGraph.IsIndepSet]⟩⟩
        obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card hind_ne
        have hIX : I ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hI_mem).1
        have hI_ind : G.IsIndepSet (I : Set V) := (Finset.mem_filter.mp hI_mem).2
        have hI_pos : 1 ≤ I.card := by
          obtain ⟨x₀, hx₀⟩ := hXne
          have hsing : ({x₀} : Finset V) ∈ indepSets :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx₀),
              by simp [SimpleGraph.IsIndepSet]⟩
          simpa using hI_max {x₀} hsing
        have hZI : Z ⊆ I := by
          intro z hz
          by_contra hzI
          have hsub : insert z I ⊆ X := Finset.insert_subset (Finset.mem_filter.mp hz).1 hIX
          have hind' : G.IsIndepSet ((insert z I : Finset V) : Set V) := by
            intro u hu v hv huv hadj
            simp only [Finset.coe_insert, Set.mem_insert_iff] at hu hv
            rcases hu with rfl | huI <;> rcases hv with rfl | hvI
            · exact huv rfl
            · exact (Finset.mem_filter.mp hz).2 v (hIX hvI) hadj
            · exact (Finset.mem_filter.mp hz).2 u (hIX huI) hadj.symm
            · exact hI_ind huI hvI huv hadj
          have hmem' : insert z I ∈ indepSets :=
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hind'⟩
          have hle := hI_max (insert z I) hmem'
          rw [Finset.card_insert_of_notMem hzI] at hle
          omega
        obtain ⟨I', hI'_sub, hI'_ind, hI'_card⟩ :=
          exists_large_indep_of_colorable hcol (Finset.sdiff_subset.trans hXE)
        have hZI'_disj : Disjoint Z I' := Finset.disjoint_sdiff.mono_right hI'_sub
        have hZI'_ind : G.IsIndepSet ((Z ∪ I' : Finset V) : Set V) := by
          intro u hu v hv huv hadj
          simp only [Finset.coe_union, Set.mem_union] at hu hv
          rcases hu with huZ | huI' <;> rcases hv with hvZ | hvI'
          · exact (Finset.mem_filter.mp huZ).2 v (Finset.mem_filter.mp hvZ).1 hadj
          · exact (Finset.mem_filter.mp huZ).2 v (Finset.sdiff_subset (hI'_sub hvI')) hadj
          · exact (Finset.mem_filter.mp hvZ).2 u (Finset.sdiff_subset (hI'_sub huI')) hadj.symm
          · exact hI'_ind huI' hvI' huv hadj
        have hZI'_le : Z.card + I'.card ≤ I.card := by
          rw [← Finset.card_union_of_disjoint hZI'_disj]
          exact hI_max (Z ∪ I') (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset (Finset.filter_subset _ X)
              (hI'_sub.trans Finset.sdiff_subset)), hZI'_ind⟩)
        have hqa : X.card + (q - 1) * Z.card ≤ q * I.card := by
          have hsplit : (X \ Z).card + Z.card = X.card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ X)
          have hqZ : (q - 1) * Z.card + Z.card = q * Z.card := by
            have : (q - 1 + 1) * Z.card = q * Z.card := by congr 1; omega
            linarith
          nlinarith
        by_cases ha1 : I.card = 1
        · have hXle : X.card ≤ q := by nlinarith
          obtain ⟨x₀, hx₀⟩ := hXne
          have hdegR := hτ.minDegree_ge hnc x₀
          have hdeg_nat : 2 * (max 2 (2 * q - 1) + r) ≤ G.degree x₀ := by
            have h1 : ((2 * (max 2 (2 * q - 1) + r) : ℕ) : ℝ) ≤ (G.degree x₀ : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]; exact hdegR
            exact_mod_cast h1
          have hdeg_le : G.degree x₀ ≤ ΓX.card := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x => G.neighborFinset x) hx₀)
          have hq_le : q ≤ max 2 (2 * q - 1) := by omega
          omega
        · have ha2 : 2 ≤ I.card := by omega
          let ΓI : Finset V := I.biUnion (fun x => G.neighborFinset x)
          have hΓI_R := hτ.card_neighbor_indep_ge (by positivity) hnc
            (Finset.card_pos.mp (by omega)) hI_ind
          have hΓI_nat : (max 2 (2 * q - 1) + r) * I.card ≤ ΓI.card := by
            have h1 : (((max 2 (2 * q - 1) + r) * I.card : ℕ) : ℝ) ≤ (ΓI.card : ℝ) := by
              rw [Nat.cast_mul]; exact hΓI_R
            exact_mod_cast h1
          have hΓI_sub : ΓI ⊆ ΓX := Finset.biUnion_subset_biUnion_of_subset_left _ hIX
          by_cases hq1 : q = 1
          · subst hq1
            have hΓI_le : ΓI.card ≤ ΓX.card := Finset.card_le_card hΓI_sub
            have hmax1 : max 2 (2 * 1 - 1) = 2 := by decide
            rw [hmax1] at hΓI_nat
            have hXleI : X.card ≤ I.card := by omega
            nlinarith
          · have hq2 : 2 ≤ q := by omega
            have hmax2 : max 2 (2 * q - 1) = 2 * q - 1 := by omega
            rw [hmax2] at hΓI_nat
            have hIZ_sub : I \ Z ⊆ ΓX := by
              intro u hu
              rcases Finset.mem_sdiff.mp hu with ⟨huI, huZ⟩
              have huX : u ∈ X := hIX huI
              have hex : ∃ y ∈ X, G.Adj u y := by
                by_contra hno; push Not at hno
                exact huZ (Finset.mem_filter.mpr ⟨huX, hno⟩)
              obtain ⟨y, hyX, huy⟩ := hex
              exact Finset.mem_biUnion.mpr ⟨y, hyX, (G.mem_neighborFinset y u).mpr huy.symm⟩
            have hIZ_disj : Disjoint ΓI (I \ Z) := by
              rw [Finset.disjoint_left]
              intro u huΓ huIZ
              rcases Finset.mem_biUnion.mp huΓ with ⟨v, hvI, hvu⟩
              have hvadj : G.Adj v u := (G.mem_neighborFinset v u).mp hvu
              exact hI_ind (Finset.mem_coe.mpr hvI)
                (Finset.mem_coe.mpr (Finset.mem_sdiff.mp huIZ).1) hvadj.ne hvadj
            have hΓX_ge : ΓI.card + (I \ Z).card ≤ ΓX.card := by
              rw [← Finset.card_union_of_disjoint hIZ_disj]
              exact Finset.card_le_card (Finset.union_subset hΓI_sub hIZ_sub)
            have hIZ_add : (I \ Z).card + Z.card = I.card := Finset.card_sdiff_add_card_eq_card hZI
            have hmul_eq : (2 * q - 1 + r) * I.card + I.card = 2 * (q * I.card) + r * I.card := by
              have h1 : (2 * q - 1 + r + 1) * I.card = (2 * q + r) * I.card := by congr 1; omega
              nlinarith
            have hqZ : Z.card ≤ 2 * ((q - 1) * Z.card) := by
              have : 1 ≤ q - 1 := by omega
              nlinarith
            have hr2 : 2 * r ≤ r * I.card := by nlinarith
            omega
      have hsdiff_card : ΓX.card ≤ (ΓX \ R).card + R.card := by
        have h1 : ΓX ⊆ (ΓX \ R) ∪ R := fun y hy => by
          by_cases hyR : y ∈ R
          · exact Finset.mem_union_right _ hyR
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hyR⟩)
        exact le_trans (Finset.card_le_card h1) (Finset.card_union_le _ _)
      have hle_biU : (ΓX \ R).card ≤ (S.biUnion t).card := Finset.card_le_card hΓX_sub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let Q : V → Finset V := fun x =>
    if hx : x ∈ E then
      (Finset.univ : Finset (Fin 2)).image (fun d => f (⟨x, hx⟩, d))
    else ∅
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Q, dif_pos hx]
    have hinj : Function.Injective (fun d : Fin 2 => f (⟨x, hx⟩, d)) := fun d₁ d₂ h =>
      congrArg Prod.snd (hfinj h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy
    simp only [Q, dif_pos hx, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨d, rfl⟩
    have hmem := hfmem (⟨x, hx⟩, d)
    rcases Finset.mem_sdiff.mp hmem with ⟨hadj, hnotR⟩
    exact ⟨(G.mem_neighborFinset x _).mp hadj, hnotR⟩
  · intro x hx y hy hne
    simp only [Q, dif_pos hx, dif_pos hy]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨d₂, _, heq⟩
    have hp := hfinj heq
    exact hne (congrArg (fun p : EType × Fin 2 => p.1.1) hp).symm

/-- **Linear Single-Core Theorem (Prescribed Matching Extension):**
If `C` (`|C| ≥ 3`) carries a spanning complete multipartite subgraph whose parts all have size
at most `|C| / 3`, the exterior `E = V \ C` is `q`-colorable (`q ≥ 1`), and `G` is
`(max 2 (2q - 1) + r)`-tough, then for any matching `M` of `r` disjoint vertex pairs, `G + M`
admits a Hamilton cycle containing every edge of `M`. -/
theorem linearSingleCore_prescribedMatching {κ : Type*} [DecidableEq κ]
    {G : SimpleGraph V} {C : Finset V} (color : V → κ)
    (hC_card : 3 ≤ C.card)
    (hC_adj : ∀ u ∈ C, ∀ v ∈ C, color u ≠ color v → G.Adj u v)
    (hC_part : ∀ j : κ, 3 * (C.filter (fun v => color v = j)).card ≤ C.card)
    {q r : ℕ} (hq : 1 ≤ q)
    (hE_col : (G.induce ((Finset.univ \ C : Finset V) : Set V)).Colorable q)
    (htough : IsTough G ((max 2 (2 * q - 1) + r : ℕ) : ℝ))
    (M : Fin r → V × V)
    (hM_ne : ∀ j : Fin r, (M j).1 ≠ (M j).2)
    (hM_disj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ →
      Disjoint ({(M j₁).1, (M j₁).2} : Finset V) {(M j₂).1, (M j₂).2}) :
    ∃ L : List V,
      IsHamiltonCycleList (addMatching G M) L ∧
      ∀ j : Fin r, CyclicContainsPath L [(M j).1, (M j).2] := by
  classical
  let Gplus : SimpleGraph V := addMatching G M
  -- Case 1: `G` is complete.
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · have hV_card : 3 ≤ (Finset.univ : Finset V).card :=
      le_trans hC_card (Finset.card_le_univ C)
    let 𝒲 : List (List V) := (List.finRange r).map (fun j => [(M j).1, (M j).2])
    have hpart_univ : ∀ v : V, 3 * ((Finset.univ : Finset V).filter (fun x => x = v)).card ≤
        (Finset.univ : Finset V).card := by
      intro v
      have h1 : ((Finset.univ : Finset V).filter (fun x => x = v)).card = 1 := by
        have heq : (Finset.univ : Finset V).filter (fun x => x = v) = {v} := by ext x; simp
        rw [heq, Finset.card_singleton]
      omega
    obtain ⟨L, hL, hL_pres⟩ := uniform_multipartite_absorption Gplus (Finset.univ : Finset V) id
      hV_card (fun u _ v _ hne => le_addMatching G M (hcomp u v hne)) hpart_univ 𝒲
      (fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp)
      (fun p hp => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp [hM_ne j])
      (fun p hp => by
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        simp [Gplus, addMatching_adj_of_mem G M j (hM_ne j)])
      (fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun p hp v hv => by rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; simp at hv)
      (by
        rw [List.pairwise_map]
        refine (List.nodup_finRange r).imp fun hne => ?_
        simpa [List.toFinset_cons, List.toFinset_nil] using hM_disj _ _ hne)
      (fun v hv => absurd (Finset.mem_univ v) hv)
    exact ⟨L, hL, fun j => hL_pres _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)⟩
  -- Case 2: `G` is noncomplete.
  push Not at hcomp
  let E : Finset V := Finset.univ \ C
  let R : Finset V := Finset.univ.biUnion (fun j : Fin r => ({(M j).1, (M j).2} : Finset V))
  have hR_card : R.card ≤ 2 * r := by
    calc R.card ≤ ∑ j : Fin r, ({(M j).1, (M j).2} : Finset V).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin r, 2 := Finset.sum_le_sum fun j _ => by
          rw [Finset.card_pair (hM_ne j)]
      _ = 2 * r := by simp [mul_comm]
  obtain ⟨Q, hQ_card, hQ_adjR, hQ_disj⟩ :=
    linearSingleCore_hall_pools hq hcomp htough hE_col hR_card
  -- Build binary digraph `D` on `E ⊔ C`.
  let D : BinaryDigraph V :=
    { E' := E
      C' := C
      out := fun x => if x ∈ E then Q x else ∅
      disj_EC := Finset.disjoint_sdiff.symm
      out_card := fun x hx => by simp [hx, hQ_card x hx]
      out_sub := fun x _ y _ => by
        by_cases hyC : y ∈ C
        · exact Finset.mem_union_right _ hyC
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyC⟩)
      out_loopless := fun x hx hmem => by
        simp only [if_pos hx] at hmem
        exact (hQ_adjR x hx x hmem).1.ne rfl
      out_disj := fun x hx y hy hne => by
        simp only [if_pos hx, if_pos hy]
        exact hQ_disj x hx y hy hne }
  have hD_le_G : D.underlyingGraph ≤ G := by
    intro a b hab
    rcases hab with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simp only [D, if_pos ha] at hb
      exact (hQ_adjR a ha b hb).1
    · simp only [D, if_pos hb] at ha
      exact (hQ_adjR b hb a ha).1.symm
  have hD_le : D.underlyingGraph ≤ Gplus := hD_le_G.trans (le_addMatching G M)
  have hR_sub_roots : R ⊆ D.roots := by
    intro v hv
    rw [D.mem_roots_iff]
    refine ⟨?_, ?_⟩
    · by_cases hvC : v ∈ C
      · exact Finset.mem_union_right _ hvC
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩)
    · intro x hx hvout
      simp only [D, if_pos hx] at hvout
      exact (hQ_adjR x hx v hvout).2 hv
  obtain ⟨_, openClosed, openPath, closedRem,
    hOC_pw, hOC_disj_OP, hOP_end, _, hCR_pw, hR_disj, hCR_disj_R, hInt_cover, _⟩ :=
    cyclic_binary_digraph_cover D R hR_sub_roots
  have hM1_R : ∀ j : Fin r, (M j).1 ∈ R := fun j =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_insert_self _ _⟩
  have hM2_R : ∀ j : Fin r, (M j).2 ∈ R := fun j =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  -- For each matching edge `j`, join the open paths at `(M j).1` and `(M j).2` via `M j`.
  let mkEdgePath : Fin r → CorePath Gplus C := fun j =>
    let p1 := (openPath (M j).1 (hM1_R j)).mono hD_le
    let p2 := (openPath (M j).2 (hM2_R j)).mono hD_le
    have hdisj12 : Disjoint p1.vertSet p2.vertSet :=
      (hR_disj (M j).1 (hM1_R j) (M j).2 (hM2_R j) (hM_ne j)).mono
        Finset.subset_union_right Finset.subset_union_right
    have hadj12 : Gplus.Adj p1.endVert p2.endVert := by
      simp only [p1, p2, OpenPath.mono_endVert, hOP_end]
      exact addMatching_adj_of_mem G M j (hM_ne j)
    CorePath.joinOpen p1 p2 hdisj12 hadj12
  have hmk_vertSet : ∀ j : Fin r,
      (mkEdgePath j).vertSet =
        (openPath (M j).1 (hM1_R j)).vertSet ∪ (openPath (M j).2 (hM2_R j)).vertSet := fun j => by
    simp [mkEdgePath, CorePath.joinOpen_vertSet]
  have hmk_intSet : ∀ j : Fin r,
      (mkEdgePath j).internalSet =
        ((openPath (M j).1 (hM1_R j)).vertSet \ C) ∪
        ((openPath (M j).2 (hM2_R j)).vertSet \ C) := fun j => by
    simp [mkEdgePath, CorePath.joinOpen_internalSet]
  have hmk_infix : ∀ j : Fin r, [(M j).1, (M j).2] <:+: (mkEdgePath j).verts := by
    intro j
    let p1 := openPath (M j).1 (hM1_R j)
    let p2 := openPath (M j).2 (hM2_R j)
    have h1 : p1.verts = p1.verts.dropLast ++ [(M j).1] := by
      have := (List.dropLast_append_getLast p1.ne_nil).symm
      rwa [show p1.verts.getLast p1.ne_nil = (M j).1 from hOP_end (M j).1 (hM1_R j)] at this
    have h2 : p2.verts.reverse = (M j).2 :: p2.verts.dropLast.reverse := by
      have := (List.dropLast_append_getLast p2.ne_nil).symm
      rw [show p2.verts.getLast p2.ne_nil = (M j).2 from hOP_end (M j).2 (hM2_R j)] at this
      conv_lhs => rw [this]
      simp
    refine ⟨p1.verts.dropLast, p2.verts.dropLast.reverse, ?_⟩
    change p1.verts.dropLast ++ [(M j).1, (M j).2] ++ p2.verts.dropLast.reverse =
      p1.verts ++ p2.verts.reverse
    rw [h1, h2]
    simp [List.append_assoc]
  -- Assemble all paths in `Gplus`: matched paths + openClosed for each `v ∈ R` + closedRem.
  let edgePaths : List (CorePath Gplus C) := (List.finRange r).map mkEdgePath
  let ocOf : V → List (CorePath Gplus C) := fun v =>
    if hv : v ∈ R then (openClosed v hv).map (CorePath.mono hD_le) else []
  let ocPaths : List (CorePath Gplus C) := R.toList.flatMap ocOf
  let crPaths : List (CorePath Gplus C) := closedRem.map (CorePath.mono hD_le)
  let 𝒲_cp : List (CorePath Gplus C) := edgePaths ++ ocPaths ++ crPaths
  -- Pairwise disjointness helpers.
  have hedge_pw : edgePaths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange r).imp fun {j₁ j₂} hne => ?_
    rw [hmk_vertSet j₁, hmk_vertSet j₂]
    have hd := hM_disj j₁ j₂ hne
    have h11 : (M j₁).1 ≠ (M j₂).1 := fun h =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
    have h12 : (M j₁).1 ≠ (M j₂).2 := fun h =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _)
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h21 : (M j₁).2 ≠ (M j₂).1 := fun h =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ Finset.mem_insert_self _ _)
    have h22 : (M j₁).2 ≠ (M j₂).2 := fun h =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨(hR_disj _ _ _ _ h11).mono Finset.subset_union_right Finset.subset_union_right,
         (hR_disj _ _ _ _ h12).mono Finset.subset_union_right Finset.subset_union_right⟩,
       Finset.disjoint_union_right.mpr
        ⟨(hR_disj _ _ _ _ h21).mono Finset.subset_union_right Finset.subset_union_right,
         (hR_disj _ _ _ _ h22).mono Finset.subset_union_right Finset.subset_union_right⟩⟩
  have hoc_verts : ∀ L : List V,
      pathListVerts (L.flatMap ocOf) = L.toFinset.biUnion (fun v => pathListVerts (ocOf v)) := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih => simp [pathListVerts_append, ih]
  have hoc_pw_gen : ∀ L : List V, L.Nodup →
      (L.flatMap ocOf).Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons v L ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      refine pairwise_disj_append ?_ (ih hnd.2) ?_
      · dsimp only [ocOf]
        split_ifs with hv
        · exact pairwise_disj_map_mono hD_le (hOC_pw v hv)
        · exact List.Pairwise.nil
      · rw [hoc_verts]
        rw [Finset.disjoint_biUnion_right]
        intro w hw
        have hvw : v ≠ w := fun h => hnd.1 (h ▸ List.mem_toFinset.mp hw)
        dsimp only [ocOf]
        split_ifs with hv hwR
        · rw [pathListVerts_map_mono, pathListVerts_map_mono]
          exact (hR_disj v hv w hwR hvw).mono Finset.subset_union_left Finset.subset_union_left
        · simp
        · simp
        · simp
  have hoc_pw : ocPaths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    hoc_pw_gen R.toList (Finset.nodup_toList R)
  have hcr_pw : crPaths.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    pairwise_disj_map_mono hD_le hCR_pw
  have hdisj_edge_oc : Disjoint (pathListVerts edgePaths) (pathListVerts ocPaths) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_pathListVerts.mp hx1 with ⟨p, hp, hxp⟩
    rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
    rw [hoc_verts] at hx2
    rcases Finset.mem_biUnion.mp hx2 with ⟨w, hw, hxw⟩
    have hwR : w ∈ R := Finset.mem_toList.mp (List.mem_toFinset.mp hw)
    simp only [ocOf, dif_pos hwR, pathListVerts_map_mono] at hxw
    rw [hmk_vertSet j, Finset.mem_union] at hxp
    rcases hxp with hx_1 | hx_2
    · by_cases heq : (M j).1 = w
      · subst heq
        exact Finset.disjoint_left.mp (hOC_disj_OP _ hwR) hxw hx_1
      · exact Finset.disjoint_left.mp (hR_disj _ (hM1_R j) w hwR heq)
          (Finset.mem_union_right _ hx_1) (Finset.mem_union_left _ hxw)
    · by_cases heq : (M j).2 = w
      · subst heq
        exact Finset.disjoint_left.mp (hOC_disj_OP _ hwR) hxw hx_2
      · exact Finset.disjoint_left.mp (hR_disj _ (hM2_R j) w hwR heq)
          (Finset.mem_union_right _ hx_2) (Finset.mem_union_left _ hxw)
  have hdisj_eoc_cr : Disjoint (pathListVerts (edgePaths ++ ocPaths)) (pathListVerts crPaths) := by
    rw [pathListVerts_append, pathListVerts_map_mono]
    refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases mem_pathListVerts.mp hx1 with ⟨p, hp, hxp⟩
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
      rw [hmk_vertSet j, Finset.mem_union] at hxp
      rcases hxp with hx1' | hx2'
      · exact Finset.disjoint_left.mp (hCR_disj_R _ (hM1_R j)) hx2 (Finset.mem_union_right _ hx1')
      · exact Finset.disjoint_left.mp (hCR_disj_R _ (hM2_R j)) hx2 (Finset.mem_union_right _ hx2')
    · rw [hoc_verts, Finset.disjoint_biUnion_left]
      intro w hw
      have hwR : w ∈ R := Finset.mem_toList.mp (List.mem_toFinset.mp hw)
      simp only [ocOf, dif_pos hwR, pathListVerts_map_mono]
      exact (hCR_disj_R w hwR).symm.mono_left Finset.subset_union_left
  have h𝒲_cp_pw : 𝒲_cp.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    pairwise_disj_append (pairwise_disj_append hedge_pw hoc_pw hdisj_edge_oc) hcr_pw hdisj_eoc_cr
  -- Verify internal vertices cover `E`.
  have hoc_int : ∀ L : List V,
      pathListInternals (L.flatMap ocOf) =
        L.toFinset.biUnion (fun v => pathListInternals (ocOf v)) := by
    intro L
    induction L with
    | nil => simp
    | cons v L ih => simp [pathListInternals_append, ih]
  have hedge_int : ∀ x : V, x ∈ pathListInternals edgePaths ↔
      ∃ j : Fin r, x ∈ (mkEdgePath j).internalSet := by
    intro x
    have haux : ∀ L : List (Fin r),
        x ∈ pathListInternals (L.map mkEdgePath) ↔ ∃ j ∈ L, x ∈ (mkEdgePath j).internalSet := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih => simp [pathListInternals_cons, ih]
    simpa [edgePaths] using haux (List.finRange r)
  have h𝒲_cp_int : pathListInternals 𝒲_cp = E := by
    change pathListInternals 𝒲_cp = D.E'
    rw [← hInt_cover]
    ext x
    simp only [𝒲_cp, ocPaths, pathListInternals_append, hoc_int, crPaths,
      pathListInternals_map_mono, Finset.mem_union, hedge_int, Finset.mem_biUnion,
      List.mem_toFinset, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ((⟨j, hxj⟩ | ⟨v, hvR, hxv⟩) | hcr)
      · rw [hmk_intSet j, Finset.mem_union] at hxj
        rcases hxj with h1 | h2
        · exact Or.inr ⟨(M j).1, hM1_R j, Or.inr h1⟩
        · exact Or.inr ⟨(M j).2, hM2_R j, Or.inr h2⟩
      · simp only [ocOf, dif_pos hvR, pathListInternals_map_mono] at hxv
        exact Or.inr ⟨v, hvR, Or.inl hxv⟩
      · exact Or.inl hcr
    · rintro (hcr | ⟨v, hvR, hoc | hop⟩)
      · exact Or.inr hcr
      · exact Or.inl (Or.inr ⟨v, hvR, by simp [ocOf, dif_pos hvR, hoc]⟩)
      · rcases Finset.mem_biUnion.mp hvR with ⟨j, _, hvj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
        rcases hvj with rfl | rfl
        · exact Or.inl (Or.inl ⟨j, by rw [hmk_intSet j]; exact Finset.mem_union_left _ hop⟩)
        · exact Or.inl (Or.inl ⟨j, by rw [hmk_intSet j]; exact Finset.mem_union_right _ hop⟩)
  -- Convert `𝒲_cp` to `List (List V)` and invoke `uniform_multipartite_absorption`.
  let 𝒲 : List (List V) := 𝒲_cp.map (fun p => p.verts)
  obtain ⟨L, hL, hL_pres⟩ := uniform_multipartite_absorption Gplus C color hC_card
    (fun u hu v hv hne => le_addMatching G M (hC_adj u hu v hv hne)) hC_part 𝒲
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.two_le_length)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.nodup)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.chain)
    (fun p hp hne => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.head_mem, q.last_mem⟩)
    (fun p hp v hv => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.internal_not_mem v hv)
    (by
      rw [List.pairwise_map]
      exact h𝒲_cp_pw.imp fun h => h)
    (fun v hv => by
      have hvE : v ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [← h𝒲_cp_int] at hvE
      have hex : ∃ q ∈ 𝒲_cp, v ∈ q.verts := by
        have haux : ∀ M : List (CorePath Gplus C), v ∈ pathListInternals M → ∃ q ∈ M, v ∈ q.verts := by
          intro M
          induction M with
          | nil => intro h; simp at h
          | cons q qs ih =>
            intro h
            simp only [pathListInternals_cons, Finset.mem_union] at h
            rcases h with hvq | hvqs
            · exact ⟨q, List.mem_cons_self, List.mem_toFinset.mp (q.internalSet_sub_vertSet hvq)⟩
            · obtain ⟨r, hr, hvr⟩ := ih hvqs
              exact ⟨r, List.mem_cons_of_mem _ hr, hvr⟩
        exact haux 𝒲_cp hvE
      obtain ⟨q, hq, hvq⟩ := hex
      exact mem_listPathVerts.mpr ⟨q.verts, List.mem_map_of_mem hq, hvq⟩)
  refine ⟨L, hL, fun j => ?_⟩
  have hj_mem : (mkEdgePath j).verts ∈ 𝒲 :=
    List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  exact cyclicContainsPath_of_infix (hL_pres _ hj_mem) (hmk_infix j)

/-- **Linear Single-Core Corollary (Hamiltonicity, `r = 0`):** -/
theorem linearSingleCore_hamiltonian {κ : Type*} [DecidableEq κ]
    {G : SimpleGraph V} {C : Finset V} (color : V → κ)
    (hC_card : 3 ≤ C.card)
    (hC_adj : ∀ u ∈ C, ∀ v ∈ C, color u ≠ color v → G.Adj u v)
    (hC_part : ∀ j : κ, 3 * (C.filter (fun v => color v = j)).card ≤ C.card)
    {q : ℕ} (hq : 1 ≤ q)
    (hE_col : (G.induce ((Finset.univ \ C : Finset V) : Set V)).Colorable q)
    (htough : IsTough G ((max 2 (2 * q - 1) : ℕ) : ℝ)) :
    G.IsHamiltonian := by
  have htough' : IsTough G ((max 2 (2 * q - 1) + 0 : ℕ) : ℝ) := by simpa using htough
  obtain ⟨L, hL, _⟩ := linearSingleCore_prescribedMatching color hC_card hC_adj hC_part hq hE_col
    htough' Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  rw [addMatching_zero] at hL
  exact isHamiltonian_of_isHamiltonCycleList hL

/-- **Linear Single-Core Corollary (Hamilton-connectedness, `r = 1`):** -/
theorem linearSingleCore_hamiltonConnected {κ : Type*} [DecidableEq κ]
    {G : SimpleGraph V} {C : Finset V} (color : V → κ)
    (hC_card : 3 ≤ C.card)
    (hC_adj : ∀ u ∈ C, ∀ v ∈ C, color u ≠ color v → G.Adj u v)
    (hC_part : ∀ j : κ, 3 * (C.filter (fun v => color v = j)).card ≤ C.card)
    {q : ℕ} (hq : 1 ≤ q)
    (hE_col : (G.induce ((Finset.univ \ C : Finset V) : Set V)).Colorable q)
    (htough : IsTough G ((max 2 (2 * q - 1) + 1 : ℕ) : ℝ)) :
    IsHamiltonConnected G := by
  intro u v huv
  obtain ⟨L, hL, hL_pres⟩ := linearSingleCore_prescribedMatching color hC_card hC_adj hC_part hq
    hE_col htough (fun _ : Fin 1 => (u, v)) (fun _ => huv) (fun j₁ j₂ hne =>
      absurd (Subsingleton.elim j₁ j₂) hne)
  rw [addMatching_one] at hL
  exact hamiltonPath_of_cycle_with_edge huv hL (hL_pres 0)

end LinearSingleCore

/-! ## Section 3: Mixed-Pool Criterion (Theorem 2.14) -/

section MixedPoolCriterion

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Core-order threshold `m₀ = 8 · M_5 = 8 · 6 · (5 c_conn + d_conn)`
(equals `1728` when `c_conn = 6, d_conn = 6`). -/
def mixedPoolCoreOrder (c_conn d_conn : ℕ) : ℕ :=
  8 * (6 * (c_conn * 5 + d_conn))

/-- Toughness threshold `T₀ = max(m₀, a + (6ℓ + 20) w)` of the Mixed-Pool Criterion. -/
def mixedPoolThreshold (c_conn d_conn a ℓ w : ℕ) : ℕ :=
  max (mixedPoolCoreOrder c_conn d_conn) (a + (6 * ℓ + 20) * w)

lemma mixedPoolCoreOrder_six_six : mixedPoolCoreOrder 6 6 = 1728 := rfl

lemma mixedPoolCoreOrder_ge {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) :
    240 ≤ mixedPoolCoreOrder c_conn d_conn := by
  unfold mixedPoolCoreOrder; omega

/-- An induced core-to-core path in `H` with respect to cores `P`: a simple core-to-core path
that induces a path (no chords) in `H`. -/
def IsInducedCorePath {N : ℕ} (H : SimpleGraph V) (P : Fin N → Finset V) (p : List V) : Prop :=
  IsSimpleCorePath H P p ∧
  ∀ (i j : Fin p.length), H.Adj p[i] p[j] ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

omit [Fintype V] [DecidableEq V] in
private lemma walk_support_isChain_pf {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support.IsChain G.Adj := by
  induction w with
  | nil => simp
  | cons h q ih =>
    cases q with
    | nil => simp [h]
    | cons h' r =>
      simp only [SimpleGraph.Walk.support_cons, List.isChain_cons_cons] at ih ⊢
      exact ⟨h, ih⟩

omit [Fintype V] [DecidableEq V] in
private lemma two_le_walk_support_length_pf {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : 2 ≤ w.support.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ q =>
    have hq : 1 ≤ q.support.length := List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)
    simp only [SimpleGraph.Walk.support_cons, List.length_cons]
    omega

omit [Fintype V] in
private lemma fracCorePath_isSimpleCorePath_pf {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (p : FracCorePath G P) :
    IsSimpleCorePath G P p.path.1.support := by
  have hne_sv : p.startVert ≠ p.endVert := fun heq =>
    Finset.disjoint_left.mp (hP_disj p.startCore p.endCore p.cores_ne)
      p.startVert_mem (heq ▸ p.endVert_mem)
  have hlen : 2 ≤ p.path.1.support.length := two_le_walk_support_length_pf p.path.1 hne_sv
  have hne : p.path.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.path.1
  have hhd_val : p.path.1.support.head hne = p.startVert := SimpleGraph.Walk.head_support p.path.1
  have hgl_val : p.path.1.support.getLast hne = p.endVert := SimpleGraph.Walk.getLast_support p.path.1
  have hhd : p.path.1.support.head? = some p.startVert := by
    rw [List.head?_eq_some_head hne, hhd_val]
  have hgl : p.path.1.support.getLast? = some p.endVert := by
    rw [List.getLast?_eq_some_getLast hne, hgl_val]
  refine ⟨p.path.2.support_nodup, walk_support_isChain_pf p.path.1, hlen,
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
private lemma pathCrossesPartition_fracCorePath_iff_pf {G : SimpleGraph V} {N : ℕ}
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

/-- Convert an `IsSimpleCorePath` into an `AlternatingComb.CorePath`. -/
private def toCombCorePath_pf {G : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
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
private lemma coreDeg_eq_corePathDeg_pf {G : SimpleGraph V} {N : ℕ} (P : Fin N → Finset V)
    (𝒲 : List (CorePath G (Finset.univ.biUnion P)))
    (hpw : 𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (i : Fin N) :
    coreDeg P 𝒲 i = corePathDeg P (𝒲.map (fun p => p.verts)) i := by
  induction 𝒲 with
  | nil => simp [coreDeg, corePathDeg, pathListEndpoints]
  | cons p L ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj_pL, hpwL⟩
    have hdisj_ep : Disjoint (p.endpoints ∩ P i) (pathListEndpoints L ∩ P i) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvp : v ∈ p.vertSet := p.endpoints_sub_vertSet (Finset.mem_inter.mp hv1).1
      have hvL : v ∈ pathListVerts L := pathListEndpoints_sub_verts L (Finset.mem_inter.mp hv2).1
      rcases mem_pathListVerts.mp hvL with ⟨q, hqL, hvq⟩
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
          exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [hsub, Finset.card_pair hne_se, if_pos hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.startVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hv⟩ => h.elim id (fun h' => absurd (h' ▸ hv) he), fun h => ⟨Or.inl h, h ▸ hs⟩⟩
        rw [hsub, Finset.card_singleton, if_pos hs, if_neg he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.endVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hv⟩ => h.elim (fun h' => absurd (h' ▸ hv) hs) id, fun h => ⟨Or.inr h, h ▸ he⟩⟩
        rw [hsub, Finset.card_singleton, if_neg hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hv <;> contradiction
        rw [hsub, Finset.card_empty, if_neg hs, if_neg he]
    have hstep : coreDeg P (p :: L) i = (p.endpoints ∩ P i).card + coreDeg P L i := by
      unfold coreDeg
      have hpe : pathListEndpoints (p :: L) = p.endpoints ∪ pathListEndpoints L := rfl
      rw [hpe, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj_ep]
    rw [hstep, hcard_p, ih hpwL]
    simp only [corePathDeg, List.map_cons, List.sum_cons, dif_pos p.ne_nil]

omit [Fintype V] in
private lemma pathListVerts_eq_listPathVerts_pf {G : SimpleGraph V} {C : Finset V}
    (L : List (CorePath G C)) :
    pathListVerts L = listPathVerts (L.map (fun p => p.verts)) := by
  induction L with
  | nil => simp [pathListVerts, listPathVerts]
  | cons p L ih =>
    simp only [pathListVerts_cons, List.map_cons, listPathVerts, List.foldr_cons]
    change p.vertSet ∪ pathListVerts L = p.verts.toFinset ∪ listPathVerts (L.map (fun q => q.verts))
    rw [ih]; rfl

omit [Fintype V] in
private lemma pathCoreGraph_connected_of_coreGraph_pf {G : SimpleGraph V} {N : ℕ} (hN : 1 ≤ N)
    {P : Fin N → Finset V} {𝒲 : List (CorePath G (Finset.univ.biUnion P))}
    (hconn : (coreGraph hN P 𝒲).Connected) :
    (pathCoreGraph P (𝒲.map (fun p => p.verts))).Connected := by
  have hle : coreGraph hN P 𝒲 ≤ pathCoreGraph P (𝒲.map (fun p => p.verts)) := by
    intro i j ⟨hne, p, hp, hdir⟩
    refine ⟨hne, p.verts, List.mem_map_of_mem hp, p.ne_nil, ?_⟩
    rcases hdir with ⟨hs, he⟩ | ⟨hs, he⟩
    · left
      exact ⟨hs ▸ mem_core_coreOf hN p.startVert_mem_C, he ▸ mem_core_coreOf hN p.endVert_mem_C⟩
    · right
      exact ⟨hs ▸ mem_core_coreOf hN p.startVert_mem_C, he ▸ mem_core_coreOf hN p.endVert_mem_C⟩
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.Connected.mk fun a b => (hconn a b).mono hle

omit [Fintype V] [DecidableEq V] in
/-- Shorten any simple path in `H` to an induced path inside its vertex set with identical endpoints. -/
private lemma shorten_to_induced_path {H : SimpleGraph V} :
    ∀ (n : ℕ) (p : List V), p.length ≤ n → p.Nodup → p.IsChain H.Adj → 2 ≤ p.length →
      ∃ q : List V,
        q.Nodup ∧ q.IsChain H.Adj ∧ 2 ≤ q.length ∧
        q.head? = p.head? ∧ q.getLast? = p.getLast? ∧
        (∀ v ∈ q, v ∈ p) ∧
        (∀ i j : Fin q.length, H.Adj q[i] q[j] ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hlen hnd hch h2
    by_cases hind : ∀ i j : Fin p.length, H.Adj p[i] p[j] ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
    · exact ⟨p, hnd, hch, h2, rfl, rfl, fun _ h => h, hind⟩
    · push Not at hind
      have hadj_consec : ∀ i j : Fin p.length,
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) → H.Adj p[i] p[j] := by
        intro i j hor
        have hch_idx := List.isChain_iff_getElem.mp hch
        rcases hor with hij | hji
        · have := hch_idx i.1 (by omega)
          simpa [hij] using this
        · have := hch_idx j.1 (by omega)
          exact (by simpa [hji] using this : H.Adj p[j] p[i]).symm
      have hchord : ∃ i j : Fin p.length, i.1 + 1 < j.1 ∧ H.Adj p[i] p[j] := by
        obtain ⟨i, j, hnot⟩ := hind
        have h1 : H.Adj p[i] p[j] ∧ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1 := by
          rcases hnot with h | ⟨hnadj, hor⟩
          · exact h
          · exact absurd (hadj_consec i j hor) hnadj
        have hne : i.1 ≠ j.1 := fun heq => h1.1.ne (congrArg (fun k : Fin p.length => p[k]) (Fin.ext heq))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨i, j, by omega, h1.1⟩
        · exact ⟨j, i, by omega, h1.1.symm⟩
      obtain ⟨i, j, hij, hadj_ij⟩ := hchord
      let p' : List V := p.take (i.1 + 1) ++ p.drop j.1
      have htk_len : (p.take (i.1 + 1)).length = i.1 + 1 := List.length_take_of_le (by omega)
      have hdr_len : (p.drop j.1).length = p.length - j.1 := List.length_drop
      have hp'_len : p'.length = (i.1 + 1) + (p.length - j.1) := by
        simp [p', htk_len, hdr_len]
      have hp'_lt : p'.length < n := by have := j.2; omega
      have hp'_2 : 2 ≤ p'.length := by have := j.2; omega
      have htk_ne : p.take (i.1 + 1) ≠ [] := by
        intro h; have := congrArg List.length h; simp [htk_len] at this
      have hdr_ne : p.drop j.1 ≠ [] := by
        intro h; have := congrArg List.length h; rw [hdr_len, List.length_nil] at this
        have := j.2; omega
      have hp'_nd : p'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hnd.take, hnd.drop, fun x hx y hy hxy => ?_⟩
        subst hxy
        obtain ⟨k₁, hk₁, hx₁⟩ := List.mem_iff_getElem.mp hx
        obtain ⟨k₂, hk₂, hx₂⟩ := List.mem_iff_getElem.mp hy
        rw [List.getElem_take] at hx₁
        rw [List.getElem_drop] at hx₂
        have heq := (List.Nodup.getElem_inj_iff hnd).mp (hx₁.trans hx₂.symm)
        omega
      have hp'_ch : p'.IsChain H.Adj := by
        refine (hch.take (i.1 + 1)).append (hch.drop j.1) ?_
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast htk_ne, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_eq_some_head hdr_ne, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        have hx_eq : (p.take (i.1 + 1)).getLast htk_ne = p[i] := by
          rw [List.getLast_eq_getElem, List.getElem_take]
          congr 1; omega
        have hy_eq : (p.drop j.1).head hdr_ne = p[j] := by
          rw [List.head_eq_getElem_zero, List.getElem_drop]
          congr 1
        rw [hx_eq, hy_eq]
        exact hadj_ij
      have hp_ne : p ≠ [] := by intro h; simp [h] at h2
      have hp'_hd : p'.head? = p.head? := by
        rw [List.head?_append_of_ne_nil _ htk_ne, List.head?_eq_some_head htk_ne,
          List.head?_eq_some_head hp_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero,
          List.getElem_take]
      have hp'_gl : p'.getLast? = p.getLast? := by
        rw [List.getLast?_append_of_ne_nil _ hdr_ne, List.getLast?_eq_some_getLast hdr_ne,
          List.getLast?_eq_some_getLast hp_ne, List.getLast_eq_getElem, List.getLast_eq_getElem,
          List.getElem_drop]
        congr 2; have := j.2; omega
      have hp'_sub : ∀ v ∈ p', v ∈ p := by
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      obtain ⟨q, hq_nd, hq_ch, hq_2, hq_hd, hq_gl, hq_sub, hq_ind⟩ :=
        ih p'.length hp'_lt p' le_rfl hp'_nd hp'_ch hp'_2
      exact ⟨q, hq_nd, hq_ch, hq_2, hq_hd.trans hp'_hd, hq_gl.trans hp'_gl,
        fun v hv => hp'_sub v (hq_sub v hv), hq_ind⟩

omit [Fintype V] in
/-- Shorten a simple core-to-core path into an induced core-to-core path inside its vertex set,
preserving its endpoints and core-to-core structure. -/
private lemma shorten_core_path {H : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
    {p : List V} (hp : IsSimpleCorePath H P p) :
    ∃ q : List V,
      IsInducedCorePath H P q ∧
      q.head? = p.head? ∧ q.getLast? = p.getLast? ∧
      ∀ v ∈ q, v ∈ p := by
  obtain ⟨q, hq_nd, hq_ch, hq_2, hq_hd, hq_gl, hq_sub, hq_ind⟩ :=
    shorten_to_induced_path p.length p le_rfl hp.1 hp.2.1 hp.2.2.1
  have hq_simple : IsSimpleCorePath H P q := by
    refine ⟨hq_nd, hq_ch, hq_2, ?_, ?_⟩
    · rcases hp.2.2.2.1 with ⟨a, b, hab, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
      exact ⟨a, b, hab, ⟨u, hu, hq_hd.trans hhu⟩, ⟨v, hv, hq_gl.trans hhv⟩⟩
    · intro v hv
      have hq_ne : q ≠ [] := by intro h; simp [h] at hq_2
      have hp_ne : p ≠ [] := isSimpleCorePath_ne_nil hp
      have hq_dec := list_decomp_of_two_le hq_2
      have hq_nd' := hq_nd
      rw [hq_dec, List.nodup_cons] at hq_nd'
      have hv_in_q : v ∈ q := by
        rw [hq_dec]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
      have hv_ne_hd : v ≠ p.head hp_ne := by
        have hhd_eq : q.head hq_ne = p.head hp_ne :=
          Option.some.inj ((List.head?_eq_some_head hq_ne).symm.trans (hq_hd.trans (List.head?_eq_some_head hp_ne)))
        rw [← hhd_eq]
        intro heq; exact hq_nd'.1 (heq ▸ List.mem_append_left _ hv)
      have hv_ne_gl : v ≠ p.getLast hp_ne := by
        have hgl_eq : q.getLast hq_ne = p.getLast hp_ne :=
          Option.some.inj ((List.getLast?_eq_some_getLast hq_ne).symm.trans
            (hq_gl.trans (List.getLast?_eq_some_getLast hp_ne)))
        rw [← hgl_eq]
        have hnd_app := List.nodup_append.mp hq_nd'.2
        intro heq
        exact hnd_app.2.2 v hv (q.getLast hq_ne) (by simp) heq
      have hv_in_p : v ∈ p := hq_sub v hv_in_q
      rcases (isSimpleCorePath_mem_decomp hp).mp hv_in_p with h1 | h2 | h3
      · exact absurd h1 hv_ne_hd
      · exact hp.2.2.2.2 v h2
      · exact absurd h3 hv_ne_gl
  exact ⟨q, ⟨hq_simple, hq_ind⟩, hq_hd, hq_gl, hq_sub⟩

omit [Fintype V] in
/-- Convert a list-indexed family of `M` `IsSimpleCorePath` spanning trees into `IsSpanningTree`s
on `(t : Fin M) × Fin (T t).length`. -/
private lemma sigma_trees_isSpanningTree_pf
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
    let hne : ∀ e : α, paths e ≠ [] := fun e =>
      isSimpleCorePath_ne_nil ((hT e.1).1 (paths e) (List.getElem_mem e.2.2))
    let src : α → Fin N := fun e => coreOf hN P ((paths e).head (hne e))
    let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (hne e))
    IsSpanningTree src dst (Finset.univ.filter (fun e : α => e.1 = j)) := by
  dsimp only
  set α := (t : Fin M) × Fin (T t).length
  set paths : α → List V := fun e => (T e.1)[e.2]
  have hpaths_simple : ∀ e : α, IsSimpleCorePath G P (paths e) := fun e =>
    (hT e.1).1 (paths e) (List.getElem_mem e.2.2)
  have hne : ∀ e : α, paths e ≠ [] := fun e => isSimpleCorePath_ne_nil (hpaths_simple e)
  set src : α → Fin N := fun e => coreOf hN P ((paths e).head (hne e))
  set dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (hne e))
  have hmem : ∀ e : α,
      (paths e).head (hne e) ∈ P (src e) ∧ (paths e).getLast (hne e) ∈ P (dst e) := by
    intro e
    rcases (hpaths_simple e).2.2.2.1 with ⟨a₀, b₀, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hhd : (paths e).head (hne e) = u :=
      Option.some.inj ((List.head?_eq_some_head (hne e)).symm.trans hhu)
    have hgl : (paths e).getLast (hne e) = v :=
      Option.some.inj ((List.getLast?_eq_some_getLast (hne e)).symm.trans hhv)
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
        subst h1; subst h2
        congr 1
      · intro idx _; exact ⟨⟨j, idx⟩, by simp, rfl⟩
    rw [hcard_eq, Finset.card_fin, (hT j).2.1, Fintype.card_fin]
    omega
  · have hgraph_eq :
        edgeGraph src dst (Finset.univ.filter (fun e : α => e.1 = j)) = coreEndpointGraph P (T j) := by
      ext x y
      simp only [edgeGraph, coreEndpointGraph]
      constructor
      · rintro ⟨hne', e, heT, hdir⟩
        have hej : e.1 = j := (Finset.mem_filter.mp heT).2
        have hpe_mem : paths e ∈ T j := by
          dsimp only [paths]
          cases e with | mk j' i' =>
          dsimp only at hej ⊢; subst hej; exact List.getElem_mem i'.2
        refine ⟨hne', paths e, hpe_mem, ?_⟩
        rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · left
          exact ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head (hne e)⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast (hne e)⟩⟩
        · right
          exact ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head (hne e)⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast (hne e)⟩⟩
      · rintro ⟨hne', p, hp, hdir⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hp
        let e : α := ⟨j, ⟨idx, hidx_lt⟩⟩
        refine ⟨hne', e, by simp [e], ?_⟩
        rcases hdir with ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ | ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
        · left
          have hhd : (paths e).head (hne e) = u :=
            Option.some.inj ((List.head?_eq_some_head (hne e)).symm.trans hhu)
          have hgl : (paths e).getLast (hne e) = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast (hne e)).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
        · right
          have hhd : (paths e).head (hne e) = u :=
            Option.some.inj ((List.head?_eq_some_head (hne e)).symm.trans hhu)
          have hgl : (paths e).getLast (hne e) = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast (hne e)).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
    rw [hgraph_eq]
    exact (hT j).2.2.connected

/-- Shared engine for the Mixed-Pool Criterion (Theorem 2.14): extracts pairwise disjoint
`(6ℓ + 18)`-element pools `Q x` (`x ∈ E`), two reserved distinct representatives `c₁ ∈ A₁, c₂ ∈ A₂`
avoiding all pools and routed trees, and two globally vertex-disjoint routed core trees `T1, T2`
leaving at least `2` unused vertices in every `Q x`. -/
private theorem mixedPool_hall_and_two_trees
    {H : SimpleGraph V} {c_conn d_conn a ℓ w N : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (_hw : 1 ≤ w) (hN : 1 ≤ N)
    (hnc : ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y)
    (hτ : IsTough H (mixedPoolThreshold c_conn d_conn a ℓ w : ℝ))
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, mixedPoolCoreOrder c_conn d_conn ≤ (P i).card)
    (hE_col : (H.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).Colorable w)
    (A B : Finset V)
    (_hAB_disj : Disjoint A B)
    (hAB_eq : A ∪ B = Finset.univ \ Finset.univ.biUnion P)
    (hA_deg : ∀ x ∈ A, ∀ S : Finset V, S ⊆ Finset.univ \ Finset.univ.biUnion P →
      (∀ y ∈ S, H.Adj x y) → S.card ≤ a)
    (hM_bound : ∀ p : List V, IsInducedCorePath H P p →
      ∀ S : Finset V, S ⊆ p.toFinset →
        (∀ y ∈ S, y ∈ Finset.univ \ Finset.univ.biUnion P ∧ ∃ x ∈ B, H.Adj x y) → S.card ≤ ℓ)
    (A₁ A₂ : Finset V) (hA₁ : 2 ≤ A₁.card) (hA₂ : 2 ≤ A₂.card) :
    let C := Finset.univ.biUnion P
    let E := Finset.univ \ C
    ∃ (Q : V → Finset V) (c₁ c₂ : V) (T1 T2 : List (CorePath H C)),
      c₁ ∈ A₁ ∧ c₂ ∈ A₂ ∧ c₁ ≠ c₂ ∧
      (∀ x ∈ E, ∀ y ∈ Q x, H.Adj x y) ∧
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (Q x) (Q y)) ∧
      (∀ x ∈ E, c₁ ∉ Q x ∧ c₂ ∉ Q x) ∧
      T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) ∧
      Disjoint (pathListVerts T1) (pathListVerts T2) ∧
      (coreGraph hN P T1).Connected ∧
      (coreGraph hN P T2).Connected ∧
      c₁ ∉ pathListVerts (T1 ++ T2) ∧
      c₂ ∉ pathListVerts (T1 ++ T2) ∧
      (∀ x ∈ E, 2 ≤ (Q x \ pathListVerts (T1 ++ T2)).card) := by
  classical
  dsimp only
  let C : Finset V := Finset.univ.biUnion P
  let E : Finset V := Finset.univ \ C
  let D : ℕ := 6 * ℓ + 18
  let m₀ : ℕ := mixedPoolCoreOrder c_conn d_conn
  let T₀ : ℕ := mixedPoolThreshold c_conn d_conn a ℓ w
  have hm₀_ge : 240 ≤ m₀ := mixedPoolCoreOrder_ge hc
  -- Step 1: Hall extraction of disjoint `D`-pools `Q x ⊆ L x` and distinct `c₁ ∈ A₁, c₂ ∈ A₂`.
  let L : V → Finset V := fun x =>
    if x ∈ A then H.neighborFinset x ∩ C else H.neighborFinset x
  let EType := ↥(E : Set V)
  let Idx := (EType × Fin D) ⊕ Fin 2
  let t : Idx → Finset V := fun idx =>
    match idx with
    | Sum.inl p => L p.1.1
    | Sum.inr j => if j = 0 then A₁ else A₂
  have hhall : ∀ S : Finset Idx, S.card ≤ (S.biUnion t).card := by
    intro S
    let S₁ : Finset (EType × Fin D) :=
      Finset.univ.filter (fun p => Sum.inl p ∈ S)
    let S₂ : Finset (Fin 2) :=
      Finset.univ.filter (fun j => Sum.inr j ∈ S)
    have hS_card : S.card = S₁.card + S₂.card := by
      have him1 : S₁.image Sum.inl = S.filter (fun idx => idx.isLeft) := by
        ext idx; cases idx <;> simp [S₁]
      have him2 : S₂.image Sum.inr = S.filter (fun idx => !idx.isLeft) := by
        ext idx; cases idx <;> simp [S₂]
      have h1 : S₁.card = (S.filter (fun idx => idx.isLeft)).card := by
        rw [← him1, Finset.card_image_of_injective _ Sum.inl_injective]
      have h2 : S₂.card = (S.filter (fun idx => !idx.isLeft)).card := by
        rw [← him2, Finset.card_image_of_injective _ Sum.inr_injective]
      rw [h1, h2]
      have := Finset.card_filter_add_card_filter_not (s := S) (p := fun idx : Idx => idx.isLeft)
      simpa using this.symm
    by_cases hS₁ : S₁.Nonempty
    · let X : Finset V := (S₁.image Prod.fst).image Subtype.val
      have hXE : X ⊆ E := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩; exact x'.2
      have hXne : X.Nonempty := (hS₁.image Prod.fst).image Subtype.val
      have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
      have hS₁_le : S₁.card ≤ D * X.card := by
        have hsub : S₁ ⊆ (S₁.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin D)) := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ _⟩
        have hXc : X.card = (S₁.image Prod.fst).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        calc S₁.card ≤ ((S₁.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin D))).card :=
              Finset.card_le_card hsub
          _ = (S₁.image Prod.fst).card * D := by simp
          _ = D * X.card := by rw [hXc]; ring
      have hS₂_le : S₂.card ≤ 2 := by
        calc S₂.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ S₂
          _ = 2 := by simp
      have hS_le : S.card ≤ (D + 2) * X.card := by
        have h2X : 2 ≤ 2 * X.card := by omega
        nlinarith
      obtain ⟨I, hIX, hI_ind, hXI⟩ := exists_large_indep_of_colorable hE_col hXE
      have hIne : I.Nonempty := by
        rw [← Finset.card_pos]
        by_contra h0
        have : I.card = 0 := by omega
        rw [this, mul_zero] at hXI; omega
      let NG : Finset V := I.biUnion (fun x => H.neighborFinset x)
      have hNG_R := hτ.card_neighbor_indep_ge (by positivity) hnc hIne hI_ind
      have hNG_nat : T₀ * I.card ≤ NG.card := by
        have h1 : ((T₀ * I.card : ℕ) : ℝ) ≤ (NG.card : ℝ) := by
          rw [Nat.cast_mul]; exact hNG_R
        exact_mod_cast h1
      have hT₀_ge : a + (6 * ℓ + 20) * w ≤ T₀ := le_max_right _ _
      have hdiff_sub : NG \ I.biUnion L ⊆ (I ∩ A).biUnion (fun x => H.neighborFinset x ∩ E) := by
        intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyNG, hyNotL⟩
        rcases Finset.mem_biUnion.mp hyNG with ⟨x, hxI, hyx⟩
        by_cases hxA : x ∈ A
        · have hyNotC : y ∉ C := fun hyC =>
            hyNotL (Finset.mem_biUnion.mpr ⟨x, hxI, by simp [L, hxA, hyx, hyC]⟩)
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_inter.mpr ⟨hxI, hxA⟩,
            Finset.mem_inter.mpr ⟨hyx, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyNotC⟩⟩⟩
        · exfalso
          exact hyNotL (Finset.mem_biUnion.mpr ⟨x, hxI, by simp [L, hxA, hyx]⟩)
      have hdiff_le : (NG \ I.biUnion L).card ≤ a * I.card := by
        calc (NG \ I.biUnion L).card
            ≤ ((I ∩ A).biUnion (fun x => H.neighborFinset x ∩ E)).card :=
              Finset.card_le_card hdiff_sub
          _ ≤ ∑ x ∈ I ∩ A, (H.neighborFinset x ∩ E).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ I ∩ A, a := Finset.sum_le_sum fun x hx =>
              hA_deg x (Finset.mem_inter.mp hx).2 (H.neighborFinset x ∩ E) Finset.inter_subset_right
                (fun y hy => (H.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1)
          _ = (I ∩ A).card * a := by simp
          _ ≤ I.card * a := Nat.mul_le_mul_right a (Finset.card_le_card Finset.inter_subset_left)
          _ = a * I.card := by ring
      have hNG_split : NG.card ≤ (I.biUnion L).card + (NG \ I.biUnion L).card := by
        have hsub : NG ⊆ I.biUnion L ∪ (NG \ I.biUnion L) := fun y hy => by
          by_cases h : y ∈ I.biUnion L
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hIL_sub_S : I.biUnion L ⊆ S.biUnion t := by
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨x, hxI, hyx⟩
        have hxX : x ∈ X := hIX hxI
        rcases Finset.mem_image.mp hxX with ⟨x', hx'im, rfl⟩
        rcases Finset.mem_image.mp hx'im with ⟨p, hpS₁, rfl⟩
        exact Finset.mem_biUnion.mpr ⟨Sum.inl p, (Finset.mem_filter.mp hpS₁).2, hyx⟩
      have hIL_le : (I.biUnion L).card ≤ (S.biUnion t).card := Finset.card_le_card hIL_sub_S
      have hD2 : D + 2 = 6 * ℓ + 20 := rfl
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS₁
      rw [hS_card, hS₁, Finset.card_empty, zero_add]
      by_cases hS₂ : S₂.Nonempty
      · obtain ⟨j, hj⟩ := hS₂
        have hjS : Sum.inr j ∈ S := (Finset.mem_filter.mp hj).2
        have hle2 : S₂.card ≤ 2 := by
          calc S₂.card ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ S₂
            _ = 2 := by simp
        have ht_ge : 2 ≤ (t (Sum.inr j)).card := by
          dsimp only [t]; split_ifs <;> assumption
        have hsub : t (Sum.inr j) ⊆ S.biUnion t := Finset.subset_biUnion_of_mem t hjS
        exact le_trans hle2 (le_trans ht_ge (Finset.card_le_card hsub))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS₂]
        simp
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let Q : V → Finset V := fun x =>
    if hx : x ∈ E then (Finset.univ : Finset (Fin D)).image (fun d => f (Sum.inl (⟨x, hx⟩, d)))
    else ∅
  let c₁ : V := f (Sum.inr 0)
  let c₂ : V := f (Sum.inr 1)
  have hc₁_A₁ : c₁ ∈ A₁ := by simpa [c₁, t] using hfmem (Sum.inr 0)
  have hc₂_A₂ : c₂ ∈ A₂ := by simpa [c₂, t] using hfmem (Sum.inr 1)
  have hc₁₂_ne : c₁ ≠ c₂ := fun h => by
    have h01 : (0 : Fin 2) = 1 := Sum.inr.inj (hfinj h)
    exact absurd h01 (by decide)
  have hQ_card : ∀ x ∈ E, (Q x).card = D := by
    intro x hx
    simp only [Q, dif_pos hx]
    have hinj : Function.Injective (fun d : Fin D => f (Sum.inl (⟨x, hx⟩, d))) := fun d₁ d₂ h =>
      congrArg Prod.snd (Sum.inl.inj (hfinj h))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hQ_sub_L : ∀ x ∈ E, Q x ⊆ L x := by
    intro x hx y hy
    simp only [Q, dif_pos hx, Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨d, rfl⟩
    exact hfmem (Sum.inl (⟨x, hx⟩, d))
  have hQ_adj : ∀ x ∈ E, ∀ y ∈ Q x, H.Adj x y := by
    intro x hx y hy
    have hyL := hQ_sub_L x hx hy
    dsimp only [L] at hyL
    split_ifs at hyL
    · exact (H.mem_neighborFinset x y).mp (Finset.mem_inter.mp hyL).1
    · exact (H.mem_neighborFinset x y).mp hyL
  have hQ_disj : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Disjoint (Q x) (Q y) := by
    intro x hx y hy hne
    simp only [Q, dif_pos hx, dif_pos hy]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨d₂, _, heq⟩
    have h1 := Sum.inl.inj (hfinj heq)
    exact hne (congrArg (fun p : EType × Fin D => p.1.1) h1).symm
  have hc_not_Q : ∀ x ∈ E, c₁ ∉ Q x ∧ c₂ ∉ Q x := by
    intro x hx
    simp only [Q, dif_pos hx, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact ⟨fun d hd => Sum.inl_ne_inr (hfinj hd), fun d hd => Sum.inl_ne_inr (hfinj hd)⟩
  -- Case `N = 1`: empty routed trees suffice!
  by_cases hN1 : N = 1
  · have hconn_nil : (coreGraph (G := H) hN P []).Connected := by
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      refine SimpleGraph.Connected.mk fun i j => ?_
      have : i = j := by ext; omega
      rw [this]
    refine ⟨Q, c₁, c₂, [], [], hc₁_A₁, hc₂_A₂, hc₁₂_ne, hQ_adj, hQ_disj, hc_not_Q,
      List.Pairwise.nil, List.Pairwise.nil, by simp, hconn_nil, hconn_nil,
      by simp, by simp, fun x hx => ?_⟩
    simp only [List.append_nil, pathListVerts_nil, Finset.sdiff_empty, hQ_card x hx, D]
    omega
  -- Case `N ≥ 2`: fractional core-tree packing → 5 trees → shorten to induced → pick 3 avoiding
  -- `{c₁, c₂}` → 2-forest matroid rounding!
  have hN2 : 2 ≤ N := by omega
  let M5 : ℕ := 6 * (c_conn * 5 + d_conn)
  have hm₀_eq : m₀ = 8 * M5 := rfl
  have hM5_pos : 1 ≤ M5 := by dsimp [M5]; omega
  have hm₀_pos : 1 ≤ m₀ := by omega
  have hm₀_le_T₀ : (m₀ : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast le_max_left m₀ (a + (6 * ℓ + 20) * w)
  obtain ⟨y_frac, hy_nonneg, hy_part, hy_core, hy_ext⟩ :=
    exists_fractional_core_tree_packing hτ hm₀_pos hm₀_le_T₀ hN P hP_disj hP_card M5
  have hpath_frac : ∀ r : FracCorePath H P, IsSimpleCorePath H P r.path.1.support :=
    fun r => fracCorePath_isSimpleCorePath_pf hP_disj r
  have hy_cut : ∀ S_cut : Finset (Fin N), S_cut.Nonempty → S_cutᶜ.Nonempty →
      ((6 * (c_conn * 5 + d_conn) : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P =>
          pathCrossesCut P S_cut r.path.1.support), y_frac r := by
    intro S_cut hSne hScne
    refine bipartition_of_finpartition P (fun r : FracCorePath H P => r.path.1.support) y_frac
      (M5 : ℝ) (fun π => ?_) S_cut hSne hScne
    have hflt : Finset.univ.filter (fun r : FracCorePath H P =>
          pathCrossesPartition P π r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath H P => π.part r.startCore ≠ π.part r.endCore) := by
      ext r; simp [pathCrossesPartition_fracCorePath_iff_pf hP_disj π r]
    rw [hflt]
    exact hy_part π
  have hy_ext1 : ∀ v ∈ extVerts P,
      ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.path.1.support), y_frac r ≤ 1 := by
    intro v hv
    have hflt : Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath H P => v ∈ r.verts) := by
      ext r; simp [FracCorePath.mem_verts_iff]
    rw [hflt]
    have h1 := hy_ext v hv
    have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by
      have : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
      linarith
    have h4le : 4 * (M5 : ℝ) ≤ (T₀ : ℝ) := by
      have : (8 * M5 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast le_max_left m₀ (a + (6 * ℓ + 20) * w)
      have hM50 : (0 : ℝ) ≤ (M5 : ℝ) := Nat.cast_nonneg _
      linarith
    have hdiv : 4 * (M5 : ℝ) / (T₀ : ℝ) ≤ 1 := (div_le_one hT₀_pos).mpr h4le
    exact le_trans h1 hdiv
  have hy_block1 : ∀ b : ↥(coreUnion P : Set V),
      ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => v = b),
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath H P => v.1 ∈ r.path.1.support), y_frac r ≤ 1 := by
    intro b
    have hsing : (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => v = b) = {b} := by
      ext v; simp
    rw [hsing, Finset.sum_singleton]
    have hflt : Finset.univ.filter (fun r : FracCorePath H P => b.1 ∈ r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath H P => b.1 ∈ r.verts) := by
      ext r; simp [FracCorePath.mem_verts_iff]
    rw [hflt]
    have h1 := hy_core b.1 b.2
    have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast (by omega : 0 < m₀)
    have h8eq : 8 * (M5 : ℝ) / (m₀ : ℝ) = 1 := by
      rw [hm₀_eq]; push_cast
      have hM5ne : (M5 : ℝ) ≠ 0 := by exact_mod_cast (by omega : M5 ≠ 0)
      field_simp [hM5ne]
    linarith
  obtain ⟨T5, hT5_tree, hT5_vdisj, _⟩ :=
    singleton_block_tree_rounding hc hPack (k := 5) (by omega) hN2 P hP_disj
      (fun v : ↥(coreUnion P : Set V) => v) (fun _ _ heq _ h => heq ▸ h)
      (fun r : FracCorePath H P => r.path.1.support) hpath_frac
      y_frac hy_nonneg hy_cut hy_ext1 hy_block1
  -- Step 2: Shorten every path in `T5` to an induced core-to-core path inside its vertex set.
  have hshort_ex : ∀ (j : Fin 5) (p : List V), ∃ q : List V,
      p ∈ T5 j → IsInducedCorePath H P q ∧ q.head? = p.head? ∧ q.getLast? = p.getLast? ∧
        ∀ v ∈ q, v ∈ p := by
    intro j p
    by_cases hp : p ∈ T5 j
    · obtain ⟨q, hq⟩ := shorten_core_path ((hT5_tree j).1 p hp)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨p, fun h => absurd h hp⟩
  choose shortOf hshortOf using hshort_ex
  let T5' : Fin 5 → List (List V) := fun j => (T5 j).map (shortOf j)
  have hT5'_len : ∀ j : Fin 5, (T5' j).length = N - 1 := fun j => by
    simp [T5', (hT5_tree j).2.1]
  have hT5'_ind : ∀ j : Fin 5, ∀ q ∈ T5' j, IsInducedCorePath H P q := by
    intro j q hq
    rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    exact (hshortOf j p hp).1
  have hT5'_tree : ∀ j : Fin 5,
      (∀ q ∈ T5' j, IsSimpleCorePath H P q) ∧
      (T5' j).length = N - 1 ∧
      (coreEndpointGraph P (T5' j)).IsTree := by
    intro j
    refine ⟨fun q hq => (hT5'_ind j q hq).1, hT5'_len j, ?_⟩
    have hgraph_eq : coreEndpointGraph P (T5' j) = coreEndpointGraph P (T5 j) := by
      ext x y
      simp only [coreEndpointGraph, T5', List.mem_map]
      constructor
      · rintro ⟨hne, _, ⟨p, hp, rfl⟩, hdir⟩
        obtain ⟨_, hhd, hgl, _⟩ := hshortOf j p hp
        refine ⟨hne, p, hp, ?_⟩
        rw [hhd, hgl] at hdir
        exact hdir
      · rintro ⟨hne, p, hp, hdir⟩
        obtain ⟨_, hhd, hgl, _⟩ := hshortOf j p hp
        refine ⟨hne, shortOf j p, ⟨p, hp, rfl⟩, ?_⟩
        rw [hhd, hgl]
        exact hdir
    rw [hgraph_eq]
    exact (hT5_tree j).2.2
  have hT5'_vdisj : ∀ j1 j2 : Fin 5, ∀ i1 : Fin (T5' j1).length, ∀ i2 : Fin (T5' j2).length,
      (j1, i1.1) ≠ (j2, i2.1) → ∀ v : V, v ∈ (T5' j1)[i1] → v ∉ (T5' j2)[i2] := by
    intro j1 j2 i1 i2 hne v hv1 hv2
    have hi1 : i1.1 < (T5 j1).length := by simpa [T5'] using i1.2
    have hi2 : i2.1 < (T5 j2).length := by simpa [T5'] using i2.2
    have h1 : (T5' j1)[i1] = shortOf j1 (T5 j1)[i1.1] := List.getElem_map ..
    have h2 : (T5' j2)[i2] = shortOf j2 (T5 j2)[i2.1] := List.getElem_map ..
    rw [h1] at hv1; rw [h2] at hv2
    have hv1' : v ∈ (T5 j1)[i1.1] := (hshortOf j1 _ (List.getElem_mem hi1)).2.2.2 v hv1
    have hv2' : v ∈ (T5 j2)[i2.1] := (hshortOf j2 _ (List.getElem_mem hi2)).2.2.2 v hv2
    exact hT5_vdisj j1 j2 ⟨i1.1, hi1⟩ ⟨i2.1, hi2⟩ hne v hv1' hv2'
  -- Step 3: Discard the `≤ 2` trees meeting `{c₁, c₂}`, leaving 3 good trees `T3`.
  let hitsVert : V → Finset (Fin 5) := fun c =>
    Finset.univ.filter (fun j : Fin 5 => c ∈ listPathVerts (T5' j))
  have hhits_le1 : ∀ c : V, (hitsVert c).card ≤ 1 := by
    intro c
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    by_contra hne
    rcases mem_listPathVerts.mp (Finset.mem_filter.mp hj₁).2 with ⟨p₁, hp₁, hcp₁⟩
    rcases mem_listPathVerts.mp (Finset.mem_filter.mp hj₂).2 with ⟨p₂, hp₂, hcp₂⟩
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hp₂
    exact hT5'_vdisj j₁ j₂ ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ (fun h => hne (Prod.mk.inj h).1) c hcp₁ hcp₂
  let good : Finset (Fin 5) := Finset.univ \ (hitsVert c₁ ∪ hitsVert c₂)
  have hgood_card : 3 ≤ good.card := by
    have hsub : hitsVert c₁ ∪ hitsVert c₂ ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    have hu : (hitsVert c₁ ∪ hitsVert c₂).card ≤ (hitsVert c₁).card + (hitsVert c₂).card :=
      Finset.card_union_le _ _
    have h1 := hhits_le1 c₁
    have h2 := hhits_le1 c₂
    have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    dsimp only [good]; omega
  let eGood : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (by simp)).symm
  let pick3 : Fin 3 → Fin 5 := fun t => (eGood ⟨t.1, by omega⟩).1
  have hpick3_inj : Function.Injective pick3 := by
    intro t₁ t₂ heq
    have hsub : eGood ⟨t₁.1, by omega⟩ = eGood ⟨t₂.1, by omega⟩ := Subtype.ext heq
    have hfin := eGood.injective hsub
    exact Fin.ext (congrArg (Fin.val : Fin good.card → ℕ) hfin)
  have hpick3_good : ∀ t : Fin 3, pick3 t ∈ good := fun t => (eGood ⟨t.1, by omega⟩).2
  let T3 : Fin 3 → List (List V) := fun t => T5' (pick3 t)
  -- Step 4: Two-tree matroid rounding on the 3 good trees.
  let α := (t : Fin 3) × Fin (T3 t).length
  let paths : α → List V := fun e => (T3 e.1)[e.2]
  have hpaths_ind : ∀ e : α, IsInducedCorePath H P (paths e) := fun e =>
    hT5'_ind (pick3 e.1) (paths e) (List.getElem_mem e.2.2)
  have hpaths_simple : ∀ e : α, IsSimpleCorePath H P (paths e) := fun e => (hpaths_ind e).1
  have hpaths_ne : ∀ e : α, paths e ≠ [] := fun e => isSimpleCorePath_ne_nil (hpaths_simple e)
  have hpaths_vdisj : Pairwise (fun e₁ e₂ : α => Disjoint (paths e₁).toFinset (paths e₂).toFinset) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hpair_ne : (pick3 e₁.1, e₁.2.1) ≠ (pick3 e₂.1, e₂.2.1) := by
      intro heq
      apply hne
      cases e₁ with | mk t₁ i₁ =>
      cases e₂ with | mk t₂ i₂ =>
      simp only [Prod.mk.injEq] at heq
      have ht : t₁ = t₂ := hpick3_inj heq.1
      subst ht
      congr 1; exact Fin.ext heq.2
    exact hT5'_vdisj (pick3 e₁.1) (pick3 e₂.1) e₁.2 e₂.2 hpair_ne v
      (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
  have hpaths_avoid_c : ∀ e : α, c₁ ∉ paths e ∧ c₂ ∉ paths e := by
    intro e
    have hg := Finset.mem_sdiff.mp (hpick3_good e.1)
    have hnot1 : pick3 e.1 ∉ hitsVert c₁ := fun h => hg.2 (Finset.mem_union_left _ h)
    have hnot2 : pick3 e.1 ∉ hitsVert c₂ := fun h => hg.2 (Finset.mem_union_right _ h)
    have hmem_T : paths e ∈ T5' (pick3 e.1) := List.getElem_mem e.2.2
    refine ⟨fun hc1 => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_listPathVerts.mpr ⟨paths e, hmem_T, hc1⟩⟩),
      fun hc2 => hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_listPathVerts.mpr ⟨paths e, hmem_T, hc2⟩⟩)⟩
  let src : α → Fin N := fun e => coreOf hN P ((paths e).head (hpaths_ne e))
  let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (hpaths_ne e))
  let T_sets : Fin 3 → Finset α := fun t => Finset.univ.filter (fun e : α => e.1 = t)
  have hT_sets_disj : Pairwise (fun t₁ t₂ => Disjoint (T_sets t₁) (T_sets t₂)) := fun t₁ t₂ hne => by
    change Disjoint (T_sets t₁) (T_sets t₂)
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hT_sets_cover : Finset.univ.biUnion T_sets = Finset.univ := by ext e; simp [T_sets]
  have hT_sets_tree : ∀ t : Fin 3, IsSpanningTree src dst (T_sets t) := fun t =>
    sigma_trees_isSpanningTree_pf hN hP_disj T3 (fun j => hT5'_tree (pick3 j)) t
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let M_mat := (graphicMatroid src dst).kUnion 2
  obtain ⟨_, hz0, hz_rk, hz_tot, hdecomp⟩ :=
    graphicMatroid_kUnion_uniform_base src dst (K := 3) (J := 2) (by omega) (by omega)
      T_sets hT_sets_disj hT_sets_cover hT_sets_tree
  let A_mat : EType → α → ℝ := fun x e => ((Q x.1 ∩ (paths e).toFinset).card : ℝ)
  let u_vec : EType → ℝ := fun _ => ((2 : ℝ) / 3) * (D : ℝ)
  let Δ : ℝ := (ℓ : ℝ) + 2
  have hA0 : ∀ x e, 0 ≤ A_mat x e := fun _ _ => Nat.cast_nonneg _
  have hΔ0 : 0 ≤ Δ := by positivity
  have hcol_bound : ∀ e : α, ∑ x : EType, A_mat x e ≤ Δ := by
    intro e
    have hdisj_Q : Set.PairwiseDisjoint ((Finset.univ : Finset EType) : Set EType)
        (fun x : EType => Q x.1 ∩ (paths e).toFinset) := by
      intro x₁ _ x₂ _ hne
      exact (hQ_disj x₁.1 x₁.2 x₂.1 x₂.2 (fun h => hne (Subtype.ext h))).mono
        Finset.inter_subset_left Finset.inter_subset_left
    have hsum_nat : ∑ x : EType, (Q x.1 ∩ (paths e).toFinset).card =
        (Finset.univ.biUnion (fun x : EType => Q x.1 ∩ (paths e).toFinset)).card :=
      (Finset.card_biUnion hdisj_Q).symm
    let U := Finset.univ.biUnion (fun x : EType => Q x.1 ∩ (paths e).toFinset)
    let U_C := U ∩ C
    let U_E := U ∩ E
    have hU_sub : U ⊆ U_C ∪ U_E := fun v hv => by
      by_cases hvC : v ∈ C
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvC⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvC⟩⟩)
    have hUC_le : U_C.card ≤ 2 := by
      have hsub : U_C ⊆ {(paths e).head (hpaths_ne e), (paths e).getLast (hpaths_ne e)} := by
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvU, hvC⟩
        rcases Finset.mem_biUnion.mp hvU with ⟨x, _, hxv⟩
        have hvp : v ∈ paths e := List.mem_toFinset.mp (Finset.mem_inter.mp hxv).2
        rcases (isSimpleCorePath_mem_decomp (hpaths_simple e)).mp hvp with h1 | h2 | h3
        · exact Finset.mem_insert_self _ _ |> fun h => h1 ▸ h
        · exact absurd hvC ((hpaths_simple e).2.2.2.2 v h2)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h3)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have hUE_le : U_E.card ≤ ℓ := by
      refine hM_bound (paths e) (hpaths_ind e) U_E ?_ ?_
      · intro v hv
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1 with ⟨x, _, hxv⟩
        exact (Finset.mem_inter.mp hxv).2
      · intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvU, hvE⟩
        rcases Finset.mem_biUnion.mp hvU with ⟨x, _, hxv⟩
        have hvQx : v ∈ Q x.1 := (Finset.mem_inter.mp hxv).1
        refine ⟨hvE, x.1, ?_, hQ_adj x.1 x.2 v hvQx⟩
        have hxAB : x.1 ∈ A ∪ B := hAB_eq ▸ x.2
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exfalso
          have hvLx := hQ_sub_L x.1 x.2 hvQx
          simp only [L, if_pos hxA, Finset.mem_inter] at hvLx
          exact (Finset.mem_sdiff.mp hvE).2 hvLx.2
        · exact hxB
    have hnat : ∑ x : EType, (Q x.1 ∩ (paths e).toFinset).card ≤ ℓ + 2 := by
      rw [hsum_nat]
      change U.card ≤ ℓ + 2
      have := le_trans (Finset.card_le_card hU_sub) (Finset.card_union_le U_C U_E)
      omega
    have hcast : ∑ x : EType, A_mat x e =
        ((∑ x : EType, (Q x.1 ∩ (paths e).toFinset).card : ℕ) : ℝ) := by
      simp [A_mat]
    rw [hcast]
    dsimp only [Δ]
    exact_mod_cast hnat
  have hAz : ∀ x : EType, ∑ e : α, A_mat x e * ((2 : ℝ) / 3) ≤ u_vec x := by
    intro x
    rw [← Finset.sum_mul, mul_comm]
    dsimp only [u_vec]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdisj_e : Set.PairwiseDisjoint ((Finset.univ : Finset α) : Set α)
        (fun e : α => Q x.1 ∩ (paths e).toFinset) := fun e₁ _ e₂ _ hne =>
      (hpaths_vdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hnat : ∑ e : α, (Q x.1 ∩ (paths e).toFinset).card ≤ D := by
      rw [← Finset.card_biUnion hdisj_e, ← hQ_card x.1 x.2]
      refine Finset.card_le_card fun v hv => ?_
      rcases Finset.mem_biUnion.mp hv with ⟨e, _, hve⟩
      exact (Finset.mem_inter.mp hve).1
    have hcast : ∑ e : α, A_mat x e = ((∑ e : α, (Q x.1 ∩ (paths e).toFinset).card : ℕ) : ℝ) := by
      simp [A_mat]
    rw [hcast]
    exact_mod_cast hnat
  obtain ⟨Z, hZbas, hZside⟩ := matroid_base_rounding M_mat (fun _ => (2 : ℝ) / 3)
    (by simpa using hz0) (by simpa using hz_rk) (by simpa using hz_tot)
    A_mat u_vec Δ hA0 hΔ0 hcol_bound hAz
  obtain ⟨S, hSdisj, hSu, hStree⟩ := hdecomp Z hZbas
  let T₁ : Finset α := S 0
  let T₂ : Finset α := S 1
  have hT₁₂_disj : Disjoint T₁ T₂ := hSdisj (by decide)
  have hZ_eq : Z = T₁ ∪ T₂ := by
    rw [← hSu]
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, T₁, T₂]
    constructor
    · rintro ⟨j, hj⟩; fin_cases j <;> [exact Or.inl hj; exact Or.inr hj]
    · rintro (h | h) <;> [exact ⟨0, h⟩; exact ⟨1, h⟩]
  let mkCP : α → CorePath H C := fun e => toCombCorePath_pf (paths e) (hpaths_simple e)
  let T1 : List (CorePath H C) := T₁.toList.map mkCP
  let T2 : List (CorePath H C) := T₂.toList.map mkCP
  have hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (T₁.nodup_toList.imp fun hne => hpaths_vdisj hne)
  have hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) :=
    List.pairwise_map.mpr (T₂.nodup_toList.imp fun hne => hpaths_vdisj hne)
  have hverts_eq : ∀ F : Finset α,
      pathListVerts (F.toList.map mkCP) = F.biUnion (fun e => (paths e).toFinset) := by
    intro F
    ext v
    simp only [mem_pathListVerts, List.mem_map, Finset.mem_toList, Finset.mem_biUnion]
    exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hv⟩ => ⟨e, he, hv⟩, fun ⟨e, he, hv⟩ => ⟨mkCP e, ⟨e, he, rfl⟩, hv⟩⟩
  have hT12_verts : pathListVerts (T1 ++ T2) = Z.biUnion (fun e => (paths e).toFinset) := by
    rw [pathListVerts_append, hverts_eq T₁, hverts_eq T₂, ← Finset.union_biUnion, ← hZ_eq]
  have hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2) := by
    rw [hverts_eq T₁, hverts_eq T₂, Finset.disjoint_biUnion_left]
    intro e₁ he₁
    rw [Finset.disjoint_biUnion_right]
    intro e₂ he₂
    exact hpaths_vdisj (fun heq => Finset.disjoint_left.mp hT₁₂_disj he₁ (heq ▸ he₂))
  have hcoreGraph_eq : ∀ F : Finset α,
      edgeGraph src dst F = coreGraph hN P (F.toList.map mkCP) := by
    intro F
    ext x y
    simp only [edgeGraph, coreGraph, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨hne, e, he, hdir⟩ => ⟨hne, mkCP e, ⟨e, he, rfl⟩, hdir⟩,
      fun ⟨hne, _, ⟨e, he, rfl⟩, hdir⟩ => ⟨hne, e, he, hdir⟩⟩
  have hT1_conn : (coreGraph hN P T1).Connected := by rw [← hcoreGraph_eq T₁]; exact (hStree 0).2
  have hT2_conn : (coreGraph hN P T2).Connected := by rw [← hcoreGraph_eq T₂]; exact (hStree 1).2
  refine ⟨Q, c₁, c₂, T1, T2, hc₁_A₁, hc₂_A₂, hc₁₂_ne, hQ_adj, hQ_disj, hc_not_Q,
    hT1_pw, hT2_pw, hT12_disj, hT1_conn, hT2_conn, ?_, ?_, ?_⟩
  · rw [hT12_verts, Finset.mem_biUnion]; push Not
    exact fun e _ hc1 => (hpaths_avoid_c e).1 (List.mem_toFinset.mp hc1)
  · rw [hT12_verts, Finset.mem_biUnion]; push Not
    exact fun e _ hc2 => (hpaths_avoid_c e).2 (List.mem_toFinset.mp hc2)
  · intro x hx
    have hdisj_Z : Set.PairwiseDisjoint (Z : Set α) (fun e => Q x ∩ (paths e).toFinset) :=
      fun e₁ _ e₂ _ hne => (hpaths_vdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hinter_eq : Q x ∩ pathListVerts (T1 ++ T2) =
        Z.biUnion (fun e => Q x ∩ (paths e).toFinset) := by
      rw [hT12_verts]
      ext v
      simp only [Finset.mem_inter, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨fun ⟨h1, e, he, h2⟩ => ⟨e, he, h1, h2⟩, fun ⟨e, he, h1, h2⟩ => ⟨h1, e, he, h2⟩⟩
    have hcard_hit : ((Q x ∩ pathListVerts (T1 ++ T2)).card : ℝ) = ∑ e ∈ Z, A_mat ⟨x, hx⟩ e := by
      rw [hinter_eq, Finset.card_biUnion hdisj_Z, Nat.cast_sum]
    have hside := hZside ⟨x, hx⟩
    rw [← hcard_hit] at hside
    have hD_R : (D : ℝ) = 6 * (ℓ : ℝ) + 18 := by dsimp [D]; push_cast; ring
    have hhit_R : ((Q x ∩ pathListVerts (T1 ++ T2)).card : ℝ) + 2 ≤ (D : ℝ) := by
      dsimp only [u_vec, Δ] at hside
      linarith
    have hhit_nat : (Q x ∩ pathListVerts (T1 ++ T2)).card + 2 ≤ D := by exact_mod_cast hhit_R
    have hsd := Finset.card_sdiff_add_card_inter (Q x) (pathListVerts (T1 ++ T2))
    rw [hQ_card x hx] at hsd
    omega

/-- **Theorem 2.14 (Mixed-Pool Criterion — Hamiltonicity):**
Let `H` be a noncomplete `T₀`-tough graph (`T₀ = max(m₀, a + (6ℓ + 20) w)`) with `N ≥ 1` disjoint
clique cores of order `≥ m₀`, `w`-colorable exterior `E = A ⊔ B` where `|N_H(x) ∩ E| ≤ a` on `A`,
and every induced core-to-core path meets `M = ⋃_{x ∈ B} (N_H(x) ∩ E)` in at most `ℓ` vertices.
Then `H` is Hamiltonian. -/
theorem mixedPool_hamiltonian
    {H : SimpleGraph V} {c_conn d_conn a ℓ w N : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hnc : ∃ x y : V, x ≠ y ∧ ¬ H.Adj x y)
    (hτ : IsTough H (mixedPoolThreshold c_conn d_conn a ℓ w : ℝ))
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_card : ∀ i : Fin N, mixedPoolCoreOrder c_conn d_conn ≤ (P i).card)
    (hP_clique : ∀ i : Fin N, H.IsClique (P i : Set V))
    (hE_col : (H.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).Colorable w)
    (A B : Finset V)
    (hAB_disj : Disjoint A B)
    (hAB_eq : A ∪ B = Finset.univ \ Finset.univ.biUnion P)
    (hA_deg : ∀ x ∈ A, ∀ S : Finset V, S ⊆ Finset.univ \ Finset.univ.biUnion P →
      (∀ y ∈ S, H.Adj x y) → S.card ≤ a)
    (hM_bound : ∀ p : List V, IsInducedCorePath H P p →
      ∀ S : Finset V, S ⊆ p.toFinset →
        (∀ y ∈ S, y ∈ Finset.univ \ Finset.univ.biUnion P ∧ ∃ x ∈ B, H.Adj x y) → S.card ≤ ℓ) :
    H.IsHamiltonian := by
  classical
  have hm₀_ge : 240 ≤ mixedPoolCoreOrder c_conn d_conn := mixedPoolCoreOrder_ge hc
  have hV_ge2 : 2 ≤ (Finset.univ : Finset V).card := by
    have h0 := hP_card ⟨0, by omega⟩
    have hle : (P ⟨0, by omega⟩).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    omega
  obtain ⟨Q, _, _, T1, T2, _, _, _, hQ_adj, hQ_disj, _, hT1_pw, hT2_pw, hT12_disj,
    hT1_conn, hT2_conn, _, _, hQ_card⟩ :=
    mixedPool_hall_and_two_trees hc hPack hw hN hnc hτ P hP_disj hP_card hE_col A B hAB_disj
      hAB_eq hA_deg hM_bound Finset.univ Finset.univ hV_ge2 hV_ge2
  have hNonempty : 2 ≤ N ∨ (Finset.univ \ Finset.univ.biUnion P).Nonempty := by
    by_cases hN2 : 2 ≤ N
    · exact Or.inl hN2
    · right
      have hN1 : N = 1 := by omega
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨x, y, hxy, hnadj⟩ := hnc
      have hxC : x ∈ Finset.univ.biUnion P := by
        by_contra h
        have : x ∈ Finset.univ \ Finset.univ.biUnion P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hyC : y ∈ Finset.univ.biUnion P := by
        by_contra h
        have : y ∈ Finset.univ \ Finset.univ.biUnion P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      rcases Finset.mem_biUnion.mp hxC with ⟨i, _, hxi⟩
      rcases Finset.mem_biUnion.mp hyC with ⟨j, _, hyj⟩
      have hij : i = j := by ext; omega
      exact hnadj (hP_clique i (Finset.mem_coe.mpr hxi) (Finset.mem_coe.mpr (hij ▸ hyj)) hxy)
  obtain ⟨𝒲, _, h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_even, _⟩ :=
    cyclic_binary_parity_assembly H N hN P hP_disj T1 T2 hT1_pw hT2_pw hT12_disj
      hT1_conn hT2_conn Q hQ_adj hQ_disj hQ_card hNonempty
  refine clique_cores_absorption_hamiltonian H N hN P hP_disj
    (fun i => by have := hP_card i; omega) hP_clique (𝒲.map (fun p => p.verts))
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.two_le_length)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.nodup)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.chain)
    (fun p hp _ => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.head_mem, q.last_mem⟩)
    (fun p hp v hv => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.internal_not_mem v hv)
    (by rw [List.pairwise_map]; exact h𝒲_pw.imp fun h => h)
    (fun v hv => by
      have hvE : v ∈ Finset.univ \ Finset.univ.biUnion P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      rw [← h𝒲_int] at hvE
      rw [← pathListVerts_eq_listPathVerts_pf]
      have hsub : pathListInternals 𝒲 ⊆ pathListVerts 𝒲 := by
        intro w hw; rw [← pathListVerts_sdiff_C] at hw; exact (Finset.mem_sdiff.mp hw).1
      exact hsub hvE)
    (pathCoreGraph_connected_of_coreGraph_pf hN h𝒲_conn)
    (fun i => by rw [← coreDeg_eq_corePathDeg_pf P 𝒲 h𝒲_pw i]; exact h𝒲_even i)

/-- Lift a `CorePath` from `deleteVerts G R` to `G` by mapping vertices through `Subtype.val`. -/
private def liftCorePathFromDelete {G : SimpleGraph V} {R : Finset V}
    {C_H : Finset {v : V // v ∉ R}} (p : CorePath (deleteVerts G R) C_H) :
    CorePath G (C_H.image Subtype.val) where
  verts := p.verts.map Subtype.val
  nodup := p.nodup.map Subtype.val_injective
  chain := by
    have hgen : ∀ L : List {v : V // v ∉ R}, L.IsChain (deleteVerts G R).Adj →
        (L.map Subtype.val).IsChain G.Adj := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a t ih =>
        cases t with
        | nil => intro _; simp
        | cons b rest =>
          intro h
          rw [List.isChain_cons_cons] at h
          simp only [List.map_cons, List.isChain_cons_cons]
          exact ⟨h.1, ih h.2⟩
    exact hgen p.verts p.chain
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
    have hxy : x = y := Subtype.ext hyx.symm
    exact p.internal_not_mem x hx (hxy ▸ hy)

/-- **Theorem 2.14 (Mixed-Pool Criterion — Endpoint Hamilton Path):**
Given distinct vertices `u, v` in `G` each having at least `2` neighbors in `H = G - {u, v}`,
if `H` satisfies the Mixed-Pool hypotheses with `N ≥ 1` disjoint clique cores of order `≥ m₀`,
then `G` contains a Hamiltonian `u`-`v` path. -/
theorem mixedPool_endpoint_hamiltonPath
    {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {c_conn d_conn a ℓ w N : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hw : 1 ≤ w) (hN : 1 ≤ N)
    (hu_deg : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ x ∈ S, x ≠ u ∧ x ≠ v ∧ G.Adj u x)
    (hv_deg : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ x ∈ S, x ≠ u ∧ x ≠ v ∧ G.Adj v x)
    (hnc : ∃ x y : {z : V // z ∉ ({u, v} : Finset V)}, x ≠ y ∧ ¬ (deleteVerts G {u, v}).Adj x y)
    (hτ : IsTough (deleteVerts G {u, v}) (mixedPoolThreshold c_conn d_conn a ℓ w : ℝ))
    (P_H : Fin N → Finset {z : V // z ∉ ({u, v} : Finset V)})
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P_H i) (P_H j))
    (hP_card : ∀ i : Fin N, mixedPoolCoreOrder c_conn d_conn ≤ (P_H i).card)
    (hP_clique : ∀ i : Fin N, (deleteVerts G {u, v}).IsClique (P_H i : Set _))
    (hE_col : ((deleteVerts G {u, v}).induce
      ((Finset.univ \ Finset.univ.biUnion P_H : Finset _) : Set _)).Colorable w)
    (A B : Finset {z : V // z ∉ ({u, v} : Finset V)})
    (hAB_disj : Disjoint A B)
    (hAB_eq : A ∪ B = Finset.univ \ Finset.univ.biUnion P_H)
    (hA_deg : ∀ x ∈ A, ∀ S : Finset {z : V // z ∉ ({u, v} : Finset V)},
      S ⊆ Finset.univ \ Finset.univ.biUnion P_H →
      (∀ y ∈ S, (deleteVerts G {u, v}).Adj x y) → S.card ≤ a)
    (hM_bound : ∀ p : List {z : V // z ∉ ({u, v} : Finset V)},
      IsInducedCorePath (deleteVerts G {u, v}) P_H p →
      ∀ S : Finset {z : V // z ∉ ({u, v} : Finset V)}, S ⊆ p.toFinset →
        (∀ y ∈ S, y ∈ Finset.univ \ Finset.univ.biUnion P_H ∧
          ∃ x ∈ B, (deleteVerts G {u, v}).Adj x y) → S.card ≤ ℓ) :
    ∃ p : G.Walk u v, p.IsHamiltonian := by
  classical
  let W := {z : V // z ∉ ({u, v} : Finset V)}
  let H : SimpleGraph W := deleteVerts G {u, v}
  let A₁ : Finset W := Finset.univ.filter (fun z : W => G.Adj u z.1)
  let A₂ : Finset W := Finset.univ.filter (fun z : W => G.Adj v z.1)
  have hA₁_ge2 : 2 ≤ A₁.card := by
    obtain ⟨S, hS2, hS⟩ := hu_deg
    have hsub : S ⊆ A₁.image Subtype.val := by
      intro x hx
      obtain ⟨hxu, hxv, hadj⟩ := hS x hx
      have hxnot : x ∉ ({u, v} : Finset V) := by simp [hxu, hxv]
      exact Finset.mem_image.mpr ⟨⟨x, hxnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    omega
  have hA₂_ge2 : 2 ≤ A₂.card := by
    obtain ⟨S, hS2, hS⟩ := hv_deg
    have hsub : S ⊆ A₂.image Subtype.val := by
      intro x hx
      obtain ⟨hxu, hxv, hadj⟩ := hS x hx
      have hxnot : x ∉ ({u, v} : Finset V) := by simp [hxu, hxv]
      exact Finset.mem_image.mpr ⟨⟨x, hxnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    omega
  obtain ⟨Q_H, c₁, c₂, T1_H, T2_H, hc₁_A₁, hc₂_A₂, hc₁₂_ne, hQH_adj, hQH_disj, hcH_not_Q,
    hT1H_pw, hT2H_pw, hT12H_disj, hT1H_conn, hT2H_conn, hc₁_not_W, hc₂_not_W, hQH_card⟩ :=
    mixedPool_hall_and_two_trees hc hPack hw hN hnc hτ P_H hP_disj hP_card hE_col A B hAB_disj
      hAB_eq hA_deg hM_bound A₁ A₂ hA₁_ge2 hA₂_ge2
  -- Lift `P_H`, `T1_H`, `T2_H`, `Q_H`, `c₁`, `c₂` from `W` to `V`.
  let P : Fin N → Finset V := fun i => (P_H i).image Subtype.val
  let C_H : Finset W := Finset.univ.biUnion P_H
  let C : Finset V := Finset.univ.biUnion P
  have hC_eq : C = C_H.image Subtype.val := by
    ext z
    simp only [C, C_H, P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, x, hxi, rfl⟩; exact ⟨x, ⟨i, hxi⟩, rfl⟩
    · rintro ⟨x, ⟨i, hxi⟩, rfl⟩; exact ⟨i, x, hxi, rfl⟩
  have hP_disjV : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp (hP_disj i j hij) hx (Subtype.ext hyx.symm ▸ hy)
  have hP_cardV : ∀ i : Fin N, 3 ≤ (P i).card := by
    intro i
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have := hP_card i
    have := mixedPoolCoreOrder_ge (d_conn := d_conn) hc
    omega
  have hP_cliqueV : ∀ i : Fin N, G.IsClique (P i : Set V) := by
    intro i x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
    exact hP_clique i (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) (fun h => hxy (congrArg Subtype.val h))
  have huv_not_C : u ∉ C ∧ v ∉ C := by
    rw [hC_eq]
    constructor <;> intro h <;> rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_self u {v})
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  let liftCP : CorePath H C_H → CorePath G C := fun p =>
    (liftCorePathFromDelete p).castGraphCore (le_refl G) (by rw [hC_eq])
      (by rw [hC_eq]; exact (liftCorePathFromDelete p).internalSet_disj_C)
  have hlift_vertSet : ∀ p : CorePath H C_H, (liftCP p).vertSet = p.vertSet.image Subtype.val := by
    intro p; ext z
    simp only [liftCP, liftCorePathFromDelete, CorePath.castGraphCore, CorePath.vertSet,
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
    refine hT1H_pw.imp fun hdisj => ?_
    rw [hlift_vertSet, hlift_vertSet, Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hdisj hx (Subtype.ext hyx.symm ▸ hy)
  have hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet) := by
    rw [List.pairwise_map]
    refine hT2H_pw.imp fun hdisj => ?_
    rw [hlift_vertSet, hlift_vertSet, Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hdisj hx (Subtype.ext hyx.symm ▸ hy)
  have hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2) := by
    rw [hlift_listVerts, hlift_listVerts, Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hT12H_disj hx (Subtype.ext hyx.symm ▸ hy)
  have hcore_lift : ∀ (L : List (CorePath H C_H)),
      coreGraph hN P_H L ≤ coreGraph hN P (L.map liftCP) := by
    intro L i j ⟨hne, p, hp, hdir⟩
    refine ⟨hne, liftCP p, List.mem_map_of_mem hp, ?_⟩
    have hstart : coreOf hN P (liftCP p).startVert = coreOf hN P_H p.startVert := by
      have hm : p.startVert ∈ P_H (coreOf hN P_H p.startVert) := mem_core_coreOf hN p.startVert_mem_C
      have hs : (liftCP p).startVert = p.startVert.1 := by
        simp only [liftCP, liftCorePathFromDelete, CorePath.castGraphCore, CorePath.startVert,
          List.head_map]
      rw [hs]
      exact coreOf_eq_of_mem hN hP_disjV (Finset.mem_image_of_mem Subtype.val hm)
    have hend : coreOf hN P (liftCP p).endVert = coreOf hN P_H p.endVert := by
      have hm : p.endVert ∈ P_H (coreOf hN P_H p.endVert) := mem_core_coreOf hN p.endVert_mem_C
      have he : (liftCP p).endVert = p.endVert.1 := by
        simp only [liftCP, liftCorePathFromDelete, CorePath.castGraphCore, CorePath.endVert,
          List.getLast_map]
      rw [he]
      exact coreOf_eq_of_mem hN hP_disjV (Finset.mem_image_of_mem Subtype.val hm)
    rw [hstart, hend]
    exact hdir
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hT1_conn : (coreGraph hN P T1).Connected :=
    SimpleGraph.Connected.mk fun a b => (hT1H_conn a b).mono (hcore_lift T1_H)
  have hT2_conn : (coreGraph hN P T2).Connected :=
    SimpleGraph.Connected.mk fun a b => (hT2H_conn a b).mono (hcore_lift T2_H)
  have huv_not_W : u ∉ pathListVerts (T1 ++ T2) ∧ v ∉ pathListVerts (T1 ++ T2) := by
    rw [hT12_verts]
    constructor <;> intro h <;> rcases Finset.mem_image.mp h with ⟨x, _, hx⟩
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_self u {v})
    · exact x.2 (by rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  let Q : V → Finset V := fun x =>
    if hx : x ∉ ({u, v} : Finset V) then (Q_H ⟨x, hx⟩).image Subtype.val else ∅
  have hmem_EH_iff : ∀ (x : V) (hx : x ∉ ({u, v} : Finset V)),
      x ∈ (Finset.univ \ C) \ {u, v} ↔ (⟨x, hx⟩ : W) ∈ Finset.univ \ C_H := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hx, not_false_eq_true, and_true, hC_eq,
      Finset.mem_image, not_exists, not_and]
    constructor
    · intro h hmem; exact h ⟨x, hx⟩ hmem rfl
    · intro h y hy hyx; exact h (Subtype.ext (show y.1 = (⟨x, hx⟩ : W).1 from hyx) ▸ hy)
  obtain ⟨p_uv, 𝒲_rest, h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_even, _, pre, suf, _, _, hpuv_eq, _, _, _, _⟩ :=
    cyclic_binary_endpoint_assembly G N hN P hP_disjV u v huv huv_not_C.1 huv_not_C.2
      T1 T2 hT1_pw hT2_pw hT12_disj hT1_conn hT2_conn huv_not_W.1 huv_not_W.2
      Q
      (fun x hx y hy => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        simp only [Q, dif_pos hxuv, Finset.mem_image] at hy
        rcases hy with ⟨z, hz, rfl⟩
        exact hQH_adj ⟨x, hxuv⟩ ((hmem_EH_iff x hxuv).mp hx) z hz)
      (fun x hx => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        simp only [Q, dif_pos hxuv, Finset.mem_image, not_exists, not_and]
        exact ⟨fun z _ hz => z.2 (by rw [hz]; exact Finset.mem_insert_self u {v}),
          fun z _ hz => z.2 (by rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩)
      (fun x hx y hy hxy => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        have hyuv : y ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hy).2
        simp only [Q, dif_pos hxuv, dif_pos hyuv]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨b, hb, hba⟩
        exact Finset.disjoint_left.mp
          (hQH_disj ⟨x, hxuv⟩ ((hmem_EH_iff x hxuv).mp hx) ⟨y, hyuv⟩ ((hmem_EH_iff y hyuv).mp hy)
            (fun h => hxy (congrArg Subtype.val h))) ha (Subtype.ext hba.symm ▸ hb))
      (fun x hx => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        simp only [Q, dif_pos hxuv, hT12_verts]
        have hsdiff : (Q_H ⟨x, hxuv⟩ \ pathListVerts (T1_H ++ T2_H)).image Subtype.val ⊆
            (Q_H ⟨x, hxuv⟩).image Subtype.val \ (pathListVerts (T1_H ++ T2_H)).image Subtype.val := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          rcases Finset.mem_sdiff.mp ha with ⟨haQ, haW⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem Subtype.val haQ, fun hm => ?_⟩
          rcases Finset.mem_image.mp hm with ⟨b, hbW, hba⟩
          exact haW (Subtype.ext hba ▸ hbW)
        have hle := Finset.card_le_card hsdiff
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        exact le_trans (hQH_card ⟨x, hxuv⟩ ((hmem_EH_iff x hxuv).mp hx)) hle)
      c₁.1 c₂.1 (fun h => hc₁₂_ne (Subtype.ext h))
      (by have h := c₁.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
      (by have h := c₂.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h)
      (Finset.mem_filter.mp hc₁_A₁).2
      (Finset.mem_filter.mp hc₂_A₂).2
      (by
        rw [hT12_verts, Finset.mem_image]; rintro ⟨z, hz, hzc⟩
        exact hc₁_not_W (Subtype.ext hzc ▸ hz))
      (by
        rw [hT12_verts, Finset.mem_image]; rintro ⟨z, hz, hzc⟩
        exact hc₂_not_W (Subtype.ext hzc ▸ hz))
      (fun x hx hc1 => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        simp only [Q, dif_pos hxuv, Finset.mem_image] at hc1
        rcases hc1 with ⟨z, hz, hzc⟩
        exact (hcH_not_Q ⟨x, hxuv⟩ ((hmem_EH_iff x hxuv).mp hx)).1 (Subtype.ext hzc ▸ hz))
      (fun x hx hc2 => by
        have hxuv : x ∉ ({u, v} : Finset V) := (Finset.mem_sdiff.mp hx).2
        simp only [Q, dif_pos hxuv, Finset.mem_image] at hc2
        rcases hc2 with ⟨z, hz, hzc⟩
        exact (hcH_not_Q ⟨x, hxuv⟩ ((hmem_EH_iff x hxuv).mp hx)).2 (Subtype.ext hzc ▸ hz))
  let 𝒲_cp : List (CorePath (addEdge G u v) C) :=
    p_uv :: 𝒲_rest.map (CorePath.mono (le_addEdge G u v))
  refine clique_cores_absorption_hamiltonPath G huv N hN P hP_disjV hP_cardV hP_cliqueV
    (𝒲_cp.map (fun p => p.verts))
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.two_le_length)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.nodup)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.chain)
    (fun p hp _ => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.head_mem, q.last_mem⟩)
    (fun p hp x hx => by rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact q.internal_not_mem x hx)
    (by rw [List.pairwise_map]; exact h𝒲_pw.imp fun h => h)
    (fun x hx => by
      have hxE : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [← h𝒲_int] at hxE
      rw [← pathListVerts_eq_listPathVerts_pf]
      have hsub : pathListInternals 𝒲_cp ⊆ pathListVerts 𝒲_cp := by
        intro w hw; rw [← pathListVerts_sdiff_C] at hw; exact (Finset.mem_sdiff.mp hw).1
      exact hsub hxE)
    (pathCoreGraph_connected_of_coreGraph_pf hN h𝒲_conn)
    (fun i => by rw [← coreDeg_eq_corePathDeg_pf P 𝒲_cp h𝒲_pw i]; exact h𝒲_even i)
    p_uv.verts (by simp [𝒲_cp])
    (Or.inl ⟨pre, suf, by simpa [List.append_assoc] using hpuv_eq.symm⟩)

end MixedPoolCriterion

/-! ## Section 4: Gravier–Hoàng–Maffray Chromatic Bound & `P_h`-Free / Linear-Forest-Free Theorems -/

section GravierHoangMaffray

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A graph is `k`-colorable if every connected component is `k`-colorable. -/
private lemma colorable_of_components {G : SimpleGraph V} {k : ℕ}
    (h : ∀ c : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = c}).Colorable k) :
    G.Colorable k := by
  let col : ∀ c : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = c}).Coloring (Fin k) :=
    fun c => Classical.choice (h c)
  refine ⟨SimpleGraph.Coloring.mk (fun v => col (G.connectedComponentMk v) ⟨v, rfl⟩) ?_⟩
  intro u v huv
  have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
    SimpleGraph.ConnectedComponent.sound huv.reachable
  have h1 : ∀ (c₁ c₂ : G.ConnectedComponent) (hc : c₁ = c₂)
      (hu₁ : G.connectedComponentMk u = c₁) (hu₂ : G.connectedComponentMk u = c₂),
      col c₁ ⟨u, hu₁⟩ = col c₂ ⟨u, hu₂⟩ := by
    rintro c _ rfl _ _; rfl
  rw [h1 _ _ heq rfl heq]
  exact (col (G.connectedComponentMk v)).valid (v := ⟨u, heq⟩) (w := ⟨v, rfl⟩) huv

omit [Fintype V] [DecidableEq V] in
private lemma colorable_of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (hH : H.Colorable k) : G.Colorable k := by
  obtain ⟨c⟩ := hH
  exact ⟨c.comp e.toHom⟩

omit [Fintype V] in
/-- If `G[S]` is not `k`-colorable, some connected component `C ⊆ S` of `G[S]` is nonempty,
connected, not `k`-colorable, and closed under neighbors inside `S`. -/
private lemma exists_noncolorable_component {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (hnot : ¬ (G.induce (S : Set V)).Colorable k) :
    ∃ C : Finset V,
      C ⊆ S ∧ C.Nonempty ∧
      (G.induce (C : Set V)).Connected ∧
      ¬ (G.induce (C : Set V)).Colorable k ∧
      (∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C) := by
  classical
  let H := G.induce (S : Set V)
  have hex : ∃ c : H.ConnectedComponent,
      ¬ (H.induce {x : (S : Set V) | H.connectedComponentMk x = c}).Colorable k := by
    by_contra hall; push Not at hall
    exact hnot (colorable_of_components hall)
  obtain ⟨c, hc_not⟩ := hex
  let C : Finset V := S.filter (fun v => ∃ hv : v ∈ S, H.connectedComponentMk ⟨v, hv⟩ = c)
  have hCS : C ⊆ S := Finset.filter_subset _ S
  have hC_ne : C.Nonempty := by
    obtain ⟨x, hx⟩ := c.exists_rep
    exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp x.2, hx⟩⟩
  let iso : H.induce {x : (S : Set V) | H.connectedComponentMk x = c} ≃g G.induce (C : Set V) :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp x.1.2, Finset.mem_coe.mp x.1.2, x.2⟩)⟩
      invFun := fun y =>
        have hy := Finset.mem_filter.mp (Finset.mem_coe.mp y.2)
        ⟨⟨y.1, Finset.mem_coe.mpr hy.1⟩, hy.2.choose_spec⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
      map_rel_iff' := Iff.rfl }
  have hC_not : ¬ (G.induce (C : Set V)).Colorable k := fun h => hc_not (colorable_of_iso iso h)
  have hC_closed : ∀ u ∈ C, ∀ v ∈ S, G.Adj u v → v ∈ C := by
    intro u hu v hv huv
    have hu_f := Finset.mem_filter.mp hu
    have hmk : H.connectedComponentMk ⟨v, Finset.mem_coe.mpr hv⟩ = c := by
      have hadj : H.Adj ⟨u, Finset.mem_coe.mpr hu_f.1⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := huv
      exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hu_f.2.choose_spec
    exact Finset.mem_filter.mpr ⟨hv, hv, hmk⟩
  have hC_conn : (G.induce (C : Set V)).Connected := by
    obtain ⟨v₀, hv₀⟩ := hC_ne
    have : Nonempty (C : Set V) := ⟨⟨v₀, Finset.mem_coe.mpr hv₀⟩⟩
    refine SimpleGraph.Connected.mk fun a b => ?_
    have ha := Finset.mem_filter.mp (Finset.mem_coe.mp a.2)
    have hb := Finset.mem_filter.mp (Finset.mem_coe.mp b.2)
    have hreach : H.Reachable ⟨a.1, Finset.mem_coe.mpr ha.1⟩ ⟨b.1, Finset.mem_coe.mpr hb.1⟩ :=
      SimpleGraph.ConnectedComponent.exact (ha.2.choose_spec.trans hb.2.choose_spec.symm)
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {x y : (S : Set V)} (q : H.Walk x y) (hx : x.1 ∈ C) (hy : y.1 ∈ C),
        (G.induce (C : Set V)).Reachable ⟨x.1, Finset.mem_coe.mpr hx⟩ ⟨y.1, Finset.mem_coe.mpr hy⟩ := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact SimpleGraph.Reachable.refl _
      | @cons x z y hxz q' ih =>
        intro hx hy
        have hz : z.1 ∈ C := hC_closed x.1 hx z.1 (Finset.mem_coe.mp z.2) hxz
        exact (show (G.induce (C : Set V)).Adj ⟨x.1, Finset.mem_coe.mpr hx⟩ ⟨z.1, Finset.mem_coe.mpr hz⟩
          from hxz).reachable.trans (ih hz hy)
    exact hwalk p (Finset.mem_coe.mp a.2) (Finset.mem_coe.mp b.2)
  exact ⟨C, hCS, hC_ne, hC_conn, hC_not, hC_closed⟩

omit [Fintype V] in
/-- If `S ⊆ A ∪ B` with `G[A]` `k₁`-colorable and `G[B]` `k₂`-colorable, then `G[S]` is
`(k₁ + k₂)`-colorable. -/
private lemma colorable_of_subset_union {G : SimpleGraph V} {S A B : Finset V} {k₁ k₂ : ℕ}
    (hsub : S ⊆ A ∪ B)
    (hA : (G.induce (A : Set V)).Colorable k₁)
    (hB : (G.induce (B : Set V)).Colorable k₂) :
    (G.induce (S : Set V)).Colorable (k₁ + k₂) := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  refine ⟨SimpleGraph.Coloring.mk (fun x =>
    if hxA : x.1 ∈ A then ⟨(cA ⟨x.1, Finset.mem_coe.mpr hxA⟩).1, by omega⟩
    else
      ⟨k₁ + (cB ⟨x.1, Finset.mem_coe.mpr
        ((Finset.mem_union.mp (hsub (Finset.mem_coe.mp x.2))).resolve_left hxA)⟩).1, by omega⟩) ?_⟩
  intro x y hxy
  split_ifs with hxA hyA hyA
  · intro heq
    have hval := congrArg (Fin.val : Fin (k₁ + k₂) → ℕ) heq
    dsimp only at hval
    exact cA.valid (v := ⟨x.1, Finset.mem_coe.mpr hxA⟩) (w := ⟨y.1, Finset.mem_coe.mpr hyA⟩)
      hxy (Fin.ext hval)
  · intro heq
    have hval := congrArg (Fin.val : Fin (k₁ + k₂) → ℕ) heq
    dsimp only at hval
    have := (cA ⟨x.1, Finset.mem_coe.mpr hxA⟩).2
    omega
  · intro heq
    have hval := congrArg (Fin.val : Fin (k₁ + k₂) → ℕ) heq
    dsimp only at hval
    have := (cA ⟨y.1, Finset.mem_coe.mpr hyA⟩).2
    omega
  · intro heq
    have hval := congrArg (Fin.val : Fin (k₁ + k₂) → ℕ) heq
    dsimp only at hval
    have hxB : x.1 ∈ B := (Finset.mem_union.mp (hsub (Finset.mem_coe.mp x.2))).resolve_left hxA
    have hyB : y.1 ∈ B := (Finset.mem_union.mp (hsub (Finset.mem_coe.mp y.2))).resolve_left hyA
    exact cB.valid (v := ⟨x.1, Finset.mem_coe.mpr hxB⟩) (w := ⟨y.1, Finset.mem_coe.mpr hyB⟩)
      hxy (Fin.ext (by omega))

omit [Fintype V] in
/-- In a connected induced subgraph `G[U]`, any nonempty component `C ⊆ U \ N` has a neighbor in
any nonempty set `N ⊆ U` provided no edge joins `C` to `(U \ N) \ C`. -/
private lemma exists_boundary_neighbor_into_component {G : SimpleGraph V} {U C N : Finset V}
    (hU_conn : (G.induce (U : Set V)).Connected)
    (hCU : C ⊆ U) (hNU : N ⊆ U) (hC_ne : C.Nonempty) (hN_ne : N.Nonempty)
    (hdisj : Disjoint C N)
    (hclosed : ∀ u ∈ C, ∀ v ∈ U \ N, G.Adj u v → v ∈ C) :
    ∃ x ∈ N, ∃ y ∈ C, G.Adj x y := by
  obtain ⟨a, haN⟩ := hN_ne
  obtain ⟨b, hbC⟩ := hC_ne
  obtain ⟨p⟩ := hU_conn ⟨a, Finset.mem_coe.mpr (hNU haN)⟩ ⟨b, Finset.mem_coe.mpr (hCU hbC)⟩
  have hstep : ∀ {x y : (U : Set V)} (q : (G.induce (U : Set V)).Walk x y),
      x.1 ∉ C → y.1 ∈ C → ∃ u v : (U : Set V), u.1 ∉ C ∧ v.1 ∈ C ∧ G.Adj u.1 v.1 := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy hx
    | @cons x z y hxz q' ih =>
      intro hx hy
      by_cases hz : z.1 ∈ C
      · exact ⟨x, z, hx, hz, hxz⟩
      · exact ih hz hy
  have ha_notC : a ∉ C := fun h => Finset.disjoint_left.mp hdisj h haN
  obtain ⟨x, y, hxnotC, hyC, hxy⟩ := hstep p ha_notC hbC
  have hxN : x.1 ∈ N := by
    by_contra hxnotN
    exact hxnotC (hclosed y.1 hyC x.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp x.2, hxnotN⟩) hxy.symm)
  exact ⟨x.1, hxN, y.1, hyC, hxy⟩

/-- Local step of Gravier–Hoàng–Maffray: in a `P_h`-free graph (`h ≥ 4`), if every open
neighborhood is `a`-colorable (`a ≥ 1`), then the graph is `((h - 2) * a)`-colorable. -/
private lemma ghm_local_claim {G : SimpleGraph V} {h a : ℕ} (hh : 4 ≤ h) (ha : 1 ≤ a)
    (hfree : IsPathFree G h)
    (hN_col : ∀ v : V, (G.induce (G.neighborSet v)).Colorable a) :
    G.Colorable ((h - 2) * a) := by
  classical
  refine colorable_of_components fun comp => ?_
  by_contra hnot
  let W := {v : V | G.connectedComponentMk v = comp}
  let G₀ : SimpleGraph W := G.induce W
  have hG₀_free : IsPathFree G₀ h := hfree.induce W
  have hG₀_Ncol : ∀ v : W, (G₀.induce (G₀.neighborFinset v : Set W)).Colorable a := by
    intro v
    obtain ⟨c⟩ := hN_col v.1
    refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x.1.1,
      (G₀.mem_neighborFinset v x.1).mp (Finset.mem_coe.mp x.2)⟩) ?_⟩
    intro x y hxy
    exact c.valid
      (v := ⟨x.1.1, (G₀.mem_neighborFinset v x.1).mp (Finset.mem_coe.mp x.2)⟩)
      (w := ⟨y.1.1, (G₀.mem_neighborFinset v y.1).mp (Finset.mem_coe.mp y.2)⟩) hxy
  have hG₀_conn : G₀.Connected := by
    obtain ⟨v₀, hv₀⟩ := comp.exists_rep
    have : Nonempty W := ⟨⟨v₀, hv₀⟩⟩
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hr : G.Reachable x.1 y.1 :=
      SimpleGraph.ConnectedComponent.exact (x.2.trans y.2.symm)
    obtain ⟨p⟩ := hr
    have hwalk : ∀ {a b : V} (q : G.Walk a b) (ha' : G.connectedComponentMk a = comp)
        (hb' : G.connectedComponentMk b = comp), G₀.Reachable ⟨a, ha'⟩ ⟨b, hb'⟩ := by
      intro a b q
      induction q with
      | nil => intro ha' hb'; exact SimpleGraph.Reachable.refl _
      | @cons a z b haz q' ih =>
        intro ha' hb'
        have hz' : G.connectedComponentMk z = comp :=
          (SimpleGraph.ConnectedComponent.sound haz.reachable).symm.trans ha'
        exact (show G₀.Adj ⟨a, ha'⟩ ⟨z, hz'⟩ from haz).reachable.trans (ih hz' hb')
    exact hwalk p x.2 y.2
  -- Base step `k = 0`: build `(v₁, v₂)` and component `C₁ ⊆ R₁` with `¬ Colorable ((h - 3) * a)`.
  obtain ⟨v₁⟩ := hG₀_conn.nonempty
  let N₁ : Finset W := G₀.neighborFinset v₁
  let R₁ : Finset W := Finset.univ \ insert v₁ N₁
  have hR₁_not : ¬ (G₀.induce (R₁ : Set W)).Colorable ((h - 3) * a) := by
    intro hR₁_col
    apply hnot
    obtain ⟨cR⟩ := hR₁_col
    obtain ⟨cN⟩ := hG₀_Ncol v₁
    have hpos : 0 < (h - 3) * a := Nat.mul_pos (by omega) ha
    have hsum_eq : (h - 3) * a + a = (h - 2) * a := by
      have : (h - 3 + 1) * a = (h - 2) * a := by congr 1; omega
      linarith
    refine ⟨SimpleGraph.Coloring.mk (fun x : W =>
      if hx1 : x = v₁ then ⟨0, by omega⟩
      else if hxN : x ∈ N₁ then ⟨(h - 3) * a + (cN ⟨x, Finset.mem_coe.mpr hxN⟩).1, by omega⟩
      else
        ⟨(cR ⟨x, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hxN]⟩)⟩).1,
          by omega⟩) ?_⟩
    intro x y hxy
    by_cases hx1 : x = v₁ <;> by_cases hy1 : y = v₁
    · exact absurd (hx1.trans hy1.symm) hxy.ne
    · subst hx1
      have hyN : y ∈ N₁ := (G₀.mem_neighborFinset x y).mpr hxy
      simp only [↓reduceDIte, hy1, hyN]
      intro heq
      have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
      dsimp only at hval; omega
    · subst hy1
      have hxN : x ∈ N₁ := (G₀.mem_neighborFinset y x).mpr hxy.symm
      simp only [hx1, ↓reduceDIte, hxN]
      intro heq
      have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
      dsimp only at hval; omega
    · simp only [hx1, hy1, ↓reduceDIte]
      split_ifs with hxN hyN hyN
      · intro heq
        have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
        dsimp only at hval
        exact cN.valid (v := ⟨x, Finset.mem_coe.mpr hxN⟩) (w := ⟨y, Finset.mem_coe.mpr hyN⟩)
          hxy (Fin.ext (by omega))
      · intro heq
        have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
        dsimp only at hval
        have hyR : y ∈ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hy1, hyN]⟩
        have := (cR ⟨y, Finset.mem_coe.mpr hyR⟩).2
        omega
      · intro heq
        have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
        dsimp only at hval
        have hxR : x ∈ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hxN]⟩
        have := (cR ⟨x, Finset.mem_coe.mpr hxR⟩).2
        omega
      · intro heq
        have hval := congrArg (Fin.val : Fin ((h - 2) * a) → ℕ) heq
        dsimp only at hval
        have hxR : x ∈ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx1, hxN]⟩
        have hyR : y ∈ R₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hy1, hyN]⟩
        exact cR.valid (v := ⟨x, Finset.mem_coe.mpr hxR⟩) (w := ⟨y, Finset.mem_coe.mpr hyR⟩)
          hxy (Fin.ext hval)
  obtain ⟨C₁, hC₁R, hC₁ne, hC₁conn, hC₁not, hC₁closed⟩ := exists_noncolorable_component hR₁_not
  have hU_conn : (G₀.induce ((Finset.univ : Finset W) : Set W)).Connected := by
    let e : G₀ ≃g G₀.induce ((Finset.univ : Finset W) : Set W) :=
      { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => by ext; rfl
        map_rel_iff' := Iff.rfl }
    have : Nonempty ((Finset.univ : Finset W) : Set W) := ⟨e v₁⟩
    exact SimpleGraph.Connected.mk fun x y => (hG₀_conn x.1 y.1).map e.toHom
  obtain ⟨v₂, hv₂_ins, w₁, hw₁_C₁, hv₂w₁⟩ := exists_boundary_neighbor_into_component
    hU_conn (Finset.subset_univ C₁) (Finset.subset_univ (insert v₁ N₁)) hC₁ne
    ⟨v₁, Finset.mem_insert_self v₁ N₁⟩
    (Finset.disjoint_sdiff.symm.mono_left hC₁R) hC₁closed
  have hv₂_N₁ : v₂ ∈ N₁ := by
    rcases Finset.mem_insert.mp hv₂_ins with rfl | hv₂N
    · exfalso
      have hw₁_N₁ : w₁ ∈ N₁ := (G₀.mem_neighborFinset v₂ w₁).mpr hv₂w₁
      exact (Finset.mem_sdiff.mp (hC₁R hw₁_C₁)).2 (Finset.mem_insert_of_mem hw₁_N₁)
    · exact hv₂N
  have hv₁₂_adj : G₀.Adj v₁ v₂ := (G₀.mem_neighborFinset v₁ v₂).mp hv₂_N₁
  -- Inductive step: for every `k ≤ h - 3`, produce an induced `P_{k+2}` and component `C`
  -- anticomplete to the first `k + 1` vertices, hit by the last vertex, and not `((h - 3 - k) * a)`-colorable.
  have hchain : ∀ k : ℕ, k ≤ h - 3 →
      ∃ (f : Fin (k + 2) → W) (C : Finset W),
        Function.Injective f ∧
        (∀ i j : Fin (k + 2), G₀.Adj (f i) (f j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∧
        (G₀.induce (C : Set W)).Connected ∧
        ¬ (G₀.induce (C : Set W)).Colorable ((h - 3 - k) * a) ∧
        (∀ i : Fin (k + 2), f i ∉ C) ∧
        (∀ i : Fin (k + 2), i.1 + 1 < k + 2 → ∀ w ∈ C, ¬ G₀.Adj (f i) w) ∧
        (∃ w ∈ C, G₀.Adj (f ⟨k + 1, by omega⟩) w) := by
    intro k
    induction k with
    | zero =>
      intro _
      let f₂ : Fin 2 → W := ![v₁, v₂]
      refine ⟨f₂, C₁, ?_, ?_, hC₁conn, hC₁not, ?_, ?_, ⟨w₁, hw₁_C₁, hv₂w₁⟩⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hv₁₂_adj.ne
        · exact absurd hij.symm hv₁₂_adj.ne
        · rfl
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [f₂, hv₁₂_adj, hv₁₂_adj.symm]
      · intro i hiC
        have hiR := Finset.mem_sdiff.mp (hC₁R hiC)
        fin_cases i
        · exact hiR.2 (Finset.mem_insert_self v₁ N₁)
        · exact hiR.2 (Finset.mem_insert_of_mem hv₂_N₁)
      · intro i hi w hwC hadj
        fin_cases i
        · have hwN : w ∈ N₁ := (G₀.mem_neighborFinset v₁ w).mpr hadj
          exact (Finset.mem_sdiff.mp (hC₁R hwC)).2 (Finset.mem_insert_of_mem hwN)
        · simp at hi
    | succ k ih =>
      intro hk
      obtain ⟨f, C, hf_inj, hf_adj, hC_conn, hC_not, hf_notC, hf_anti, ⟨w₀, hw₀C, hvw₀⟩⟩ :=
        ih (by omega)
      let v : W := f ⟨k + 1, by omega⟩
      let Nk : Finset W := C.filter (fun w => G₀.Adj v w)
      let Rk : Finset W := C \ Nk
      have hNk_sub : Nk ⊆ G₀.neighborFinset v := fun w hw =>
        (G₀.mem_neighborFinset v w).mpr (Finset.mem_filter.mp hw).2
      have hNk_col : (G₀.induce (Nk : Set W)).Colorable a := by
        obtain ⟨c⟩ := hG₀_Ncol v
        exact ⟨SimpleGraph.Coloring.mk (fun x => c ⟨x.1, Finset.mem_coe.mpr (hNk_sub (Finset.mem_coe.mp x.2))⟩)
          fun hxy => c.valid hxy⟩
      have hRk_not : ¬ (G₀.induce (Rk : Set W)).Colorable ((h - 3 - (k + 1)) * a) := by
        intro hRk_col
        apply hC_not
        have hsum : (h - 3 - (k + 1)) * a + a = (h - 3 - k) * a := by
          have : (h - 3 - (k + 1) + 1) * a = (h - 3 - k) * a := by congr 1; omega
          linarith
        rw [← hsum]
        refine colorable_of_subset_union (A := Rk) (B := Nk) ?_ hRk_col hNk_col
        intro x hx
        by_cases hxN : x ∈ Nk
        · exact Finset.mem_union_right _ hxN
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
      obtain ⟨C', hC'R, hC'ne, hC'conn, hC'not, hC'closed⟩ := exists_noncolorable_component hRk_not
      have hC'C : C' ⊆ C := hC'R.trans Finset.sdiff_subset
      have hNk_ne : Nk.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀C, hvw₀⟩⟩
      obtain ⟨v_next, hv_next_Nk, w_next, hw_next_C', hv_next_adj⟩ :=
        exists_boundary_neighbor_into_component hC_conn hC'C (Finset.filter_subset _ C)
          hC'ne hNk_ne (Finset.disjoint_sdiff.symm.mono_left hC'R) hC'closed
      have hv_next_C : v_next ∈ C := (Finset.mem_filter.mp hv_next_Nk).1
      have hv_adj_next : G₀.Adj v v_next := (Finset.mem_filter.mp hv_next_Nk).2
      let f' : Fin (k + 3) → W := Fin.snoc (α := fun _ => W) f v_next
      have hf'_last : f' ⟨k + 2, by omega⟩ = v_next :=
        Fin.snoc_last (α := fun _ => W) v_next f
      have hf'_inj : Function.Injective f' := by
        intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro _; rfl
          · intro hij; exfalso
            simp only [f', Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hf_notC j' (hij ▸ hv_next_C)
        · intro j
          refine Fin.lastCases ?_ (fun j' => ?_) j
          · intro hij; exfalso
            simp only [f', Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact hf_notC i' (hij.symm ▸ hv_next_C)
          · intro hij
            simp only [f', Fin.snoc_castSucc] at hij
            rw [hf_inj hij]
      have hf'_adj : ∀ i j : Fin (k + 3), G₀.Adj (f' i) (f' j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
        intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [f']
          · simp only [f', Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            by_cases hj' : j'.1 = k + 1
            · have hjeq : j' = ⟨k + 1, by omega⟩ := Fin.ext hj'
              rw [hjeq]
              simp [v, hv_adj_next.symm]
            · have hjlt : j'.1 + 1 < k + 2 := by omega
              have hnotadj : ¬ G₀.Adj v_next (f j') := fun h => hf_anti j' hjlt v_next hv_next_C h.symm
              simp only [hnotadj, false_iff, not_or]
              omega
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp only [f', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
            by_cases hi' : i'.1 = k + 1
            · have hieq : i' = ⟨k + 1, by omega⟩ := Fin.ext hi'
              rw [hieq]
              simp [v, hv_adj_next]
            · have hilt : i'.1 + 1 < k + 2 := by omega
              have hnotadj : ¬ G₀.Adj (f i') v_next := hf_anti i' hilt v_next hv_next_C
              simp only [hnotadj, false_iff, not_or]
              omega
          · simp only [f', Fin.snoc_castSucc, Fin.val_castSucc]
            exact hf_adj i' j'
      refine ⟨f', C', hf'_inj, hf'_adj, hC'conn, hC'not, ?_, ?_, ⟨w_next, hw_next_C', by
        rwa [hf'_last]⟩⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [f', Fin.snoc_last]
          exact fun h => (Finset.mem_sdiff.mp (hC'R h)).2 hv_next_Nk
        · simp only [f', Fin.snoc_castSucc]
          exact fun h => hf_notC i' (hC'C h)
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hlt; simp at hlt
        · intro _ w hwC' hadj'
          simp only [f', Fin.snoc_castSucc] at hadj'
          by_cases hi' : i'.1 = k + 1
          · have hieq : i' = ⟨k + 1, by omega⟩ := Fin.ext hi'
            rw [hieq] at hadj'
            have hwNk : w ∈ Nk := Finset.mem_filter.mpr ⟨hC'C hwC', hadj'⟩
            exact (Finset.mem_sdiff.mp (hC'R hwC')).2 hwNk
          · exact hf_anti i' (by omega) w (hC'C hwC') hadj'
  -- Finish: at `k = h - 3`, append `w ∈ C` to get an induced `P_h` in `G₀`!
  obtain ⟨f, C, hf_inj, hf_adj, _, _, hf_notC, hf_anti, ⟨w_last, hw_last_C, hlast_adj⟩⟩ :=
    hchain (h - 3) le_rfl
  let f_snoc : Fin ((h - 3) + 2 + 1) → W := Fin.snoc (α := fun _ => W) f w_last
  let f_h : Fin h → W := fun i => f_snoc ⟨i.1, by omega⟩
  apply hG₀_free
  refine ⟨f_h, ?_, ?_⟩
  · intro i j hij
    have hsnoc_inj : Function.Injective f_snoc := by
      intro a
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · intro b
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro _; rfl
        · intro hab; exfalso
          simp only [f_snoc, Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact hf_notC b' (hab ▸ hw_last_C)
      · intro b
        refine Fin.lastCases ?_ (fun b' => ?_) b
        · intro hab; exfalso
          simp only [f_snoc, Fin.snoc_castSucc, Fin.snoc_last] at hab
          exact hf_notC a' (hab.symm ▸ hw_last_C)
        · intro hab
          simp only [f_snoc, Fin.snoc_castSucc] at hab
          rw [hf_inj hab]
    exact Fin.ext (congrArg (Fin.val : Fin ((h - 3) + 2 + 1) → ℕ) (hsnoc_inj hij))
  · intro i j
    change G₀.Adj (f_snoc ⟨i.1, _⟩) (f_snoc ⟨j.1, _⟩) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    have hsnoc_adj : ∀ a b : Fin ((h - 3) + 2 + 1),
        G₀.Adj (f_snoc a) (f_snoc b) ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
      intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp [f_snoc]
        · simp only [f_snoc, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
          by_cases hb' : b'.1 = (h - 3) + 1
          · have hbeq : b' = ⟨(h - 3) + 1, by omega⟩ := Fin.ext hb'
            rw [hbeq]; simp [hlast_adj.symm]
          · have hnotadj : ¬ G₀.Adj w_last (f b') := fun h => hf_anti b' (by omega) w_last hw_last_C h.symm
            simp only [hnotadj, false_iff, not_or]; omega
      · refine Fin.lastCases ?_ (fun b' => ?_) b
        · simp only [f_snoc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
          by_cases ha' : a'.1 = (h - 3) + 1
          · have haeq : a' = ⟨(h - 3) + 1, by omega⟩ := Fin.ext ha'
            rw [haeq]; simp [hlast_adj]
          · have hnotadj : ¬ G₀.Adj (f a') w_last := hf_anti a' (by omega) w_last hw_last_C
            simp only [hnotadj, false_iff, not_or]; omega
        · simp only [f_snoc, Fin.snoc_castSucc, Fin.val_castSucc]
          exact hf_adj a' b'
    exact hsnoc_adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩

/-- **Gravier–Hoàng–Maffray Chromatic Bound (2003):**
For all integers `h ≥ 4` and `r ≥ 1`, every `P_h`-free graph with clique number at most `r`
(i.e. `G.CliqueFree (r + 1)`) is `(h - 2) ^ (r - 1)`-colorable. -/
theorem gravier_hoang_maffray_chi {h r : ℕ} (hh : 4 ≤ h) (hr : 1 ≤ r) :
    ∀ {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W},
      IsPathFree G h → G.CliqueFree (r + 1) → G.Colorable ((h - 2) ^ (r - 1)) := by
  induction r with
  | zero => omega
  | succ r' ih =>
    intro W _ _ G hfree hcf
    classical
    by_cases hr'0 : r' = 0
    · subst hr'0
      simp only [Nat.sub_self, pow_zero]
      refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
      intro u v huv
      exfalso
      apply hcf {u, v}
      refine ⟨?_, Finset.card_pair huv.ne⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact huv
      · exact huv.symm
      · exact absurd rfl hab
    · have hr'1 : 1 ≤ r' := by omega
      have hpow_pos : 1 ≤ (h - 2) ^ (r' - 1) := Nat.one_le_pow _ _ (by omega)
      have hpow_eq : (h - 2) * (h - 2) ^ (r' - 1) = (h - 2) ^ r' := by
        rw [← pow_succ']
        congr 1; omega
      rw [show r' + 1 - 1 = r' by omega, ← hpow_eq]
      refine ghm_local_claim hh hpow_pos hfree fun v => ?_
      refine ih hr'1 (hfree.induce _) ?_
      intro t ht
      let T : Finset W := insert v (t.image Subtype.val)
      have hv_not : v ∉ t.image Subtype.val := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨x, _, hxv⟩
        have hadj : G.Adj v x.1 := x.2
        rw [hxv] at hadj
        exact G.loopless.irrefl v hadj
      apply hcf T
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [T, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_image] at ha hb
        rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
        · exact absurd rfl hab
        · exact y.2
        · exact x.2.symm
        · exact ht.1 hx hy (fun h => hab (congrArg Subtype.val h))
      · rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ Subtype.val_injective,
          ht.2]

end GravierHoangMaffray

section PathFreeMain

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Explicit toughness threshold for `P_h`-free graphs (`h ≥ 4`):
`max(m₀, (6(h - 3) + 20) · (h - 2) ^ (m₀ - 2))` where `m₀ = mixedPoolCoreOrder c_conn d_conn`. -/
def pathFreeThreshold (c_conn d_conn h : ℕ) : ℕ :=
  mixedPoolThreshold c_conn d_conn 0 (h - 3) ((h - 2) ^ (mixedPoolCoreOrder c_conn d_conn - 2))

/-- At the DeVos–McDonald–Pivotto constants `c_conn = 6, d_conn = 6`, `pathFreeThreshold 6 6 h`
equals `(6 * h + 2) * (h - 2) ^ 1726` for all `h ≥ 4`. -/
theorem pathFreeThreshold_six_six {h : ℕ} (hh : 4 ≤ h) :
    pathFreeThreshold 6 6 h = (6 * h + 2) * (h - 2) ^ 1726 := by
  unfold pathFreeThreshold mixedPoolThreshold
  rw [mixedPoolCoreOrder_six_six]
  have h2 : 2 ≤ h - 2 := by omega
  have hpow_gen : ∀ e : ℕ, 11 ≤ e → 1728 ≤ (h - 2) ^ e := fun e he =>
    le_trans (by decide : 1728 ≤ 2 ^ 11)
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he)
        (Nat.pow_le_pow_left h2 e))
  have hpow : 1728 ≤ (h - 2) ^ 1726 := hpow_gen 1726 (by decide)
  have h6 : 6 * (h - 3) + 20 = 6 * h + 2 := by omega
  have h1726 : (1728 : ℕ) - 2 = 1726 := rfl
  rw [zero_add, h6, h1726]
  have hle : 1728 ≤ (6 * h + 2) * (h - 2) ^ 1726 :=
    le_trans hpow (Nat.le_mul_of_pos_left _ (by omega))
  exact max_eq_right hle

/-- Inclusion-maximal packing of pairwise disjoint `m`-cliques leaves a `CliqueFree m` exterior. -/
private lemma exists_maximal_clique_packing (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (N : ℕ) (P : Fin N → Finset V),
      (∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ i : Fin N, (P i).card = m) ∧
      (∀ i : Fin N, G.IsClique (P i : Set V)) ∧
      (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).CliqueFree m := by
  classical
  let valid : Finset (Finset V) → Prop := fun 𝒞 =>
    (∀ K ∈ 𝒞, K.card = m ∧ G.IsClique (K : Set V)) ∧
    Set.Pairwise (𝒞 : Set (Finset V)) Disjoint
  let cands : Finset (Finset (Finset V)) := Finset.univ.filter valid
  have hne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [valid]⟩⟩
  obtain ⟨𝒞, h𝒞_mem, h𝒞_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨h𝒞_cl, h𝒞_pw⟩ := (Finset.mem_filter.mp h𝒞_mem).2
  let e : Fin 𝒞.card ≃ 𝒞 := (Fintype.equivFinOfCardEq (by simp)).symm
  let P : Fin 𝒞.card → Finset V := fun i => (e i).1
  refine ⟨𝒞.card, P, ?_, fun i => (h𝒞_cl (e i).1 (e i).2).1, fun i => (h𝒞_cl (e i).1 (e i).2).2, ?_⟩
  · intro i j hij
    exact h𝒞_pw (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · intro t ht
    let K : Finset V := t.image Subtype.val
    have hK_card : K.card = m := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ht.2]
    have hK_cl : G.IsClique (K : Set V) := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨y, hy, rfl⟩
      exact ht.1 hx hy (fun h => hab (congrArg Subtype.val h))
    have hK_disj : ∀ K' ∈ 𝒞, Disjoint K K' := by
      intro K' hK'
      rw [Finset.disjoint_left]
      intro v hvK hvK'
      rcases Finset.mem_image.mp hvK with ⟨x, _, rfl⟩
      have hx_in : x.1 ∈ Finset.univ.biUnion P :=
        Finset.mem_biUnion.mpr ⟨e.symm ⟨K', hK'⟩, Finset.mem_univ _, by simpa [P] using hvK'⟩
      exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp x.2)).2 hx_in
    have hK_not_mem : K ∉ 𝒞 := by
      intro hmem
      have hdisj := hK_disj K hmem
      have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hKne
      exact Finset.disjoint_left.mp hdisj hv hv
    have h𝒞'_valid : valid (insert K 𝒞) := by
      refine ⟨fun K' hK' => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hK' with rfl | hK'𝒞
        · exact ⟨hK_card, hK_cl⟩
        · exact h𝒞_cl K' hK'𝒞
      · intro A hA B hB hAB
        simp only [Finset.coe_insert, Set.mem_insert_iff] at hA hB
        rcases hA with rfl | hA𝒞 <;> rcases hB with rfl | hB𝒞
        · exact absurd rfl hAB
        · exact hK_disj B hB𝒞
        · exact (hK_disj A hA𝒞).symm
        · exact h𝒞_pw hA𝒞 hB𝒞 hAB
    have hle := h𝒞_max (insert K 𝒞) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒞'_valid⟩)
    rw [Finset.card_insert_of_notMem hK_not_mem] at hle
    omega

/-- If `G` is noncomplete and `T`-tough with `w ≤ T`, and a packing `P : Fin N → Finset V` leaves
a `w`-colorable exterior, then `1 ≤ N`. -/
private lemma core_packing_nonempty_of_colorable {G : SimpleGraph V} {N w : ℕ} {T : ℝ}
    (_hw : 1 ≤ w) (hwT : (w : ℝ) ≤ T)
    (hnc : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y)
    (hτ : IsTough G T)
    {P : Fin N → Finset V}
    (hE_col : (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).Colorable w) :
    1 ≤ N := by
  classical
  by_contra hN0
  have hN : N = 0 := by omega
  subst hN
  have hE_eq : (Finset.univ \ Finset.univ.biUnion P : Finset V) = Finset.univ := by simp
  rw [hE_eq] at hE_col
  obtain ⟨I, _, hI_ind, hI_card⟩ := exists_large_indep_of_colorable hE_col Subset.rfl
  have hV_pos : 0 < (Finset.univ : Finset V).card := by
    obtain ⟨x, _, _, _⟩ := hnc
    exact Finset.card_pos.mpr ⟨x, Finset.mem_univ x⟩
  have hI_ne : I.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have : I.card = 0 := by omega
    rw [this, mul_zero] at hI_card; omega
  let NG : Finset V := I.biUnion (fun x => G.neighborFinset x)
  have hNG_sub : NG ⊆ Finset.univ \ I := by
    intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨x, hxI, hyx⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => ?_⟩
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hyx
    exact hI_ind (Finset.mem_coe.mpr hxI) (Finset.mem_coe.mpr hyI) hadj.ne hadj
  have hNG_le : NG.card + I.card ≤ (Finset.univ : Finset V).card := by
    have h1 := Finset.card_le_card hNG_sub
    have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
    omega
  have hNG_ge := hτ.card_neighbor_indep_ge (le_trans (Nat.cast_nonneg w) hwT) hnc hI_ne hI_ind
  have hNG_le_R : (NG.card : ℝ) + (I.card : ℝ) ≤ (w : ℝ) * (I.card : ℝ) := by
    have h1 : (NG.card : ℝ) + (I.card : ℝ) ≤ ((Finset.univ : Finset V).card : ℝ) := by exact_mod_cast hNG_le
    have h2 : ((Finset.univ : Finset V).card : ℝ) ≤ (w : ℝ) * (I.card : ℝ) := by exact_mod_cast hI_card
    linarith
  have hI_posR : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hI_ne)
  nlinarith

/-- In a `P_h`-free graph, every induced core-to-core path has at most `h - 3` exterior vertices. -/
private lemma inducedCorePath_ext_card_le {H : SimpleGraph V} {h N : ℕ}
    (hfree : IsPathFree H h) {P : Fin N → Finset V} {p : List V}
    (hp : IsInducedCorePath H P p) {S : Finset V}
    (hSp : S ⊆ p.toFinset) (hSE : ∀ y ∈ S, y ∈ Finset.univ \ Finset.univ.biUnion P) :
    S.card ≤ h - 3 := by
  have hlt : p.length < h := by
    by_contra hge; push Not at hge
    apply hfree
    refine ⟨fun i : Fin h => p[i.1]'(by omega), ?_, ?_⟩
    · intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp.1.1).mp hij)
    · intro i j
      exact hp.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hS_sub : S ⊆ p.tail.dropLast.toFinset := by
    intro y hy
    have hyp : y ∈ p := List.mem_toFinset.mp (hSp hy)
    have hyNotC : y ∉ coreUnion P := (Finset.mem_sdiff.mp (hSE y hy)).2
    have hne := isSimpleCorePath_ne_nil hp.1
    rcases hp.1.2.2.2.1 with ⟨a, b, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hhd : p.head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    have hgl : p.getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    rcases (isSimpleCorePath_mem_decomp hp.1).mp hyp with h1 | h2 | h3
    · exact absurd (by rw [h1, hhd]; exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩) hyNotC
    · exact List.mem_toFinset.mpr h2
    · exact absurd (by rw [h3, hgl]; exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩) hyNotC
  have hcard_le : S.card ≤ p.tail.dropLast.length :=
    le_trans (Finset.card_le_card hS_sub) (List.toFinset_card_le _)
  have htd_len : p.tail.dropLast.length = p.length - 2 := by simp; omega
  omega

omit [Fintype V] in
/-- Extending a Hamiltonian walk in `deleteVerts G {u, v}` between distinct neighbors `c_u, c_v`
of `u, v` to a Hamiltonian `u`-`v` walk in `G`. -/
private lemma extend_hamiltonWalk_delete_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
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

/-- **Main Theorem (`P_h`-Free Toughness Implies Hamiltonicity):**
For every `h ≥ 4` and `hPack : TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`), every
`pathFreeThreshold c_conn d_conn h`-tough `P_h`-free graph on at least `3` vertices is Hamiltonian. -/
theorem pathFree_tough_hamiltonian {G : SimpleGraph V} {c_conn d_conn h : ℕ}
    (hc : 1 ≤ c_conn) (hh : 4 ≤ h)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsPathFree G h)
    (htough : IsTough G (pathFreeThreshold c_conn d_conn h : ℝ)) :
    G.IsHamiltonian := by
  classical
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonian_of_complete hcomp hcard
  push Not at hcomp
  let m₀ := mixedPoolCoreOrder c_conn d_conn
  have hm₀_ge : 240 ≤ m₀ := mixedPoolCoreOrder_ge hc
  obtain ⟨N, P, hP_disj, hP_card, hP_clique, hE_cf⟩ := exists_maximal_clique_packing G (by omega : 1 ≤ m₀)
  let E := Finset.univ \ Finset.univ.biUnion P
  let w := (h - 2) ^ (m₀ - 2)
  have hw_pos : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
  have hE_col : (G.induce (E : Set V)).Colorable w := by
    have hcf' : (G.induce (E : Set V)).CliqueFree ((m₀ - 1) + 1) := by
      rwa [show (m₀ - 1) + 1 = m₀ by omega]
    have hcol := gravier_hoang_maffray_chi hh (by omega : 1 ≤ m₀ - 1) (hfree.induce (E : Set V)) hcf'
    rwa [show m₀ - 1 - 1 = m₀ - 2 by omega] at hcol
  have hw_le_T : (w : ℝ) ≤ (pathFreeThreshold c_conn d_conn h : ℝ) := by
    have hnat : w ≤ pathFreeThreshold c_conn d_conn h := by
      have h1 : w ≤ 0 + (6 * (h - 3) + 20) * w := by nlinarith
      exact le_trans h1 (le_max_right _ _)
    exact_mod_cast hnat
  have hN : 1 ≤ N := core_packing_nonempty_of_colorable hw_pos hw_le_T hcomp htough hE_col
  exact mixedPool_hamiltonian hc hPack hw_pos hN hcomp htough P hP_disj
    (fun i => le_of_eq (hP_card i).symm) hP_clique hE_col ∅ E (Finset.disjoint_empty_left E)
    (Finset.empty_union E) (fun _ hx => absurd hx (Finset.notMem_empty _))
    (fun p hp S hSp hS => inducedCorePath_ext_card_le hfree hp hSp (fun y hy => (hS y hy).1))

/-- **Main Theorem (`P_h`-Free Toughness Implies Hamilton-Connectedness):**
For every `h ≥ 4` and `hPack : TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`), every
`(pathFreeThreshold c_conn d_conn h + 1)`-tough `P_h`-free graph on at least `3` vertices is
Hamilton-connected. -/
theorem pathFree_tough_hamiltonConnected {G : SimpleGraph V} {c_conn d_conn h : ℕ}
    (hc : 1 ≤ c_conn) (hh : 4 ≤ h)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsPathFree G h)
    (htough : IsTough G ((pathFreeThreshold c_conn d_conn h : ℝ) + 1)) :
    IsHamiltonConnected G := by
  classical
  by_cases hcomp : ∀ x y : V, x ≠ y → G.Adj x y
  · exact isHamiltonConnected_of_complete hcomp hcard
  push Not at hcomp
  intro u v huv
  let T₀ := pathFreeThreshold c_conn d_conn h
  let m₀ := mixedPoolCoreOrder c_conn d_conn
  have hm₀_ge : 240 ≤ m₀ := mixedPoolCoreOrder_ge hc
  have hT₀_ge : 240 ≤ T₀ := le_trans hm₀_ge (le_max_left _ _)
  let W := {z : V // z ∉ ({u, v} : Finset V)}
  let H : SimpleGraph W := deleteVerts G {u, v}
  have hH_tough : IsTough H (T₀ : ℝ) := by
    have hdel := htough.of_deleteVerts {u, v}
    rw [Finset.card_pair huv] at hdel
    have heq : ((T₀ : ℝ) + 1) - (2 : ℕ) / 2 = (T₀ : ℝ) := by norm_num
    rwa [heq] at hdel
  have hH_free : IsPathFree H h := hfree.induce _
  have hu_nbrs : 2 ≤ ((G.neighborFinset u).erase v).card := by
    have hdegR := htough.minDegree_ge hcomp u
    have hdeg_nat : 2 * (T₀ + 1) ≤ G.degree u := by
      have h1 : ((2 * (T₀ + 1) : ℕ) : ℝ) ≤ (G.degree u : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    rw [← G.card_neighborFinset_eq_degree] at hdeg_nat
    have h1 : (G.neighborFinset u).card - 1 ≤ ((G.neighborFinset u).erase v).card :=
      Finset.pred_card_le_card_erase
    omega
  have hv_nbrs : 2 ≤ ((G.neighborFinset v).erase u).card := by
    have hdegR := htough.minDegree_ge hcomp v
    have hdeg_nat : 2 * (T₀ + 1) ≤ G.degree v := by
      have h1 : ((2 * (T₀ + 1) : ℕ) : ℝ) ≤ (G.degree v : ℝ) := by push_cast; linarith
      exact_mod_cast h1
    rw [← G.card_neighborFinset_eq_degree] at hdeg_nat
    have h1 : (G.neighborFinset v).card - 1 ≤ ((G.neighborFinset v).erase u).card :=
      Finset.pred_card_le_card_erase
    omega
  have hu_deg : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ x ∈ S, x ≠ u ∧ x ≠ v ∧ G.Adj u x := by
    refine ⟨(G.neighborFinset u).erase v, hu_nbrs, fun x hx => ?_⟩
    rcases Finset.mem_erase.mp hx with ⟨hxv, hxuN⟩
    have hadj : G.Adj u x := (G.mem_neighborFinset u x).mp hxuN
    exact ⟨hadj.ne.symm, hxv, hadj⟩
  have hv_deg : ∃ S : Finset V, 2 ≤ S.card ∧ ∀ x ∈ S, x ≠ u ∧ x ≠ v ∧ G.Adj v x := by
    refine ⟨(G.neighborFinset v).erase u, hv_nbrs, fun x hx => ?_⟩
    rcases Finset.mem_erase.mp hx with ⟨hxu, hxvN⟩
    have hadj : G.Adj v x := (G.mem_neighborFinset v x).mp hxvN
    exact ⟨hxu, hadj.ne.symm, hadj⟩
  by_cases hH_comp : ∀ x y : W, x ≠ y → H.Adj x y
  · have hW_card : 3 ≤ Fintype.card W := by
      have hdegR := htough.minDegree_ge hcomp u
      have hdeg_nat : 2 * (T₀ + 1) ≤ G.degree u := by
        have h1 : ((2 * (T₀ + 1) : ℕ) : ℝ) ≤ (G.degree u : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      have hV_ge : 2 * (T₀ + 1) ≤ Fintype.card V :=
        le_trans hdeg_nat (by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _)
      have hW_eq : Fintype.card W = Fintype.card V - 2 := by
        change Fintype.card {z : V // z ∉ ({u, v} : Finset V)} = _
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair huv]
      omega
    obtain ⟨S_u, hSu2, hSu⟩ := hu_deg
    obtain ⟨S_v, hSv2, hSv⟩ := hv_deg
    obtain ⟨a, haSu⟩ := Finset.card_pos.mp (by omega : 0 < S_u.card)
    have hSv_er_pos : 0 < (S_v.erase a).card := by
      have := Finset.pred_card_le_card_erase (s := S_v) (a := a); omega
    obtain ⟨b, hbSv⟩ := Finset.card_pos.mp hSv_er_pos
    have hba : b ≠ a := Finset.ne_of_mem_erase hbSv
    have hbSv' : b ∈ S_v := Finset.mem_of_mem_erase hbSv
    let c_u : W := ⟨a, by simp [(hSu a haSu).1, (hSu a haSu).2.1]⟩
    let c_v : W := ⟨b, by simp [(hSv b hbSv').1, (hSv b hbSv').2.1]⟩
    have hc_ne : c_u ≠ c_v := fun h => hba (congrArg Subtype.val h).symm
    obtain ⟨wH, hwH⟩ := isHamiltonConnected_of_complete hH_comp hW_card c_u c_v hc_ne
    exact extend_hamiltonWalk_delete_pair huv (hSu a haSu).2.2 (hSv b hbSv').2.2.symm wH hwH
  · push Not at hH_comp
    obtain ⟨N, P_H, hP_disj, hP_card, hP_clique, hE_cf⟩ :=
      exists_maximal_clique_packing H (by omega : 1 ≤ m₀)
    let E_H := Finset.univ \ Finset.univ.biUnion P_H
    let w := (h - 2) ^ (m₀ - 2)
    have hw_pos : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
    have hE_col : (H.induce (E_H : Set W)).Colorable w := by
      have hcf' : (H.induce (E_H : Set W)).CliqueFree ((m₀ - 1) + 1) := by
        rwa [show (m₀ - 1) + 1 = m₀ by omega]
      have hcol := gravier_hoang_maffray_chi hh (by omega : 1 ≤ m₀ - 1) (hH_free.induce (E_H : Set W)) hcf'
      rwa [show m₀ - 1 - 1 = m₀ - 2 by omega] at hcol
    have hw_le_T : (w : ℝ) ≤ (T₀ : ℝ) := by
      have hnat : w ≤ T₀ := by
        have h1 : w ≤ 0 + (6 * (h - 3) + 20) * w := by nlinarith
        exact le_trans h1 (le_max_right _ _)
      exact_mod_cast hnat
    have hN : 1 ≤ N := core_packing_nonempty_of_colorable hw_pos hw_le_T hH_comp hH_tough hE_col
    exact mixedPool_endpoint_hamiltonPath huv hc hPack hw_pos hN hu_deg hv_deg hH_comp hH_tough
      P_H hP_disj (fun i => le_of_eq (hP_card i).symm) hP_clique hE_col ∅ E_H
      (Finset.disjoint_empty_left E_H) (Finset.empty_union E_H)
      (fun _ hx => absurd hx (Finset.notMem_empty _))
      (fun p hp S hSp hS => inducedCorePath_ext_card_le hH_free hp hSp (fun y hy => (hS y hy).1))

/-- **`r`-Hamiltonicity for `P_h`-free graphs:** -/
theorem pathFree_tough_rHamiltonian {G : SimpleGraph V} {c_conn d_conn h r : ℕ}
    (hc : 1 ≤ c_conn) (hh : 4 ≤ h)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsPathFree G h)
    (htough : IsTough G ((pathFreeThreshold c_conn d_conn h : ℝ) + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hfreeS : IsPathFree (deleteVerts G S) h := hfree.induce _
  have htoughS : IsTough (deleteVerts G S) (pathFreeThreshold c_conn d_conn h : ℝ) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact pathFree_tough_hamiltonian hc hh hPack hcardS hfreeS htoughS

/-- **`r`-Hamilton-connectedness for `P_h`-free graphs:** -/
theorem pathFree_tough_rHamiltonConnected {G : SimpleGraph V} {c_conn d_conn h r : ℕ}
    (hc : 1 ≤ c_conn) (hh : 4 ≤ h)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsPathFree G h)
    (htough : IsTough G ((pathFreeThreshold c_conn d_conn h : ℝ) + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have hfreeS : IsPathFree (deleteVerts G S) h := hfree.induce _
  have htoughS : IsTough (deleteVerts G S) ((pathFreeThreshold c_conn d_conn h : ℝ) + 1) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact pathFree_tough_hamiltonConnected hc hh hPack hcardS hfreeS htoughS

/-- **Linear-Forest-Free Toughness Implies Hamiltonicity:**
For ANY linear forest `L`, setting `h := max 4 (L.sum + L.length - 1)`, every
`pathFreeThreshold c_conn d_conn h`-tough `L`-free graph on `≥ 3` vertices is Hamiltonian. -/
theorem linearForestFree_tough_hamiltonian {G : SimpleGraph V} {c_conn d_conn : ℕ}
    (L : List ℕ) (hc : 1 ≤ c_conn)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsLinearForestFree G L)
    (htough : IsTough G (pathFreeThreshold c_conn d_conn (max 4 (L.sum + L.length - 1)) : ℝ)) :
    G.IsHamiltonian :=
  pathFree_tough_hamiltonian hc (le_max_left 4 _) hPack hcard
    (isPathFree_mono (le_max_right 4 _) (isPathFree_of_isLinearForestFree hfree)) htough

/-- **Linear-Forest-Free Toughness Implies Hamilton-Connectedness:** -/
theorem linearForestFree_tough_hamiltonConnected {G : SimpleGraph V} {c_conn d_conn : ℕ}
    (L : List ℕ) (hc : 1 ≤ c_conn)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsLinearForestFree G L)
    (htough : IsTough G ((pathFreeThreshold c_conn d_conn (max 4 (L.sum + L.length - 1)) : ℝ) + 1)) :
    IsHamiltonConnected G :=
  pathFree_tough_hamiltonConnected hc (le_max_left 4 _) hPack hcard
    (isPathFree_mono (le_max_right 4 _) (isPathFree_of_isLinearForestFree hfree)) htough

/-- **Linear-Forest-Free `r`-Hamiltonicity:** -/
theorem linearForestFree_tough_rHamiltonian {G : SimpleGraph V} {c_conn d_conn r : ℕ}
    (L : List ℕ) (hc : 1 ≤ c_conn)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsLinearForestFree G L)
    (htough : IsTough G
      ((pathFreeThreshold c_conn d_conn (max 4 (L.sum + L.length - 1)) : ℝ) + (r : ℝ) / 2)) :
    IsRHamiltonian G r :=
  pathFree_tough_rHamiltonian hc (le_max_left 4 _) hPack hcard
    (isPathFree_mono (le_max_right 4 _) (isPathFree_of_isLinearForestFree hfree)) htough

/-- **Linear-Forest-Free `r`-Hamilton-Connectedness:** -/
theorem linearForestFree_tough_rHamiltonConnected {G : SimpleGraph V} {c_conn d_conn r : ℕ}
    (L : List ℕ) (hc : 1 ≤ c_conn)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsLinearForestFree G L)
    (htough : IsTough G
      ((pathFreeThreshold c_conn d_conn (max 4 (L.sum + L.length - 1)) : ℝ) + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r :=
  pathFree_tough_rHamiltonConnected hc (le_max_left 4 _) hPack hcard
    (isPathFree_mono (le_max_right 4 _) (isPathFree_of_isLinearForestFree hfree)) htough

end PathFreeMain

end BoundedTreeAlphaToughness

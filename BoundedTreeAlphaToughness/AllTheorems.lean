import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.Corollaries
import BoundedTreeAlphaToughness.MainTheorem
import BoundedTreeAlphaToughness.StarFree
import BoundedTreeAlphaToughness.PathFree
import BoundedTreeAlphaToughness.ForkFree
import BoundedTreeAlphaToughness.TreeAlphaHC

/-!
# Master Assembly: Fork-Free Toughness and All Ten Five-Vertex Forests

This module combines the verified pipelines (`StarFree`, `PathFree`, `ForkFree`, `MainTheorem`)
into the unconditional fork-free toughness theorems and the unified theorem for all ten
5-vertex forests, parameterized explicitly by `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`)
and `DJMVPrimeForkFree`:

1. **Bridge Lemmas:**
   - `isClawFree_iff_isStarFree_three`: equivalence between `IsClawFree G` and `IsStarFree G 3`.
   - `hasInducedPathLen_iff_hasInducedPath`: equivalence between `HasInducedPathLen` and
     `HasInducedPath`.
   - `joinCliqueEquivGraphJoin`: graph isomorphism `joinClique H k ≃g graphJoin H ⊤`.
2. **Fork-Free Toughness Theorems:**
   - `forkFree_tough_hamiltonian`, `forkFree_tough_hamiltonConnected`,
     `forkFree_tough_rHamiltonian`, `forkFree_tough_rHamiltonConnected`.
3. **All Ten Five-Vertex Forests:**
   - `FiveVertexForest`, `IsFiveVertexForestFree`, `fiveVertexForestThreshold`,
     and `allTenFiveVertexForests_tough_{hamiltonian, hamiltonConnected, rHamiltonian, rHamiltonConnected}`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

/-! ## Section 1: Bridge Lemmas -/

section Bridges

/-- `G` is claw-free iff `G` is `K_{1,3}`-free. -/
lemma isClawFree_iff_isStarFree_three {V : Type*} {G : SimpleGraph V} :
    IsClawFree G ↔ IsStarFree G 3 := by
  classical
  rw [isClawFree_iff_indep_neighbor_le_two]
  constructor <;> intro h v I hN hI <;> have := h v I hN hI <;> omega

/-- `HasInducedPathLen` (from `ForkFree`) and `HasInducedPath` (from `PathFree`) coincide. -/
lemma hasInducedPathLen_iff_hasInducedPath {V : Type*} {G : SimpleGraph V} {h : ℕ} :
    HasInducedPathLen G h ↔ HasInducedPath G h :=
  Iff.rfl

/-- `joinClique H k` (from `ForkFree`) is isomorphic to `graphJoin H ⊤` (from `StarFree`). -/
def joinCliqueEquivGraphJoin {W : Type u} (H : SimpleGraph W) (k : ℕ) :
    joinClique H k ≃g graphJoin H (⊤ : SimpleGraph (Fin k)) where
  toEquiv := Equiv.refl _
  map_rel_iff' := fun {a b} => by
    cases a <;> cases b <;> simp [joinClique, graphJoin]

/-- `pathFreeThreshold` is monotone in the forbidden path order `h`. -/
lemma pathFreeThreshold_mono {c_conn d_conn h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    pathFreeThreshold c_conn d_conn h₁ ≤ pathFreeThreshold c_conn d_conn h₂ := by
  unfold pathFreeThreshold mixedPoolThreshold
  refine max_le_max_left _ ?_
  rw [zero_add, zero_add]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

/-- For `1 ≤ c_conn`, `pathFreeThreshold c_conn d_conn h` is at least `240` (hence `≥ 1`). -/
lemma pathFreeThreshold_ge_240 {c_conn d_conn h : ℕ} (hc : 1 ≤ c_conn) :
    240 ≤ pathFreeThreshold c_conn d_conn h :=
  le_trans (mixedPoolCoreOrder_ge hc) (le_max_left _ _)

/-- For `1 ≤ c_conn`, `(1 : ℝ) ≤ pathFreeThreshold c_conn d_conn h`. -/
lemma one_le_pathFreeThreshold {c_conn d_conn h : ℕ} (hc : 1 ≤ c_conn) :
    (1 : ℝ) ≤ (pathFreeThreshold c_conn d_conn h : ℝ) := by
  have h240 := pathFreeThreshold_ge_240 (d_conn := d_conn) (h := h) hc
  exact_mod_cast (by omega : 1 ≤ pathFreeThreshold c_conn d_conn h)

end Bridges

/-! ## Section 2: Unconditional Fork-Free Toughness Theorems -/

section ForkFreeMain

/-- Exact natural-number clique-join toughness constant for claw-free graphs (`b = 2`),
matching `cliqueJoinThreshold c_conn d_conn 2`. -/
def forkFreeClawJoinConst (c_conn d_conn : ℕ) : ℕ :=
  (20 * AStar 2 + 1) * wJoin c_conn d_conn 2

/-- Cast identity connecting `forkFreeClawJoinConst` to `cliqueJoinThreshold c_conn d_conn 2`. -/
lemma forkFreeClawJoinConst_cast (c_conn d_conn : ℕ) :
    (forkFreeClawJoinConst c_conn d_conn : ℝ) = cliqueJoinThreshold c_conn d_conn 2 :=
  rfl

/-- `1 ≤ forkFreeClawJoinConst c_conn d_conn` whenever `1 ≤ c_conn`. -/
lemma forkFreeClawJoinConst_pos {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) :
    1 ≤ forkFreeClawJoinConst c_conn d_conn := by
  unfold forkFreeClawJoinConst
  have hA : 1 ≤ AStar 2 := AStar_pos (by omega)
  have hw : 1 ≤ wJoin c_conn d_conn 2 := wJoin_pos hc (by omega)
  nlinarith

/-- Fork-free Hamiltonicity toughness threshold `c · f(36)`. -/
noncomputable def forkFreeHamThreshold (c_conn d_conn : ℕ) : ℝ :=
  (forkFreeClawJoinConst c_conn d_conn : ℝ) * (pathFreeThreshold c_conn d_conn 36 : ℝ)

/-- Fork-free Hamilton-connectedness toughness threshold `2 (c + 1) (f(36) + 1)`. -/
noncomputable def forkFreeHCThreshold (c_conn d_conn : ℕ) : ℝ :=
  2 * ((forkFreeClawJoinConst c_conn d_conn : ℝ) + 1) *
    ((pathFreeThreshold c_conn d_conn 36 : ℝ) + 1)

/-- Common fork-free toughness threshold `2 (c + 1) (f(36) + 1) - 1` supporting both
Hamiltonicity, Hamilton-connectedness at `+ 1`, and `r`-deletion extensions. -/
noncomputable def forkFreeCommonThreshold (c_conn d_conn : ℕ) : ℝ :=
  forkFreeHCThreshold c_conn d_conn - 1

lemma forkFreeHamThreshold_le_common {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) :
    forkFreeHamThreshold c_conn d_conn ≤ forkFreeCommonThreshold c_conn d_conn := by
  unfold forkFreeHamThreshold forkFreeCommonThreshold forkFreeHCThreshold
  have hc1 : (1 : ℝ) ≤ (forkFreeClawJoinConst c_conn d_conn : ℝ) := by
    exact_mod_cast forkFreeClawJoinConst_pos (d_conn := d_conn) hc
  have hf1 : (1 : ℝ) ≤ (pathFreeThreshold c_conn d_conn 36 : ℝ) :=
    one_le_pathFreeThreshold hc
  nlinarith

/-- **Fork-Free Toughness Implies Hamiltonicity:**
Every `forkFreeHamThreshold c_conn d_conn`-tough fork-free graph on at least `3` vertices
is Hamiltonian. -/
theorem forkFree_tough_hamiltonian
    {c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hF : IsForkFree G)
    (hτ : IsTough G (forkFreeHamThreshold c_conn d_conn)) :
    G.IsHamiltonian := by
  refine forkFree_transfer_hamiltonian hDJMV hcard
    (forkFreeClawJoinConst_pos hc) (one_le_pathFreeThreshold hc) hF hτ ?_ ?_
  · intro M hMclaw k hM3 hMT
    let e := joinCliqueEquivGraphJoin (G.induce (M : Set V)) k
    have hcard_sum : 3 ≤ Fintype.card ((M : Set V) ⊕ Fin k) := by
      simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Fintype.card_fin]
      exact hM3
    have hMsf : IsStarFree (G.induce (M : Set V)) (2 + 1) :=
      isClawFree_iff_isStarFree_three.mp hMclaw
    have hT_gj : IsTough (graphJoin (G.induce (M : Set V)) (⊤ : SimpleGraph (Fin k)))
        (cliqueJoinThreshold c_conn d_conn 2) :=
      hMT.of_iso e
    exact isHamiltonian_of_iso e.symm
      (cliqueJoin_starFree_hamiltonian hc (by omega : 1 ≤ 2) hPack hcard_sum hMsf hT_gj)
  · intro H hPh hTH
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 36) hPack hcard
      (fun h => hPh (hasInducedPathLen_iff_hasInducedPath.mpr h)) hTH

/-- **Fork-Free Toughness Implies Hamilton-Connectedness:**
Every `forkFreeHCThreshold c_conn d_conn`-tough fork-free graph on at least `3` vertices
is Hamilton-connected. -/
theorem forkFree_tough_hamiltonConnected
    {c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) (hF : IsForkFree G)
    (hτ : IsTough G (forkFreeHCThreshold c_conn d_conn)) :
    IsHamiltonConnected G := by
  refine forkFree_transfer_hamiltonConnected hDJMV hcard
    (forkFreeClawJoinConst_pos hc) (one_le_pathFreeThreshold hc) hF hτ ?_ ?_
  · intro M hMclaw k hM3 hMT
    let e := joinCliqueEquivGraphJoin (G.induce (M : Set V)) k
    have hcard_sum : 3 ≤ Fintype.card ((M : Set V) ⊕ Fin k) := by
      simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Fintype.card_fin]
      exact hM3
    have hMsf : IsStarFree (G.induce (M : Set V)) (2 + 1) :=
      isClawFree_iff_isStarFree_three.mp hMclaw
    have hT_gj : IsTough (graphJoin (G.induce (M : Set V)) (⊤ : SimpleGraph (Fin k)))
        (cliqueJoinThreshold c_conn d_conn 2 + 1) :=
      hMT.of_iso e
    exact isHamiltonConnected_of_iso e.symm
      (cliqueJoin_starFree_hamiltonConnected hc (by omega : 1 ≤ 2) hPack hcard_sum hMsf hT_gj)
  · intro H hPh hTH
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 36) hPack hcard
      (fun h => hPh (hasInducedPathLen_iff_hasInducedPath.mpr h)) hTH

/-- **Fork-Free `r`-Hamiltonicity:**
Every `(forkFreeCommonThreshold c_conn d_conn + r / 2)`-tough fork-free graph on at least
`r + 3` vertices is `r`-Hamiltonian. -/
theorem forkFree_tough_rHamiltonian
    {c_conn d_conn r : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : r + 3 ≤ Fintype.card V) (hF : IsForkFree G)
    (hτ : IsTough G (forkFreeCommonThreshold c_conn d_conn + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  refine forkFree_transfer_rHamiltonian hDJMV hcard
    (forkFreeClawJoinConst_pos hc) (one_le_pathFreeThreshold hc) hF hτ ?_ ?_
  · intro M hMclaw k hM3 hMT
    let e := joinCliqueEquivGraphJoin (G.induce (M : Set V)) k
    have hcard_sum : 3 ≤ Fintype.card ((M : Set V) ⊕ Fin k) := by
      simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Fintype.card_fin]
      exact hM3
    have hMsf : IsStarFree (G.induce (M : Set V)) (2 + 1) :=
      isClawFree_iff_isStarFree_three.mp hMclaw
    have hT_gj : IsTough (graphJoin (G.induce (M : Set V)) (⊤ : SimpleGraph (Fin k)))
        (cliqueJoinThreshold c_conn d_conn 2 + 1) :=
      hMT.of_iso e
    exact isHamiltonConnected_of_iso e.symm
      (cliqueJoin_starFree_hamiltonConnected hc (by omega : 1 ≤ 2) hPack hcard_sum hMsf hT_gj)
  · intro W _ _ H hW3 hPh hTH
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 36) hPack hW3
      (fun h => hPh (hasInducedPathLen_iff_hasInducedPath.mpr h)) hTH

/-- **Fork-Free `r`-Hamilton-Connectedness:**
Every `(forkFreeCommonThreshold c_conn d_conn + r / 2 + 1)`-tough fork-free graph on at least
`r + 3` vertices is `r`-Hamilton-connected. -/
theorem forkFree_tough_rHamiltonConnected
    {c_conn d_conn r : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hcard : r + 3 ≤ Fintype.card V) (hF : IsForkFree G)
    (hτ : IsTough G (forkFreeCommonThreshold c_conn d_conn + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hFS : IsForkFree (deleteVerts G S) := hF.induce _
  have hτS : IsTough (deleteVerts G S) (forkFreeHCThreshold c_conn d_conn) := by
    have hdel := hτ.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by unfold forkFreeCommonThreshold; linarith)
  exact forkFree_tough_hamiltonConnected hc hPack hDJMV hcardS hFS hτS

end ForkFreeMain

/-! ## Section 3: Star-Free Modulator and `h = 0` Wrappers -/

section StarFreeWrappers

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma starFree_modulator_deleteVerts {G : SimpleGraph V} {b h : ℕ}
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (S : Finset V) :
    ∃ Z_S : Finset {v : V // v ∉ S}, Z_S.card ≤ h ∧
      IsStarFree ((deleteVerts G S).induce (Z_Sᶜ : Set {v : V // v ∉ S})) (b + 1) := by
  classical
  obtain ⟨Z, hZ_card, hZ_sf⟩ := hmod
  let Z_S : Finset {v : V // v ∉ S} := Finset.univ.filter (fun x => x.1 ∈ Z)
  refine ⟨Z_S, ?_, ?_⟩
  · have hsub : Z_S.image Subtype.val ⊆ Z := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
    omega
  · let f : (deleteVerts G S).induce (Z_Sᶜ : Set {v : V // v ∉ S}) ↪g G.induce (Zᶜ : Set V) :=
      { toFun := fun x => ⟨x.1.1, fun hxZ =>
          x.2 (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxZ⟩))⟩
        inj' := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : (Zᶜ : Set V) => z.1) h))
        map_rel_iff' := Iff.rfl }
    intro x I hI_nbr hI_ind
    let I' : Finset (Zᶜ : Set V) := I.image f
    have hI'nbr : ∀ y ∈ I', (G.induce (Zᶜ : Set V)).Adj (f x) y := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      exact hI_nbr a ha
    have hI'ind : (G.induce (Zᶜ : Set V)).IsIndepSet (I' : Set (Zᶜ : Set V)) := by
      intro a ha b' hb' hab hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b₀, hb₀, rfl⟩
      exact hI_ind (Finset.mem_coe.mpr ha₀) (Finset.mem_coe.mpr hb₀)
        (fun h => hab (congrArg f h)) hadj
    have hlt := hZ_sf (f x) I' hI'nbr hI'ind
    rwa [Finset.card_image_of_injective _ f.injective] at hlt

/-- `r`-Hamiltonicity with an `h`-vertex modulator to `K_{1,b+1}`-free (`b ≥ 1`). -/
theorem starFree_modulator_rHamiltonian {G : SimpleGraph V} {c_conn d_conn b h r : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b h + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have htoughS : IsTough (deleteVerts G S) (starModThreshold c_conn d_conn b h) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starFree_modulator_hamiltonian hc hb hPack hcardS
    (starFree_modulator_deleteVerts hmod S) htoughS

/-- `r`-Hamilton-connectedness with an `h`-vertex modulator to `K_{1,b+1}`-free (`b ≥ 1`). -/
theorem starFree_modulator_rHamiltonConnected {G : SimpleGraph V} {c_conn d_conn b h r : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hmod : ∃ Z : Finset V, Z.card ≤ h ∧ IsStarFree (G.induce (Zᶜ : Set V)) (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b h + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have htoughS : IsTough (deleteVerts G S) (starModThreshold c_conn d_conn b h + 1) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starFree_modulator_hamiltonConnected hc hb hPack hcardS
    (starFree_modulator_deleteVerts hmod S) htoughS

/-- `K_{1,b+1}`-free toughness implies Hamiltonicity (`b ≥ 1`). -/
theorem starFree_tough_hamiltonian {G : SimpleGraph V} {c_conn d_conn b : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarFree G (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b 0)) :
    G.IsHamiltonian :=
  starFree_modulator_hamiltonian hc hb hPack hcard ⟨∅, by simp, hfree.induce _⟩ htough

/-- `K_{1,b+1}`-free toughness implies Hamilton-connectedness (`b ≥ 1`). -/
theorem starFree_tough_hamiltonConnected {G : SimpleGraph V} {c_conn d_conn b : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hfree : IsStarFree G (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b 0 + 1)) :
    IsHamiltonConnected G :=
  starFree_modulator_hamiltonConnected hc hb hPack hcard ⟨∅, by simp, hfree.induce _⟩ htough

/-- `K_{1,b+1}`-free `r`-Hamiltonicity (`b ≥ 1`). -/
theorem starFree_tough_rHamiltonian {G : SimpleGraph V} {c_conn d_conn b r : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsStarFree G (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b 0 + (r : ℝ) / 2)) :
    IsRHamiltonian G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hfreeS : IsStarFree (deleteVerts G S) (b + 1) := hfree.induce _
  have htoughS : IsTough (deleteVerts G S) (starModThreshold c_conn d_conn b 0) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starFree_tough_hamiltonian hc hb hPack hcardS hfreeS htoughS

/-- `K_{1,b+1}`-free `r`-Hamilton-connectedness (`b ≥ 1`). -/
theorem starFree_tough_rHamiltonConnected {G : SimpleGraph V} {c_conn d_conn b r : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (hfree : IsStarFree G (b + 1))
    (htough : IsTough G (starModThreshold c_conn d_conn b 0 + (r : ℝ) / 2 + 1)) :
    IsRHamiltonConnected G r := by
  intro S hS
  have hcardS : 3 ≤ Fintype.card {v : V // v ∉ S} := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  have hfreeS : IsStarFree (deleteVerts G S) (b + 1) := hfree.induce _
  have htoughS : IsTough (deleteVerts G S) (starModThreshold c_conn d_conn b 0 + 1) := by
    have hdel := htough.of_deleteVerts S
    have hSr : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS
    exact hdel.mono (by linarith)
  exact starFree_tough_hamiltonConnected hc hb hPack hcardS hfreeS htoughS

end StarFreeWrappers

/-! ## Section 4: All Ten Five-Vertex Forests Theorem -/

section AllTenFiveVertexForests

/-- The ten isomorphism classes of 5-vertex forests:
seven linear forests (`P_5`, `P_4 ∪ P_1`, `P_3 ∪ P_2`, `P_3 ∪ 2 P_1`, `2 P_2 ∪ P_1`,
`P_2 ∪ 3 P_1`, `5 P_1`), the star `K_{1,4}`, the star plus an isolate `K_{1,3} ∪ P_1`,
and the fork `T_{1,1,2}`. -/
inductive FiveVertexForest
  | P5 | P4_P1 | P3_P2 | P3_2P1 | twoP2_P1 | P2_3P1 | fiveP1
  | K14 | K13_P1 | Fork
  deriving DecidableEq, Repr

/-- `G` is `F`-free for a 5-vertex forest `F`. -/
def IsFiveVertexForestFree {V : Type*} (G : SimpleGraph V) : FiveVertexForest → Prop
  | .P5       => IsLinearForestFree G [5]
  | .P4_P1    => IsLinearForestFree G [4, 1]
  | .P3_P2    => IsLinearForestFree G [3, 2]
  | .P3_2P1   => IsLinearForestFree G [3, 1, 1]
  | .twoP2_P1 => IsLinearForestFree G [2, 2, 1]
  | .P2_3P1   => IsLinearForestFree G [2, 1, 1, 1]
  | .fiveP1   => IsLinearForestFree G [1, 1, 1, 1, 1]
  | .K14      => IsStarFree G 4
  | .K13_P1   => IsStarPlusIsolateFree G 3
  | .Fork     => IsForkFree G

/-- Explicit uniform toughness threshold covering all ten 5-vertex forests. -/
noncomputable def fiveVertexForestThreshold (c_conn d_conn : ℕ) : ℝ :=
  max (max (pathFreeThreshold c_conn d_conn 9 : ℝ) (starModThreshold c_conn d_conn 3 0))
    (max (starPlusIsolateThreshold c_conn d_conn 3) (forkFreeCommonThreshold c_conn d_conn))

lemma pathFreeThreshold_nine_le_fiveVertexForestThreshold (c_conn d_conn : ℕ) :
    (pathFreeThreshold c_conn d_conn 9 : ℝ) ≤ fiveVertexForestThreshold c_conn d_conn :=
  le_trans (le_max_left _ _) (le_max_left _ _)

lemma starModThreshold_three_le_fiveVertexForestThreshold (c_conn d_conn : ℕ) :
    starModThreshold c_conn d_conn 3 0 ≤ fiveVertexForestThreshold c_conn d_conn :=
  le_trans (le_max_right _ _) (le_max_left _ _)

lemma starPlusIsolateThreshold_three_le_fiveVertexForestThreshold (c_conn d_conn : ℕ) :
    starPlusIsolateThreshold c_conn d_conn 3 ≤ fiveVertexForestThreshold c_conn d_conn :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma forkFreeCommonThreshold_le_fiveVertexForestThreshold (c_conn d_conn : ℕ) :
    forkFreeCommonThreshold c_conn d_conn ≤ fiveVertexForestThreshold c_conn d_conn :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- For every `1 ≤ c_conn`, the fork-free threshold dominates the other three branches, so
`fiveVertexForestThreshold c_conn d_conn = forkFreeCommonThreshold c_conn d_conn`. -/
theorem fiveVertexForestThreshold_eq_forkFreeCommonThreshold {c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) :
    fiveVertexForestThreshold c_conn d_conn = forkFreeCommonThreshold c_conn d_conn := by
  have hpf36_ge : 1000 ≤ pathFreeThreshold c_conn d_conn 36 := by
    unfold pathFreeThreshold mixedPoolThreshold
    have hm₀ : 240 ≤ mixedPoolCoreOrder c_conn d_conn := mixedPoolCoreOrder_ge hc
    have hpow : 34 ^ 4 ≤ (36 - 2) ^ (mixedPoolCoreOrder c_conn d_conn - 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 34) (by omega)
    have h1 : 1000 ≤ 0 + (6 * (36 - 3) + 20) * (36 - 2) ^ (mixedPoolCoreOrder c_conn d_conn - 2) := by
      have h34 : 1000 ≤ 34 ^ 4 := by norm_num
      nlinarith
    exact le_trans h1 (le_max_right _ _)
  have hpf36_geR : (1000 : ℝ) ≤ (pathFreeThreshold c_conn d_conn 36 : ℝ) := by
    exact_mod_cast hpf36_ge
  have h1 : (pathFreeThreshold c_conn d_conn 9 : ℝ) ≤ forkFreeCommonThreshold c_conn d_conn := by
    have hmono : (pathFreeThreshold c_conn d_conn 9 : ℝ) ≤ (pathFreeThreshold c_conn d_conn 36 : ℝ) := by
      exact_mod_cast pathFreeThreshold_mono (c_conn := c_conn) (d_conn := d_conn) (by omega : 9 ≤ 36)
    have hc1 : (1 : ℝ) ≤ (forkFreeClawJoinConst c_conn d_conn : ℝ) := by
      exact_mod_cast forkFreeClawJoinConst_pos (d_conn := d_conn) hc
    have hf1 : (1 : ℝ) ≤ (pathFreeThreshold c_conn d_conn 36 : ℝ) :=
      one_le_pathFreeThreshold hc
    unfold forkFreeCommonThreshold forkFreeHCThreshold
    nlinarith
  have h2 : starModThreshold c_conn d_conn 3 0 ≤ forkFreeCommonThreshold c_conn d_conn := by
    have hlin : tStar c_conn d_conn 3 0 ≤ 1000 * forkFreeClawJoinConst c_conn d_conn := by
      unfold tStar WStar wStar mStar M3Star forkFreeClawJoinConst wJoin mJoin M5Join AStar
      omega
    have hlinR : starModThreshold c_conn d_conn 3 0 ≤
        1000 * (forkFreeClawJoinConst c_conn d_conn : ℝ) := by
      unfold starModThreshold
      have hcast : (tStar c_conn d_conn 3 0 : ℝ) ≤
          1000 * (forkFreeClawJoinConst c_conn d_conn : ℝ) := by
        exact_mod_cast hlin
      simp only [Nat.cast_zero, zero_div, add_zero]
      exact hcast
    have hham : 1000 * (forkFreeClawJoinConst c_conn d_conn : ℝ) ≤
        forkFreeHamThreshold c_conn d_conn := by
      unfold forkFreeHamThreshold
      have hc0 : (0 : ℝ) ≤ (forkFreeClawJoinConst c_conn d_conn : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans hlinR (le_trans hham (forkFreeHamThreshold_le_common hc))
  have h3 : starPlusIsolateThreshold c_conn d_conn 3 ≤ forkFreeCommonThreshold c_conn d_conn := by
    have hlin : (20 * AStar (3 ^ 2 - 1) + 1) * wJoin c_conn d_conn (3 ^ 2 - 1) ≤
        1000 * forkFreeClawJoinConst c_conn d_conn := by
      unfold forkFreeClawJoinConst wJoin mJoin M5Join AStar
      omega
    have hlinR : starPlusIsolateThreshold c_conn d_conn 3 ≤
        1000 * (forkFreeClawJoinConst c_conn d_conn : ℝ) := by
      unfold starPlusIsolateThreshold cliqueJoinThreshold
      exact_mod_cast hlin
    have hham : 1000 * (forkFreeClawJoinConst c_conn d_conn : ℝ) ≤
        forkFreeHamThreshold c_conn d_conn := by
      unfold forkFreeHamThreshold
      have hc0 : (0 : ℝ) ≤ (forkFreeClawJoinConst c_conn d_conn : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans hlinR (le_trans hham (forkFreeHamThreshold_le_common hc))
  exact le_antisymm
    (max_le (max_le h1 h2) (max_le h3 le_rfl))
    (forkFreeCommonThreshold_le_fiveVertexForestThreshold c_conn d_conn)

private lemma isPathFree_nine_of_linearForest {V : Type*} {G : SimpleGraph V} {L : List ℕ}
    (hL : IsLinearForestFree G L) (hlen : L.sum + L.length - 1 ≤ 9) :
    IsPathFree G 9 :=
  isPathFree_mono hlen (isPathFree_of_isLinearForestFree hL)

/-- **All Ten Five-Vertex Forests (Hamiltonicity):**
For every 5-vertex forest `F`, every `fiveVertexForestThreshold c_conn d_conn`-tough `F`-free
graph on at least `3` vertices is Hamiltonian. -/
theorem allTenFiveVertexForests_tough_hamiltonian
    {c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : FiveVertexForest)
    (hF : IsFiveVertexForestFree G F)
    (hτ : IsTough G (fiveVertexForestThreshold c_conn d_conn))
    (hcard : 3 ≤ Fintype.card V) :
    G.IsHamiltonian := by
  cases F with
  | P5 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | P4_P1 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | P3_P2 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | P3_2P1 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | twoP2_P1 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | P2_3P1 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | fiveP1 =>
    exact pathFree_tough_hamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn))
  | K14 =>
    exact starFree_tough_hamiltonian hc (by omega : 1 ≤ 3) hPack hcard hF
      (hτ.mono (starModThreshold_three_le_fiveVertexForestThreshold c_conn d_conn))
  | K13_P1 =>
    exact starPlusIsolate_tough_hamiltonian hc (by omega : 2 ≤ 3) hPack hcard hF
      (hτ.mono (starPlusIsolateThreshold_three_le_fiveVertexForestThreshold c_conn d_conn))
  | Fork =>
    exact forkFree_tough_hamiltonian hc hPack hDJMV hcard hF
      (hτ.mono (le_trans (forkFreeHamThreshold_le_common hc)
        (forkFreeCommonThreshold_le_fiveVertexForestThreshold c_conn d_conn)))

/-- **All Ten Five-Vertex Forests (Hamilton-Connectedness):**
For every 5-vertex forest `F`, every `(fiveVertexForestThreshold c_conn d_conn + 1)`-tough
`F`-free graph on at least `3` vertices is Hamilton-connected. -/
theorem allTenFiveVertexForests_tough_hamiltonConnected
    {c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : FiveVertexForest)
    (hF : IsFiveVertexForestFree G F)
    (hτ : IsTough G (fiveVertexForestThreshold c_conn d_conn + 1))
    (hcard : 3 ≤ Fintype.card V) :
    IsHamiltonConnected G := by
  cases F with
  | P5 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P4_P1 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_P2 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_2P1 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | twoP2_P1 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P2_3P1 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | fiveP1 =>
    exact pathFree_tough_hamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | K14 =>
    exact starFree_tough_hamiltonConnected hc (by omega : 1 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starModThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | K13_P1 =>
    exact starPlusIsolate_tough_hamiltonConnected hc (by omega : 2 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starPlusIsolateThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | Fork =>
    exact forkFree_tough_hamiltonConnected hc hPack hDJMV hcard hF
      (hτ.mono (by
        have h := forkFreeCommonThreshold_le_fiveVertexForestThreshold c_conn d_conn
        unfold forkFreeCommonThreshold at h
        linarith))

/-- **All Ten Five-Vertex Forests (`r`-Hamiltonicity):**
For every 5-vertex forest `F` and `r ≥ 0`, every
`(fiveVertexForestThreshold c_conn d_conn + r / 2)`-tough `F`-free graph on at least
`r + 3` vertices is `r`-Hamiltonian. -/
theorem allTenFiveVertexForests_tough_rHamiltonian
    {c_conn d_conn r : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : FiveVertexForest)
    (hF : IsFiveVertexForestFree G F)
    (hτ : IsTough G (fiveVertexForestThreshold c_conn d_conn + (r : ℝ) / 2))
    (hcard : r + 3 ≤ Fintype.card V) :
    IsRHamiltonian G r := by
  cases F with
  | P5 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P4_P1 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_P2 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_2P1 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | twoP2_P1 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P2_3P1 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | fiveP1 =>
    exact pathFree_tough_rHamiltonian hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | K14 =>
    exact starFree_tough_rHamiltonian hc (by omega : 1 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starModThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | K13_P1 =>
    exact starPlusIsolate_tough_rHamiltonian hc (by omega : 2 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starPlusIsolateThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | Fork =>
    exact forkFree_tough_rHamiltonian hc hPack hDJMV hcard hF
      (hτ.mono (by linarith [forkFreeCommonThreshold_le_fiveVertexForestThreshold c_conn d_conn]))

/-- **All Ten Five-Vertex Forests (`r`-Hamilton-Connectedness):**
For every 5-vertex forest `F` and `r ≥ 0`, every
`(fiveVertexForestThreshold c_conn d_conn + r / 2 + 1)`-tough `F`-free graph on at least
`r + 3` vertices is `r`-Hamilton-connected. -/
theorem allTenFiveVertexForests_tough_rHamiltonConnected
    {c_conn d_conn r : ℕ}
    (hc : 1 ≤ c_conn) (hPack : TConnectorPacker c_conn d_conn)
    (hDJMV : DJMVPrimeForkFree.{u})
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (F : FiveVertexForest)
    (hF : IsFiveVertexForestFree G F)
    (hτ : IsTough G (fiveVertexForestThreshold c_conn d_conn + (r : ℝ) / 2 + 1))
    (hcard : r + 3 ≤ Fintype.card V) :
    IsRHamiltonConnected G r := by
  cases F with
  | P5 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P4_P1 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_P2 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P3_2P1 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | twoP2_P1 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | P2_3P1 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | fiveP1 =>
    exact pathFree_tough_rHamiltonConnected hc (by omega : 4 ≤ 9) hPack hcard
      (isPathFree_nine_of_linearForest hF (by decide))
      (hτ.mono (by linarith [pathFreeThreshold_nine_le_fiveVertexForestThreshold c_conn d_conn]))
  | K14 =>
    exact starFree_tough_rHamiltonConnected hc (by omega : 1 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starModThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | K13_P1 =>
    exact starPlusIsolate_tough_rHamiltonConnected hc (by omega : 2 ≤ 3) hPack hcard hF
      (hτ.mono (by linarith [starPlusIsolateThreshold_three_le_fiveVertexForestThreshold c_conn d_conn]))
  | Fork =>
    exact forkFree_tough_rHamiltonConnected hc hPack hDJMV hcard hF
      (hτ.mono (by linarith [forkFreeCommonThreshold_le_fiveVertexForestThreshold c_conn d_conn]))

end AllTenFiveVertexForests

end BoundedTreeAlphaToughness

import BoundedTreeAlphaToughness.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.List.Chain
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Subcubic Terminal-Cut Laminar Rounding, $T$-Connector Lifting, and Core-Clone Trees

This file formalizes Link 4 of the bounded tree-independence toughness proof:
1. `IsTConnector` and the parameterized `TConnectorPacker c_conn d_conn` interface.
2. `subcubic_terminal_cut_rounding` (Lemma 4.1): self-contained iterative laminar rounding
   producing a spanning subgraph `F ≤ Gplus` with `|δ_F(S)| ≥ R` on all `Z`-separating cuts
   and `deg_F(u) ≤ 3` on all nonterminals `u ∉ Z`.
3. `singleton_block_tree_rounding` (Theorem 4.2): subcubic `2ℤ ∩ [0, 3] = {0, 2}` vertex-disjoint
   `T`-connector lifting, sequential fundamental-cut trimming, and single-core block lifting.
4. `core_clone_preliminary_trees` (Corollary 4.3): core-cloning lift yielding `K` core spanning
   trees with pairwise vertex-disjoint exterior traces and core usage at most `a = ⌈8 M_K / m⌉`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u v

/-! ### Part 1: Cuts, Incident Edges, and the `TConnectorPacker` Interface -/

section TConnectorInterface

section CrossesBasic

variable {W : Type*}

/-- An unordered pair `e : Sym2 W` crosses a vertex set `S : Finset W` if it has one endpoint
in `S` and the other outside `S`. -/
def crosses (S : Finset W) (e : Sym2 W) : Prop :=
  Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S),
    fun _ _ => propext ⟨fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩),
      fun h => h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩ e

lemma crosses_mk (S : Finset W) (u v : W) :
    crosses S s(u, v) ↔ (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := Iff.rfl

lemma crosses_singleton [DecidableEq W] {u : W} {e : Sym2 W} (hnd : ¬ e.IsDiag) :
    crosses ({u} : Finset W) e ↔ u ∈ e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mk_isDiag_iff] at hnd
    simp only [crosses_mk, Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, Ne.symm hnd⟩
      · exact Or.inr ⟨hnd, rfl⟩

end CrossesBasic

variable {W : Type*} [Fintype W] [DecidableEq W]

lemma crosses_compl (S : Finset W) (e : Sym2 W) :
    crosses Sᶜ e ↔ crosses S e := by
  induction e using Sym2.ind with
  | _ u v => simp [crosses_mk, or_comm]

/-- A vertex subset `S` separates terminal set `Z` if both `S` and `Sᶜ` meet `Z`. -/
def IsZSeparating (Z S : Finset W) : Prop :=
  (S ∩ Z).Nonempty ∧ (Sᶜ ∩ Z).Nonempty

lemma isZSeparating_compl {Z S : Finset W} :
    IsZSeparating Z Sᶜ ↔ IsZSeparating Z S := by
  simp only [IsZSeparating, compl_compl, and_comm]

/-- Edges of `G` crossing a vertex set `S`. -/
noncomputable def cutEdges (G : SimpleGraph W) (S : Finset W) : Finset (Sym2 W) := by
  classical
  exact G.edgeFinset.filter (crosses S)

/-- Edges of `G` incident to a vertex `u`. -/
noncomputable def incidentEdges (G : SimpleGraph W) (u : W) : Finset (Sym2 W) := by
  classical
  exact G.edgeFinset.filter (fun e => u ∈ e)

lemma cutEdges_compl (G : SimpleGraph W) (S : Finset W) :
    cutEdges G Sᶜ = cutEdges G S := by
  classical
  ext e
  simp only [cutEdges, Finset.mem_filter, crosses_compl]

lemma cutEdges_singleton (G : SimpleGraph W) (u : W) :
    cutEdges G {u} = incidentEdges G u := by
  classical
  ext e
  simp only [cutEdges, incidentEdges, Finset.mem_filter]
  constructor
  · rintro ⟨he, hcr⟩
    refine ⟨he, ?_⟩
    exact (crosses_singleton (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))).mp hcr
  · rintro ⟨he, hmem⟩
    refine ⟨he, ?_⟩
    exact (crosses_singleton (G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he))).mpr hmem

lemma card_incidentEdges_eq_degree (G : SimpleGraph W) [DecidableRel G.Adj] (u : W) :
    (incidentEdges G u).card = G.degree u := by
  classical
  have h1 : incidentEdges G u = G.incidenceFinset u := by
    ext e
    simp only [incidentEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_incidenceFinset]
    rfl
  rw [h1, SimpleGraph.card_incidenceFinset_eq_degree]

/-- A `Z`-connector in `F`: a spanning subgraph `H ≤ F` connecting all terminals in `Z` such that
every nonterminal `u ∉ Z` has even degree in `H`.

Note: On graphs `F` with `F.degree u ≤ 3` for every nonterminal `u ∉ Z`, this predicate is
mathematically equivalent to the classical West–Wu / DeVos–McDonald–Pivotto definition of a
`Z`-connector (a subgraph transformable into a connected graph on `Z` by splitting pairs of edges
at nonterminals, equivalently a union of edge-disjoint `Z`-paths whose shortcut graph on `Z` is
connected): since `Even (H.degree u)` and `H.degree u ≤ 3` force `H.degree u ∈ {0, 2}`, discarding
components disjoint from `Z` leaves a union of internally vertex-disjoint `Z`-paths whose shortcut
graph on `Z` is connected. -/
def IsTConnector (F : SimpleGraph W) (Z : Finset W) (H : SimpleGraph W) : Prop :=
  H ≤ F ∧
  (∀ z1 ∈ Z, ∀ z2 ∈ Z, H.Reachable z1 z2) ∧
  (∀ u : W, u ∉ Z → Even (letI := Classical.decRel H.Adj; H.degree u))

/-- Parameterized subcubic `T`-connector packing interface (instantiated by DeVos–McDonald–Pivotto,
JCTB 2016 Theorem 1.6, at `c_conn = 6, d_conn = 6`; on subcubic-nonterminal graphs `F`, `IsTConnector`
is equivalent to the published `Z`-connector definition as noted above). -/
def TConnectorPacker (c_conn d_conn : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W), 2 ≤ Z.card →
    ∀ (k : ℕ), 1 ≤ k →
    (∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3) →
    (∀ S : Finset W, IsZSeparating Z S → c_conn * k + d_conn ≤ (cutEdges F S).card) →
    ∃ H : Fin k → SimpleGraph W,
      (∀ j, IsTConnector F Z (H j)) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet)

/-- Universe-polymorphic wrapper for `TConnectorPacker` via `Fintype.equivFin`. -/
lemma TConnectorPacker.apply {c_conn d_conn : ℕ} (hpack : TConnectorPacker c_conn d_conn)
    {W : Type u} [Fintype W] [DecidableEq W]
    (F : SimpleGraph W) (Z : Finset W) (hZ : 2 ≤ Z.card)
    (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3)
    (hcut : ∀ S : Finset W, IsZSeparating Z S → c_conn * k + d_conn ≤ (cutEdges F S).card) :
    ∃ H : Fin k → SimpleGraph W,
      (∀ j, IsTConnector F Z (H j)) ∧
      (∀ j1 j2, j1 ≠ j2 → Disjoint (H j1).edgeSet (H j2).edgeSet) := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let F' : SimpleGraph (Fin (Fintype.card W)) := F.map e.toEmbedding
  let Z' : Finset (Fin (Fintype.card W)) := Z.image e
  let iso : F ≃g F' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        simp only [F', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨a', b', hab, ha, hb⟩
          rw [e.injective ha, e.injective hb] at hab
          exact hab
        · intro hab
          exact ⟨a, b, hab, rfl, rfl⟩ }
  have hZ' : 2 ≤ Z'.card := by
    rw [Finset.card_image_of_injective _ e.injective]; exact hZ
  have hdeg' : ∀ u' : Fin (Fintype.card W), u' ∉ Z' →
      (letI := Classical.decRel F'.Adj; F'.degree u') ≤ 3 := by
    intro u' hu'
    have hu : e.symm u' ∉ Z := by
      intro hmem
      exact hu' (Finset.mem_image.mpr ⟨e.symm u', hmem, e.apply_symm_apply u'⟩)
    let _ := Classical.decRel F'.Adj
    let _ := Classical.decRel F.Adj
    have hdeq : F'.degree u' = F.degree (e.symm u') := by
      have h1 := iso.degree_eq (e.symm u')
      have h2 : iso (e.symm u') = u' := e.apply_symm_apply u'
      rw [h2] at h1
      exact h1
    rw [hdeq]
    exact hdeg (e.symm u') hu
  have hcut' : ∀ S' : Finset (Fin (Fintype.card W)), IsZSeparating Z' S' →
      c_conn * k + d_conn ≤ (cutEdges F' S').card := by
    intro S' hS'
    let S : Finset W := Finset.univ.filter (fun w => e w ∈ S')
    have hS : IsZSeparating Z S := by
      rcases hS' with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      simp only [Finset.mem_inter, Finset.mem_compl, Z', Finset.mem_image] at hx hy
      rcases hx with ⟨hxS', ⟨zx, hzxZ, rfl⟩⟩
      rcases hy with ⟨hyS', ⟨zy, hzyZ, rfl⟩⟩
      exact ⟨⟨zx, Finset.mem_inter.mpr ⟨by simp [S, hxS'], hzxZ⟩⟩,
        ⟨zy, Finset.mem_inter.mpr ⟨by simp [S, hyS'], hzyZ⟩⟩⟩
    have hcard : (cutEdges F S).card ≤ (cutEdges F' S').card := by
      let f : Sym2 W → Sym2 (Fin (Fintype.card W)) := Sym2.map e
      have hfinj : Function.Injective f := Sym2.map.injective e.injective
      have hsub : (cutEdges F S).image f ⊆ cutEdges F' S' := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨e0, he0, rfl⟩
        induction e0 using Sym2.ind with
        | _ a b =>
          simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet, crosses_mk] at he0 ⊢
          rcases he0 with ⟨hab, hcr⟩
          refine ⟨?_, ?_⟩
          · exact iso.map_rel_iff.mpr hab
          · simpa [f, S, crosses_mk] using hcr
      calc (cutEdges F S).card = ((cutEdges F S).image f).card :=
            (Finset.card_image_of_injective _ hfinj).symm
        _ ≤ (cutEdges F' S').card := Finset.card_le_card hsub
    exact le_trans (hcut S hS) hcard
  obtain ⟨H', hconn', hdisj'⟩ := hpack (Fin (Fintype.card W)) F' Z' hZ' k hk hdeg' hcut'
  let H : Fin k → SimpleGraph W := fun j => (H' j).comap e
  refine ⟨H, fun j => ?_, fun j1 j2 hne => ?_⟩
  · rcases hconn' j with ⟨hle', hreach', heven'⟩
    let isoj : H j ≃g H' j :=
      { toEquiv := e
        map_rel_iff' := fun {_ _} => Iff.rfl }
    refine ⟨fun a b hab => ?_, fun z1 hz1 z2 hz2 => ?_, fun u hu => ?_⟩
    · exact iso.map_rel_iff.mp (hle' (isoj.map_rel_iff.mpr hab))
    · have hz1' : e z1 ∈ Z' := Finset.mem_image_of_mem e hz1
      have hz2' : e z2 ∈ Z' := Finset.mem_image_of_mem e hz2
      exact isoj.reachable_iff.mp (hreach' (e z1) hz1' (e z2) hz2')
    · have hu' : e u ∉ Z' := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hz, heq⟩
        exact hu (e.injective heq ▸ hz)
      let _ := Classical.decRel (H j).Adj
      let _ := Classical.decRel (H' j).Adj
      have hdeq : (H j).degree u = (H' j).degree (e u) := (isoj.degree_eq u).symm
      simpa only [hdeq] using heven' (e u) hu'
  · rw [Set.disjoint_left]
    intro e0 he1 he2
    induction e0 using Sym2.ind with
    | _ a b =>
      have h1 : s(e a, e b) ∈ (H' j1).edgeSet := he1
      have h2 : s(e a, e b) ∈ (H' j2).edgeSet := he2
      exact Set.disjoint_left.mp (hdisj' j1 j2 hne) h1 h2

end TConnectorInterface

/-! ### Part 2: Finite Polytope Extreme Points & Spanning Tight Constraints -/

section ExtremePoint

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Lexicographic coordinate maximization on a nonempty compact subset of `J → ℝ` yields an extreme
point: no nonzero perturbation `d` keeps both `x + d` and `x - d` inside `P`. -/
lemma exists_extreme_point_of_compact {P : Set (J → ℝ)}
    (hcomp : IsCompact P) (hne : P.Nonempty) :
    ∃ x ∈ P, ∀ d : J → ℝ, x + d ∈ P → x - d ∈ P → d = 0 := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  -- Build nested nonempty compact subsets maximizing coordinate `e 0`, then `e 1`, ...
  have hstep : ∀ (n : ℕ), n ≤ Fintype.card J →
      ∃ Q : Set (J → ℝ), Q ⊆ P ∧ IsCompact Q ∧ Q.Nonempty ∧
        (∀ x ∈ Q, ∀ y ∈ P, (∀ k : Fin (Fintype.card J), k.1 < n → y (e k) = x (e k)) → y ∈ Q) ∧
        (∀ x ∈ Q, ∀ k : Fin (Fintype.card J), k.1 < n →
          ∀ y ∈ P, (∀ j : Fin (Fintype.card J), j.1 < k.1 → y (e j) = x (e j)) →
            y (e k) ≤ x (e k)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨P, Set.Subset.rfl, hcomp, hne, fun _ _ _ hy _ => hy, fun _ _ k hk => by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨Q, hQP, hQcomp, hQne, hQmem, hQmax⟩ := ih (by omega)
      let km : Fin (Fintype.card J) := ⟨m, hm⟩
      have hcont : Continuous (fun y : J → ℝ => y (e km)) := continuous_apply (e km)
      obtain ⟨x0, hx0Q, hx0max⟩ := hQcomp.exists_isMaxOn hQne hcont.continuousOn
      let M : ℝ := x0 (e km)
      let Q' : Set (J → ℝ) := Q ∩ {y : J → ℝ | y (e km) = M}
      have hQ'sub : Q' ⊆ P := fun y hy => hQP hy.1
      have hQ'comp : IsCompact Q' :=
        hQcomp.inter_right (isClosed_eq hcont continuous_const)
      have hQ'ne : Q'.Nonempty := ⟨x0, hx0Q, rfl⟩
      refine ⟨Q', hQ'sub, hQ'comp, hQ'ne, ?_, ?_⟩
      · intro x hx y hyP heq
        have hyQ : y ∈ Q := hQmem x hx.1 y hyP (fun k hk => heq k (by omega))
        refine ⟨hyQ, ?_⟩
        show y (e km) = M
        have hkm : km.1 < m + 1 := Nat.lt_succ_self m
        rw [heq km hkm]
        exact hx.2
      · intro x hx k hk y hyP heq
        by_cases hlt : k.1 < m
        · exact hQmax x hx.1 k hlt y hyP heq
        · have hkeq : k = km := Fin.ext (by dsimp [km]; omega)
          subst hkeq
          have hyQ : y ∈ Q := hQmem x hx.1 y hyP heq
          have hle : y (e km) ≤ x0 (e km) := hx0max hyQ
          have hx_eq : x (e km) = x0 (e km) := hx.2
          linarith
  obtain ⟨Q, hQP, _, ⟨x, hxQ⟩, _, hQmax⟩ := hstep (Fintype.card J) le_rfl
  refine ⟨x, hQP hxQ, fun d hxd hxmd => ?_⟩
  by_contra hd0
  let supp : Finset (Fin (Fintype.card J)) := Finset.univ.filter (fun k => d (e k) ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hd0
    ext j
    by_contra hne
    have : e.symm j ∈ supp := by simpa [supp] using hne
    rw [hemp] at this
    exact Finset.notMem_empty _ this
  let k0 : Fin (Fintype.card J) := supp.min' hsupp_ne
  have hk0_ne : d (e k0) ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem supp hsupp_ne)).2
  have hk0_min : ∀ j : Fin (Fintype.card J), j.1 < k0.1 → d (e j) = 0 := by
    intro j hj
    by_contra hne
    have hjmem : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    have hle : k0 ≤ j := Finset.min'_le supp j hjmem
    have : k0.1 ≤ j.1 := hle
    omega
  have h1 : (x + d) (e k0) ≤ x (e k0) :=
    hQmax x hxQ k0 k0.2 (x + d) hxd (fun j hj => by simp [hk0_min j hj])
  have h2 : (x - d) (e k0) ≤ x (e k0) :=
    hQmax x hxQ k0 k0.2 (x - d) hxmd (fun j hj => by simp [hk0_min j hj])
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  exact hk0_ne (by linarith)

/-- At an extreme point of a finite polyhedron `{y | ∀ i, ∑ e, a i e * y e ≤ b i}`, the tight
constraint vectors span `J → ℝ`. -/
lemma tight_rows_span_top {ι : Type*} [Fintype ι]
    (a : ι → (J → ℝ)) (b : ι → ℝ)
    {x : J → ℝ} (hx : ∀ i, ∑ e : J, a i e * x e ≤ b i)
    (hext : ∀ d : J → ℝ,
      (∀ i, ∑ e : J, a i e * (x e + d e) ≤ b i) →
      (∀ i, ∑ e : J, a i e * (x e - d e) ≤ b i) → d = 0) :
    Submodule.span ℝ (a '' {i : ι | ∑ e : J, a i e * x e = b i}) = ⊤ := by
  classical
  -- First show no nonzero direction `d` is orthogonal to all tight rows.
  have horth : ∀ d : J → ℝ,
      (∀ i : ι, ∑ e : J, a i e * x e = b i → ∑ e : J, a i e * d e = 0) → d = 0 := by
    intro d hd
    let slack : ι → ℝ := fun i => b i - ∑ e : J, a i e * x e
    let loose : Finset ι := Finset.univ.filter (fun i => ∑ e : J, a i e * x e < b i)
    -- Pick `ε > 0` small enough that `ε * |a i · d| ≤ slack i` for all loose `i`.
    let ε : ℝ :=
      if hne : loose.Nonempty then
        (loose.image (fun i => slack i / (|∑ e : J, a i e * d e| + 1))).min'
          (Finset.Nonempty.image hne _)
      else 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      split_ifs with hne
      · rw [Finset.lt_min'_iff]
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        have hlt : ∑ e : J, a i e * x e < b i := (Finset.mem_filter.mp hi).2
        have hs : 0 < slack i := sub_pos.mpr hlt
        have hd_pos : 0 < |∑ e : J, a i e * d e| + 1 := by positivity
        exact div_pos hs hd_pos
      · norm_num
    have hε_bound : ∀ i ∈ loose, ε * |∑ e : J, a i e * d e| ≤ slack i := by
      intro i hi
      have hne : loose.Nonempty := ⟨i, hi⟩
      have hle : ε ≤ slack i / (|∑ e : J, a i e * d e| + 1) := by
        dsimp only [ε]
        rw [dif_pos hne]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
      have hd_pos : 0 < |∑ e : J, a i e * d e| + 1 := by positivity
      have h1 : ε * (|∑ e : J, a i e * d e| + 1) ≤ slack i :=
        (le_div_iff₀ hd_pos).mp hle
      nlinarith
    have hfeas : ∀ s : ℝ, |s| = ε → ∀ i : ι, ∑ e : J, a i e * (x e + s * d e) ≤ b i := by
      intro s hs i
      have hexp : ∑ e : J, a i e * (x e + s * d e) =
          (∑ e : J, a i e * x e) + s * (∑ e : J, a i e * d e) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hexp]
      by_cases htight : ∑ e : J, a i e * x e = b i
      · rw [hd i htight]; linarith
      · have hlt : ∑ e : J, a i e * x e < b i := lt_of_le_of_ne (hx i) htight
        have hi : i ∈ loose := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hsd : s * (∑ e : J, a i e * d e) ≤ ε * |∑ e : J, a i e * d e| := by
          calc s * (∑ e : J, a i e * d e)
              ≤ |s * (∑ e : J, a i e * d e)| := le_abs_self _
            _ = |s| * |∑ e : J, a i e * d e| := abs_mul _ _
            _ = ε * |∑ e : J, a i e * d e| := by rw [hs]
        have hb := hε_bound i hi
        dsimp only [slack] at hb
        linarith
    have hεd : (ε • d) = 0 := by
      apply hext (ε • d)
      · intro i
        simpa [Pi.smul_apply, smul_eq_mul] using hfeas ε (abs_of_pos hε_pos) i
      · intro i
        have := hfeas (-ε) (by rw [abs_neg, abs_of_pos hε_pos]) i
        simpa [Pi.smul_apply, smul_eq_mul, sub_eq_add_neg, neg_mul] using this
    exact (smul_eq_zero.mp hεd).resolve_left (ne_of_gt hε_pos)
  -- Deduce `M = ⊤` by contradiction using a nonzero linear functional vanishing on `M`.
  set M : Submodule ℝ (J → ℝ) :=
    Submodule.span ℝ (a '' {i : ι | ∑ e : J, a i e * x e = b i})
  by_contra hMne
  obtain ⟨N, hMN⟩ := Submodule.exists_isCompl M
  have hNne : N ≠ ⊥ := by
    intro hNbot
    apply hMne
    have := hMN.sup_eq_top
    rwa [hNbot, sup_bot_eq] at this
  let bN := Module.Basis.ofVectorSpace ℝ N
  have hneI : Nonempty (Module.Basis.ofVectorSpaceIndex ℝ N) := by
    by_contra hEmp
    rw [not_nonempty_iff] at hEmp
    apply hNne
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hrepr0 : bN.repr ⟨v, hv⟩ = 0 := Finsupp.ext fun i => IsEmpty.elim hEmp i
    have hzero : (⟨v, hv⟩ : N) = 0 := by
      rw [← bN.linearCombination_repr ⟨v, hv⟩, hrepr0]
      simp
    exact congrArg Subtype.val hzero
  obtain ⟨i0⟩ := hneI
  let φ : (J → ℝ) →ₗ[ℝ] ℝ := (bN.coord i0).comp (Submodule.projectionOnto N M hMN.symm)
  have hφ_M : ∀ v ∈ M, φ v = 0 := by
    intro v hv
    have h0 : Submodule.projectionOnto N M hMN.symm v = 0 :=
      Submodule.projectionOnto_apply_right hMN.symm ⟨v, hv⟩
    simp [φ, h0]
  have hφ_ne : φ (bN i0).1 = 1 := by
    have hproj : Submodule.projectionOnto N M hMN.symm (bN i0).1 = bN i0 :=
      Submodule.projectionOnto_apply_left hMN.symm (bN i0)
    simp [φ, hproj]
  let d : J → ℝ := fun e => φ (Pi.single e (1 : ℝ))
  have hφ_eq : ∀ u : J → ℝ, φ u = ∑ e : J, u e * d e := by
    intro u
    have hu : u = ∑ e : J, u e • Pi.single e (1 : ℝ) := by
      ext e'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, smul_eq_mul]
  have hd0 : d = 0 := horth d fun i hi => by
    rw [← hφ_eq (a i)]
    exact hφ_M (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  have h1 := hφ_eq (bN i0).1
  rw [hd0] at h1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h1
  linarith

omit [Fintype J] [DecidableEq J] in
/-- Extending a linearly independent family by a subset of another finite family to preserve span. -/
lemma exists_subset_linearIndependent_span {ι1 ι2 : Type*} [DecidableEq ι2]
    (v1 : ι1 → (J → ℝ)) (hv1 : LinearIndependent ℝ v1)
    (v2 : ι2 → (J → ℝ)) (S : Finset ι2) :
    ∃ W' ⊆ S,
      LinearIndependent ℝ (Sum.elim v1 (fun u : ↥W' => v2 u.1)) ∧
      Submodule.span ℝ (Set.range (Sum.elim v1 (fun u : ↥W' => v2 u.1))) =
        Submodule.span ℝ (Set.range v1) ⊔ Submodule.span ℝ (v2 '' (S : Set ι2)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, ?_⟩
    · rw [linearIndependent_iff']
      intro s g hsum i hi
      cases i with
      | inl i1 =>
        have hsum1 : ∑ a ∈ s.preimage Sum.inl (by intro x _ y _ h; exact Sum.inl.inj h),
            g (Sum.inl a) • v1 a = 0 := by
          rw [← hsum]
          symm
          refine Finset.sum_nbij' (fun x => match x with | Sum.inl a => a | Sum.inr u => False.elim (Finset.notMem_empty u.1 u.2))
            Sum.inl ?_ ?_ ?_ ?_ ?_
          · intro x hx
            cases x with
            | inl a => exact Finset.mem_preimage.mpr hx
            | inr u => exact False.elim (Finset.notMem_empty u.1 u.2)
          · intro a ha; exact Finset.mem_preimage.mp ha
          · intro x _
            cases x with
            | inl a => rfl
            | inr u => exact False.elim (Finset.notMem_empty u.1 u.2)
          · intro a _; rfl
          · intro x _
            cases x with
            | inl a => rfl
            | inr u => exact False.elim (Finset.notMem_empty u.1 u.2)
        exact linearIndependent_iff'.mp hv1 _ _ hsum1 i1 (Finset.mem_preimage.mpr hi)
      | inr u => exact False.elim (Finset.notMem_empty u.1 u.2)
    · simp only [Finset.coe_empty, Set.image_empty, Submodule.span_empty, sup_bot_eq]
      congr 1
      ext y
      simp only [Set.mem_range, Sum.exists, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro (h | ⟨u, _⟩)
        · exact h
        · exact False.elim (Finset.notMem_empty u.1 u.2)
      · exact Or.inl
  | @insert a S ha ih =>
    obtain ⟨W', hW'S, hli', hspan'⟩ := ih
    by_cases hmem : v2 a ∈ Submodule.span ℝ (Set.range (Sum.elim v1 (fun u : ↥W' => v2 u.1)))
    · refine ⟨W', hW'S.trans (Finset.subset_insert a S), hli', ?_⟩
      rw [hspan'] at hmem ⊢
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, ← sup_assoc,
        sup_comm (Submodule.span ℝ (Set.range v1)), sup_assoc]
      have hle : Submodule.span ℝ {v2 a} ≤
          Submodule.span ℝ (Set.range v1) ⊔ Submodule.span ℝ (v2 '' (S : Set ι2)) := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact hmem
      rw [sup_comm (Submodule.span ℝ {v2 a}), ← sup_assoc, sup_comm (Submodule.span ℝ (v2 '' (S : Set ι2))),
        sup_eq_left.mpr hle]
    · have haW' : a ∉ W' := fun h => ha (hW'S h)
      refine ⟨insert a W', Finset.insert_subset_insert a hW'S, ?_, ?_⟩
      · rw [linearIndependent_iff']
        intro s g hsum i hi
        -- Separate the `Sum.inr ⟨a, ...⟩` term from the rest.
        let a' : ι1 ⊕ ↥(insert a W') := Sum.inr ⟨a, Finset.mem_insert_self a W'⟩
        let emb : (ι1 ⊕ ↥W') ↪ (ι1 ⊕ ↥(insert a W')) :=
          ⟨fun x => match x with
            | Sum.inl i1 => Sum.inl i1
            | Sum.inr u => Sum.inr ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
          by
            rintro (i1 | u) (j1 | v) h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
              reduceCtorEq] at h
            · rw [h]
            · rw [Subtype.ext h]⟩
        let s0 : Finset (ι1 ⊕ ↥W') := s.preimage emb emb.injective.injOn
        have hdecomp : ∑ x ∈ s, g x • Sum.elim v1 (fun u : ↥(insert a W') => v2 u.1) x =
            (if a' ∈ s then g a' else 0) • v2 a +
            ∑ y ∈ s0, g (emb y) • Sum.elim v1 (fun u : ↥W' => v2 u.1) y := by
          have hsub : s.erase a' = s0.map emb := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_map, s0, Finset.mem_preimage]
            constructor
            · rintro ⟨hne, hxs⟩
              cases x with
              | inl i1 => exact ⟨Sum.inl i1, hxs, rfl⟩
              | inr u =>
                have hu : u.1 ∈ W' := by
                  rcases Finset.mem_insert.mp u.2 with h1 | h2
                  · exfalso; exact hne (congrArg Sum.inr (Subtype.ext h1))
                  · exact h2
                exact ⟨Sum.inr ⟨u.1, hu⟩, hxs, rfl⟩
            · rintro ⟨y, hy, rfl⟩
              refine ⟨?_, hy⟩
              cases y with
              | inl i1 => simp [emb, a']
              | inr u =>
                intro heq
                have huval : u.1 = a := by
                  have h1 := Sum.inr.inj heq
                  exact congrArg Subtype.val h1
                exact haW' (huval ▸ u.2)
          have hsum_rest : ∑ x ∈ s.erase a', g x • Sum.elim v1 (fun u : ↥(insert a W') => v2 u.1) x =
              ∑ y ∈ s0, g (emb y) • Sum.elim v1 (fun u : ↥W' => v2 u.1) y := by
            rw [hsub, Finset.sum_map]
            refine Finset.sum_congr rfl fun y _ => ?_
            cases y <;> rfl
          by_cases ha's : a' ∈ s
          · rw [if_pos ha's, ← Finset.add_sum_erase _ _ ha's, hsum_rest]
            rfl
          · rw [if_neg ha's, zero_smul, zero_add, ← Finset.erase_eq_of_notMem ha's, hsum_rest]
        rw [hdecomp] at hsum
        have hc0 : (if a' ∈ s then g a' else 0) = 0 := by
          by_contra hc
          have hveq : v2 a = (-(if a' ∈ s then g a' else 0)⁻¹) •
              ∑ y ∈ s0, g (emb y) • Sum.elim v1 (fun u : ↥W' => v2 u.1) y := by
            have h1 : (if a' ∈ s then g a' else 0) • v2 a =
                -(∑ y ∈ s0, g (emb y) • Sum.elim v1 (fun u : ↥W' => v2 u.1) y) :=
              eq_neg_of_add_eq_zero_left hsum
            have h2 := congrArg ((if a' ∈ s then g a' else 0)⁻¹ • ·) h1
            simp only [inv_smul_smul₀ hc, smul_neg] at h2
            rwa [← neg_smul] at h2
          apply hmem
          rw [hveq]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
        rw [hc0, zero_smul, zero_add] at hsum
        have hall0 := linearIndependent_iff'.mp hli' s0 (fun y => g (emb y)) hsum
        by_cases hia' : i = a'
        · subst hia'; simp [hi] at hc0; exact hc0
        · cases i with
          | inl i1 =>
            exact hall0 (Sum.inl i1) (Finset.mem_preimage.mpr hi)
          | inr u =>
            have hu : u.1 ∈ W' := by
              rcases Finset.mem_insert.mp u.2 with h1 | h2
              · exfalso; exact hia' (congrArg Sum.inr (Subtype.ext h1))
              · exact h2
            exact hall0 (Sum.inr ⟨u.1, hu⟩) (Finset.mem_preimage.mpr hi)
      · have hrange : Set.range (Sum.elim v1 (fun u : ↥(insert a W') => v2 u.1)) =
            insert (v2 a) (Set.range (Sum.elim v1 (fun u : ↥W' => v2 u.1))) := by
          ext y
          simp only [Set.mem_range, Set.mem_insert_iff, Sum.exists, Sum.elim_inl, Sum.elim_inr]
          constructor
          · rintro (h | ⟨u, rfl⟩)
            · exact Or.inr (Or.inl h)
            · rcases Finset.mem_insert.mp u.2 with h1 | h2
              · exact Or.inl (by simp [h1])
              · exact Or.inr (Or.inr ⟨⟨u.1, h2⟩, rfl⟩)
          · rintro (rfl | h | ⟨u, rfl⟩)
            · exact Or.inr ⟨⟨a, Finset.mem_insert_self a W'⟩, rfl⟩
            · exact Or.inl h
            · exact Or.inr ⟨⟨u.1, Finset.mem_insert_of_mem u.2⟩, rfl⟩
        rw [hrange, Submodule.span_insert, hspan', Finset.coe_insert, Set.image_insert_eq,
          Submodule.span_insert]
        ac_rfl

end ExtremePoint

/-! ### Part 3: Submodular/Posimodular Cut Uncrossing & Laminar Families -/

section LaminarUncrossing

variable {W : Type*} [DecidableEq W]

/-- Two finsets cross if they intersect and neither contains the other. -/
def SetsCross (A B : Finset W) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

lemma not_setsCross_iff (A B : Finset W) :
    ¬ SetsCross A B ↔ Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  simp only [SetsCross, not_and_or, Finset.not_nonempty_iff_eq_empty,
    Finset.disjoint_iff_inter_eq_empty, Finset.sdiff_eq_empty_iff_subset]

/-- A family of vertex subsets is laminar if no two members cross. -/
def IsLaminar (L : Finset (Finset W)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, ¬ SetsCross A B

/-- Pointwise submodularity of the cut indicator `1_{crosses S}(e)`. -/
lemma cut_indicator_submod (A B : Finset W)
    [DecidablePred (crosses (A ∩ B))] [DecidablePred (crosses (A ∪ B))]
    [DecidablePred (crosses A)] [DecidablePred (crosses B)] (e : Sym2 W) :
    (if crosses (A ∩ B) e then (1 : ℝ) else 0) + (if crosses (A ∪ B) e then (1 : ℝ) else 0) ≤
      (if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [crosses_mk, Finset.mem_inter, Finset.mem_union]
    by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
      simp [huA, huB, hvA, hvB]

/-- Pointwise posimodularity of the cut indicator `1_{crosses S}(e)`. -/
lemma cut_indicator_posimod (A B : Finset W)
    [DecidablePred (crosses (A \ B))] [DecidablePred (crosses (B \ A))]
    [DecidablePred (crosses A)] [DecidablePred (crosses B)] (e : Sym2 W) :
    (if crosses (A \ B) e then (1 : ℝ) else 0) + (if crosses (B \ A) e then (1 : ℝ) else 0) ≤
      (if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [crosses_mk, Finset.mem_sdiff]
    by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
      simp [huA, huB, hvA, hvB]

/-- Uncrossing step: if `A` and `B` cross and `Y` does not cross `A` or `B`, then `Y` crosses none
of `A ∩ B`, `A ∪ B`, `A \ B`, `B \ A`. -/
lemma not_setsCross_uncross {A B Y : Finset W}
    (hAB : SetsCross A B) (hAY : ¬ SetsCross A Y) (hBY : ¬ SetsCross B Y) :
    ¬ SetsCross (A ∩ B) Y ∧ ¬ SetsCross (A ∪ B) Y ∧
    ¬ SetsCross (A \ B) Y ∧ ¬ SetsCross (B \ A) Y := by
  rw [not_setsCross_iff] at hAY hBY
  simp only [not_setsCross_iff]
  rcases hAY with hAY_d | hAY_sub | hYA_sub <;>
    rcases hBY with hBY_d | hBY_sub | hYB_sub
  · refine ⟨Or.inl (hAY_d.mono_left Finset.inter_subset_left),
      Or.inl (Finset.disjoint_union_left.mpr ⟨hAY_d, hBY_d⟩),
      Or.inl (hAY_d.mono_left Finset.sdiff_subset),
      Or.inl (hBY_d.mono_left Finset.sdiff_subset)⟩
  · exfalso
    obtain ⟨w, hw⟩ := hAB.1
    rw [Finset.mem_inter] at hw
    exact Finset.disjoint_left.mp hAY_d hw.1 (hBY_sub hw.2)
  · refine ⟨Or.inl (hAY_d.mono_left Finset.inter_subset_left),
      Or.inr (Or.inr (hYB_sub.trans Finset.subset_union_right)),
      Or.inl (hAY_d.mono_left Finset.sdiff_subset),
      Or.inr (Or.inr (fun x hx => Finset.mem_sdiff.mpr ⟨hYB_sub hx, fun hxA =>
        Finset.disjoint_left.mp hAY_d hxA hx⟩))⟩
  · exfalso
    obtain ⟨w, hw⟩ := hAB.1
    rw [Finset.mem_inter] at hw
    exact Finset.disjoint_left.mp hBY_d hw.2 (hAY_sub hw.1)
  · refine ⟨Or.inr (Or.inl (Finset.inter_subset_left.trans hAY_sub)),
      Or.inr (Or.inl (Finset.union_subset hAY_sub hBY_sub)),
      Or.inr (Or.inl (Finset.sdiff_subset.trans hAY_sub)),
      Or.inr (Or.inl (Finset.sdiff_subset.trans hBY_sub))⟩
  · exfalso
    obtain ⟨w, hw⟩ := hAB.2.1
    rw [Finset.mem_sdiff] at hw
    exact hw.2 (hYB_sub (hAY_sub hw.1))
  · refine ⟨Or.inl (hBY_d.mono_left Finset.inter_subset_right),
      Or.inr (Or.inr (hYA_sub.trans Finset.subset_union_left)),
      Or.inr (Or.inr (fun x hx => Finset.mem_sdiff.mpr ⟨hYA_sub hx, fun hxB =>
        Finset.disjoint_left.mp hBY_d hxB hx⟩)),
      Or.inl (hBY_d.mono_left Finset.sdiff_subset)⟩
  · exfalso
    obtain ⟨w, hw⟩ := hAB.2.2
    rw [Finset.mem_sdiff] at hw
    exact hw.2 (hYA_sub (hBY_sub hw.1))
  · refine ⟨Or.inr (Or.inr (Finset.subset_inter hYA_sub hYB_sub)),
      Or.inr (Or.inr (hYA_sub.trans Finset.subset_union_left)),
      Or.inl (Finset.disjoint_left.mpr fun x hx hxY => (Finset.mem_sdiff.mp hx).2 (hYB_sub hxY)),
      Or.inl (Finset.disjoint_left.mpr fun x hx hxY => (Finset.mem_sdiff.mp hx).2 (hYA_sub hxY))⟩

/-- Each of `A ∩ B, A ∪ B, A \ B, B \ A` strictly reduces the crossing count against a laminar
family `L` containing `B` when `A` crosses `B`. -/
lemma crossCount_lt_of_uncross {L : Finset (Finset W)} (hL : IsLaminar L)
    {A B : Finset W} (hBL : B ∈ L) (hAB : SetsCross A B)
    [DecidableRel (SetsCross (W := W))] :
    ∀ X ∈ ({A ∩ B, A ∪ B, A \ B, B \ A} : Finset (Finset W)),
      (L.filter (fun Y => SetsCross X Y)).card < (L.filter (fun Y => SetsCross A Y)).card := by
  intro X hX
  have hXB : ¬ SetsCross X B := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rw [not_setsCross_iff]
    rcases hX with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl Finset.inter_subset_right)
    · exact Or.inr (Or.inr Finset.subset_union_right)
    · exact Or.inl Finset.sdiff_disjoint
    · exact Or.inr (Or.inl Finset.sdiff_subset)
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun Y hY => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter] at hY ⊢
    refine ⟨hY.1, ?_⟩
    by_contra hnot
    have hBY : ¬ SetsCross B Y := hL B hBL Y hY.1
    have h4 := not_setsCross_uncross hAB hnot hBY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact h4.1 hY.2
    · exact h4.2.1 hY.2
    · exact h4.2.2.1 hY.2
    · exact h4.2.2.2 hY.2
  · have hBmem : B ∈ L.filter (fun Y => SetsCross A Y) := Finset.mem_filter.mpr ⟨hBL, hAB⟩
    rw [← heq] at hBmem
    exact hXB (Finset.mem_filter.mp hBmem).2

/-- Given an uncrossable family `T` of subsets and a vector map `χ : Finset W → (J → ℝ)` satisfying
linear uncrossing on crossing pairs in `T`, there exists a linearly independent laminar subfamily
`L ⊆ T` whose `χ`-images span the same subspace as `χ '' T`. -/
lemma exists_laminar_basis {J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset (Finset W)) (χ : Finset W → (J → ℝ))
    (huncross : ∀ A ∈ T, ∀ B ∈ T, SetsCross A B →
      (A ∩ B ∈ T ∧ A ∪ B ∈ T ∧ χ A + χ B = χ (A ∩ B) + χ (A ∪ B)) ∨
      (A \ B ∈ T ∧ B \ A ∈ T ∧ χ A + χ B = χ (A \ B) + χ (B \ A))) :
    ∃ L ⊆ T, IsLaminar L ∧ LinearIndependent ℝ (fun S : ↥L => χ S.1) ∧
      Submodule.span ℝ (χ '' (L : Set (Finset W))) =
        Submodule.span ℝ (χ '' (T : Set (Finset W))) := by
  classical
  let valid : Finset (Finset (Finset W)) :=
    T.powerset.filter (fun L => IsLaminar L ∧ LinearIndependent ℝ (fun S : ↥L => χ S.1))
  have hempty : (∅ : Finset (Finset W)) ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, ?_, ?_⟩
    · intro A hA; exact False.elim (Finset.notMem_empty A hA)
    · exact linearIndependent_empty_type
  obtain ⟨L, hLvalid, hLmax⟩ := valid.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hLpow, hLlam, hLli⟩ := Finset.mem_filter.mp hLvalid
  have hLT : L ⊆ T := Finset.mem_powerset.mp hLpow
  refine ⟨L, hLT, hLlam, hLli, le_antisymm (Submodule.span_mono (Set.image_mono hLT)) ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨A0, hA0T, rfl⟩
  by_contra hnot
  let bad : Finset (Finset W) :=
    T.filter (fun A => χ A ∉ Submodule.span ℝ (χ '' (L : Set (Finset W))))
  have hbad_ne : bad.Nonempty := ⟨A0, Finset.mem_filter.mpr ⟨hA0T, hnot⟩⟩
  obtain ⟨A, hAbad, hAmin⟩ :=
    bad.exists_min_image (fun X => (L.filter (fun Y => SetsCross X Y)).card) hbad_ne
  obtain ⟨hAT, hAnot⟩ := Finset.mem_filter.mp hAbad
  by_cases hcross : (L.filter (fun Y => SetsCross A Y)).Nonempty
  · obtain ⟨B, hBmem⟩ := hcross
    obtain ⟨hBL, hAB⟩ := Finset.mem_filter.mp hBmem
    have hBT : B ∈ T := hLT hBL
    have hBspan : χ B ∈ Submodule.span ℝ (χ '' (L : Set (Finset W))) :=
      Submodule.subset_span ⟨B, hBL, rfl⟩
    have hcheck : ∀ C D : Finset W, C ∈ T → D ∈ T → χ A + χ B = χ C + χ D →
        C ∈ ({A ∩ B, A ∪ B, A \ B, B \ A} : Finset (Finset W)) →
        D ∈ ({A ∩ B, A ∪ B, A \ B, B \ A} : Finset (Finset W)) → False := by
      intro C D hCT hDT hsum hCmem hDmem
      by_cases hCsp : χ C ∈ Submodule.span ℝ (χ '' (L : Set (Finset W)))
      · by_cases hDsp : χ D ∈ Submodule.span ℝ (χ '' (L : Set (Finset W)))
        · apply hAnot
          have hAeq : χ A = χ C + χ D - χ B := eq_sub_of_add_eq hsum
          rw [hAeq]
          exact Submodule.sub_mem _ (Submodule.add_mem _ hCsp hDsp) hBspan
        · have hDbad : D ∈ bad := Finset.mem_filter.mpr ⟨hDT, hDsp⟩
          have hlt := crossCount_lt_of_uncross hLlam hBL hAB D hDmem
          exact not_lt_of_ge (hAmin D hDbad) hlt
      · have hCbad : C ∈ bad := Finset.mem_filter.mpr ⟨hCT, hCsp⟩
        have hlt := crossCount_lt_of_uncross hLlam hBL hAB C hCmem
        exact not_lt_of_ge (hAmin C hCbad) hlt
    rcases huncross A hAT B hBT hAB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hcheck (A ∩ B) (A ∪ B) h1 h2 h3 (by simp) (by simp)
    · exact hcheck (A \ B) (B \ A) h1 h2 h3 (by simp) (by simp)
  · -- `A` crosses nothing in `L`, so `insert A L` is valid and strictly larger!
    rw [Finset.not_nonempty_iff_eq_empty] at hcross
    have hAL : A ∉ L := fun h => hAnot (Submodule.subset_span ⟨A, h, rfl⟩)
    have hlam' : IsLaminar (insert A L) := by
      intro X hX Y hY
      rcases Finset.mem_insert.mp hX with hXA | hXL <;>
        rcases Finset.mem_insert.mp hY with hYA | hYL
      · subst hXA; subst hYA; intro h; simp [SetsCross] at h
      · subst hXA
        intro h; have : Y ∈ L.filter (fun Z => SetsCross X Z) := Finset.mem_filter.mpr ⟨hYL, h⟩
        rw [hcross] at this; exact Finset.notMem_empty Y this
      · subst hYA
        intro h
        have hsym : SetsCross Y X := ⟨by rw [Finset.inter_comm]; exact h.1, h.2.2, h.2.1⟩
        have : X ∈ L.filter (fun Z => SetsCross Y Z) := Finset.mem_filter.mpr ⟨hXL, hsym⟩
        rw [hcross] at this; exact Finset.notMem_empty X this
      · exact hLlam X hXL Y hYL
    have hli' : LinearIndependent ℝ (fun S : ↥(insert A L) => χ S.1) := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      let A' : ↥(insert A L) := ⟨A, Finset.mem_insert_self A L⟩
      let emb : ↥L ↪ ↥(insert A L) :=
        ⟨fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
          fun x y h => Subtype.ext (Subtype.mk.inj h)⟩
      let s0 : Finset ↥L := s.preimage emb emb.injective.injOn
      have hdecomp : ∑ x ∈ s, g x • χ x.1 =
          (if A' ∈ s then g A' else 0) • χ A + ∑ y ∈ s0, g (emb y) • χ y.1 := by
        have hsub : s.erase A' = s0.map emb := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_map, s0, Finset.mem_preimage]
          constructor
          · rintro ⟨hne, hxs⟩
            have hxL : x.1 ∈ L := by
              rcases Finset.mem_insert.mp x.2 with h1 | h2
              · exfalso; exact hne (Subtype.ext h1)
              · exact h2
            exact ⟨⟨x.1, hxL⟩, hxs, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            refine ⟨fun h => ?_, hy⟩
            have h1 : y.1 = A := congrArg Subtype.val h
            exact hAL (h1 ▸ y.2)
        have hrest : ∑ x ∈ s.erase A', g x • χ x.1 = ∑ y ∈ s0, g (emb y) • χ y.1 := by
          rw [hsub, Finset.sum_map]; rfl
        by_cases hA's : A' ∈ s
        · rw [if_pos hA's, ← Finset.add_sum_erase _ _ hA's, hrest]
        · rw [if_neg hA's, zero_smul, zero_add, ← Finset.erase_eq_of_notMem hA's, hrest]
      rw [hdecomp] at hsum
      have hc0 : (if A' ∈ s then g A' else 0) = 0 := by
        by_contra hc
        have hAeq : χ A = (-(if A' ∈ s then g A' else 0)⁻¹) • ∑ y ∈ s0, g (emb y) • χ y.1 := by
          have h1 : (if A' ∈ s then g A' else 0) • χ A = -(∑ y ∈ s0, g (emb y) • χ y.1) :=
            eq_neg_of_add_eq_zero_left hsum
          have h2 := congrArg ((if A' ∈ s then g A' else 0)⁻¹ • ·) h1
          simp only [inv_smul_smul₀ hc, smul_neg] at h2
          rwa [← neg_smul] at h2
        apply hAnot
        rw [hAeq]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun y _ => ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y.1, y.2, rfl⟩)
      rw [hc0, zero_smul, zero_add] at hsum
      have hall0 := linearIndependent_iff'.mp hLli s0 (fun y => g (emb y)) hsum
      by_cases hiA : i = A'
      · subst hiA; simp [hi] at hc0; exact hc0
      · have hiL : i.1 ∈ L := by
          rcases Finset.mem_insert.mp i.2 with h1 | h2
          · exfalso; exact hiA (Subtype.ext h1)
          · exact h2
        exact hall0 ⟨i.1, hiL⟩ (Finset.mem_preimage.mpr hi)
    have hins : insert A L ∈ valid :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hAT hLT), hlam', hli'⟩
    have hle := hLmax (insert A L) hins
    rw [Finset.card_insert_of_notMem hAL] at hle
    omega

end LaminarUncrossing

/-! ### Part 4: Subcubic Terminal-Cut Laminar Rounding (Lemma 4.1) -/

section SubcubicTerminalCutRounding

section LaminarForestDefs

variable {W : Type*} [DecidableEq W]

/-- Inclusion-maximal proper subsets of `X` in a laminar family `F`. -/
def laminarChildren (F : Finset (Finset W)) (X : Finset W) : Finset (Finset W) :=
  F.filter (fun Y => Y ⊂ X ∧ ∀ Z ∈ F, Y ⊂ Z → ¬ Z ⊂ X)

lemma mem_laminarChildren {F : Finset (Finset W)} {X Y : Finset W} :
    Y ∈ laminarChildren F X ↔ Y ∈ F ∧ Y ⊂ X ∧ ∀ Z ∈ F, Y ⊂ Z → ¬ Z ⊂ X :=
  Finset.mem_filter

/-- Subtree of `F` rooted at `X`: all members `Y ∈ F` contained in `X`. -/
def laminarSub (F : Finset (Finset W)) (X : Finset W) : Finset (Finset W) :=
  F.filter (fun Y => Y ⊆ X)

/-- Inclusion-maximal members (roots) of a laminar family `F`. -/
def laminarRoots (F : Finset (Finset W)) : Finset (Finset W) :=
  F.filter (fun X => ∀ Z ∈ F, ¬ X ⊂ Z)

lemma mem_laminarRoots {F : Finset (Finset W)} {X : Finset W} :
    X ∈ laminarRoots F ↔ X ∈ F ∧ ∀ Z ∈ F, ¬ X ⊂ Z :=
  Finset.mem_filter

/-- Any proper subset `Z ∈ F` of `X` lies inside some child of `X`. -/
lemma exists_child_superset {F : Finset (Finset W)} {X Z : Finset W}
    (hZF : Z ∈ F) (hZX : Z ⊂ X) :
    ∃ Y ∈ laminarChildren F X, Z ⊆ Y := by
  let cands : Finset (Finset W) := F.filter (fun Y => Z ⊆ Y ∧ Y ⊂ X)
  have hne : cands.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hZF, Finset.Subset.refl _, hZX⟩⟩
  obtain ⟨Y, hYc, hYmax⟩ := cands.exists_max_image Finset.card hne
  obtain ⟨hYF, hZY, hYX⟩ := Finset.mem_filter.mp hYc
  refine ⟨Y, Finset.mem_filter.mpr ⟨hYF, hYX, fun U hUF hYU hUX => ?_⟩, hZY⟩
  have hUc : U ∈ cands := Finset.mem_filter.mpr ⟨hUF, hZY.trans hYU.subset, hUX⟩
  have hle := hYmax U hUc
  have hlt := Finset.card_lt_card hYU
  omega

/-- Every member `Z ∈ F` lies inside some root of `F`. -/
lemma exists_root_superset {F : Finset (Finset W)} {Z : Finset W} (hZF : Z ∈ F) :
    ∃ R ∈ laminarRoots F, Z ⊆ R := by
  let cands : Finset (Finset W) := F.filter (fun R => Z ⊆ R)
  have hne : cands.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hZF, Finset.Subset.refl _⟩⟩
  obtain ⟨R, hRc, hRmax⟩ := cands.exists_max_image Finset.card hne
  obtain ⟨hRF, hZR⟩ := Finset.mem_filter.mp hRc
  refine ⟨R, Finset.mem_filter.mpr ⟨hRF, fun U hUF hRU => ?_⟩, hZR⟩
  have hUc : U ∈ cands := Finset.mem_filter.mpr ⟨hUF, hZR.trans hRU.subset⟩
  have hle := hRmax U hUc
  have hlt := Finset.card_lt_card hRU
  omega

/-- Distinct children of `X` in a laminar family of nonempty sets have disjoint subtrees. -/
lemma laminarChildren_sub_disjoint {F : Finset (Finset W)} (hF : IsLaminar F)
    (hFne : ∀ Z ∈ F, Z.Nonempty)
    {X Y1 Y2 : Finset W} (h1 : Y1 ∈ laminarChildren F X) (h2 : Y2 ∈ laminarChildren F X)
    (hne : Y1 ≠ Y2) :
    Disjoint (laminarSub F Y1) (laminarSub F Y2) := by
  obtain ⟨h1F, h1X, h1max⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2F, h2X, h2max⟩ := Finset.mem_filter.mp h2
  rw [Finset.disjoint_left]
  intro Z hZ1 hZ2
  obtain ⟨hZF, hZY1⟩ := Finset.mem_filter.mp hZ1
  obtain ⟨_, hZY2⟩ := Finset.mem_filter.mp hZ2
  have hnc := (not_setsCross_iff Y1 Y2).mp (hF Y1 h1F Y2 h2F)
  rcases hnc with hdisj | hsub12 | hsub21
  · obtain ⟨w, hw⟩ := hFne Z hZF
    exact Finset.disjoint_left.mp hdisj (hZY1 hw) (hZY2 hw)
  · exact h1max Y2 h2F (Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne⟩) h2X
  · exact h2max Y1 h1F (Finset.ssubset_iff_subset_ne.mpr ⟨hsub21, hne.symm⟩) h1X

/-- Distinct roots of a laminar family of nonempty sets have disjoint subtrees. -/
lemma laminarRoots_sub_disjoint {F : Finset (Finset W)} (hF : IsLaminar F)
    (hFne : ∀ Z ∈ F, Z.Nonempty)
    {R1 R2 : Finset W} (h1 : R1 ∈ laminarRoots F) (h2 : R2 ∈ laminarRoots F)
    (hne : R1 ≠ R2) :
    Disjoint (laminarSub F R1) (laminarSub F R2) := by
  obtain ⟨h1F, h1max⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2F, h2max⟩ := Finset.mem_filter.mp h2
  rw [Finset.disjoint_left]
  intro Z hZ1 hZ2
  obtain ⟨hZF, hZR1⟩ := Finset.mem_filter.mp hZ1
  obtain ⟨_, hZR2⟩ := Finset.mem_filter.mp hZ2
  have hnc := (not_setsCross_iff R1 R2).mp (hF R1 h1F R2 h2F)
  rcases hnc with hdisj | hsub12 | hsub21
  · obtain ⟨w, hw⟩ := hFne Z hZF
    exact Finset.disjoint_left.mp hdisj (hZR1 hw) (hZR2 hw)
  · exact h1max R2 h2F (Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne⟩)
  · exact h2max R1 h1F (Finset.ssubset_iff_subset_ne.mpr ⟨hsub21, hne.symm⟩)

/-- Subtree decomposition: `laminarSub F X = insert X (biUnion of child subtrees)`. -/
lemma laminarSub_eq_insert_biUnion {F : Finset (Finset W)} {X : Finset W} (hXF : X ∈ F) :
    laminarSub F X = insert X ((laminarChildren F X).biUnion (laminarSub F)) ∧
    X ∉ (laminarChildren F X).biUnion (laminarSub F) := by
  refine ⟨?_, ?_⟩
  · ext Z
    simp only [laminarSub, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨hZF, hZX⟩
      by_cases hEq : Z = X
      · exact Or.inl hEq
      · right
        obtain ⟨Y, hYch, hZY⟩ := exists_child_superset hZF (Finset.ssubset_iff_subset_ne.mpr ⟨hZX, hEq⟩)
        exact ⟨Y, hYch, hZF, hZY⟩
    · rintro (rfl | ⟨Y, hYch, hZF, hZY⟩)
      · exact ⟨hXF, Finset.Subset.refl _⟩
      · exact ⟨hZF, hZY.trans (Finset.mem_filter.mp hYch).2.1.subset⟩
  · intro hmem
    rcases Finset.mem_biUnion.mp hmem with ⟨Y, hYch, hXY⟩
    have hYX : Y ⊂ X := (Finset.mem_filter.mp hYch).2.1
    have hXY' : X ⊆ Y := (Finset.mem_filter.mp hXY).2
    exact hYX.not_subset hXY'

end LaminarForestDefs

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Edge endpoints `(u, e)` (`e ∈ J`, `u ∈ e`) owned by node `X` in a laminar family `F`:
those with `u ∈ X` and `u ∉ Y` for every child `Y` of `X`. -/
def laminarOwn (F : Finset (Finset W)) (J : Finset (Sym2 W)) (X : Finset W) :
    Finset (W × Sym2 W) :=
  (Finset.univ ×ˢ J).filter (fun p => p.1 ∈ p.2 ∧ p.1 ∈ X ∧ ∀ Y ∈ laminarChildren F X, p.1 ∉ Y)

/-- Distinct members of a laminar family own pairwise disjoint endpoint sets. -/
lemma laminarOwn_disjoint {F : Finset (Finset W)} (hF : IsLaminar F)
    (J : Finset (Sym2 W)) {X1 X2 : Finset W} (h1 : X1 ∈ F) (h2 : X2 ∈ F) (hne : X1 ≠ X2) :
    Disjoint (laminarOwn F J X1) (laminarOwn F J X2) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  obtain ⟨_, _, hu1, hnot1⟩ := Finset.mem_filter.mp hp1
  obtain ⟨_, _, hu2, hnot2⟩ := Finset.mem_filter.mp hp2
  have hnc := (not_setsCross_iff X1 X2).mp (hF X1 h1 X2 h2)
  rcases hnc with hdisj | hsub12 | hsub21
  · exact Finset.disjoint_left.mp hdisj hu1 hu2
  · have hss : X1 ⊂ X2 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne⟩
    obtain ⟨Y, hYch, hX1Y⟩ := exists_child_superset h1 hss
    exact hnot2 Y hYch (hX1Y hu1)
  · have hss : X2 ⊂ X1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub21, hne.symm⟩
    obtain ⟨Y, hYch, hX2Y⟩ := exists_child_superset h2 hss
    exact hnot1 Y hYch (hX2Y hu2)

/-- Each non-diagonal edge in `J` has exactly 2 endpoints, so total endpoints = `2 * J.card`. -/
lemma card_endpoints_eq (J : Finset (Sym2 W)) (hnd : ∀ e ∈ J, ¬ e.IsDiag) :
    ((Finset.univ ×ˢ J).filter (fun p : W × Sym2 W => p.1 ∈ p.2)).card = 2 * J.card := by
  have hprod :
      ((Finset.univ ×ˢ J).filter (fun p : W × Sym2 W => p.1 ∈ p.2)).card =
        ∑ e ∈ J, (Finset.univ.filter (fun u : W => u ∈ e)).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.card_filter]
  rw [hprod]
  have heach : ∀ e ∈ J, (Finset.univ.filter (fun u : W => u ∈ e)).card = 2 := by
    intro e he
    have hndiag := hnd e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff] at hndiag
      have heq : Finset.univ.filter (fun u : W => u ∈ s(a, b)) = {a, b} := by
        ext u
        simp [Sym2.mem_iff]
      rw [heq, Finset.card_pair hndiag]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Laminar token-counting contradiction: if every leaf owns `≥ 4` endpoints and every 1-child
node owns `≥ 2` endpoints, then a nonempty laminar family `F` of size `|J|` cannot exist. -/
lemma laminar_token_contradiction {F : Finset (Finset W)} {J : Finset (Sym2 W)}
    (hF : IsLaminar F) (hFne_fam : F.Nonempty) (hFne : ∀ X ∈ F, X.Nonempty)
    (hcard : F.card = J.card) (hnd : ∀ e ∈ J, ¬ e.IsDiag)
    (hleaf : ∀ X ∈ F, (laminarChildren F X).card = 0 → 4 ≤ (laminarOwn F J X).card)
    (hone : ∀ X ∈ F, (laminarChildren F X).card = 1 → 2 ≤ (laminarOwn F J X).card) :
    False := by
  -- Strong induction on `X.card`: every subtree rooted at `X ∈ F` has `≥ 2 * |sub X| + 2` tokens.
  have hsub_bound : ∀ n : ℕ, ∀ X ∈ F, X.card ≤ n →
      2 * (laminarSub F X).card + 2 ≤ ∑ Y ∈ laminarSub F X, (laminarOwn F J Y).card := by
    intro n
    induction n with
    | zero =>
      intro X hXF hle
      have hpos : 0 < X.card := Finset.card_pos.mpr (hFne X hXF)
      omega
    | succ k ih =>
      intro X hXF hle
      obtain ⟨hdecomp, hXnot⟩ := laminarSub_eq_insert_biUnion hXF
      have hdisj : Set.PairwiseDisjoint (laminarChildren F X : Set (Finset W)) (laminarSub F) :=
        fun Y1 h1 Y2 h2 hne => laminarChildren_sub_disjoint hF hFne h1 h2 hne
      have hcard_sub : (laminarSub F X).card =
          1 + ∑ Y ∈ laminarChildren F X, (laminarSub F Y).card := by
        rw [hdecomp, Finset.card_insert_of_notMem hXnot, Finset.card_biUnion hdisj]
        omega
      have hsum_sub : ∑ Z ∈ laminarSub F X, (laminarOwn F J Z).card =
          (laminarOwn F J X).card +
            ∑ Y ∈ laminarChildren F X, ∑ Z ∈ laminarSub F Y, (laminarOwn F J Z).card := by
        rw [hdecomp, Finset.sum_insert hXnot, Finset.sum_biUnion hdisj]
      have hch_ih : ∑ Y ∈ laminarChildren F X, (2 * (laminarSub F Y).card + 2) ≤
          ∑ Y ∈ laminarChildren F X, ∑ Z ∈ laminarSub F Y, (laminarOwn F J Z).card := by
        refine Finset.sum_le_sum fun Y hY => ?_
        obtain ⟨hYF, hYX, _⟩ := mem_laminarChildren.mp hY
        have hlt : Y.card < X.card := Finset.card_lt_card hYX
        exact ih Y hYF (by omega)
      have hsum_split : ∑ Y ∈ laminarChildren F X, (2 * (laminarSub F Y).card + 2) =
          2 * (∑ Y ∈ laminarChildren F X, (laminarSub F Y).card) +
            2 * (laminarChildren F X).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm 2]
        ring
      have hfour : 4 ≤ (laminarOwn F J X).card + 2 * (laminarChildren F X).card := by
        by_cases h0 : (laminarChildren F X).card = 0
        · have := hleaf X hXF h0; omega
        · by_cases h1 : (laminarChildren F X).card = 1
          · have := hone X hXF h1; omega
          · omega
      rw [hcard_sub, hsum_sub]
      omega
  -- Sum over roots of `F`.
  have hroots_disj : Set.PairwiseDisjoint (laminarRoots F : Set (Finset W)) (laminarSub F) :=
    fun R1 h1 R2 h2 hne => laminarRoots_sub_disjoint hF hFne h1 h2 hne
  have hF_eq : F = (laminarRoots F).biUnion (laminarSub F) := by
    ext Z
    simp only [Finset.mem_biUnion, laminarSub, Finset.mem_filter]
    constructor
    · intro hZF
      obtain ⟨R, hR, hZR⟩ := exists_root_superset hZF
      exact ⟨R, hR, hZF, hZR⟩
    · rintro ⟨_, _, hZF, _⟩
      exact hZF
  have hroots_ne : (laminarRoots F).Nonempty := by
    obtain ⟨Z0, hZ0⟩ := hFne_fam
    obtain ⟨R, hR, _⟩ := exists_root_superset hZ0
    exact ⟨R, hR⟩
  have hlb : 2 * F.card + 2 * (laminarRoots F).card ≤ ∑ X ∈ F, (laminarOwn F J X).card := by
    have hcardF : F.card = ∑ R ∈ laminarRoots F, (laminarSub F R).card := by
      conv_lhs => rw [hF_eq]
      exact Finset.card_biUnion hroots_disj
    have hsumF : ∑ X ∈ F, (laminarOwn F J X).card =
        ∑ R ∈ laminarRoots F, ∑ Y ∈ laminarSub F R, (laminarOwn F J Y).card := by
      nth_rw 1 [hF_eq]
      exact Finset.sum_biUnion hroots_disj
    rw [hcardF, hsumF]
    have h1 : ∑ R ∈ laminarRoots F, (2 * (laminarSub F R).card + 2) ≤
        ∑ R ∈ laminarRoots F, ∑ Y ∈ laminarSub F R, (laminarOwn F J Y).card :=
      Finset.sum_le_sum fun R hR =>
        hsub_bound R.card R (mem_laminarRoots.mp hR).1 le_rfl
    have h2 : ∑ R ∈ laminarRoots F, (2 * (laminarSub F R).card + 2) =
        2 * (∑ R ∈ laminarRoots F, (laminarSub F R).card) + 2 * (laminarRoots F).card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm 2]
      ring
    omega
  -- Upper bound total owned tokens by `2 * J.card`.
  have hown_disj : Set.PairwiseDisjoint (F : Set (Finset W)) (laminarOwn F J) :=
    fun X1 h1 X2 h2 hne => laminarOwn_disjoint hF J h1 h2 hne
  have hub : ∑ X ∈ F, (laminarOwn F J X).card ≤ 2 * J.card := by
    rw [← Finset.card_biUnion hown_disj, ← card_endpoints_eq J hnd]
    refine Finset.card_le_card ?_
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨X, _, hpX⟩
    obtain ⟨hp_prod, hp_mem, _, _⟩ := Finset.mem_filter.mp hpX
    exact Finset.mem_filter.mpr ⟨hp_prod, hp_mem⟩
  have hrpos : 1 ≤ (laminarRoots F).card := Finset.card_pos.mpr hroots_ne
  omega

/-- **Lemma 4.1 (Subcubic Terminal-Cut Laminar Rounding).**
Given a finite simple graph `Gplus` with terminal set `Z` (`|Z| ≥ 2`), `R ≥ 1`, and fractional edge
weights `x : Sym2 W → ℝ` supported on `Gplus.edgeFinset` satisfying `0 ≤ x e ≤ 1`,
`x(δ(S)) ≥ R` on every `Z`-separating cut `S`, and `x(δ(u)) ≤ 1/3` on every nonterminal `u ∉ Z`,
there exists a spanning subgraph `F ≤ Gplus` with `|δ_F(S)| ≥ R` on every `Z`-separating cut `S`
and `F.degree u ≤ 3` for every nonterminal `u ∉ Z`. -/
theorem subcubic_terminal_cut_rounding
    (Gplus : SimpleGraph W) (Z : Finset W) (hZ : 2 ≤ Z.card)
    (R : ℕ) (hR : 1 ≤ R)
    (x : Sym2 W → ℝ)
    (hx_bounds : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hx_supp : ∀ e, e ∉ (letI := Classical.decRel Gplus.Adj; Gplus.edgeFinset) → x e = 0)
    (hx_cut : ∀ S : Finset W, IsZSeparating Z S → (R : ℝ) ≤ ∑ e ∈ cutEdges Gplus S, x e)
    (hx_deg : ∀ u : W, u ∉ Z → ∑ e ∈ incidentEdges Gplus u, x e ≤ 1 / 3) :
    ∃ F : SimpleGraph W,
      F ≤ Gplus ∧
      (∀ S : Finset W, IsZSeparating Z S → R ≤ (cutEdges F S).card) ∧
      (∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3) := by
  classical
  have _ := hx_supp
  have _ := hR
  -- Pick a root terminal `z0 ∈ Z`.
  have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z0, hz0⟩ := hZne
  let E0 : Finset (Sym2 W) := Gplus.edgeFinset
  have hE0_nd : ∀ e ∈ E0, ¬ e.IsDiag := fun e he =>
    Gplus.not_isDiag_of_mem_edgeSet (Gplus.mem_edgeFinset.mp he)
  -- Helper: build `F ≤ Gplus` from `Ffix ⊆ E0` when `J = ∅`.
  have hbase : ∀ (Ffix : Finset (Sym2 W)) (Uact : Finset W),
      Ffix ⊆ E0 →
      (∀ u ∈ Uact, ∀ e ∈ Ffix, u ∉ e) →
      (∀ u : W, u ∉ Z → u ∉ Uact → (Ffix.filter (fun e => u ∈ e)).card ≤ 3) →
      (∀ S : Finset W, IsZSeparating Z S → R ≤ (Ffix.filter (crosses S)).card) →
      ∃ F : SimpleGraph W,
        F ≤ Gplus ∧
        (∀ S : Finset W, IsZSeparating Z S → R ≤ (cutEdges F S).card) ∧
        (∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3) := by
    intro Ffix Uact hFsub hUfix hUinact hcutF
    let F : SimpleGraph W := SimpleGraph.fromEdgeSet (Ffix : Set (Sym2 W))
    have hFedgeSet : ∀ e : Sym2 W, e ∈ F.edgeSet ↔ e ∈ Ffix := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [F, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
        refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
        have hnd := hE0_nd s(a, b) (hFsub h)
        rwa [Sym2.mk_isDiag_iff] at hnd
    refine ⟨F, ?_, ?_, ?_⟩
    · intro a b hab
      have hmem : s(a, b) ∈ Ffix := (hFedgeSet s(a, b)).mp hab
      exact Gplus.mem_edgeFinset.mp (hFsub hmem)
    · intro S hS
      have hcut_eq : cutEdges F S = Ffix.filter (crosses S) := by
        ext e
        simp only [cutEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, hFedgeSet]
      rw [hcut_eq]
      exact hcutF S hS
    · intro u hu
      let _ := Classical.decRel F.Adj
      rw [← card_incidentEdges_eq_degree F u]
      have hinc_eq : incidentEdges F u = Ffix.filter (fun e => u ∈ e) := by
        ext e
        simp only [incidentEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, hFedgeSet]
      rw [hinc_eq]
      by_cases huU : u ∈ Uact
      · have hem : Ffix.filter (fun e => u ∈ e) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun e he => hUfix u huU e he
        rw [hem, Finset.card_empty]; omega
      · exact hUinact u hu huU
  -- Strong induction on `n = 2 * J.card + Uact.card`.
  have hmain : ∀ (n : ℕ) (Ffix J : Finset (Sym2 W)) (Uact : Finset W),
      2 * J.card + Uact.card ≤ n →
      Ffix ⊆ E0 →
      J ⊆ E0 →
      Disjoint Ffix J →
      Uact ⊆ Zᶜ →
      (∀ u ∈ Uact, ∀ e ∈ Ffix, u ∉ e) →
      (∀ u : W, u ∉ Z → u ∉ Uact → ((Ffix ∪ J).filter (fun e => u ∈ e)).card ≤ 3) →
      (∃ y : ↥J → ℝ,
        (∀ e : ↥J, 0 ≤ y e ∧ y e ≤ 1) ∧
        (∀ S : Finset W, IsZSeparating Z S →
          (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ) ≤
            ∑ e : ↥J, if crosses S e.1 then y e else 0) ∧
        (∀ u ∈ Uact, ∑ e : ↥J, (if u ∈ e.1 then y e else 0) ≤ 1 / 3)) →
      ∃ F : SimpleGraph W,
        F ≤ Gplus ∧
        (∀ S : Finset W, IsZSeparating Z S → R ≤ (cutEdges F S).card) ∧
        (∀ u : W, u ∉ Z → (letI := Classical.decRel F.Adj; F.degree u) ≤ 3) := by
    intro n
    induction n with
    | zero =>
      intro Ffix J Uact hn hFsub _ _ _ hUfix hUinact ⟨y, _, hycut, _⟩
      have hJempty : J = ∅ := Finset.card_eq_zero.mp (by omega)
      refine hbase Ffix Uact hFsub hUfix (fun u hu huU => ?_) (fun S hS => ?_)
      · have h3 := hUinact u hu huU
        rwa [hJempty, Finset.union_empty] at h3
      · have h1 := hycut S hS
        have hsum0 : (∑ e : ↥J, if crosses S e.1 then y e else 0) = 0 := by
          subst hJempty; simp
        rw [hsum0] at h1
        have hle : (R : ℝ) ≤ ((Ffix.filter (crosses S)).card : ℝ) := by linarith
        exact_mod_cast hle
    | succ m ih =>
      intro Ffix J Uact hn hFsub hJsub hFJdisj hUsub hUfix hUinact hfeas
      -- Base case: `J = ∅` finishes immediately regardless of `Uact`.
      by_cases hJemp : J = ∅
      · rcases hfeas with ⟨y, _, hycut, _⟩
        refine hbase Ffix Uact hFsub hUfix (fun u hu huU => ?_) (fun S hS => ?_)
        · have h3 := hUinact u hu huU
          rwa [hJemp, Finset.union_empty] at h3
        · have h1 := hycut S hS
          have hsum0 : (∑ e : ↥J, if crosses S e.1 then y e else 0) = 0 := by
            subst hJemp; simp
          rw [hsum0] at h1
          have hle : (R : ℝ) ≤ ((Ffix.filter (crosses S)).card : ℝ) := by linarith
          exact_mod_cast hle
      have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
      -- Define the residual polytope `P ⊆ (↥J → ℝ)`.
      let P : Set (↥J → ℝ) := {y : ↥J → ℝ |
        (∀ e : ↥J, 0 ≤ y e ∧ y e ≤ 1) ∧
        (∀ S : Finset W, IsZSeparating Z S →
          (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ) ≤
            ∑ e : ↥J, if crosses S e.1 then y e else 0) ∧
        (∀ u ∈ Uact, ∑ e : ↥J, (if u ∈ e.1 then y e else 0) ≤ 1 / 3)}
      have hPne : P.Nonempty := hfeas
      have hPsub : P ⊆ Set.pi Set.univ (fun _ : ↥J => Set.Icc (0 : ℝ) 1) := by
        intro y hy e _
        exact hy.1 e
      have hPclosed : IsClosed P := by
        have h1 : IsClosed {y : ↥J → ℝ | ∀ e : ↥J, 0 ≤ y e ∧ y e ≤ 1} := by
          have : {y : ↥J → ℝ | ∀ e : ↥J, 0 ≤ y e ∧ y e ≤ 1} =
              ⋂ e : ↥J, ({y : ↥J → ℝ | 0 ≤ y e} ∩ {y : ↥J → ℝ | y e ≤ 1}) := by
            ext y; simp
          rw [this]
          exact isClosed_iInter fun e =>
            (isClosed_le continuous_const (continuous_apply e)).inter
              (isClosed_le (continuous_apply e) continuous_const)
        have h2 : IsClosed {y : ↥J → ℝ | ∀ S : Finset W, IsZSeparating Z S →
            (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ) ≤
              ∑ e : ↥J, if crosses S e.1 then y e else 0} := by
          have : {y : ↥J → ℝ | ∀ S : Finset W, IsZSeparating Z S →
              (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ) ≤
                ∑ e : ↥J, if crosses S e.1 then y e else 0} =
              ⋂ (S : Finset W) (_ : IsZSeparating Z S),
                {y : ↥J → ℝ | (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ) ≤
                  ∑ e : ↥J, if crosses S e.1 then y e else 0} := by
            ext y; simp
          rw [this]
          refine isClosed_iInter fun S => isClosed_iInter fun _ => ?_
          refine isClosed_le continuous_const (continuous_finsetSum _ fun e _ => ?_)
          by_cases hcr : crosses S e.1 <;> simp [hcr, continuous_apply, continuous_const]
        have h3 : IsClosed {y : ↥J → ℝ | ∀ u ∈ Uact,
            ∑ e : ↥J, (if u ∈ e.1 then y e else 0) ≤ 1 / 3} := by
          have : {y : ↥J → ℝ | ∀ u ∈ Uact,
              ∑ e : ↥J, (if u ∈ e.1 then y e else 0) ≤ 1 / 3} =
              ⋂ (u : W) (_ : u ∈ Uact),
                {y : ↥J → ℝ | ∑ e : ↥J, (if u ∈ e.1 then y e else 0) ≤ 1 / 3} := by
            ext y; simp
          rw [this]
          refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
          refine isClosed_le (continuous_finsetSum _ fun e _ => ?_) continuous_const
          by_cases hmem : u ∈ e.1 <;> simp [hmem, continuous_apply, continuous_const]
        exact h1.inter (h2.inter h3)
      have hPcomp : IsCompact P :=
        (isCompact_univ_pi fun _ : ↥J => isCompact_Icc).of_isClosed_subset hPclosed hPsub
      obtain ⟨y, hyP, hyext⟩ := exists_extreme_point_of_compact hPcomp hPne
      -- Rule (a): if some `e ∈ J` has `y e = 0`, drop `e` from `J`.
      by_cases hRuleA : ∃ e : ↥J, y e = 0
      · obtain ⟨⟨e0, he0J⟩, hy0⟩ := hRuleA
        let J' : Finset (Sym2 W) := J.erase e0
        have hJ'card : J'.card + 1 = J.card := Finset.card_erase_add_one he0J
        refine ih Ffix J' Uact (by omega) hFsub (Finset.erase_subset e0 J |>.trans hJsub)
          (hFJdisj.mono_right (Finset.erase_subset e0 J)) hUsub hUfix ?_ ?_
        · intro u huZ huU
          calc ((Ffix ∪ J').filter (fun e => u ∈ e)).card
              ≤ ((Ffix ∪ J).filter (fun e => u ∈ e)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _
                  (Finset.union_subset_union_right (Finset.erase_subset e0 J)))
            _ ≤ 3 := hUinact u huZ huU
        · refine ⟨fun e => y ⟨e.1, Finset.mem_of_mem_erase e.2⟩,
            fun e => hyP.1 ⟨e.1, Finset.mem_of_mem_erase e.2⟩, fun S hS => ?_, fun u hu => ?_⟩
          · have hsum_eq : ∑ e : ↥J', (if crosses S e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                ∑ e : ↥J, (if crosses S e.1 then y e else 0) := by
              have hA : ∑ e : ↥J', (if crosses S e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                  ∑ e ∈ J', if he : e ∈ J then (if crosses S e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J')]
                refine Finset.sum_congr rfl fun e _ => by
                  simp [Finset.mem_of_mem_erase e.2]
              have hB : ∑ e : ↥J, (if crosses S e.1 then y e else 0) =
                  ∑ e ∈ J, if he : e ∈ J then (if crosses S e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J)]
                refine Finset.sum_congr rfl fun e _ => by simp [e.2]
              rw [hA, hB, ← Finset.add_sum_erase _ _ he0J]
              simp [J', he0J, hy0]
            rw [hsum_eq]
            exact hyP.2.1 S hS
          · have hsum_eq : ∑ e : ↥J', (if u ∈ e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                ∑ e : ↥J, (if u ∈ e.1 then y e else 0) := by
              have hA : ∑ e : ↥J', (if u ∈ e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                  ∑ e ∈ J', if he : e ∈ J then (if u ∈ e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J')]
                refine Finset.sum_congr rfl fun e _ => by
                  simp [Finset.mem_of_mem_erase e.2]
              have hB : ∑ e : ↥J, (if u ∈ e.1 then y e else 0) =
                  ∑ e ∈ J, if he : e ∈ J then (if u ∈ e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J)]
                refine Finset.sum_congr rfl fun e _ => by simp [e.2]
              rw [hA, hB, ← Finset.add_sum_erase _ _ he0J]
              simp [J', he0J, hy0]
            rw [hsum_eq]
            exact hyP.2.2 u hu
      -- Rule (b): if some `u ∈ Uact` has `deg_J(u) ≤ 3`, drop `u` from `Uact`.
      by_cases hRuleB : ∃ u ∈ Uact, (J.filter (fun e => u ∈ e)).card ≤ 3
      · obtain ⟨u0, hu0U, hdeg3⟩ := hRuleB
        let Uact' : Finset W := Uact.erase u0
        have hU'card : Uact'.card + 1 = Uact.card := Finset.card_erase_add_one hu0U
        refine ih Ffix J Uact' (by omega) hFsub hJsub hFJdisj
          ((Finset.erase_subset u0 Uact).trans hUsub)
          (fun u hu => hUfix u (Finset.mem_of_mem_erase hu)) ?_ ?_
        · intro u huZ huU'
          by_cases hu0 : u = u0
          · subst hu0
            have hfilter_eq : (Ffix ∪ J).filter (fun e => u ∈ e) = J.filter (fun e => u ∈ e) := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hF | hJ, hmem⟩
                · exact absurd hmem (hUfix u hu0U e hF)
                · exact ⟨hJ, hmem⟩
              · rintro ⟨hJ, hmem⟩
                exact ⟨Or.inr hJ, hmem⟩
            rw [hfilter_eq]
            exact hdeg3
          · have huU : u ∉ Uact := fun h => huU' (Finset.mem_erase.mpr ⟨hu0, h⟩)
            exact hUinact u huZ huU
        · exact ⟨y, hyP.1, hyP.2.1, fun u hu => hyP.2.2 u (Finset.mem_of_mem_erase hu)⟩
      -- From ¬ Rule (a) and ¬ Rule (b): `0 < y e` for all `e` and `4 ≤ deg_J(u)` for all `u ∈ Uact`.
      have hy_pos : ∀ e : ↥J, 0 < y e := fun e =>
        lt_of_le_of_ne (hyP.1 e).1 (Ne.symm fun h => hRuleA ⟨e, h⟩)
      have hdeg4 : ∀ u ∈ Uact, 4 ≤ (J.filter (fun e => u ∈ e)).card := by
        intro u hu
        by_contra hlt
        exact hRuleB ⟨u, hu, by omega⟩
      -- Rule (c): if some `e ∈ J` has `1/3 ≤ y e`, move `e` into `Ffix`.
      by_cases hRuleC : ∃ e : ↥J, 1 / 3 ≤ y e
      · obtain ⟨⟨e0, he0J⟩, hyge⟩ := hRuleC
        -- Neither endpoint of `e0` lies in `Uact`.
        have he0_notU : ∀ u ∈ Uact, u ∉ e0 := by
          intro u huU hu_mem
          have h4 := hdeg4 u huU
          have hne_other : ((J.filter (fun e => u ∈ e)).erase e0).Nonempty := by
            apply Finset.card_pos.mp
            have he0_in : e0 ∈ J.filter (fun e => u ∈ e) := Finset.mem_filter.mpr ⟨he0J, hu_mem⟩
            have := Finset.card_erase_add_one he0_in
            omega
          obtain ⟨e1, he1⟩ := hne_other
          obtain ⟨he1_ne, he1_flt⟩ := Finset.mem_erase.mp he1
          obtain ⟨he1J, hu_e1⟩ := Finset.mem_filter.mp he1_flt
          have hsum_ge : y ⟨e0, he0J⟩ + y ⟨e1, he1J⟩ ≤ ∑ e : ↥J, (if u ∈ e.1 then y e else 0) := by
            have hne_sub : (⟨e0, he0J⟩ : ↥J) ≠ ⟨e1, he1J⟩ :=
              fun h => he1_ne (congrArg Subtype.val h).symm
            calc y ⟨e0, he0J⟩ + y ⟨e1, he1J⟩
                = ∑ e ∈ ({⟨e0, he0J⟩, ⟨e1, he1J⟩} : Finset ↥J),
                    (if u ∈ e.1 then y e else 0) := by
                  rw [Finset.sum_pair hne_sub, if_pos hu_mem, if_pos hu_e1]
              _ ≤ ∑ e : ↥J, (if u ∈ e.1 then y e else 0) :=
                  Finset.sum_le_univ_sum_of_nonneg fun e => by
                    split_ifs
                    · exact (hyP.1 e).1
                    · exact le_refl 0
          have hdeg_le := hyP.2.2 u huU
          have hy1_pos := hy_pos ⟨e1, he1J⟩
          linarith
        let Ffix' : Finset (Sym2 W) := insert e0 Ffix
        let J' : Finset (Sym2 W) := J.erase e0
        have hJ'card : J'.card + 1 = J.card := Finset.card_erase_add_one he0J
        have he0_notF : e0 ∉ Ffix := Finset.disjoint_right.mp hFJdisj he0J
        have hunion_eq : Ffix' ∪ J' = Ffix ∪ J := by
          ext e
          simp only [Ffix', J', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases h : e = e0
          · subst h; simp [he0J]
          · simp [h]
        refine ih Ffix' J' Uact (by omega)
          (Finset.insert_subset (hJsub he0J) hFsub)
          ((Finset.erase_subset e0 J).trans hJsub)
          (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase e0 J,
            hFJdisj.mono_right (Finset.erase_subset e0 J)⟩)
          hUsub ?_ ?_ ?_
        · intro u huU e heF'
          rcases Finset.mem_insert.mp heF' with rfl | heF
          · exact he0_notU u huU
          · exact hUfix u huU e heF
        · intro u huZ huU
          rw [hunion_eq]
          exact hUinact u huZ huU
        · refine ⟨fun e => y ⟨e.1, Finset.mem_of_mem_erase e.2⟩,
            fun e => hyP.1 ⟨e.1, Finset.mem_of_mem_erase e.2⟩, fun S hS => ?_, fun u hu => ?_⟩
          · have hsplit : ∑ e : ↥J, (if crosses S e.1 then y e else 0) =
                (if crosses S e0 then y ⟨e0, he0J⟩ else 0) +
                ∑ e : ↥J', (if crosses S e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) := by
              have hA : ∑ e : ↥J', (if crosses S e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                  ∑ e ∈ J', if he : e ∈ J then (if crosses S e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J')]
                refine Finset.sum_congr rfl fun e _ => by simp [Finset.mem_of_mem_erase e.2]
              have hB : ∑ e : ↥J, (if crosses S e.1 then y e else 0) =
                  ∑ e ∈ J, if he : e ∈ J then (if crosses S e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J)]
                refine Finset.sum_congr rfl fun e _ => by simp [e.2]
              rw [hA, hB, ← Finset.add_sum_erase _ _ he0J]
              simp [J', he0J]
            have hcut := hyP.2.1 S hS
            rw [hsplit] at hcut
            by_cases hcr : crosses S e0
            · have hcardF : (Ffix'.filter (crosses S)).card = (Ffix.filter (crosses S)).card + 1 := by
                have hfeq : Ffix'.filter (crosses S) = insert e0 (Ffix.filter (crosses S)) := by
                  ext e
                  simp only [Ffix', Finset.mem_filter, Finset.mem_insert]
                  constructor
                  · rintro ⟨rfl | hF, hc⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hF, hc⟩
                  · rintro (rfl | ⟨hF, hc⟩)
                    · exact ⟨Or.inl rfl, hcr⟩
                    · exact ⟨Or.inr hF, hc⟩
                rw [hfeq, Finset.card_insert_of_notMem (fun h => he0_notF (Finset.mem_filter.mp h).1)]
              rw [hcardF, Nat.cast_add, Nat.cast_one]
              rw [if_pos hcr] at hcut
              have hle1 := (hyP.1 ⟨e0, he0J⟩).2
              linarith
            · have hcardF : (Ffix'.filter (crosses S)).card = (Ffix.filter (crosses S)).card := by
                congr 1
                ext e
                simp only [Ffix', Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hF, hc⟩
                  · exact absurd hc hcr
                  · exact ⟨hF, hc⟩
                · rintro ⟨hF, hc⟩
                  exact ⟨Or.inr hF, hc⟩
              rw [hcardF]
              rw [if_neg hcr] at hcut
              linarith
          · have hsplit : ∑ e : ↥J, (if u ∈ e.1 then y e else 0) =
                (if u ∈ e0 then y ⟨e0, he0J⟩ else 0) +
                ∑ e : ↥J', (if u ∈ e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) := by
              have hA : ∑ e : ↥J', (if u ∈ e.1 then y ⟨e.1, Finset.mem_of_mem_erase e.2⟩ else 0) =
                  ∑ e ∈ J', if he : e ∈ J then (if u ∈ e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J')]
                refine Finset.sum_congr rfl fun e _ => by simp [Finset.mem_of_mem_erase e.2]
              have hB : ∑ e : ↥J, (if u ∈ e.1 then y e else 0) =
                  ∑ e ∈ J, if he : e ∈ J then (if u ∈ e then y ⟨e, he⟩ else 0) else 0 := by
                rw [← Finset.sum_attach (s := J)]
                refine Finset.sum_congr rfl fun e _ => by simp [e.2]
              rw [hA, hB, ← Finset.add_sum_erase _ _ he0J]
              simp [J', he0J]
            have hdeg := hyP.2.2 u hu
            rw [hsplit, if_neg (he0_notU u hu), zero_add] at hdeg
            exact hdeg
      -- None of Rules (a), (b), (c) apply: derive a contradiction via uncrossing + token counting!
      exfalso
      have hy_lt : ∀ e : ↥J, y e < 1 / 3 := fun e =>
        lt_of_not_ge fun hge => hRuleC ⟨e, hge⟩
      -- Set up the finite linear system whose solution set is `P`.
      let ι := (↥J ⊕ ↥J) ⊕ ({S : Finset W // IsZSeparating Z S} ⊕ ↥Uact)
      let rowA : ι → (↥J → ℝ) := fun idx e =>
        match idx with
        | Sum.inl (Sum.inl e0) => if e = e0 then -1 else 0
        | Sum.inl (Sum.inr e0) => if e = e0 then 1 else 0
        | Sum.inr (Sum.inl S) => if crosses S.1 e.1 then -1 else 0
        | Sum.inr (Sum.inr u) => if u.1 ∈ e.1 then 1 else 0
      let rhsB : ι → ℝ := fun idx =>
        match idx with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr _) => 1
        | Sum.inr (Sum.inl S) => -((R : ℝ) - ((Ffix.filter (crosses S.1)).card : ℝ))
        | Sum.inr (Sum.inr _) => 1 / 3
      have hfeas_iff : ∀ z : ↥J → ℝ, z ∈ P ↔ ∀ i : ι, ∑ e : ↥J, rowA i e * z e ≤ rhsB i := by
        intro z
        constructor
        · rintro ⟨h1, h2, h3⟩ i
          rcases i with (e0 | e0) | (S | u)
          · simp only [rowA, rhsB, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            linarith [(h1 e0).1]
          · simp only [rowA, rhsB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
            exact (h1 e0).2
          · have hsum : ∑ e : ↥J, (if crosses S.1 e.1 then (-1 : ℝ) else 0) * z e =
                -(∑ e : ↥J, if crosses S.1 e.1 then z e else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            dsimp only [rowA, rhsB]
            rw [hsum]
            linarith [h2 S.1 S.2]
          · have hsum : ∑ e : ↥J, (if u.1 ∈ e.1 then (1 : ℝ) else 0) * z e =
                ∑ e : ↥J, if u.1 ∈ e.1 then z e else 0 :=
              Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            dsimp only [rowA, rhsB]
            rw [hsum]
            exact h3 u.1 u.2
        · intro hi
          refine ⟨fun e0 => ⟨?_, ?_⟩, fun S hS => ?_, fun u hu => ?_⟩
          · have h := hi (Sum.inl (Sum.inl e0))
            simp only [rowA, rhsB, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at h
            linarith
          · have h := hi (Sum.inl (Sum.inr e0))
            simp only [rowA, rhsB, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at h
            exact h
          · have h := hi (Sum.inr (Sum.inl ⟨S, hS⟩))
            have hsum : ∑ e : ↥J, (if crosses S e.1 then (-1 : ℝ) else 0) * z e =
                -(∑ e : ↥J, if crosses S e.1 then z e else 0) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            dsimp only [rowA, rhsB] at h
            rw [hsum] at h
            linarith
          · have h := hi (Sum.inr (Sum.inr ⟨u, hu⟩))
            have hsum : ∑ e : ↥J, (if u ∈ e.1 then (1 : ℝ) else 0) * z e =
                ∑ e : ↥J, if u ∈ e.1 then z e else 0 :=
              Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
            dsimp only [rowA, rhsB] at h
            rw [hsum] at h
            exact h
      have hspan_top : Submodule.span ℝ (rowA '' {i : ι | ∑ e : ↥J, rowA i e * y e = rhsB i}) = ⊤ :=
        tight_rows_span_top rowA rhsB ((hfeas_iff y).mp hyP) (fun d h1 h2 =>
          hyext d ((hfeas_iff (y + d)).mpr h1) ((hfeas_iff (y - d)).mpr h2))
      -- Define the cut indicator vector `χ S` on `↥J → ℝ`.
      let χ : Finset W → (↥J → ℝ) := fun S e => if crosses S e.1 then 1 else 0
      -- Tight cuts not containing `z0`, and tight active nonterminals.
      let Tcuts : Finset (Finset W) := Finset.univ.filter (fun S : Finset W =>
        z0 ∉ S ∧ (S ∩ Z).Nonempty ∧
        ∑ e : ↥J, (if crosses S e.1 then y e else 0) =
          (R : ℝ) - ((Ffix.filter (crosses S)).card : ℝ))
      let Wtight : Finset W := Uact.filter (fun u =>
        ∑ e : ↥J, (if u ∈ e.1 then y e else 0) = 1 / 3)
      -- Show `span(χ '' Tcuts) ⊔ span(χ '' {{u} | u ∈ Wtight}) = ⊤`.
      have hspan_split :
          Submodule.span ℝ (χ '' (Tcuts : Set (Finset W))) ⊔
            Submodule.span ℝ ((fun u : W => χ {u}) '' (Wtight : Set W)) = ⊤ := by
        rw [eq_top_iff, ← hspan_top, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        rcases i with (e0 | e0) | (S | u)
        · -- Lower bound `-y e0 = 0` impossible since `0 < y e0`.
          exfalso
          simp only [Set.mem_ofPred_eq, rowA, rhsB, ite_mul, neg_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
          linarith [hy_pos e0]
        · -- Upper bound `y e0 = 1` impossible since `y e0 < 1/3`.
          exfalso
          simp only [Set.mem_ofPred_eq, rowA, rhsB, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi
          linarith [hy_lt e0]
        · -- Tight `Z`-separating cut `S`: pick whichever of `S` or `Sᶜ` avoids `z0`.
          have hsum : ∑ e : ↥J, (if crosses S.1 e.1 then (-1 : ℝ) else 0) * y e =
              -(∑ e : ↥J, if crosses S.1 e.1 then y e else 0) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          simp only [Set.mem_ofPred_eq, rowA, rhsB] at hi
          rw [hsum] at hi
          have htightS : ∑ e : ↥J, (if crosses S.1 e.1 then y e else 0) =
              (R : ℝ) - ((Ffix.filter (crosses S.1)).card : ℝ) := by linarith
          have hrow_eq : rowA (Sum.inr (Sum.inl S)) = -(χ S.1) := by
            ext e; simp [rowA, χ]; split_ifs <;> norm_num
          rw [hrow_eq]
          refine Submodule.neg_mem _ (Submodule.mem_sup_left ?_)
          by_cases hzS : z0 ∈ S.1
          · have hSc_mem : S.1ᶜ ∈ Tcuts := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hzS], S.2.2, ?_⟩
              have h1 : Ffix.filter (crosses S.1ᶜ) = Ffix.filter (crosses S.1) := by
                ext e; simp [crosses_compl]
              rw [h1]
              simpa [crosses_compl] using htightS
            have hchi_eq : χ S.1 = χ S.1ᶜ := by ext e; simp [χ, crosses_compl]
            rw [hchi_eq]
            exact Submodule.subset_span ⟨S.1ᶜ, hSc_mem, rfl⟩
          · have hS_mem : S.1 ∈ Tcuts :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, S.2.1, htightS⟩
            exact Submodule.subset_span ⟨S.1, hS_mem, rfl⟩
        · -- Tight active nonterminal `u ∈ Uact`.
          have hsum : ∑ e : ↥J, (if u.1 ∈ e.1 then (1 : ℝ) else 0) * y e =
              ∑ e : ↥J, if u.1 ∈ e.1 then y e else 0 :=
            Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
          simp only [Set.mem_ofPred_eq, rowA, rhsB] at hi
          rw [hsum] at hi
          have hu_mem : u.1 ∈ Wtight := Finset.mem_filter.mpr ⟨u.2, hi⟩
          have hrow_eq : rowA (Sum.inr (Sum.inr u)) = χ {u.1} := by
            ext e
            simp only [rowA, χ]
            by_cases hmem : u.1 ∈ e.1
            · rw [if_pos hmem, if_pos ((crosses_singleton (hE0_nd e.1 (hJsub e.2))).mpr hmem)]
            · rw [if_neg hmem, if_neg (fun hc => hmem ((crosses_singleton (hE0_nd e.1 (hJsub e.2))).mp hc))]
          rw [hrow_eq]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨u.1, hu_mem, rfl⟩)
      -- Verify linear uncrossing on `Tcuts` using combined weight `w` on `Ffix ∪ J`.
      let w : Sym2 W → ℝ := fun e =>
        if e ∈ Ffix then 1 else if he : e ∈ J then y ⟨e, he⟩ else 0
      have hw_nonneg : ∀ e : Sym2 W, 0 ≤ w e := by
        intro e; dsimp only [w]; split_ifs with h1 h2
        · norm_num
        · exact (hyP.1 ⟨e, h2⟩).1
        · exact le_refl 0
      have hw_sum : ∀ S : Finset W,
          ∑ e ∈ Ffix ∪ J, (if crosses S e then (1 : ℝ) else 0) * w e =
            ((Ffix.filter (crosses S)).card : ℝ) + ∑ e : ↥J, if crosses S e.1 then y e else 0 := by
        intro S
        rw [Finset.sum_union hFJdisj]
        congr 1
        · rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun e he => ?_
          simp only [w, he, ↓reduceIte, mul_one]
          split_ifs <;> simp
        · rw [← Finset.sum_attach (s := J)]
          refine Finset.sum_congr rfl fun e _ => ?_
          have henotF : e.1 ∉ Ffix := Finset.disjoint_right.mp hFJdisj e.2
          simp only [w, henotF, ↓reduceIte, e.2, ↓reduceDIte]
          split_ifs <;> ring
      have hw_ge_R : ∀ S : Finset W, z0 ∉ S → (S ∩ Z).Nonempty →
          (R : ℝ) ≤ ∑ e ∈ Ffix ∪ J, (if crosses S e then (1 : ℝ) else 0) * w e := by
        intro S hzS hSZ
        have hsep : IsZSeparating Z S := ⟨hSZ, ⟨z0, Finset.mem_inter.mpr ⟨by simp [hzS], hz0⟩⟩⟩
        rw [hw_sum S]
        linarith [hyP.2.1 S hsep]
      have hw_eq_R : ∀ S ∈ Tcuts,
          ∑ e ∈ Ffix ∪ J, (if crosses S e then (1 : ℝ) else 0) * w e = (R : ℝ) := by
        intro S hS
        obtain ⟨_, _, _, htight⟩ := Finset.mem_filter.mp hS
        rw [hw_sum S, htight]; ring
      have huncross : ∀ A ∈ Tcuts, ∀ B ∈ Tcuts, SetsCross A B →
          (A ∩ B ∈ Tcuts ∧ A ∪ B ∈ Tcuts ∧ χ A + χ B = χ (A ∩ B) + χ (A ∪ B)) ∨
          (A \ B ∈ Tcuts ∧ B \ A ∈ Tcuts ∧ χ A + χ B = χ (A \ B) + χ (B \ A)) := by
        intro A hA B hB _
        obtain ⟨_, hzA, hAZ, _⟩ := Finset.mem_filter.mp hA
        obtain ⟨_, hzB, hBZ, _⟩ := Finset.mem_filter.mp hB
        by_cases hinterZ : ((A ∩ B) ∩ Z).Nonempty
        · left
          have hAB_ge := hw_ge_R (A ∩ B) (fun h => hzA (Finset.mem_inter.mp h).1) hinterZ
          have hAuB_ne : ((A ∪ B) ∩ Z).Nonempty := by
            obtain ⟨z, hz⟩ := hAZ
            exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hz).1,
              (Finset.mem_inter.mp hz).2⟩⟩
          have hAuB_ge := hw_ge_R (A ∪ B)
            (fun h => (Finset.mem_union.mp h).elim hzA hzB) hAuB_ne
          have hdiff_nonneg : ∀ e ∈ Ffix ∪ J,
              0 ≤ (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                   ((if crosses (A ∩ B) e then (1 : ℝ) else 0) +
                    (if crosses (A ∪ B) e then (1 : ℝ) else 0))) * w e := fun e _ =>
            mul_nonneg (sub_nonneg.mpr (cut_indicator_submod A B e)) (hw_nonneg e)
          have hdiff_sum :
              ∑ e ∈ Ffix ∪ J,
                (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                 ((if crosses (A ∩ B) e then (1 : ℝ) else 0) +
                  (if crosses (A ∪ B) e then (1 : ℝ) else 0))) * w e =
                (∑ e ∈ Ffix ∪ J, (if crosses A e then (1 : ℝ) else 0) * w e) +
                (∑ e ∈ Ffix ∪ J, (if crosses B e then (1 : ℝ) else 0) * w e) -
                (∑ e ∈ Ffix ∪ J, (if crosses (A ∩ B) e then (1 : ℝ) else 0) * w e) -
                (∑ e ∈ Ffix ∪ J, (if crosses (A ∪ B) e then (1 : ℝ) else 0) * w e) := by
            simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
          have hsum_nonneg := Finset.sum_nonneg hdiff_nonneg
          rw [hdiff_sum, hw_eq_R A hA, hw_eq_R B hB] at hsum_nonneg
          have hAB_eq : ∑ e ∈ Ffix ∪ J, (if crosses (A ∩ B) e then (1 : ℝ) else 0) * w e = (R : ℝ) := by
            linarith
          have hAuB_eq : ∑ e ∈ Ffix ∪ J, (if crosses (A ∪ B) e then (1 : ℝ) else 0) * w e = (R : ℝ) := by
            linarith
          have hsum_zero :
              ∑ e ∈ Ffix ∪ J,
                (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                 ((if crosses (A ∩ B) e then (1 : ℝ) else 0) +
                  (if crosses (A ∪ B) e then (1 : ℝ) else 0))) * w e = 0 := by
            rw [hdiff_sum, hw_eq_R A hA, hw_eq_R B hB, hAB_eq, hAuB_eq]; ring
          have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_zero
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hzA (Finset.mem_inter.mp h).1,
              hinterZ, by linarith [hw_sum (A ∩ B)]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_union.mp h).elim hzA hzB,
              hAuB_ne, by linarith [hw_sum (A ∪ B)]⟩, ?_⟩
          ext e
          have he_term := hall_zero e.1 (Finset.mem_union_right _ e.2)
          have hwe_pos : 0 < w e.1 := by
            have hnotF : e.1 ∉ Ffix := Finset.disjoint_right.mp hFJdisj e.2
            simp only [w, hnotF, ↓reduceIte, e.2, ↓reduceDIte]
            exact hy_pos e
          have hzero : ((if crosses A e.1 then (1 : ℝ) else 0) + (if crosses B e.1 then (1 : ℝ) else 0)) -
              ((if crosses (A ∩ B) e.1 then (1 : ℝ) else 0) + (if crosses (A ∪ B) e.1 then (1 : ℝ) else 0)) = 0 :=
            (mul_eq_zero.mp he_term).resolve_right (ne_of_gt hwe_pos)
          simp only [Pi.add_apply, χ]
          linarith
        · right
          rw [Finset.not_nonempty_iff_eq_empty] at hinterZ
          have hAsB_ne : ((A \ B) ∩ Z).Nonempty := by
            obtain ⟨z, hz⟩ := hAZ
            obtain ⟨hzA', hzZ⟩ := Finset.mem_inter.mp hz
            have hznotB : z ∉ B := fun hzB' => by
              have : z ∈ (A ∩ B) ∩ Z :=
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hzA', hzB'⟩, hzZ⟩
              rw [hinterZ] at this
              exact Finset.notMem_empty z this
            exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzA', hznotB⟩, hzZ⟩⟩
          have hBsA_ne : ((B \ A) ∩ Z).Nonempty := by
            obtain ⟨z, hz⟩ := hBZ
            obtain ⟨hzB', hzZ⟩ := Finset.mem_inter.mp hz
            have hznotA : z ∉ A := fun hzA' => by
              have : z ∈ (A ∩ B) ∩ Z :=
                Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hzA', hzB'⟩, hzZ⟩
              rw [hinterZ] at this
              exact Finset.notMem_empty z this
            exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzB', hznotA⟩, hzZ⟩⟩
          have hAsB_ge := hw_ge_R (A \ B) (fun h => hzA (Finset.mem_sdiff.mp h).1) hAsB_ne
          have hBsA_ge := hw_ge_R (B \ A) (fun h => hzB (Finset.mem_sdiff.mp h).1) hBsA_ne
          have hdiff_nonneg : ∀ e ∈ Ffix ∪ J,
              0 ≤ (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                   ((if crosses (A \ B) e then (1 : ℝ) else 0) +
                    (if crosses (B \ A) e then (1 : ℝ) else 0))) * w e := fun e _ =>
            mul_nonneg (sub_nonneg.mpr (cut_indicator_posimod A B e)) (hw_nonneg e)
          have hdiff_sum :
              ∑ e ∈ Ffix ∪ J,
                (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                 ((if crosses (A \ B) e then (1 : ℝ) else 0) +
                  (if crosses (B \ A) e then (1 : ℝ) else 0))) * w e =
                (∑ e ∈ Ffix ∪ J, (if crosses A e then (1 : ℝ) else 0) * w e) +
                (∑ e ∈ Ffix ∪ J, (if crosses B e then (1 : ℝ) else 0) * w e) -
                (∑ e ∈ Ffix ∪ J, (if crosses (A \ B) e then (1 : ℝ) else 0) * w e) -
                (∑ e ∈ Ffix ∪ J, (if crosses (B \ A) e then (1 : ℝ) else 0) * w e) := by
            simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            ring
          have hsum_nonneg := Finset.sum_nonneg hdiff_nonneg
          rw [hdiff_sum, hw_eq_R A hA, hw_eq_R B hB] at hsum_nonneg
          have hAsB_eq : ∑ e ∈ Ffix ∪ J, (if crosses (A \ B) e then (1 : ℝ) else 0) * w e = (R : ℝ) := by
            linarith
          have hBsA_eq : ∑ e ∈ Ffix ∪ J, (if crosses (B \ A) e then (1 : ℝ) else 0) * w e = (R : ℝ) := by
            linarith
          have hsum_zero :
              ∑ e ∈ Ffix ∪ J,
                (((if crosses A e then (1 : ℝ) else 0) + (if crosses B e then (1 : ℝ) else 0)) -
                 ((if crosses (A \ B) e then (1 : ℝ) else 0) +
                  (if crosses (B \ A) e then (1 : ℝ) else 0))) * w e = 0 := by
            rw [hdiff_sum, hw_eq_R A hA, hw_eq_R B hB, hAsB_eq, hBsA_eq]; ring
          have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hsum_zero
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hzA (Finset.mem_sdiff.mp h).1,
              hAsB_ne, by linarith [hw_sum (A \ B)]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hzB (Finset.mem_sdiff.mp h).1,
              hBsA_ne, by linarith [hw_sum (B \ A)]⟩, ?_⟩
          ext e
          have he_term := hall_zero e.1 (Finset.mem_union_right _ e.2)
          have hwe_pos : 0 < w e.1 := by
            have hnotF : e.1 ∉ Ffix := Finset.disjoint_right.mp hFJdisj e.2
            simp only [w, hnotF, ↓reduceIte, e.2, ↓reduceDIte]
            exact hy_pos e
          have hzero : ((if crosses A e.1 then (1 : ℝ) else 0) + (if crosses B e.1 then (1 : ℝ) else 0)) -
              ((if crosses (A \ B) e.1 then (1 : ℝ) else 0) + (if crosses (B \ A) e.1 then (1 : ℝ) else 0)) = 0 :=
            (mul_eq_zero.mp he_term).resolve_right (ne_of_gt hwe_pos)
          simp only [Pi.add_apply, χ]
          linarith
      -- Extract a laminar basis `L ⊆ Tcuts` and extend with `W' ⊆ Wtight` to a basis of `↥J → ℝ`.
      obtain ⟨L, hLT, hLlam, hLli, hLspan⟩ := exists_laminar_basis Tcuts χ huncross
      obtain ⟨W', hW'sub, hLWli, hLWspan⟩ :=
        exists_subset_linearIndependent_span (fun S : ↥L => χ S.1) hLli (fun u : W => χ {u}) Wtight
      have hLW_top : Submodule.span ℝ
          (Set.range (Sum.elim (fun S : ↥L => χ S.1) (fun u : ↥W' => χ {u.1}))) = ⊤ := by
        rw [hLWspan]
        have hrangeL : Set.range (fun S : ↥L => χ S.1) = χ '' (L : Set (Finset W)) := by
          ext v; simp
        rw [hrangeL, hLspan, hspan_split]
      -- Compute `L.card + W'.card = J.card`.
      let bJ : Module.Basis (↥L ⊕ ↥W') ℝ (↥J → ℝ) :=
        Module.Basis.mk hLWli (le_of_eq hLW_top.symm)
      have hcard_sum : L.card + W'.card = J.card := by
        have h1 := Module.finrank_eq_card_basis bJ
        have h2 : Module.finrank ℝ (↥J → ℝ) = Fintype.card ↥J := Module.finrank_pi ℝ
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at h1
        rw [Fintype.card_coe] at h2
        omega
      -- Combine into a single laminar family `Flam = L ∪ W'.image singleton`.
      let Wsing : Finset (Finset W) := W'.image (fun u => ({u} : Finset W))
      have hLW_disj : Disjoint L Wsing := by
        rw [Finset.disjoint_left]
        intro X hXL hXW
        rcases Finset.mem_image.mp hXW with ⟨u, huW', rfl⟩
        have huU : u ∈ Uact := (Finset.mem_filter.mp (hW'sub huW')).1
        have huNotZ : u ∉ Z := Finset.mem_compl.mp (hUsub huU)
        obtain ⟨z, hz⟩ := (Finset.mem_filter.mp (hLT hXL)).2.2.1
        obtain ⟨hzu, hzZ⟩ := Finset.mem_inter.mp hz
        rw [Finset.mem_singleton] at hzu
        exact huNotZ (hzu ▸ hzZ)
      let Flam : Finset (Finset W) := L ∪ Wsing
      have hFlam_card : Flam.card = J.card := by
        rw [Finset.card_union_of_disjoint hLW_disj,
          Finset.card_image_of_injective W' (fun a b h => Finset.singleton_injective h), hcard_sum]
      have hFlam_ne : Flam.Nonempty := Finset.card_pos.mp (by rw [hFlam_card]; exact Finset.card_pos.mpr hJne)
      have hFlam_mem_ne : ∀ X ∈ Flam, X.Nonempty := by
        intro X hX
        rcases Finset.mem_union.mp hX with hXL | hXW
        · obtain ⟨z, hz⟩ := (Finset.mem_filter.mp (hLT hXL)).2.2.1
          exact ⟨z, (Finset.mem_inter.mp hz).1⟩
        · rcases Finset.mem_image.mp hXW with ⟨u, _, rfl⟩
          exact Finset.singleton_nonempty u
      have hFlam_lam : IsLaminar Flam := by
        intro A hA B hB
        rcases Finset.mem_union.mp hA with hAL | hAW <;>
          rcases Finset.mem_union.mp hB with hBL | hBW
        · exact hLlam A hAL B hBL
        · rcases Finset.mem_image.mp hBW with ⟨u, _, rfl⟩
          rw [not_setsCross_iff]
          by_cases hu : u ∈ A
          · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hu))
          · exact Or.inl (Finset.disjoint_singleton_right.mpr hu)
        · rcases Finset.mem_image.mp hAW with ⟨u, _, rfl⟩
          rw [not_setsCross_iff]
          by_cases hu : u ∈ B
          · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hu))
          · exact Or.inl (Finset.disjoint_singleton_left.mpr hu)
        · rcases Finset.mem_image.mp hAW with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hBW with ⟨v, _, rfl⟩
          rw [not_setsCross_iff]
          by_cases huv : u = v
          · subst huv; exact Or.inr (Or.inl Finset.Subset.rfl)
          · exact Or.inl (Finset.disjoint_singleton.mpr huv)
      -- Helper: distinct members of `Flam` have distinct `χ`-vectors, and every `X ∈ Flam` has `χ X ≠ 0`.
      have hchi_ne_zero : ∀ X ∈ Flam, χ X ≠ 0 := by
        intro X hX
        rcases Finset.mem_union.mp hX with hXL | hXW
        · exact hLWli.ne_zero (Sum.inl ⟨X, hXL⟩)
        · rcases Finset.mem_image.mp hXW with ⟨u, huW', rfl⟩
          exact hLWli.ne_zero (Sum.inr ⟨u, huW'⟩)
      have hchi_inj : ∀ X ∈ Flam, ∀ Y ∈ Flam, X ≠ Y → χ X ≠ χ Y := by
        intro X hX Y hY hne hEq
        have hidx : ∀ S ∈ Flam, ∃ idx : ↥L ⊕ ↥W',
            Sum.elim (fun A : ↥L => χ A.1) (fun u : ↥W' => χ {u.1}) idx = χ S ∧
            (match idx with | Sum.inl A => A.1 | Sum.inr u => {u.1}) = S := by
          intro S hS
          rcases Finset.mem_union.mp hS with hSL | hSW
          · exact ⟨Sum.inl ⟨S, hSL⟩, rfl, rfl⟩
          · rcases Finset.mem_image.mp hSW with ⟨u, huW', rfl⟩
            exact ⟨Sum.inr ⟨u, huW'⟩, rfl, rfl⟩
        obtain ⟨ix, hix_chi, hix_set⟩ := hidx X hX
        obtain ⟨iy, hiy_chi, hiy_set⟩ := hidx Y hY
        have hix_ne : ix ≠ iy := fun h => hne (by rw [← hix_set, ← hiy_set, h])
        exact hix_ne (hLWli.injective (by rw [hix_chi, hiy_chi, hEq]))
      -- Helper: for `X ∈ L`, `∑_{e ∈ δ_J(X)} y e` is an integer `≥ 1`.
      have hL_cut_ge_one : ∀ X ∈ L,
          ∃ k : ℤ, (1 : ℤ) ≤ k ∧ ∑ e : ↥J, (if crosses X e.1 then y e else 0) = (k : ℝ) := by
        intro X hXL
        have htight := (Finset.mem_filter.mp (hLT hXL)).2.2.2
        let k : ℤ := (R : ℤ) - ((Ffix.filter (crosses X)).card : ℤ)
        have hval : ∑ e : ↥J, (if crosses X e.1 then y e else 0) = (k : ℝ) := by
          rw [htight]; simp [k]
        have hchi_nz : χ X ≠ 0 := hchi_ne_zero X (Finset.mem_union_left _ hXL)
        have hex : ∃ e : ↥J, crosses X e.1 := by
          by_contra hno
          push Not at hno
          apply hchi_nz
          ext e; simp [χ, hno e]
        obtain ⟨e0, he0⟩ := hex
        have hpos : 0 < ∑ e : ↥J, (if crosses X e.1 then y e else 0) := by
          have h1 : y e0 ≤ ∑ e : ↥J, (if crosses X e.1 then y e else 0) := by
            have := Finset.single_le_sum (f := fun e : ↥J => if crosses X e.1 then y e else 0)
              (fun e _ => by split_ifs; exact (hyP.1 e).1; exact le_refl 0) (Finset.mem_univ e0)
            simpa [he0] using this
          linarith [hy_pos e0]
        have hkpos : (0 : ℤ) < k := by
          have : (0 : ℝ) < (k : ℝ) := by linarith
          exact_mod_cast this
        exact ⟨k, by omega, hval⟩
      -- Apply `laminar_token_contradiction`!
      refine laminar_token_contradiction hFlam_lam hFlam_ne hFlam_mem_ne hFlam_card
        (fun e he => hE0_nd e (hJsub he)) ?_ ?_
      · -- Case: leaf (`children Flam X = ∅`) owns `≥ 4` endpoints.
        intro X hXF hch0
        have hch_empty : laminarChildren Flam X = ∅ := Finset.card_eq_zero.mp hch0
        -- Show `(J.filter (crosses X)).card ≤ (laminarOwn Flam J X).card`.
        have hcut_le_own : (J.filter (crosses X)).card ≤ (laminarOwn Flam J X).card := by
          have hsub : J.filter (crosses X) ⊆ (laminarOwn Flam J X).image Prod.snd := by
            intro e he
            obtain ⟨heJ, hcr⟩ := Finset.mem_filter.mp he
            have hex_u : ∃ u : W, u ∈ e ∧ u ∈ X := by
              induction e using Sym2.ind with
              | _ a b =>
                rw [crosses_mk] at hcr
                rcases hcr with ⟨ha, _⟩ | ⟨_, hb⟩
                · exact ⟨a, Sym2.mem_mk_left a b, ha⟩
                · exact ⟨b, Sym2.mem_mk_right a b, hb⟩
            obtain ⟨u, hue, huX⟩ := hex_u
            refine Finset.mem_image.mpr ⟨(u, e), ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u, heJ⟩,
              hue, huX, fun Y hY => by rw [hch_empty] at hY; exact False.elim (Finset.notMem_empty Y hY)⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        rcases Finset.mem_union.mp hXF with hXL | hXW
        · obtain ⟨k, hk1, hval⟩ := hL_cut_ge_one X hXL
          have h1 : (1 : ℝ) ≤ ∑ e : ↥J, (if crosses X e.1 then y e else 0) := by
            rw [hval]; exact_mod_cast hk1
          have hlt : ∑ e : ↥J, (if crosses X e.1 then y e else 0) <
              ((J.filter (crosses X)).card : ℝ) * (1 / 3) := by
            have hne_cr : (J.filter (crosses X)).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have h0 : ∑ e : ↥J, (if crosses X e.1 then y e else 0) = 0 := by
                refine Finset.sum_eq_zero fun e _ => ?_
                have hnot : ¬ crosses X e.1 := fun hc => by
                  have : e.1 ∈ J.filter (crosses X) := Finset.mem_filter.mpr ⟨e.2, hc⟩
                  rw [hemp] at this; exact Finset.notMem_empty _ this
                simp [hnot]
              linarith
            have hsum_flt : ∑ e : ↥J, (if crosses X e.1 then y e else 0) =
                ∑ e ∈ (Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1), y e := by
              rw [Finset.sum_filter]
            have hcard_flt : ((Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1)).card =
                (J.filter (crosses X)).card := by
              have hbij : ((Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1)).image Subtype.val =
                  J.filter (crosses X) := by
                ext e
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨a, ha, hval⟩ => ⟨hval ▸ a.2, hval ▸ ha⟩, fun ⟨heJ, hc⟩ => ⟨⟨e, heJ⟩, hc, rfl⟩⟩
              rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
            have hne_sub : ((Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1)).Nonempty :=
              Finset.card_pos.mp (by rw [hcard_flt]; exact Finset.card_pos.mpr hne_cr)
            rw [hsum_flt]
            calc ∑ e ∈ (Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1), y e
                < ∑ _e ∈ (Finset.univ : Finset ↥J).filter (fun e : ↥J => crosses X e.1), (1 / 3 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hne_sub fun e _ => hy_lt e
              _ = ((J.filter (crosses X)).card : ℝ) * (1 / 3) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hcard_flt]
          have hgt3 : (3 : ℝ) < ((J.filter (crosses X)).card : ℝ) := by linarith
          have hge4 : 4 ≤ (J.filter (crosses X)).card := by
            have : (3 : ℕ) < (J.filter (crosses X)).card := by exact_mod_cast hgt3
            omega
          exact le_trans hge4 hcut_le_own
        · rcases Finset.mem_image.mp hXW with ⟨u, huW', rfl⟩
          have huU : u ∈ Uact := (Finset.mem_filter.mp (hW'sub huW')).1
          have h4 := hdeg4 u huU
          have heq : J.filter (crosses {u}) = J.filter (fun e => u ∈ e) := by
            ext e
            simp only [Finset.mem_filter]
            exact and_congr_right fun heJ => crosses_singleton (hE0_nd e (hJsub heJ))
          rw [← heq] at h4
          exact le_trans h4 hcut_le_own
      · -- Case: 1-child node (`children Flam X = {Y}`) owns `≥ 2` endpoints.
        intro X hXF hch1
        obtain ⟨Y, hch_eq⟩ := Finset.card_eq_one.mp hch1
        have hYch : Y ∈ laminarChildren Flam X := by rw [hch_eq]; exact Finset.mem_singleton_self Y
        obtain ⟨hYF, hYX, _⟩ := mem_laminarChildren.mp hYch
        -- `X` cannot be a singleton (since `Y ⊂ X` and `Y.Nonempty`), so `X ∈ L`.
        have hXL : X ∈ L := by
          rcases Finset.mem_union.mp hXF with h1 | hXW
          · exact h1
          · exfalso
            rcases Finset.mem_image.mp hXW with ⟨u, _, rfl⟩
            have hlt : Y.card < ({u} : Finset W).card := Finset.card_lt_card hYX
            have hpos : 0 < Y.card := Finset.card_pos.mpr (hFlam_mem_ne Y hYF)
            rw [Finset.card_singleton] at hlt
            omega
        -- Symmetric difference of cuts: `A = δ_J(X) \ δ_J(Y)` and `B = δ_J(Y) \ δ_J(X)`.
        let A : Finset (Sym2 W) := J.filter (fun e => crosses X e ∧ ¬ crosses Y e)
        let B : Finset (Sym2 W) := J.filter (fun e => crosses Y e ∧ ¬ crosses X e)
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro e heA heB
          exact (Finset.mem_filter.mp heA).2.2 (Finset.mem_filter.mp heB).2.1
        -- Every `e ∈ A ∪ B` has an endpoint in `X \ Y`, hence contributes to `laminarOwn Flam J X`.
        have hAB_le_own : A.card + B.card ≤ (laminarOwn Flam J X).card := by
          rw [← Finset.card_union_of_disjoint hAB_disj]
          have hsub : A ∪ B ⊆ (laminarOwn Flam J X).image Prod.snd := by
            intro e he
            have hex_u : ∃ u : W, u ∈ e ∧ u ∈ X ∧ u ∉ Y := by
              rcases Finset.mem_union.mp he with heA | heB
              · obtain ⟨_, hcrX, hncrY⟩ := Finset.mem_filter.mp heA
                induction e using Sym2.ind with
                | _ a b =>
                  rw [crosses_mk] at hcrX hncrY
                  rcases hcrX with ⟨haX, hbX⟩ | ⟨haX, hbX⟩
                  · have haY : a ∉ Y := fun haY' =>
                      hncrY (Or.inl ⟨haY', fun hbY => hbX (hYX.subset hbY)⟩)
                    exact ⟨a, Sym2.mem_mk_left a b, haX, haY⟩
                  · have hbY : b ∉ Y := fun hbY' =>
                      hncrY (Or.inr ⟨fun haY => haX (hYX.subset haY), hbY'⟩)
                    exact ⟨b, Sym2.mem_mk_right a b, hbX, hbY⟩
              · obtain ⟨_, hcrY, hncrX⟩ := Finset.mem_filter.mp heB
                induction e using Sym2.ind with
                | _ a b =>
                  rw [crosses_mk] at hcrY hncrX
                  rcases hcrY with ⟨haY, hbY⟩ | ⟨haY, hbY⟩
                  · have hbX : b ∈ X := by
                      by_contra hbnotX
                      exact hncrX (Or.inl ⟨hYX.subset haY, hbnotX⟩)
                    exact ⟨b, Sym2.mem_mk_right a b, hbX, hbY⟩
                  · have haX : a ∈ X := by
                      by_contra hanotX
                      exact hncrX (Or.inr ⟨hanotX, hYX.subset hbY⟩)
                    exact ⟨a, Sym2.mem_mk_left a b, haX, haY⟩
            obtain ⟨u, hue, huX, huY⟩ := hex_u
            have heJ : e ∈ J := (Finset.mem_union.mp he).elim
              (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)
            refine Finset.mem_image.mpr ⟨(u, e), ?_, rfl⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u, heJ⟩,
              hue, huX, fun Z' hZ' => ?_⟩
            rw [hch_eq, Finset.mem_singleton] at hZ'
            exact hZ' ▸ huY
          exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
        -- `χ X ≠ χ Y` forces `A ∪ B` nonempty, so `1 ≤ A.card + B.card`.
        have hAB_pos : 1 ≤ A.card + B.card := by
          have hne : χ X ≠ χ Y := hchi_inj X hXF Y hYF (ne_of_gt hYX)
          have hex : ∃ e : ↥J, crosses X e.1 ≠ crosses Y e.1 := by
            by_contra hall
            push Not at hall
            apply hne
            ext e
            simp only [χ, hall e]
          obtain ⟨e0, he0⟩ := hex
          by_cases hcX : crosses X e0.1
          · have hcY : ¬ crosses Y e0.1 := fun h => he0 (propext ⟨fun _ => h, fun _ => hcX⟩)
            have : e0.1 ∈ A := Finset.mem_filter.mpr ⟨e0.2, hcX, hcY⟩
            have := Finset.card_pos.mpr ⟨e0.1, this⟩
            omega
          · have hcY : crosses Y e0.1 := by
              by_contra h
              exact he0 (propext ⟨fun h1 => absurd h1 hcX, fun h2 => absurd h2 h⟩)
            have : e0.1 ∈ B := Finset.mem_filter.mpr ⟨e0.2, hcY, hcX⟩
            have := Finset.card_pos.mpr ⟨e0.1, this⟩
            omega
        -- Difference identity: `y(δ_J(X)) - y(δ_J(Y)) = y(A) - y(B)`.
        let A' : Finset ↥J := Finset.univ.filter (fun e : ↥J => crosses X e.1 ∧ ¬ crosses Y e.1)
        let B' : Finset ↥J := Finset.univ.filter (fun e : ↥J => crosses Y e.1 ∧ ¬ crosses X e.1)
        have hA'_card : A'.card = A.card := by
          have hbij : A'.image Subtype.val = A := by
            ext e; simp only [A', A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨a, ha, hval⟩ => ⟨hval ▸ a.2, hval ▸ ha⟩, fun ⟨heJ, h⟩ => ⟨⟨e, heJ⟩, h, rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have hB'_card : B'.card = B.card := by
          have hbij : B'.image Subtype.val = B := by
            ext e; simp only [B', B, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨a, ha, hval⟩ => ⟨hval ▸ a.2, hval ▸ ha⟩, fun ⟨heJ, h⟩ => ⟨⟨e, heJ⟩, h, rfl⟩⟩
          rw [← hbij, Finset.card_image_of_injective _ Subtype.val_injective]
        have hdiff_eq :
            (∑ e : ↥J, if crosses X e.1 then y e else 0) -
            (∑ e : ↥J, if crosses Y e.1 then y e else 0) =
            (∑ e ∈ A', y e) - (∑ e ∈ B', y e) := by
          rw [← Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h1 : crosses X e.1 <;> by_cases h2 : crosses Y e.1 <;> simp [h1, h2]
        obtain ⟨kX, hkX1, hXval⟩ := hL_cut_ge_one X hXL
        rcases Finset.mem_union.mp hYF with hYL | hYW
        · -- Subcase 3a: `Y ∈ L` (cut child): `y(A) - y(B)` is an integer, so `|A| + |B| ≠ 1`.
          obtain ⟨kY, _, hYval⟩ := hL_cut_ge_one Y hYL
          have hdiff_int : (∑ e ∈ A', y e) - (∑ e ∈ B', y e) = ((kX - kY : ℤ) : ℝ) := by
            rw [← hdiff_eq, hXval, hYval]; push_cast; ring
          suffices hge2 : 2 ≤ A.card + B.card from le_trans hge2 hAB_le_own
          by_contra hlt2
          have hsum1 : A'.card + B'.card = 1 := by omega
          rcases (show (A'.card = 1 ∧ B'.card = 0) ∨ (A'.card = 0 ∧ B'.card = 1) by omega) with
            ⟨hA1, hB0⟩ | ⟨hA0, hB1⟩
          · obtain ⟨e0, hAeq⟩ := Finset.card_eq_one.mp hA1
            have hBeq : B' = ∅ := Finset.card_eq_zero.mp hB0
            rw [hAeq, hBeq, Finset.sum_singleton, Finset.sum_empty, sub_zero] at hdiff_int
            have hpos0 := hy_pos e0
            have hlt1 : y e0 < 1 := lt_trans (hy_lt e0) (by norm_num)
            have hk_gt : (0 : ℤ) < kX - kY := by
              have : (0 : ℝ) < ((kX - kY : ℤ) : ℝ) := by linarith
              exact_mod_cast this
            have hk_lt : kX - kY < (1 : ℤ) := by
              have : ((kX - kY : ℤ) : ℝ) < (1 : ℝ) := by linarith
              exact_mod_cast this
            omega
          · obtain ⟨e0, hBeq⟩ := Finset.card_eq_one.mp hB1
            have hAeq : A' = ∅ := Finset.card_eq_zero.mp hA0
            rw [hAeq, hBeq, Finset.sum_singleton, Finset.sum_empty, zero_sub] at hdiff_int
            have hpos0 := hy_pos e0
            have hlt1 : y e0 < 1 := lt_trans (hy_lt e0) (by norm_num)
            have hk_lt : kX - kY < (0 : ℤ) := by
              have : ((kX - kY : ℤ) : ℝ) < (0 : ℝ) := by linarith
              exact_mod_cast this
            have hk_gt : (-1 : ℤ) < kX - kY := by
              have : (-1 : ℝ) < ((kX - kY : ℤ) : ℝ) := by linarith
              exact_mod_cast this
            omega
        · -- Subcase 3b: `Y = {u}` (tight degree child): `y(A) ≥ kX - 1/3 ≥ 2/3` forces `|A| ≥ 3`.
          rcases Finset.mem_image.mp hYW with ⟨u, huW', rfl⟩
          have hu_tight : ∑ e : ↥J, (if u ∈ e.1 then y e else 0) = 1 / 3 :=
            (Finset.mem_filter.mp (hW'sub huW')).2
          have hYval : ∑ e : ↥J, (if crosses ({u} : Finset W) e.1 then y e else 0) = 1 / 3 := by
            rw [← hu_tight]
            refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hmem : u ∈ e.1
            · rw [if_pos ((crosses_singleton (hE0_nd e.1 (hJsub e.2))).mpr hmem), if_pos hmem]
            · rw [if_neg (fun hc => hmem ((crosses_singleton (hE0_nd e.1 (hJsub e.2))).mp hc)), if_neg hmem]
          have hBnonneg : 0 ≤ ∑ e ∈ B', y e :=
            Finset.sum_nonneg fun e _ => (hyP.1 e).1
          have hA_ge : 2 / 3 ≤ ∑ e ∈ A', y e := by
            have hk1 : (1 : ℝ) ≤ (kX : ℝ) := by exact_mod_cast hkX1
            linarith [hdiff_eq, hXval, hYval]
          have hA_ne : A'.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Finset.sum_empty] at hA_ge
            linarith
          have hA_lt : ∑ e ∈ A', y e < (A'.card : ℝ) * (1 / 3) := by
            calc ∑ e ∈ A', y e < ∑ _e ∈ A', (1 / 3 : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty hA_ne fun e _ => hy_lt e
              _ = (A'.card : ℝ) * (1 / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
          have hgt2 : (2 : ℝ) < (A'.card : ℝ) := by linarith
          have hge3 : 3 ≤ A'.card := by
            have : (2 : ℕ) < A'.card := by exact_mod_cast hgt2
            omega
          omega
  -- Instantiate the strong induction at `(∅, E0, Zᶜ)`.
  refine hmain (2 * E0.card + (Zᶜ : Finset W).card) ∅ E0 Zᶜ le_rfl (Finset.empty_subset _)
    Finset.Subset.rfl (Finset.disjoint_empty_left _) Finset.Subset.rfl
    (fun _ _ _ he => False.elim (Finset.notMem_empty _ he))
    (fun u huZ huU => False.elim (huU (Finset.mem_compl.mpr huZ))) ?_
  refine ⟨fun e => x e.1, fun e => hx_bounds e.1, fun S hS => ?_, fun u hu => ?_⟩
  · simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, sub_zero]
    have hsum_eq : ∑ e : ↥E0, (if crosses S e.1 then x e.1 else 0) =
        ∑ e ∈ cutEdges Gplus S, x e := by
      rw [Finset.sum_coe_sort E0 (fun e => if crosses S e then x e else 0)]
      have hcut_eq : cutEdges Gplus S = E0.filter (crosses S) := by
        ext e; simp [cutEdges, E0]
      rw [hcut_eq, Finset.sum_filter]
    rw [hsum_eq]
    exact hx_cut S hS
  · have huZ : u ∉ Z := Finset.mem_compl.mp hu
    have hsum_eq : ∑ e : ↥E0, (if u ∈ e.1 then x e.1 else 0) =
        ∑ e ∈ incidentEdges Gplus u, x e := by
      rw [Finset.sum_coe_sort E0 (fun e => if u ∈ e then x e else 0)]
      have hinc_eq : incidentEdges Gplus u = E0.filter (fun e => u ∈ e) := by
        ext e; simp [incidentEdges, E0]
      rw [hinc_eq, Finset.sum_filter]
    rw [hsum_eq]
    exact hx_deg u huZ

end SubcubicTerminalCutRounding

/-! ### Part 5: Core-to-Core Paths, Degree-2 Thread Extraction, Sequential Trimming, & Theorem 4.2 -/

section CorePathDefs

variable {V : Type u} [Fintype V] [DecidableEq V] {N : ℕ}

/-- Union of all cores `P 0, ..., P (N - 1)`. -/
def coreUnion (P : Fin N → Finset V) : Finset V :=
  Finset.univ.biUnion P

/-- Exterior vertices `V \ ⋃ i, P i`. -/
def extVerts (P : Fin N → Finset V) : Finset V :=
  Finset.univ \ coreUnion P

/-- A simple core-to-core path in `G`: vertex-simple (`Nodup`), adjacent along `G`, length `≥ 2`,
endpoints in distinct cores `P a, P b`, and all internal vertices strictly outside `coreUnion P`. -/
def IsSimpleCorePath (G : SimpleGraph V) (P : Fin N → Finset V) (p : List V) : Prop :=
  p.Nodup ∧
  p.IsChain G.Adj ∧
  2 ≤ p.length ∧
  (∃ a b : Fin N, a ≠ b ∧
    (∃ u ∈ P a, p.head? = some u) ∧
    (∃ v ∈ P b, p.getLast? = some v)) ∧
  (∀ v ∈ p.tail.dropLast, v ∉ coreUnion P)

/-- Endpoint graph on `Fin N` formed by a list of core-to-core paths. -/
def coreEndpointGraph (P : Fin N → Finset V) (T : List (List V)) : SimpleGraph (Fin N) where
  Adj a b := a ≠ b ∧ ∃ p ∈ T,
    ((∃ u ∈ P a, p.head? = some u) ∧ (∃ v ∈ P b, p.getLast? = some v)) ∨
    ((∃ u ∈ P b, p.head? = some u) ∧ (∃ v ∈ P a, p.getLast? = some v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ ⟨hp, hdir⟩ => ⟨hp, hdir.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Predicate: path `p` crosses the core bipartition `(A, Aᶜ)`. -/
def pathCrossesCut (P : Fin N → Finset V) (A : Finset (Fin N)) (p : List V) : Prop :=
  ∃ a b : Fin N, ((a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A)) ∧
    (∃ u ∈ P a, p.head? = some u) ∧ (∃ v ∈ P b, p.getLast? = some v)

/-- Predicate: `p` crosses a `Finpartition` `π` of `Fin N` (endpoints in different parts of `π`). -/
def pathCrossesPartition (P : Fin N → Finset V)
    (π : Finpartition (Finset.univ : Finset (Fin N))) (p : List V) : Prop :=
  ∃ a b : Fin N, π.part a ≠ π.part b ∧
    (∃ u ∈ P a, p.head? = some u) ∧ (∃ v ∈ P b, p.getLast? = some v)

omit [Fintype V] [DecidableEq V] in
open Classical in
/-- Any fractional crossing lower bound on all `Finpartition`s of `Fin N` implies the corresponding
bipartition cut lower bound. -/
lemma bipartition_of_finpartition {ι : Type*} [Fintype ι]
    (P : Fin N → Finset V) (path : ι → List V) (y : ι → ℝ) (M : ℝ)
    (hpart : ∀ π : Finpartition (Finset.univ : Finset (Fin N)),
      M * ((π.parts.card : ℝ) - 1) ≤
        ∑ r ∈ Finset.univ.filter (fun r => pathCrossesPartition P π (path r)), y r)
    (A : Finset (Fin N)) (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    M ≤ ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r := by
  have hne : A ≠ Aᶜ := fun h => by
    obtain ⟨x, hx⟩ := hAne
    have : x ∈ Aᶜ := h ▸ hx
    exact (Finset.mem_compl.mp this) hx
  let π : Finpartition (Finset.univ : Finset (Fin N)) :=
    { parts := {A, Aᶜ}
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact disjoint_compl_right
        · exact disjoint_compl_left
        · exact absurd rfl hxy
      sup_parts := by
        simp only [Finset.sup_insert, Finset.sup_singleton, sup_eq_union, id_eq]
        ext x; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        exact Classical.em (x ∈ A)
      bot_notMem := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.bot_eq_empty, not_or]
        exact ⟨hAne.ne_empty.symm, hAcne.ne_empty.symm⟩ }
  have hcard : π.parts.card = 2 := Finset.card_pair hne
  have hpartA : ∀ x : Fin N, x ∈ A → π.part x = A := fun x hx =>
    π.part_eq_of_mem (by simp [π]) hx
  have hpartAc : ∀ x : Fin N, x ∉ A → π.part x = Aᶜ := fun x hx =>
    π.part_eq_of_mem (by simp [π]) (Finset.mem_compl.mpr hx)
  have hiff : ∀ r : ι, pathCrossesPartition P π (path r) ↔ pathCrossesCut P A (path r) := by
    intro r
    constructor
    · rintro ⟨a, b, hne_ab, hu, hv⟩
      refine ⟨a, b, ?_, hu, hv⟩
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
      · exfalso; exact hne_ab (by rw [hpartA a ha, hpartA b hb])
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hb⟩
      · exfalso; exact hne_ab (by rw [hpartAc a ha, hpartAc b hb])
    · rintro ⟨a, b, (⟨ha, hb⟩ | ⟨ha, hb⟩), hu, hv⟩
      · exact ⟨a, b, by rw [hpartA a ha, hpartAc b hb]; exact hne, hu, hv⟩
      · exact ⟨a, b, by rw [hpartAc a ha, hpartA b hb]; exact hne.symm, hu, hv⟩
  have hflt : Finset.univ.filter (fun r => pathCrossesPartition P π (path r)) =
      Finset.univ.filter (fun r => pathCrossesCut P A (path r)) := by
    ext r; simp [hiff]
  have hbound := hpart π
  rw [hcard, hflt] at hbound
  norm_num at hbound
  exact hbound

lemma list_decomp_of_two_le {α : Type*} {l : List α} (h : 2 ≤ l.length) :
    l = l.head (by intro he; simp [he] at h) :: (l.tail.dropLast ++
      [l.getLast (by intro he; simp [he] at h)]) := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b r =>
      simp only [List.head_cons, List.tail_cons, List.getLast_cons (List.cons_ne_nil b r)]
      congr 1
      exact (List.dropLast_append_getLast (List.cons_ne_nil b r)).symm

omit [Fintype V] in
lemma isSimpleCorePath_ne_nil {G : SimpleGraph V} {P : Fin N → Finset V} {p : List V}
    (hp : IsSimpleCorePath G P p) : p ≠ [] := by
  intro h; have := hp.2.2.1; simp [h] at this

omit [Fintype V] in
lemma isSimpleCorePath_mem_decomp {G : SimpleGraph V} {P : Fin N → Finset V} {p : List V}
    (hp : IsSimpleCorePath G P p) {v : V} :
    v ∈ p ↔ v = p.head (isSimpleCorePath_ne_nil hp) ∨
      v ∈ p.tail.dropLast ∨ v = p.getLast (isSimpleCorePath_ne_nil hp) := by
  conv_lhs => rw [list_decomp_of_two_le hp.2.2.1]
  simp

end CorePathDefs

section PathEdgesAndTrees

/-- Consecutive unordered edges along a vertex list. -/
def listEdges {α : Type*} : List α → List (Sym2 α)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: listEdges (b :: t)

lemma mem_of_mem_listEdges {α : Type*} :
    ∀ {l : List α} {e : Sym2 α} {u : α}, e ∈ listEdges l → u ∈ e → u ∈ l
  | [], _, _, he, _ => by simp [listEdges] at he
  | [_], _, _, he, _ => by simp [listEdges] at he
  | a :: b :: t, e, u, he, hu => by
    simp only [listEdges, List.mem_cons] at he
    rcases he with rfl | htail
    · rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_listEdges htail hu)

lemma listEdges_mem_edgeSet {α : Type*} {G : SimpleGraph α} :
    ∀ {l : List α}, l.IsChain G.Adj → ∀ e ∈ listEdges l, e ∈ G.edgeSet
  | [], _, _, he => by simp [listEdges] at he
  | [_], _, _, he => by simp [listEdges] at he
  | a :: b :: t, hch, e, he => by
    rw [List.isChain_cons_cons] at hch
    simp only [listEdges, List.mem_cons] at he
    rcases he with rfl | htail
    · exact hch.1
    · exact listEdges_mem_edgeSet hch.2 e htail

lemma listEdges_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → (listEdges l).Nodup
  | [], _ => by simp [listEdges]
  | [_], _ => by simp [listEdges]
  | a :: b :: t, hnd => by
    have hnd_a : a ∉ b :: t := (List.nodup_cons.mp hnd).1
    have hnd_bt : (b :: t).Nodup := (List.nodup_cons.mp hnd).2
    simp only [listEdges, List.nodup_cons]
    refine ⟨fun hmem => hnd_a (mem_of_mem_listEdges hmem (Sym2.mem_mk_left a b)),
      listEdges_nodup hnd_bt⟩

lemma exists_listEdge_crosses {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ {l : List α} {a b : α},
      l.head? = some a → l.getLast? = some b →
      ((a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)) →
      ∃ e ∈ listEdges l, crosses S e
  | [], _, _, ha, _, _ => by simp at ha
  | [x], a, b, ha, hb, hab => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    subst ha; subst hb
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 h2
    · exact absurd h2 h1
  | x :: y :: t, a, b, ha, hb, hab => by
    simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have hlast : (y :: t).getLast? = some b := by simpa using hb
    by_cases hcr : crosses S s(x, y)
    · exact ⟨s(x, y), List.mem_cons_self, hcr⟩
    · rw [crosses_mk] at hcr
      have hab' : (y ∈ S ∧ b ∉ S) ∨ (y ∉ S ∧ b ∈ S) := by
        rcases hab with ⟨haS, hbS⟩ | ⟨haS, hbS⟩
        · have hyS : y ∈ S := by by_contra hy; exact hcr (Or.inl ⟨haS, hy⟩)
          exact Or.inl ⟨hyS, hbS⟩
        · have hyS : y ∉ S := fun hy => hcr (Or.inr ⟨haS, hy⟩)
          exact Or.inr ⟨hyS, hbS⟩
      obtain ⟨e, he, hcre⟩ := exists_listEdge_crosses S (l := y :: t) rfl hlast hab'
      exact ⟨e, List.mem_cons_of_mem _ he, hcre⟩

lemma count_listEdges_incident {α : Type*} [DecidableEq α] (w : α) :
    ∀ {l : List α}, l.Nodup → 2 ≤ l.length →
      ((listEdges l).filter (fun e => decide (w ∈ e))).length =
        if w ∈ l then
          (if l.head? = some w then 0 else 1) + (if l.getLast? = some w then 0 else 1)
        else 0
  | [], _, hlen => by simp at hlen
  | [_], _, hlen => by simp at hlen
  | [a, b], hnd, _ => by
    have hab : a ≠ b := by simpa using hnd
    simp only [listEdges, List.filter_cons, List.filter_nil, List.mem_cons, List.not_mem_nil,
      or_false, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq, Sym2.mem_iff]
    by_cases hwa : w = a
    · subst hwa; simp [hab, Ne.symm hab]
    · by_cases hwb : w = b
      · subst hwb; simp [hab, Ne.symm hab]
      · simp [hwa, hwb]
  | a :: b :: c :: t, hnd, _ => by
    have hnd_tail : (b :: c :: t).Nodup := (List.nodup_cons.mp hnd).2
    have ha_not : a ∉ b :: c :: t := (List.nodup_cons.mp hnd).1
    have ih := count_listEdges_incident w hnd_tail (by simp)
    have hstep : listEdges (a :: b :: c :: t) = s(a, b) :: listEdges (b :: c :: t) := rfl
    rw [hstep, List.filter_cons]
    have hlast_eq : (a :: b :: c :: t).getLast? = (b :: c :: t).getLast? := by simp
    by_cases hwa : w = a
    · subst hwa
      have hlast_ne : (b :: c :: t).getLast? ≠ some w := fun hl => ha_not (List.mem_of_getLast? hl)
      have hmem_ab : decide (w ∈ s(w, b)) = true := by simp
      rw [hmem_ab, if_pos rfl, List.length_cons, ih, if_neg ha_not, if_pos List.mem_cons_self,
        List.head?_cons, if_pos rfl, hlast_eq, if_neg hlast_ne]
    · by_cases hwb : w = b
      · subst hwb
        have hb_not : w ∉ c :: t := (List.nodup_cons.mp hnd_tail).1
        have hlast_ne : (w :: c :: t).getLast? ≠ some w := fun hl => by
          have h1 : (c :: t).getLast? = some w := by simpa using hl
          exact hb_not (List.mem_of_getLast? h1)
        have hmem_ab : decide (w ∈ s(a, w)) = true := by simp
        rw [hmem_ab, if_pos rfl, List.length_cons, ih, if_pos List.mem_cons_self,
          List.head?_cons, if_pos rfl, if_neg hlast_ne,
          if_pos (List.mem_cons_of_mem _ List.mem_cons_self), List.head?_cons,
          if_neg (by simp [Ne.symm hwa]), hlast_eq, if_neg hlast_ne]
      · have hnot_ab : decide (w ∈ s(a, b)) = false := by
          simp [Sym2.mem_iff, hwa, hwb]
        rw [hnot_ab, if_neg Bool.false_ne_true, ih]
        by_cases hm : w ∈ b :: c :: t
        · have hm' : w ∈ a :: b :: c :: t := List.mem_cons_of_mem a hm
          rw [if_pos hm, if_pos hm', List.head?_cons, List.head?_cons, hlast_eq]
          rw [if_neg (show some b ≠ some w by simp [Ne.symm hwb]),
            if_neg (show some a ≠ some w by simp [Ne.symm hwa])]
        · have hm' : w ∉ a :: b :: c :: t := by simp [hwa, hm]
          rw [if_neg hm, if_neg hm']

lemma card_listEdges_toFinset_incident {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (hlen : 2 ≤ l.length) {w : α}
    (hhead : l.head? ≠ some w) (hlast : l.getLast? ≠ some w) :
    ((listEdges l).toFinset.filter (fun e => w ∈ e)).card = if w ∈ l then 2 else 0 := by
  have h1 : (listEdges l).toFinset.filter (fun e => w ∈ e) =
      ((listEdges l).filter (fun e => decide (w ∈ e))).toFinset := by
    ext e; simp
  rw [h1, List.toFinset_card_of_nodup ((listEdges_nodup hnd).filter _),
    count_listEdges_incident w hnd hlen]
  by_cases hm : w ∈ l
  · rw [if_pos hm, if_pos hm, if_neg hhead, if_neg hlast]
  · rw [if_neg hm, if_neg hm]

/-- Every connected finite simple graph on a nonempty vertex type contains a spanning tree. -/
lemma exists_spanning_tree {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) (hG : G.Connected) :
    ∃ T : SimpleGraph α, T ≤ G ∧ T.IsTree := by
  classical
  let cands : Finset (SimpleGraph α) := Finset.univ.filter (fun H => H ≤ G ∧ H.Connected)
  have hGmem : G ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ G, le_rfl, hG⟩
  obtain ⟨T, hTmem, hTmin⟩ :=
    cands.exists_min_image (fun H => H.edgeFinset.card) ⟨G, hGmem⟩
  obtain ⟨_, hTle, hTconn⟩ := Finset.mem_filter.mp hTmem
  refine ⟨T, hTle, hTconn, ?_⟩
  -- Prove `T.IsAcyclic` by minimality of `T.edgeFinset.card`.
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ h q =>
    let e0 : Sym2 α := s(v, w)
    let T' : SimpleGraph α := T.deleteEdges {e0}
    have hT'le : T' ≤ T := SimpleGraph.deleteEdges_le _
    have hq_not_e0 : e0 ∉ q.edges := by
      have hnd := hc.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_in_T' : T'.Reachable w v := by
      have htr : ∀ {a b : α} (p : T.Walk a b), e0 ∉ p.edges → T'.Reachable a b := by
        intro a b p hp
        induction p with
        | nil => exact Reachable.refl _
        | @cons x y z hxy r ihr =>
          simp only [Walk.edges_cons, List.mem_cons, not_or] at hp
          have hxy' : T'.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, fun hm => hp.1 hm.symm⟩
          exact hxy'.reachable.trans (ihr hp.2)
      exact htr q hq_not_e0
    have hT'conn : T'.Connected := by
      refine SimpleGraph.Connected.mk fun a b => ?_
      obtain ⟨p⟩ := hTconn a b
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy r ihr =>
        have hstep : T'.Reachable x y := by
          by_cases he : s(x, y) = e0
          · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hq_in_T'.symm
            · exact hq_in_T'
          · exact (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩ : T'.Adj x y).reachable
        exact hstep.trans ihr
    have hT'mem : T' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ T', hT'le.trans hTle, hT'conn⟩
    have hle : T.edgeFinset.card ≤ T'.edgeFinset.card := by
      have h0 := hTmin T' hT'mem
      refine h0.trans_eq ?_
      congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
    have hlt : T'.edgeFinset.card < T.edgeFinset.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro e he
        exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hT'le (SimpleGraph.mem_edgeFinset.mp he))
      · intro heq
        have he0T : e0 ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
        rw [← heq] at he0T
        have hadj' : T'.Adj v w := SimpleGraph.mem_edgeFinset.mp he0T
        exact (SimpleGraph.deleteEdges_adj.mp hadj').2 rfl
    omega

/-- A connected graph on `Fin N` (`1 ≤ N`) with at most `N - 1` edges is a tree with `N - 1` edges. -/
lemma isTree_of_connected_card_edges_le {N : ℕ} (hN : 1 ≤ N)
    (T : SimpleGraph (Fin N)) [DecidableRel T.Adj]
    (hconn : T.Connected) (hcard : T.edgeFinset.card ≤ N - 1) :
    T.IsTree ∧ T.edgeFinset.card = N - 1 := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T0, hT0le, hT0tree⟩ := exists_spanning_tree T hconn
  have hT0card : T0.edgeFinset.card + 1 = N := by
    have := hT0tree.card_edgeFinset
    simpa [Fintype.card_fin] using this
  have hsub : T0.edgeFinset ⊆ T.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hT0le (SimpleGraph.mem_edgeFinset.mp he))
  have heq_fin : T0.edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hTeq : T = T0 := by
    ext a b
    have := Finset.ext_iff.mp heq_fin s(a, b)
    simpa [SimpleGraph.mem_edgeFinset] using this.symm
  exact ⟨hTeq.symm ▸ hT0tree, by rw [← heq_fin]; omega⟩

open Classical in
/-- Fundamental cut rejoining of a tree: deleting edge `a - b` from a tree `T` yields a bipartition
`(A, Aᶜ)` with `a ∈ A, b ∉ A`, and adding any edge between `a' ∈ A` and `b' ∉ A` restores a
connected graph (hence a tree). -/
lemma tree_delete_edge_rejoin {N : ℕ} {T : SimpleGraph (Fin N)} (hT : T.IsTree)
    {a b : Fin N} (hab : T.Adj a b) :
    let T' := T.deleteEdges {s(a, b)}
    let A := Finset.univ.filter (fun x : Fin N => T'.Reachable a x)
    a ∈ A ∧ b ∉ A ∧
    ∀ a' b' : Fin N, a' ∈ A → b' ∉ A →
      (T' ⊔ SimpleGraph.fromEdgeSet {s(a', b')}).Connected := by
  intro T' A
  have haA : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Reachable.refl a⟩
  have hbA : b ∉ A := by
    intro hb
    have hreach : T'.Reachable a b := (Finset.mem_filter.mp hb).2
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    let qT : T.Walk a b := q.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    have hqT_path : qT.IsPath := by
      rw [Walk.isPath_def, Walk.support_map]
      exact q.2.support_nodup.map Function.injective_id
    have h1_path : (Walk.cons hab Walk.nil).IsPath := by
      simp [Walk.isPath_def, hab.ne]
    have huniq := (hT.existsUnique_path a b).unique hqT_path h1_path
    have he_mem : s(a, b) ∈ qT.edges := by rw [huniq]; simp
    rw [Walk.edges_map] at he_mem
    rcases List.mem_map.mp he_mem with ⟨e, heq, hemap⟩
    have he_eq : e = s(a, b) := by
      induction e using Sym2.ind with
      | _ u v => simpa using hemap
    subst he_eq
    have hmem_edge : T'.Adj a b := Walk.edges_subset_edgeSet q.1 heq
    exact (SimpleGraph.deleteEdges_adj.mp hmem_edge).2 rfl
  -- Every `x : Fin N` is reachable in `T'` from either `a` or `b`.
  have hcover : ∀ x : Fin N, T'.Reachable a x ∨ T'.Reachable b x := by
    intro x
    obtain ⟨p⟩ := hT.connected a x
    have hwalk : ∀ {u v : Fin N} (w : T.Walk u v),
        (T'.Reachable a u ∨ T'.Reachable b u) → (T'.Reachable a v ∨ T'.Reachable b v) := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons x0 y0 z0 hxy r ihr =>
        intro hx0
        apply ihr
        by_cases he : s(x0, y0) = s(a, b)
        · have hy : y0 = a ∨ y0 = b := by
            have hmem : y0 ∈ s(a, b) := he ▸ Sym2.mem_mk_right x0 y0
            exact Sym2.mem_iff.mp hmem
          rcases hy with rfl | rfl
          · exact Or.inl (Reachable.refl _)
          · exact Or.inr (Reachable.refl _)
        · have hxy' : T'.Adj x0 y0 := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩
          exact hx0.imp (fun h => h.trans hxy'.reachable) (fun h => h.trans hxy'.reachable)
    exact hwalk p (Or.inl (Reachable.refl a))
  refine ⟨haA, hbA, fun a' b' ha' hb' => ?_⟩
  let T'' : SimpleGraph (Fin N) := T' ⊔ SimpleGraph.fromEdgeSet {s(a', b')}
  have hle : T' ≤ T'' := le_sup_left
  have ha'b'_ne : a' ≠ b' := fun h => hb' (h ▸ ha')
  have ha'b'_adj : T''.Adj a' b' := Or.inr ⟨rfl, ha'b'_ne⟩
  have ha_a' : T''.Reachable a a' :=
    ((Finset.mem_filter.mp ha').2).mono hle
  have hb_b' : T''.Reachable b b' := by
    have hnot_a : ¬ T'.Reachable a b' := fun h => hb' (Finset.mem_filter.mpr ⟨Finset.mem_univ b', h⟩)
    exact ((hcover b').resolve_left hnot_a).mono hle
  have ha_b : T''.Reachable a b := ha_a'.trans (ha'b'_adj.reachable.trans hb_b'.symm)
  have : Nonempty (Fin N) := ⟨a⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  have hax : ∀ z : Fin N, T''.Reachable a z := fun z =>
    (hcover z).elim (fun h => h.mono hle) (fun h => ha_b.trans (h.mono hle))
  exact (hax x).symm.trans (hax y)

end PathEdgesAndTrees

section SubcubicThreadExtraction

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A `Z`-thread in `H`: a simple path in `H` whose endpoints are in `Z` and whose internal
vertices are all outside `Z`. -/
def IsZThread (H : SimpleGraph W) (Z : Finset W) (q : List W) : Prop :=
  q.Nodup ∧
  q.IsChain H.Adj ∧
  2 ≤ q.length ∧
  (∃ z1 ∈ Z, q.head? = some z1) ∧
  (∃ z2 ∈ Z, q.getLast? = some z2) ∧
  (∀ w ∈ q.tail.dropLast, w ∉ Z)

/-- Forward deterministic extension along nonterminals of degree `≤ 2`. -/
lemma zThread_forward_unique {H : SimpleGraph W} [DecidableRel H.Adj] {Z : Finset W}
    (hdeg : ∀ u ∉ Z, H.degree u ≤ 2) :
    ∀ {l1 l2 : List W} {p : W},
      (p :: l1).Nodup → (p :: l1).IsChain H.Adj →
      (p :: l2).Nodup → (p :: l2).IsChain H.Adj →
      ∀ (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      l1.head h1 = l2.head h2 →
      l1.getLast h1 ∈ Z → l2.getLast h2 ∈ Z →
      (∀ w ∈ l1.dropLast, w ∉ Z) → (∀ w ∈ l2.dropLast, w ∉ Z) →
      l1 = l2
  | [], _, _, _, _, _, _, h1, _, _, _, _, _, _ => absurd rfl h1
  | _, [], _, _, _, _, _, _, h2, _, _, _, _, _ => absurd rfl h2
  | [a], b :: t2, p, _, _, _, _, _, _, hhd, haZ, _, _, hdrop2 => by
    simp only [List.head_cons] at hhd
    subst hhd
    cases t2 with
    | nil => rfl
    | cons c r2 =>
      exfalso
      have ha_drop : a ∈ (a :: c :: r2).dropLast := by simp
      exact hdrop2 a ha_drop haZ
  | a :: b :: t1, c :: t2, p, hnd1, hch1, hnd2, hch2, _, _, hhd, hlast1, hlast2, hdrop1, hdrop2 => by
    simp only [List.head_cons] at hhd
    subst hhd
    have ha_notZ : a ∉ Z := hdrop1 a (by simp)
    cases t2 with
    | nil =>
      simp only [List.getLast_singleton] at hlast2
      exact absurd hlast2 ha_notZ
    | cons d r2 =>
      -- `a` has degree `≤ 2` and neighbors `p`, `b`, `d` with `b ≠ p` and `d ≠ p`; hence `b = d`.
      have hap : H.Adj a p := (List.isChain_cons_cons.mp hch1).1.symm
      have hab : H.Adj a b := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch1).2).1
      have had : H.Adj a d := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch2).2).1
      have hbp : b ≠ p := by
        intro heq; subst heq
        have hpnot : b ∉ a :: b :: t1 := (List.nodup_cons.mp hnd1).1
        exact hpnot (List.mem_cons_of_mem _ List.mem_cons_self)
      have hdp : d ≠ p := by
        intro heq; subst heq
        have hpnot : d ∉ a :: d :: r2 := (List.nodup_cons.mp hnd2).1
        exact hpnot (List.mem_cons_of_mem _ List.mem_cons_self)
      have hbd : b = d := by
        by_contra hne
        have hsub : ({p, b, d} : Finset W) ⊆ H.neighborFinset a := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [SimpleGraph.mem_neighborFinset]
          rcases hx with rfl | rfl | rfl
          · exact hap
          · exact hab
          · exact had
        have h3 : ({p, b, d} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hbp.symm, hdp.symm]),
            Finset.card_pair hne]
        have hle := Finset.card_le_card hsub
        rw [h3, SimpleGraph.card_neighborFinset_eq_degree] at hle
        have h2 := hdeg a ha_notZ
        omega
      subst hbd
      congr 1
      refine zThread_forward_unique hdeg (p := a)
        (List.nodup_cons.mp hnd1).2 (List.isChain_cons_cons.mp hch1).2
        (List.nodup_cons.mp hnd2).2 (List.isChain_cons_cons.mp hch2).2
        (List.cons_ne_nil b t1) (List.cons_ne_nil b r2) rfl
        (by simpa using hlast1) (by simpa using hlast2)
        (fun w hw => hdrop1 w (by simpa using List.mem_cons_of_mem a hw))
        (fun w hw => hdrop2 w (by simpa using List.mem_cons_of_mem a hw))

/-- Two `Z`-threads in a graph with `H.degree u ≤ 2` on all nonterminals `u ∉ Z` that share any
nonterminal vertex must coincide up to reversal. -/
lemma zThread_unique_of_shared_nonterminal {H : SimpleGraph W} [DecidableRel H.Adj] {Z : Finset W}
    (hdeg : ∀ u ∉ Z, H.degree u ≤ 2)
    {q1 q2 : List W} (hq1 : IsZThread H Z q1) (hq2 : IsZThread H Z q2)
    {u : W} (huZ : u ∉ Z) (hu1 : u ∈ q1) (hu2 : u ∈ q2) :
    q1 = q2 ∨ q1 = q2.reverse := by
  have hsplit : ∀ {q : List W}, IsZThread H Z q → u ∈ q →
      ∃ (pre suf : List W) (hpre : pre ≠ []) (hsuf : suf ≠ []),
        q = pre ++ (u :: suf) ∧
        (u :: suf).Nodup ∧ (u :: suf).IsChain H.Adj ∧
        (u :: pre.reverse).Nodup ∧ (u :: pre.reverse).IsChain H.Adj ∧
        suf.getLast hsuf ∈ Z ∧ pre.reverse.getLast (by simpa using hpre) ∈ Z ∧
        (∀ w ∈ suf.dropLast, w ∉ Z) ∧ (∀ w ∈ pre.reverse.dropLast, w ∉ Z) := by
    intro q hq huq
    obtain ⟨pre, suf, hqeq⟩ := List.append_of_mem huq
    have hpre_ne : pre ≠ [] := by
      intro hemp
      subst hemp
      rcases hq.2.2.2.1 with ⟨z1, hz1Z, hz1h⟩
      simp [hqeq] at hz1h
      exact huZ (hz1h ▸ hz1Z)
    have hsuf_ne : suf ≠ [] := by
      intro hemp
      subst hemp
      rcases hq.2.2.2.2.1 with ⟨z2, hz2Z, hz2l⟩
      simp [hqeq] at hz2l
      exact huZ (hz2l ▸ hz2Z)
    have hqeq_assoc : q = (pre ++ [u]) ++ suf := by simpa [List.append_assoc] using hqeq
    have husuf_nd : (u :: suf).Nodup := (hqeq ▸ hq.1).of_append_right
    have husuf_ch : (u :: suf).IsChain H.Adj := (hqeq ▸ hq.2.1).right_of_append
    have hpreu_nd : (pre ++ [u]).Nodup := (hqeq_assoc ▸ hq.1).of_append_left
    have hpreu_ch : (pre ++ [u]).IsChain H.Adj := (hqeq_assoc ▸ hq.2.1).left_of_append
    have hupre_nd : (u :: pre.reverse).Nodup := by
      have hrev := List.nodup_reverse.mpr hpreu_nd
      simpa using hrev
    have hupre_ch : (u :: pre.reverse).IsChain H.Adj := by
      have hrev : (pre ++ [u]).reverse.IsChain (fun a b => H.Adj b a) :=
        List.isChain_reverse.mpr hpreu_ch
      have hsym : (fun a b => H.Adj b a) = H.Adj :=
        funext fun a => funext fun b => propext (H.adj_comm b a)
      rw [hsym] at hrev
      simpa using hrev
    have hsuf_last : suf.getLast hsuf_ne ∈ Z := by
      rcases hq.2.2.2.2.1 with ⟨z2, hz2Z, hz2l⟩
      have hgl : q.getLast? = some (suf.getLast hsuf_ne) := by
        rw [hqeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u suf),
          List.getLast?_cons_of_ne_nil hsuf_ne, List.getLast?_eq_some_getLast hsuf_ne]
      rw [hgl, Option.some.injEq] at hz2l
      exact hz2l ▸ hz2Z
    have hpre_rev_ne : pre.reverse ≠ [] := by simpa using hpre_ne
    have hpre_last : pre.reverse.getLast hpre_rev_ne ∈ Z := by
      rcases hq.2.2.2.1 with ⟨z1, hz1Z, hz1h⟩
      have hhd : q.head? = some (pre.head hpre_ne) := by
        rw [hqeq, List.head?_append_of_ne_nil _ hpre_ne, List.head?_eq_some_head hpre_ne]
      rw [hhd, Option.some.injEq] at hz1h
      have hgl : pre.reverse.getLast hpre_rev_ne = pre.head hpre_ne :=
        List.getLast_reverse hpre_rev_ne
      rw [hgl, hz1h]
      exact hz1Z
    have hqne : q ≠ [] := by intro h; have := hq.2.2.1; simp [h] at this
    have hmem_int : ∀ w : W, w ∈ q → w ≠ q.head hqne → w ≠ q.getLast hqne → w ∈ q.tail.dropLast := by
      intro w hw hne1 hne2
      have hdec := list_decomp_of_two_le hq.2.2.1
      rw [hdec] at hw
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hmid | rfl
      · exact absurd rfl hne1
      · exact hmid
      · exact absurd rfl hne2
    have hqhead : q.head hqne = pre.head hpre_ne := by
      have h1 : q.head? = some (pre.head hpre_ne) := by
        rw [hqeq, List.head?_append_of_ne_nil _ hpre_ne, List.head?_eq_some_head hpre_ne]
      exact Option.some.inj ((List.head?_eq_some_head hqne).symm.trans h1)
    have hqlast : q.getLast hqne = suf.getLast hsuf_ne := by
      have h1 : q.getLast? = some (suf.getLast hsuf_ne) := by
        rw [hqeq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u suf),
          List.getLast?_cons_of_ne_nil hsuf_ne, List.getLast?_eq_some_getLast hsuf_ne]
      exact Option.some.inj ((List.getLast?_eq_some_getLast hqne).symm.trans h1)
    have hsuf_drop : ∀ w ∈ suf.dropLast, w ∉ Z := by
      intro w hw
      have hwsuf : w ∈ suf := List.mem_of_mem_dropLast hw
      have hwq : w ∈ q := by rw [hqeq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hwsuf)
      have hne1 : w ≠ q.head hqne := by
        rw [hqhead]
        intro heq
        have hp : pre.head hpre_ne ∈ pre := List.head_mem hpre_ne
        have hdisj := List.disjoint_of_nodup_append (hqeq ▸ hq.1)
        exact hdisj hp (heq ▸ List.mem_cons_of_mem _ hwsuf)
      have hne2 : w ≠ q.getLast hqne := by
        rw [hqlast]
        intro heq
        have hsuf_nd : suf.Nodup := (List.nodup_cons.mp husuf_nd).2
        have hsdec : suf = suf.dropLast ++ [suf.getLast hsuf_ne] :=
          (List.dropLast_append_getLast hsuf_ne).symm
        rw [hsdec] at hsuf_nd
        exact List.disjoint_of_nodup_append hsuf_nd hw (heq ▸ List.mem_singleton_self _)
      exact hq.2.2.2.2.2 w (hmem_int w hwq hne1 hne2)
    have hpre_drop : ∀ w ∈ pre.reverse.dropLast, w ∉ Z := by
      intro w hw
      have hwpre : w ∈ pre := List.mem_reverse.mp (List.mem_of_mem_dropLast hw)
      have hwq : w ∈ q := by rw [hqeq]; exact List.mem_append_left _ hwpre
      have hne1 : w ≠ q.head hqne := by
        rw [hqhead]
        intro heq
        have hrev_nd : pre.reverse.Nodup := (List.nodup_cons.mp hupre_nd).2
        have hrdec : pre.reverse = pre.reverse.dropLast ++ [pre.reverse.getLast hpre_rev_ne] :=
          (List.dropLast_append_getLast hpre_rev_ne).symm
        rw [hrdec] at hrev_nd
        have hgl : pre.reverse.getLast hpre_rev_ne = pre.head hpre_ne :=
          List.getLast_reverse hpre_rev_ne
        exact List.disjoint_of_nodup_append hrev_nd hw (by rw [hgl, heq]; exact List.mem_singleton_self _)
      have hne2 : w ≠ q.getLast hqne := by
        rw [hqlast]
        intro heq
        have hs : suf.getLast hsuf_ne ∈ suf := List.getLast_mem hsuf_ne
        have hdisj := List.disjoint_of_nodup_append (hqeq ▸ hq.1)
        exact hdisj hwpre (heq ▸ List.mem_cons_of_mem _ hs)
      exact hq.2.2.2.2.2 w (hmem_int w hwq hne1 hne2)
    exact ⟨pre, suf, hpre_ne, hsuf_ne, hqeq, husuf_nd, husuf_ch, hupre_nd, hupre_ch,
      hsuf_last, hpre_last, hsuf_drop, hpre_drop⟩
  obtain ⟨pre1, suf1, hpre1_ne, hsuf1_ne, hq1eq, hs1_nd, hs1_ch, hp1_nd, hp1_ch,
    hs1_Z, hp1_Z, hs1_drop, hp1_drop⟩ := hsplit hq1 hu1
  obtain ⟨pre2, suf2, hpre2_ne, hsuf2_ne, hq2eq, hs2_nd, hs2_ch, hp2_nd, hp2_ch,
    hs2_Z, hp2_Z, hs2_drop, hp2_drop⟩ := hsplit hq2 hu2
  have hpre1r_ne : pre1.reverse ≠ [] := by simpa using hpre1_ne
  have hpre2r_ne : pre2.reverse ≠ [] := by simpa using hpre2_ne
  let a1 : W := pre1.reverse.head hpre1r_ne
  let b1 : W := suf1.head hsuf1_ne
  let a2 : W := pre2.reverse.head hpre2r_ne
  let b2 : W := suf2.head hsuf2_ne
  have hadj_head : ∀ {l : List W} (hl : l ≠ []), (u :: l).IsChain H.Adj → H.Adj u (l.head hl) := by
    intro l hl hch
    cases l with
    | nil => exact absurd rfl hl
    | cons x xs => exact (List.isChain_cons_cons.mp hch).1
  have hadj_a1 : H.Adj u a1 := hadj_head hpre1r_ne hp1_ch
  have hadj_b1 : H.Adj u b1 := hadj_head hsuf1_ne hs1_ch
  have hadj_a2 : H.Adj u a2 := hadj_head hpre2r_ne hp2_ch
  have hadj_b2 : H.Adj u b2 := hadj_head hsuf2_ne hs2_ch
  have ha1b1 : a1 ≠ b1 := by
    intro heq
    have ha1_mem : a1 ∈ pre1 := List.mem_reverse.mp (List.head_mem hpre1r_ne)
    have hb1_mem : b1 ∈ suf1 := List.head_mem hsuf1_ne
    have hdisj := List.disjoint_of_nodup_append (hq1eq ▸ hq1.1)
    exact hdisj ha1_mem (heq ▸ List.mem_cons_of_mem _ hb1_mem)
  have ha2b2 : a2 ≠ b2 := by
    intro heq
    have ha2_mem : a2 ∈ pre2 := List.mem_reverse.mp (List.head_mem hpre2r_ne)
    have hb2_mem : b2 ∈ suf2 := List.head_mem hsuf2_ne
    have hdisj := List.disjoint_of_nodup_append (hq2eq ▸ hq2.1)
    exact hdisj ha2_mem (heq ▸ List.mem_cons_of_mem _ hb2_mem)
  -- Since `H.degree u ≤ 2`, `{a1, b1} = H.neighborFinset u = {a2, b2}`.
  have hnb1 : H.neighborFinset u = {a1, b1} := by
    have hsub : ({a1, b1} : Finset W) ⊆ H.neighborFinset u := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({a1, b1} : Finset W).card = 2 := Finset.card_pair ha1b1
    have hle : (H.neighborFinset u).card ≤ 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u huZ
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have ha2_in : a2 ∈ ({a1, b1} : Finset W) := by
    rw [← hnb1, SimpleGraph.mem_neighborFinset]; exact hadj_a2
  have hb2_in : b2 ∈ ({a1, b1} : Finset W) := by
    rw [← hnb1, SimpleGraph.mem_neighborFinset]; exact hadj_b2
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha2_in hb2_in
  rcases ha2_in with ha_eq | ha_eq <;> rcases hb2_in with hb_eq | hb_eq
  · exact absurd (ha_eq.trans hb_eq.symm) ha2b2
  · left
    have hsuf_eq : suf1 = suf2 :=
      zThread_forward_unique hdeg hs1_nd hs1_ch hs2_nd hs2_ch hsuf1_ne hsuf2_ne hb_eq.symm
        hs1_Z hs2_Z hs1_drop hs2_drop
    have hpre_rev_eq : pre1.reverse = pre2.reverse :=
      zThread_forward_unique hdeg hp1_nd hp1_ch hp2_nd hp2_ch hpre1r_ne hpre2r_ne ha_eq.symm
        hp1_Z hp2_Z hp1_drop hp2_drop
    have hpre_eq : pre1 = pre2 := List.reverse_injective hpre_rev_eq
    rw [hq1eq, hq2eq, hpre_eq, hsuf_eq]
  · right
    have hsuf_eq : suf1 = pre2.reverse :=
      zThread_forward_unique hdeg hs1_nd hs1_ch hp2_nd hp2_ch hsuf1_ne hpre2r_ne ha_eq.symm
        hs1_Z hp2_Z hs1_drop hp2_drop
    have hpre_rev_eq : pre1.reverse = suf2 :=
      zThread_forward_unique hdeg hp1_nd hp1_ch hs2_nd hs2_ch hpre1r_ne hsuf2_ne hb_eq.symm
        hp1_Z hs2_Z hp1_drop hs2_drop
    have hpre_eq : pre1 = suf2.reverse := by
      have := congrArg List.reverse hpre_rev_eq
      simpa using this
    rw [hq1eq, hq2eq, hpre_eq, hsuf_eq]
    simp [List.append_assoc]
  · exact absurd (ha_eq.trans hb_eq.symm) ha2b2

omit [Fintype W] [DecidableEq W] in
/-- Reversal of a `Z`-thread is a `Z`-thread. -/
lemma isZThread_reverse {H : SimpleGraph W} {Z : Finset W} {q : List W}
    (hq : IsZThread H Z q) : IsZThread H Z q.reverse := by
  refine ⟨List.nodup_reverse.mpr hq.1, ?_, by simpa using hq.2.2.1,
    ?_, ?_, fun w hw => ?_⟩
  · have hc := List.isChain_reverse.mpr hq.2.1
    have hsym : (fun a b => H.Adj b a) = H.Adj :=
      funext fun a => funext fun b => propext (H.adj_comm b a)
    rwa [hsym] at hc
  · rcases hq.2.2.2.2.1 with ⟨z2, hz2Z, hz2⟩
    exact ⟨z2, hz2Z, by simpa [List.head?_reverse] using hz2⟩
  · rcases hq.2.2.2.1 with ⟨z1, hz1Z, hz1⟩
    exact ⟨z1, hz1Z, by simpa [List.getLast?_reverse] using hz1⟩
  · have hdec := list_decomp_of_two_le hq.2.2.1
    have hrev_dec : q.reverse =
        q.getLast (by intro h; have := hq.2.2.1; simp [h] at this) ::
        (q.tail.dropLast.reverse ++ [q.head (by intro h; have := hq.2.2.1; simp [h] at this)]) := by
      conv_lhs => rw [hdec]
      simp
    have htd : q.reverse.tail.dropLast = q.tail.dropLast.reverse := by
      rw [hrev_dec]
      simp [List.dropLast_append_of_ne_nil]
    rw [htd, List.mem_reverse] at hw
    exact hq.2.2.2.2.2 w hw

/-- Shortcut simple graph on `↥Z` whose edges correspond to `Z`-threads in `H`. -/
def zThreadShortcutGraph (H : SimpleGraph W) (Z : Finset W) : SimpleGraph ↥Z where
  Adj a b := a ≠ b ∧ ∃ q : List W, IsZThread H Z q ∧
    q.head? = some a.1 ∧ q.getLast? = some b.1
  symm := ⟨fun _ _ ⟨hne, q, hq, h1, h2⟩ =>
    ⟨hne.symm, q.reverse, isZThread_reverse hq,
      by simpa [List.head?_reverse] using h2, by simpa [List.getLast?_reverse] using h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype W] in
/-- The shortcut graph on `↥Z` is connected whenever `H` connects all pairs of terminals in `Z`. -/
lemma zThreadShortcutGraph_connected (H : SimpleGraph W) (Z : Finset W) (hZne : Z.Nonempty)
    (hreach : ∀ z1 ∈ Z, ∀ z2 ∈ Z, H.Reachable z1 z2) :
    (zThreadShortcutGraph H Z).Connected := by
  have : Nonempty ↥Z := ⟨⟨hZne.choose, hZne.choose_spec⟩⟩
  let S := zThreadShortcutGraph H Z
  have hpath_reach : ∀ (n : ℕ) (l : List W) (a b : ↥Z),
      l.length ≤ n → l.Nodup → l.IsChain H.Adj → 1 ≤ l.length →
      l.head? = some a.1 → l.getLast? = some b.1 → S.Reachable a b := by
    intro n
    induction n with
    | zero => intro l _ _ hle _ _ h1; omega
    | succ k ih =>
      intro l a b hlen hnd hch h1 hhd hgl
      by_cases hl1 : l.length = 1
      · cases l with
        | nil => simp at hl1
        | cons x t =>
          cases t with
          | nil =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            simp only [List.getLast?_singleton, Option.some.injEq] at hgl
            have : a = b := Subtype.ext (hhd.symm.trans hgl)
            rw [this]
          | cons _ _ => simp at hl1
      · have h2 : 2 ≤ l.length := by omega
        by_cases hintZ : ∃ w ∈ l.tail.dropLast, w ∈ Z
        · obtain ⟨w, hw_int, hwZ⟩ := hintZ
          have hw_mem : w ∈ l := List.mem_of_mem_tail (List.mem_of_mem_dropLast hw_int)
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hw_mem
          have hidx_pos : 0 < idx := by
            by_contra h0
            have hi0 : idx = 0 := by omega
            subst hi0
            have hlne : l ≠ [] := by intro h; simp [h] at h2
            have hweq : w = l.head hlne := by rw [List.head_eq_getElem_zero, hidx_eq]
            cases hleq : l with
            | nil => exact hlne hleq
            | cons x t =>
              simp only [hleq, List.head_cons, List.tail_cons] at hweq hw_int
              have hnd' := hleq ▸ hnd
              exact (List.nodup_cons.mp hnd').1 (hweq ▸ List.mem_of_mem_dropLast hw_int)
          have hidx_last : idx < l.length - 1 := by
            by_contra hge
            have hilast : idx = l.length - 1 := by omega
            have hlne : l ≠ [] := by intro h; simp [h] at h2
            have hweq : w = l.getLast hlne := by
              rw [List.getLast_eq_getElem, ← hidx_eq]; congr 1
            have hdec := list_decomp_of_two_le h2
            have hnd_tail := (List.nodup_cons.mp (hdec ▸ hnd)).2
            exact List.disjoint_of_nodup_append hnd_tail hw_int (hweq ▸ List.mem_singleton_self _)
          let l1 := l.take (idx + 1)
          let l2 := l.drop idx
          have hl1_len : l1.length = idx + 1 := List.length_take_of_le (by omega)
          have hl2_len : l2.length = l.length - idx := List.length_drop
          have hl1_ne : l1 ≠ [] := by intro h; have := congrArg List.length h; simp [hl1_len] at this
          have hl2_ne : l2 ≠ [] := by intro h; have := congrArg List.length h; simp [hl2_len] at this; omega
          have hl1_hd : l1.head? = some a.1 := by
            rw [List.head?_eq_some_head hl1_ne, List.head_eq_getElem_zero]
            have : l1[0] = l[0] := List.getElem_take
            rw [this, ← List.head_eq_getElem_zero (by intro h; simp [h] at h2),
              ← Option.some.inj (hhd.symm.trans (List.head?_eq_some_head _))]
          have hl1_gl : l1.getLast? = some w := by
            rw [List.getLast?_eq_some_getLast hl1_ne, List.getLast_eq_getElem]
            congr 1
            have : l1[l1.length - 1] = l[idx] := by
              have h1 : l1[l1.length - 1] = l[l1.length - 1]'(by rw [hl1_len]; omega) := List.getElem_take
              rw [h1]; congr 1; omega
            rw [this, hidx_eq]
          have hl2_hd : l2.head? = some w := by
            rw [List.head?_eq_some_head hl2_ne, List.head_eq_getElem_zero]
            congr 1
            simp only [l2, List.getElem_drop, add_zero, hidx_eq]
          have hl2_gl : l2.getLast? = some b.1 := by
            rw [List.getLast?_eq_some_getLast hl2_ne, List.getLast_eq_getElem]
            have hgl' : b.1 = l.getLast (by intro h; simp [h] at h2) :=
              Option.some.inj (hgl.symm.trans (List.getLast?_eq_some_getLast _))
            rw [hgl', List.getLast_eq_getElem]
            congr 1
            have h2' : l2[l2.length - 1] = l[idx + (l2.length - 1)]'(by rw [hl2_len]; omega) := List.getElem_drop
            rw [h2']; congr 1; omega
          have hl1_le : l1.length ≤ k := by rw [hl1_len]; omega
          have hl1_ge : 1 ≤ l1.length := by rw [hl1_len]; omega
          have hl2_le : l2.length ≤ k := by rw [hl2_len]; omega
          have hl2_ge : 1 ≤ l2.length := by rw [hl2_len]; omega
          have hr1 : S.Reachable a ⟨w, hwZ⟩ :=
            ih l1 a ⟨w, hwZ⟩ hl1_le hnd.take (hch.take _) hl1_ge hl1_hd hl1_gl
          have hr2 : S.Reachable ⟨w, hwZ⟩ b :=
            ih l2 ⟨w, hwZ⟩ b hl2_le hnd.drop (hch.drop _) hl2_ge hl2_hd hl2_gl
          exact hr1.trans hr2
        · push Not at hintZ
          have hab_ne : a ≠ b := by
            intro heq
            subst heq
            have hlne : l ≠ [] := by intro h; simp [h] at h2
            have hdec := list_decomp_of_two_le h2
            have hhd' : l.head hlne = a.1 := Option.some.inj ((List.head?_eq_some_head hlne).symm.trans hhd)
            have hgl' : l.getLast hlne = a.1 := Option.some.inj ((List.getLast?_eq_some_getLast hlne).symm.trans hgl)
            have hnd' := List.nodup_cons.mp (hdec ▸ hnd)
            exact hnd'.1 (by rw [hhd', ← hgl']; simp)
          have hthr : IsZThread H Z l :=
            ⟨hnd, hch, h2, ⟨a.1, a.2, hhd⟩, ⟨b.1, b.2, hgl⟩, hintZ⟩
          exact (show S.Adj a b from ⟨hab_ne, l, hthr, hhd, hgl⟩).reachable
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨w⟩ := hreach a.1 a.2 b.1 b.2
  let p := w.toPath
  have h1 : 1 ≤ p.1.support.length := by
    have := Walk.length_support p.1; omega
  have hhd : p.1.support.head? = some a.1 := by
    rw [List.head?_eq_some_head (Walk.support_ne_nil p.1), Walk.head_support]
  have hgl : p.1.support.getLast? = some b.1 := by
    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p.1), Walk.getLast_support]
  exact hpath_reach p.1.support.length p.1.support a b le_rfl p.2.support_nodup
    (Walk.isChain_adj_support p.1) h1 hhd hgl

end SubcubicThreadExtraction

section SequentialTrimming

variable {Etype Btype : Type*} {N : ℕ}

/-- A simple path in the nonterminal graph `(Etype ⊕ Btype)` whose endpoints are blocks belonging
to distinct cores in `Fin N`. -/
def IsBlockPath (AdjU : (Etype ⊕ Btype) → (Etype ⊕ Btype) → Prop) (blockCore : Btype → Fin N)
    (q : List (Etype ⊕ Btype)) : Prop :=
  q.Nodup ∧
  q.IsChain AdjU ∧
  2 ≤ q.length ∧
  ∃ b1 b2 : Btype, blockCore b1 ≠ blockCore b2 ∧
    q.head? = some (Sum.inr b1) ∧ q.getLast? = some (Sum.inr b2)

/-- A block-to-block simple path whose internal vertices all lie strictly in `Etype`. -/
def IsPureBlockPath (AdjU : (Etype ⊕ Btype) → (Etype ⊕ Btype) → Prop) (blockCore : Btype → Fin N)
    (q : List (Etype ⊕ Btype)) : Prop :=
  IsBlockPath AdjU blockCore q ∧ ∀ w ∈ q.tail.dropLast, ∃ e : Etype, w = Sum.inl e

/-- Endpoint graph on `Fin N` induced by a list of block paths. -/
def blockPathGraph (blockCore : Btype → Fin N) (L : List (List (Etype ⊕ Btype))) :
    SimpleGraph (Fin N) where
  Adj a b := a ≠ b ∧ ∃ q ∈ L, ∃ b1 b2 : Btype,
    q.head? = some (Sum.inr b1) ∧ q.getLast? = some (Sum.inr b2) ∧
    ((blockCore b1 = a ∧ blockCore b2 = b) ∨ (blockCore b1 = b ∧ blockCore b2 = a))
  symm := ⟨fun _ _ ⟨hne, q, hq, b1, b2, h1, h2, hdir⟩ =>
    ⟨hne.symm, q, hq, b1, b2, h1, h2, hdir.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- One-segment fundamental-cut extraction: any simple path from a block in `A` to a block outside
`A` contains a contiguous subpath from a block in `A` to a block outside `A` whose interior lies
strictly in `Etype`. -/
lemma one_segment_trim {AdjU : (Etype ⊕ Btype) → (Etype ⊕ Btype) → Prop}
    {blockCore : Btype → Fin N} (A : Finset (Fin N)) :
    ∀ (n : ℕ) (q : List (Etype ⊕ Btype)),
      q.length ≤ n → q.Nodup → q.IsChain AdjU → 2 ≤ q.length →
      (∃ b1 b2 : Btype, blockCore b1 ∈ A ∧ blockCore b2 ∉ A ∧
        q.head? = some (Sum.inr b1) ∧ q.getLast? = some (Sum.inr b2)) →
      ∃ q' : List (Etype ⊕ Btype),
        IsPureBlockPath AdjU blockCore q' ∧
        (∃ b1' b2' : Btype, blockCore b1' ∈ A ∧ blockCore b2' ∉ A ∧
          q'.head? = some (Sum.inr b1') ∧ q'.getLast? = some (Sum.inr b2')) ∧
        (∀ w ∈ q', w ∈ q) := by
  intro n
  induction n with
  | zero => intro q hle _ _ h2; omega
  | succ k ih =>
    intro q hlen hnd hch h2 ⟨b1, b2, hb1A, hb2A, hhd, hgl⟩
    by_cases hint : ∃ w ∈ q.tail.dropLast, ∃ bm : Btype, w = Sum.inr bm
    · obtain ⟨w, hw_int, bm, rfl⟩ := hint
      have hw_mem : Sum.inr bm ∈ q := List.mem_of_mem_tail (List.mem_of_mem_dropLast hw_int)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hw_mem
      have hidx_pos : 0 < idx := by
        by_contra h0
        have hi0 : idx = 0 := by omega
        subst hi0
        have hqne : q ≠ [] := by intro h; simp [h] at h2
        have hweq : Sum.inr bm = q.head hqne := by rw [List.head_eq_getElem_zero, hidx_eq]
        cases hqeq : q with
        | nil => exact hqne hqeq
        | cons x t =>
          simp only [hqeq, List.head_cons, List.tail_cons] at hweq hw_int
          exact (List.nodup_cons.mp (hqeq ▸ hnd)).1 (hweq ▸ List.mem_of_mem_dropLast hw_int)
      have hidx_last : idx < q.length - 1 := by
        by_contra hge
        have hilast : idx = q.length - 1 := by omega
        have hqne : q ≠ [] := by intro h; simp [h] at h2
        have hweq : Sum.inr bm = q.getLast hqne := by
          rw [List.getLast_eq_getElem, ← hidx_eq]; congr 1
        have hdec := list_decomp_of_two_le h2
        have hnd_tail := (List.nodup_cons.mp (hdec ▸ hnd)).2
        exact List.disjoint_of_nodup_append hnd_tail hw_int (hweq ▸ List.mem_singleton_self _)
      by_cases hbmA : blockCore bm ∈ A
      · -- Recurse on the right suffix `q.drop idx`.
        let qR := q.drop idx
        have hqR_len : qR.length = q.length - idx := List.length_drop
        have hqR_ne : qR ≠ [] := by intro h; have := congrArg List.length h; simp [hqR_len] at this; omega
        have hqR_hd : qR.head? = some (Sum.inr bm) := by
          rw [List.head?_eq_some_head hqR_ne, List.head_eq_getElem_zero]
          congr 1; simp only [qR, List.getElem_drop, add_zero, hidx_eq]
        have hqR_gl : qR.getLast? = some (Sum.inr b2) := by
          rw [List.getLast?_eq_some_getLast hqR_ne, List.getLast_eq_getElem]
          have hgl' : (Sum.inr b2 : Etype ⊕ Btype) = q.getLast (by intro h; simp [h] at h2) :=
            Option.some.inj (hgl.symm.trans (List.getLast?_eq_some_getLast _))
          rw [hgl', List.getLast_eq_getElem]
          congr 1
          have h2' : qR[qR.length - 1] = q[idx + (qR.length - 1)]'(by rw [hqR_len]; omega) := List.getElem_drop
          rw [h2']; congr 1; omega
        have hqR_le : qR.length ≤ k := by rw [hqR_len]; omega
        have hqR_ge : 2 ≤ qR.length := by rw [hqR_len]; omega
        obtain ⟨q', hq'pure, hq'ends, hq'sub⟩ :=
          ih qR hqR_le hnd.drop (hch.drop _) hqR_ge ⟨bm, b2, hbmA, hb2A, hqR_hd, hqR_gl⟩
        exact ⟨q', hq'pure, hq'ends, fun w hw => List.mem_of_mem_drop (hq'sub w hw)⟩
      · -- Recurse on the left prefix `q.take (idx + 1)`.
        let qL := q.take (idx + 1)
        have hqL_len : qL.length = idx + 1 := List.length_take_of_le (by omega)
        have hqL_ne : qL ≠ [] := by intro h; have := congrArg List.length h; simp [hqL_len] at this
        have hqL_hd : qL.head? = some (Sum.inr b1) := by
          rw [List.head?_eq_some_head hqL_ne, List.head_eq_getElem_zero]
          have : qL[0] = q[0] := List.getElem_take
          rw [this, ← List.head_eq_getElem_zero (by intro h; simp [h] at h2),
            ← Option.some.inj (hhd.symm.trans (List.head?_eq_some_head _))]
        have hqL_gl : qL.getLast? = some (Sum.inr bm) := by
          rw [List.getLast?_eq_some_getLast hqL_ne, List.getLast_eq_getElem]
          congr 1
          have : qL[qL.length - 1] = q[idx] := by
            have h1' : qL[qL.length - 1] = q[qL.length - 1]'(by rw [hqL_len]; omega) := List.getElem_take
            rw [h1']; congr 1; omega
          rw [this, hidx_eq]
        have hqL_le : qL.length ≤ k := by rw [hqL_len]; omega
        have hqL_ge : 2 ≤ qL.length := by rw [hqL_len]; omega
        obtain ⟨q', hq'pure, hq'ends, hq'sub⟩ :=
          ih qL hqL_le hnd.take (hch.take _) hqL_ge ⟨b1, bm, hb1A, hbmA, hqL_hd, hqL_gl⟩
        exact ⟨q', hq'pure, hq'ends, fun w hw => List.mem_of_mem_take (hq'sub w hw)⟩
    · -- No internal block vertex: `q` itself is pure!
      push Not at hint
      have hne_c : blockCore b1 ≠ blockCore b2 := fun h => hb2A (h ▸ hb1A)
      refine ⟨q, ⟨⟨hnd, hch, h2, b1, b2, hne_c, hhd, hgl⟩, fun w hw => ?_⟩,
        ⟨b1, b2, hb1A, hb2A, hhd, hgl⟩, fun _ hw => hw⟩
      cases w with
      | inl e => exact ⟨e, rfl⟩
      | inr bm => exact absurd rfl (hint (Sum.inr bm) hw bm)

/-- Sequential edge-by-edge fundamental-cut trimming: processes each block path in `todo`
one-by-one, updating the spanning tree on `Fin N` after each step while preserving global
vertex-disjointness and shrinking the total vertex footprint. -/
lemma sequential_trim_block_paths {AdjU : (Etype ⊕ Btype) → (Etype ⊕ Btype) → Prop}
    {blockCore : Btype → Fin N} (hN : 2 ≤ N) :
    ∀ (todo done : List (List (Etype ⊕ Btype))),
      (done ++ todo).length = N - 1 →
      (∀ q ∈ done ++ todo, IsBlockPath AdjU blockCore q) →
      (∀ q ∈ done, IsPureBlockPath AdjU blockCore q) →
      (blockPathGraph blockCore (done ++ todo)).Connected →
      (∀ i j : Fin (done ++ todo).length, i ≠ j →
        ∀ w, w ∈ (done ++ todo)[i] → w ∉ (done ++ todo)[j]) →
      ∃ res : List (List (Etype ⊕ Btype)),
        res.length = N - 1 ∧
        (∀ q ∈ res, IsPureBlockPath AdjU blockCore q) ∧
        (blockPathGraph blockCore res).IsTree ∧
        (∀ i j : Fin res.length, i ≠ j → ∀ w, w ∈ res[i] → w ∉ res[j]) ∧
        (∀ q ∈ res, ∀ w ∈ q, ∃ q0 ∈ done ++ todo, w ∈ q0) := by
  classical
  have htree_of_list : ∀ (L : List (List (Etype ⊕ Btype))),
      L.length = N - 1 →
      (∀ q ∈ L, IsBlockPath AdjU blockCore q) →
      (blockPathGraph blockCore L).Connected →
      (blockPathGraph blockCore L).IsTree := by
    intro L hlen hbp hconn
    let G := blockPathGraph blockCore L
    have hex : ∀ i : Fin L.length, ∃ b1 b2 : Btype, blockCore b1 ≠ blockCore b2 ∧
        L[i].head? = some (Sum.inr b1) ∧ L[i].getLast? = some (Sum.inr b2) :=
      fun i => (hbp L[i] (List.getElem_mem i.2)).2.2.2
    choose eb1 eb2 _ heb_hd heb_gl using hex
    let edgeOf : Fin L.length → Sym2 (Fin N) := fun i => s(blockCore (eb1 i), blockCore (eb2 i))
    have hsub : G.edgeFinset ⊆ Finset.univ.image edgeOf := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
        rcases hadj with ⟨_, q, hqL, b1, b2, h1, h2, hdir⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hqL
        refine Finset.mem_image.mpr ⟨⟨idx, hidx_lt⟩, Finset.mem_univ _, ?_⟩
        have hb1 : eb1 ⟨idx, hidx_lt⟩ = b1 := Sum.inr.inj (Option.some.inj ((heb_hd ⟨idx, hidx_lt⟩).symm.trans h1))
        have hb2 : eb2 ⟨idx, hidx_lt⟩ = b2 := Sum.inr.inj (Option.some.inj ((heb_gl ⟨idx, hidx_lt⟩).symm.trans h2))
        dsimp only [edgeOf]
        rw [hb1, hb2]
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    have hcard_le : G.edgeFinset.card ≤ N - 1 := by
      calc G.edgeFinset.card ≤ (Finset.univ.image edgeOf).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin L.length)).card := Finset.card_image_le
        _ = L.length := by simp
        _ = N - 1 := hlen
    exact (isTree_of_connected_card_edges_le (by omega : 1 ≤ N) G hconn hcard_le).1
  intro todo
  induction todo with
  | nil =>
    intro done hlen hbp hpure hconn hdisj
    have hlen' : done.length = N - 1 := by simpa using hlen
    have hbp' : ∀ q ∈ done, IsBlockPath AdjU blockCore q := by simpa using hbp
    have hconn' : (blockPathGraph blockCore done).Connected := by simpa using hconn
    refine ⟨done, hlen', hpure, htree_of_list done hlen' hbp' hconn', ?_, fun q hq w hw => ⟨q, by simpa using hq, hw⟩⟩
    intro i j hne w hwi hwj
    have hi : i.1 < (done ++ []).length := by simp [i.2]
    have hj : j.1 < (done ++ []).length := by simp [j.2]
    have hne' : (⟨i.1, hi⟩ : Fin (done ++ []).length) ≠ ⟨j.1, hj⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
    have hwi' : w ∈ (done ++ [])[i.1]'hi := by simpa using hwi
    have hwj' : w ∈ (done ++ [])[j.1]'hj := by simpa using hwj
    exact hdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne' w hwi' hwj'
  | cons q rest ih =>
    intro done hlen hbp hpure hconn hdisj
    let L := done ++ (q :: rest)
    have hTcur := htree_of_list L hlen hbp hconn
    have hqL : q ∈ L := List.mem_append_right done List.mem_cons_self
    have hqbp : IsBlockPath AdjU blockCore q := hbp q hqL
    obtain ⟨hqnd, hqch, hq2, b1, b2, hbne, hqhd, hqgl⟩ := hqbp
    have hadj_q : (blockPathGraph blockCore L).Adj (blockCore b1) (blockCore b2) :=
      ⟨hbne, q, hqL, b1, b2, hqhd, hqgl, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨haA, hbA, hrejoin⟩ := tree_delete_edge_rejoin hTcur hadj_q
    let Tminus := (blockPathGraph blockCore L).deleteEdges {s(blockCore b1, blockCore b2)}
    let A := Finset.univ.filter (fun x : Fin N => Tminus.Reachable (blockCore b1) x)
    obtain ⟨q', hq'pure, ⟨b1', b2', hb1'A, hb2'A, hq'hd, hq'gl⟩, hq'sub⟩ :=
      one_segment_trim (AdjU := AdjU) (blockCore := blockCore) A q.length q le_rfl hqnd hqch hq2
        ⟨b1, b2, haA, hbA, hqhd, hqgl⟩
    let done' := q' :: done
    let L' := done' ++ rest
    have hL'len : L'.length = N - 1 := by
      simp only [L', done', List.cons_append, List.length_cons, List.length_append] at hlen ⊢
      omega
    have hTminus_le : Tminus ≤ blockPathGraph blockCore (done ++ rest) := by
      intro u v huv
      obtain ⟨⟨huv_ne, p, hpL, c1, c2, hc1, hc2, hdir⟩, hne_edge⟩ :=
        SimpleGraph.deleteEdges_adj.mp huv
      refine ⟨huv_ne, p, ?_, c1, c2, hc1, hc2, hdir⟩
      obtain ⟨idx, hidx_lt, hp_eq⟩ := List.mem_iff_getElem.mp hpL
      by_cases hidx_q : idx = done.length
      · exfalso
        have hpq : p = q := by rw [← hp_eq]; simp [L, hidx_q]
        subst hpq
        have hc1' : c1 = b1 := Sum.inr.inj (Option.some.inj (hc1.symm.trans hqhd))
        have hc2' : c2 = b2 := Sum.inr.inj (Option.some.inj (hc2.symm.trans hqgl))
        subst hc1'; subst hc2'
        apply hne_edge
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
      · rw [← hp_eq]
        by_cases hlt : idx < done.length
        · have : L[idx] = done[idx] := List.getElem_append_left hlt
          rw [this]; exact List.mem_append_left rest (List.getElem_mem hlt)
        · have hidx_qrest : idx - done.length < (q :: rest).length := by
            simp only [L, List.length_append] at hidx_lt; omega
          have hidx' : idx - done.length - 1 < rest.length := by
            simp only [L, List.length_append, List.length_cons] at hidx_lt; omega
          have hget : L[idx] = rest[idx - done.length - 1]'hidx' := by
            have h1 : L[idx] = (q :: rest)[idx - done.length]'hidx_qrest :=
              List.getElem_append_right (by omega)
            rw [h1]
            have h2 : (q :: rest)[idx - done.length]'hidx_qrest =
                (q :: rest)[(idx - done.length - 1) + 1]'(by simp; omega) := by
              congr 1; omega
            rw [h2, List.getElem_cons_succ]
          rw [hget]; exact List.mem_append_right done (List.getElem_mem hidx')
    have hL'conn : (blockPathGraph blockCore L').Connected := by
      have hconn_new := hrejoin (blockCore b1') (blockCore b2') hb1'A hb2'A
      refine SimpleGraph.Connected.mono ?_ hconn_new
      intro u v huv
      rcases huv with hTm | hnew
      · obtain ⟨hne, p, hp, c1, c2, h1, h2, hdir⟩ := hTminus_le hTm
        refine ⟨hne, p, ?_, c1, c2, h1, h2, hdir⟩
        simp only [L', done', List.cons_append, List.mem_cons]
        exact Or.inr hp
      · obtain ⟨heq_e, huv_ne⟩ := hnew
        refine ⟨huv_ne, q', List.mem_cons_self, b1', b2', hq'hd, hq'gl, ?_⟩
        rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    have hL_len_eq : L.length = done.length + rest.length + 1 := by
      simp only [L, List.length_append, List.length_cons]; omega
    have hL'_len_eq : L'.length = done.length + rest.length + 1 := by
      simp only [L', done', List.cons_append, List.length_cons, List.length_append]
    let origIdx : Fin L'.length → Fin L.length := fun i =>
      if h0 : i.1 = 0 then ⟨done.length, by omega⟩
      else if hlt : i.1 ≤ done.length then ⟨i.1 - 1, by omega⟩
      else ⟨i.1, by have := i.2; omega⟩
    have horig_inj : Function.Injective origIdx := by
      intro i j hij
      dsimp only [origIdx] at hij
      split_ifs at hij with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (by omega)
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega
      · have := congrArg Fin.val hij; dsimp at this; omega
      · exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
    have horig_sub : ∀ (i : Fin L'.length) (w : Etype ⊕ Btype), w ∈ L'[i] → w ∈ L[origIdx i] := by
      intro i w hw
      have hi_lt : i.1 < L'.length := i.2
      dsimp only [origIdx]
      split_ifs with h0 hlt
      · have hi0 : L'[i.1]'hi_lt = q' := by
          have : L'[i.1]'hi_lt = (q' :: (done ++ rest))[0] := by
            simp only [L', done', List.cons_append]; congr 1
          exact this
        have hLq : L[done.length]'(by omega) = q := by simp [L]
        change w ∈ L'[i.1]'hi_lt at hw
        rw [hi0] at hw
        change w ∈ L[done.length]'(by omega)
        rw [hLq]
        exact hq'sub w hw
      · have hm_lt : i.1 - 1 < done.length := by omega
        have h1 : L'[i.1]'hi_lt = done[i.1 - 1]'hm_lt := by
          have hstep : L'[i.1]'hi_lt = (q' :: (done ++ rest))[i.1 - 1 + 1]'(by simp; omega) := by
            simp only [L', done', List.cons_append]; congr 1; omega
          rw [hstep, List.getElem_cons_succ, List.getElem_append_left hm_lt]
        have h2 : L[i.1 - 1]'(by omega) = done[i.1 - 1]'hm_lt := List.getElem_append_left hm_lt
        change w ∈ L'[i.1]'hi_lt at hw
        rw [h1] at hw
        change w ∈ L[i.1 - 1]'(by omega)
        rwa [h2]
      · have hr_lt : i.1 - 1 - done.length < rest.length := by omega
        have h1 : L'[i.1]'hi_lt = rest[i.1 - 1 - done.length]'hr_lt := by
          have hstep : L'[i.1]'hi_lt = (q' :: (done ++ rest))[i.1 - 1 + 1]'(by simp; omega) := by
            simp only [L', done', List.cons_append]; congr 1; omega
          rw [hstep, List.getElem_cons_succ, List.getElem_append_right (by omega)]
        have h2 : L[i.1]'(by omega) = rest[i.1 - 1 - done.length]'hr_lt := by
          have ha : L[i.1]'(by omega) = (q :: rest)[i.1 - done.length]'(by simp; omega) :=
            List.getElem_append_right (by omega)
          rw [ha]
          have hsub_eq : i.1 - done.length = (i.1 - 1 - done.length) + 1 := by omega
          have hstep2 : (q :: rest)[i.1 - done.length]'(by simp; omega) =
              (q :: rest)[(i.1 - 1 - done.length) + 1]'(by simp; omega) := by congr 1
          rw [hstep2, List.getElem_cons_succ]
        change w ∈ L'[i.1]'hi_lt at hw
        rw [h1] at hw
        change w ∈ L[i.1]'(by omega)
        rwa [h2]
    have hL'disj : ∀ i j : Fin L'.length, i ≠ j → ∀ w, w ∈ L'[i] → w ∉ L'[j] := fun i j hne w hwi hwj =>
      hdisj (origIdx i) (origIdx j) (fun h => hne (horig_inj h)) w (horig_sub i w hwi) (horig_sub j w hwj)
    have hL'bp : ∀ p ∈ L', IsBlockPath AdjU blockCore p := by
      intro p hp
      simp only [L', done', List.cons_append, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hq'pure.1
      · rcases List.mem_append.mp hp' with hd | hr
        · exact hbp p (List.mem_append_left _ hd)
        · exact hbp p (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
    have hdone'pure : ∀ p ∈ done', IsPureBlockPath AdjU blockCore p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpd
      · exact hq'pure
      · exact hpure p hpd
    obtain ⟨res, hres_len, hres_pure, hres_tree, hres_disj, hres_sub⟩ :=
      ih done' hL'len hL'bp hdone'pure hL'conn hL'disj
    refine ⟨res, hres_len, hres_pure, hres_tree, hres_disj, fun p hp w hw => ?_⟩
    obtain ⟨q0, hq0L', hwq0⟩ := hres_sub p hp w hw
    simp only [done', List.cons_append, List.mem_cons] at hq0L'
    rcases hq0L' with rfl | hq0'
    · exact ⟨q, hqL, hq'sub w hwq0⟩
    · rcases List.mem_append.mp hq0' with hd | hr
      · exact ⟨q0, List.mem_append_left _ hd, hwq0⟩
      · exact ⟨q0, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hwq0⟩

end SequentialTrimming

section SingletonBlockTreeRounding

variable {V : Type u} [Fintype V] [DecidableEq V]

open Classical in
/-- Extract a spanning tree of `N - 1` pairwise vertex-disjoint pure block paths from a single
`Z`-connector `H ≤ Gplus` whose nonterminals have degree `≤ 2`. -/
private theorem extract_pure_block_tree
    {Etype Btype : Type*} [Fintype Etype] [DecidableEq Etype] [Fintype Btype] [DecidableEq Btype]
    {N : ℕ} (hN : 2 ≤ N)
    (AdjU : (Etype ⊕ Btype) → (Etype ⊕ Btype) → Prop)
    (blockCore : Btype → Fin N)
    (Gplus H : SimpleGraph (Fin N ⊕ (Etype ⊕ Btype)))
    (hH_le_G : H ≤ Gplus)
    (hG_inl_inl : ∀ i j : Fin N, ¬ Gplus.Adj (Sum.inl i) (Sum.inl j))
    (hG_inl_inr : ∀ (i : Fin N) (u : Etype ⊕ Btype),
      Gplus.Adj (Sum.inl i) (Sum.inr u) → ∃ b : Btype, u = Sum.inr b ∧ blockCore b = i)
    (hG_inr_inr : ∀ w1 w2 : Etype ⊕ Btype, Gplus.Adj (Sum.inr w1) (Sum.inr w2) → AdjU w1 w2)
    (hH_reach : ∀ z1 ∈ (Finset.univ.image Sum.inl : Finset (Fin N ⊕ (Etype ⊕ Btype))),
      ∀ z2 ∈ (Finset.univ.image Sum.inl : Finset (Fin N ⊕ (Etype ⊕ Btype))), H.Reachable z1 z2)
    (hH_deg2 : ∀ u : Etype ⊕ Btype, H.degree (Sum.inr u) ≤ 2) :
    ∃ res : List (List (Etype ⊕ Btype)),
      res.length = N - 1 ∧
      (∀ q ∈ res, IsPureBlockPath AdjU blockCore q) ∧
      (blockPathGraph blockCore res).IsTree ∧
      (∀ i1 i2 : Fin res.length, i1 ≠ i2 → ∀ u, u ∈ res[i1] → u ∉ res[i2]) ∧
      (∀ q ∈ res, ∀ u ∈ q, 0 < H.degree (Sum.inr u)) := by
  classical
  let U := Etype ⊕ Btype
  let W := Fin N ⊕ U
  let Z : Finset W := Finset.univ.image Sum.inl
  have hZcard : 2 ≤ Z.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact hN
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let S_Z : SimpleGraph ↥Z := zThreadShortcutGraph H Z
  have hSZ_conn : S_Z.Connected :=
    zThreadShortcutGraph_connected H Z (Finset.card_pos.mp (by omega)) hH_reach
  let eZ : Fin N ≃ ↥Z :=
    { toFun := fun i => ⟨Sum.inl i, Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)⟩
      invFun := fun z =>
        match h : z.1 with
        | Sum.inl i => i
        | Sum.inr u => False.elim (by
            have hz := z.2
            rw [h] at hz
            rcases Finset.mem_image.mp hz with ⟨_, _, heq⟩
            exact Sum.inl_ne_inr heq)
      left_inv := fun i => rfl
      right_inv := fun z => by
        rcases z with ⟨w, hw⟩
        cases w with
        | inl i => rfl
        | inr u =>
          exfalso
          rcases Finset.mem_image.mp hw with ⟨_, _, heq⟩
          exact Sum.inl_ne_inr heq }
  let S_N : SimpleGraph (Fin N) := S_Z.comap eZ
  let isoZ : S_N ≃g S_Z := { toEquiv := eZ, map_rel_iff' := fun {_ _} => Iff.rfl }
  have hSN_conn : S_N.Connected := isoZ.connected_iff.mpr hSZ_conn
  obtain ⟨T0, hT0le, hT0tree⟩ := exists_spanning_tree S_N hSN_conn
  have hT0card : T0.edgeFinset.card = N - 1 := by
    have := hT0tree.card_edgeFinset
    simp only [Fintype.card_fin] at this
    omega
  let edgeList : List (Sym2 (Fin N)) := T0.edgeFinset.toList
  have hedgeList_nd : edgeList.Nodup := Finset.nodup_toList _
  have hedgeList_len : edgeList.length = N - 1 := by rw [Finset.length_toList, hT0card]
  have hstrip : ∀ e : Sym2 (Fin N), e ∈ T0.edgeFinset →
      ∃ (qW : List W) (qU : List U) (a b : Fin N),
        e = s(a, b) ∧ a ≠ b ∧
        IsZThread H Z qW ∧ qW.head? = some (Sum.inl a) ∧ qW.getLast? = some (Sum.inl b) ∧
        qW.tail.dropLast = qU.map Sum.inr ∧
        IsBlockPath AdjU blockCore qU ∧
        (∃ b1 b2 : Btype, blockCore b1 = a ∧ blockCore b2 = b ∧
          qU.head? = some (Sum.inr b1) ∧ qU.getLast? = some (Sum.inr b2)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : S_N.Adj a b := hT0le (SimpleGraph.mem_edgeFinset.mp he)
      obtain ⟨hne_z, qW, hqW, hhdW, hglW⟩ := hadj
      have hab : a ≠ b := fun h => hne_z (congrArg eZ h)
      have hint_inr : ∀ w ∈ qW.tail.dropLast, ∃ u : U, w = Sum.inr u := by
        intro w hw
        cases w with
        | inl c =>
          exact absurd (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ c))
            (hqW.2.2.2.2.2 (Sum.inl c) hw)
        | inr u => exact ⟨u, rfl⟩
      have hex_lift : ∀ l : List W, (∀ w ∈ l, ∃ u : U, w = Sum.inr u) →
          ∃ lU : List U, l = lU.map Sum.inr := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons x t iht =>
          intro hall
          obtain ⟨u, rfl⟩ := hall x List.mem_cons_self
          obtain ⟨tU, htU⟩ := iht (fun y hy => hall y (List.mem_cons_of_mem _ hy))
          exact ⟨u :: tU, by simp [htU]⟩
      obtain ⟨qU, hqU_map⟩ := hex_lift qW.tail.dropLast hint_inr
      have hqW_ne : qW ≠ [] := by intro h; have := hqW.2.2.1; simp [h] at this
      have hqW_dec := list_decomp_of_two_le hqW.2.2.1
      have hqW_hd' : qW.head hqW_ne = Sum.inl a :=
        Option.some.inj ((List.head?_eq_some_head hqW_ne).symm.trans hhdW)
      have hqW_gl' : qW.getLast hqW_ne = Sum.inl b :=
        Option.some.inj ((List.getLast?_eq_some_getLast hqW_ne).symm.trans hglW)
      have hqW_eq : qW = Sum.inl a :: qU.map Sum.inr ++ [Sum.inl b] := by
        rw [← hqU_map, ← hqW_hd', ← hqW_gl']; exact hqW_dec
      have hqW_Gch : qW.IsChain Gplus.Adj := hqW.2.1.imp fun _ _ h => hH_le_G h
      rw [hqW_eq] at hqW_Gch
      have hqU_ne : qU ≠ [] := by
        intro hemp
        rw [hemp] at hqW_Gch
        simp only [List.map_nil, List.cons_append, List.nil_append, List.isChain_cons_cons] at hqW_Gch
        exact hG_inl_inl a b hqW_Gch.1
      have hqU_hd_block : ∃ b1 : Btype, blockCore b1 = a ∧ qU.head? = some (Sum.inr b1) := by
        cases hqU_eq : qU with
        | nil => exact absurd hqU_eq hqU_ne
        | cons u0 restU =>
          rw [hqU_eq] at hqW_Gch
          simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hqW_Gch
          obtain ⟨b1, rfl, hb1⟩ := hG_inl_inr a u0 hqW_Gch.1
          exact ⟨b1, hb1, rfl⟩
      have hqU_gl_block : ∃ b2 : Btype, blockCore b2 = b ∧ qU.getLast? = some (Sum.inr b2) := by
        have hrev := List.dropLast_append_getLast hqU_ne
        rw [← hrev] at hqW_Gch
        simp only [List.map_append, List.map_singleton, List.cons_append, List.append_assoc] at hqW_Gch
        have htail_ch : ([Sum.inr (qU.getLast hqU_ne), Sum.inl b] : List W).IsChain Gplus.Adj := by
          have h1 := hqW_Gch.right_of_append (l₁ := Sum.inl a :: qU.dropLast.map Sum.inr)
          simpa using h1
        rw [List.isChain_cons_cons] at htail_ch
        obtain ⟨b2, hlast, hb2⟩ := hG_inl_inr b (qU.getLast hqU_ne) ((Gplus.adj_comm _ _).mp htail_ch.1)
        exact ⟨b2, hb2, by rw [List.getLast?_eq_some_getLast hqU_ne, hlast]⟩
      obtain ⟨b1, hb1_core, hb1_hd⟩ := hqU_hd_block
      obtain ⟨b2, hb2_core, hb2_gl⟩ := hqU_gl_block
      have hqU_len2 : 2 ≤ qU.length := by
        by_contra hlt
        cases hqU_eq : qU with
        | nil => exact hqU_ne hqU_eq
        | cons x t =>
          cases t with
          | nil =>
            rw [hqU_eq] at hb1_hd hb2_gl
            simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hb1_hd hb2_gl
            have hbeq : b1 = b2 := Sum.inr.inj (hb1_hd.symm.trans hb2_gl)
            exact hab (hb1_core.symm.trans (by rw [hbeq, hb2_core]))
          | cons _ _ => simp [hqU_eq] at hlt
      have hqU_nd : qU.Nodup := by
        have hnd_mid : (qU.map (Sum.inr : U → W)).Nodup :=
          (List.nodup_cons.mp (hqW_eq ▸ hqW.1).of_append_left).2
        exact hnd_mid.of_map
      have hqU_ch : qU.IsChain AdjU := by
        have hch_mid : (qU.map (Sum.inr : U → W)).IsChain Gplus.Adj := by
          have htail : (qU.map Sum.inr ++ [Sum.inl b]).IsChain Gplus.Adj :=
            (List.isChain_cons.mp hqW_Gch).2
          exact htail.left_of_append
        have hgen : ∀ l : List U, (l.map (Sum.inr : U → W)).IsChain Gplus.Adj → l.IsChain AdjU := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x t iht =>
            cases t with
            | nil => intro _; simp
            | cons y r =>
              intro h
              simp only [List.map_cons, List.isChain_cons_cons] at h ⊢
              exact ⟨hG_inr_inr x y h.1, iht h.2⟩
        exact hgen qU hch_mid
      refine ⟨qW, qU, a, b, rfl, hab, hqW, hhdW, hglW, hqU_map,
        ⟨hqU_nd, hqU_ch, hqU_len2, b1, b2, by rw [hb1_core, hb2_core]; exact hab, hb1_hd, hb2_gl⟩,
        ⟨b1, b2, hb1_core, hb2_core, hb1_hd, hb2_gl⟩⟩
  let eSub : List ↥T0.edgeFinset := edgeList.attach.map (fun x => ⟨x.1, Finset.mem_toList.mp x.2⟩)
  have heSub_len : eSub.length = N - 1 := by simp [eSub, hedgeList_len]
  have heSub_nd : eSub.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hedgeList_nd)]
    intro x _ y _ h
    exact Subtype.ext (Subtype.mk.inj h)
  choose qWOf qUOf eaOf ebOf he_eq he_ne hqW_thr hqW_hd hqW_gl hqW_mid hqU_bp hqU_ends using
    fun e : ↥T0.edgeFinset => hstrip e.1 e.2
  let todo : List (List U) := eSub.map qUOf
  have htodo_len : todo.length = N - 1 := by simp [todo, heSub_len]
  have htodo_bp : ∀ q ∈ todo, IsBlockPath AdjU blockCore q := by
    intro q hq
    rcases List.mem_map.mp hq with ⟨e, _, rfl⟩
    exact hqU_bp e
  have htodo_conn : (blockPathGraph blockCore todo).Connected := by
    refine SimpleGraph.Connected.mono ?_ hT0tree.connected
    intro a b hab
    have heT0 : s(a, b) ∈ T0.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
    let e : ↥T0.edgeFinset := ⟨s(a, b), heT0⟩
    have he_mem : e ∈ eSub := by
      refine List.mem_map.mpr ⟨⟨s(a, b), Finset.mem_toList.mpr heT0⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨b1, b2, hb1c, hb2c, hb1h, hb2g⟩ := hqU_ends e
    refine ⟨hab.ne, qUOf e, List.mem_map_of_mem he_mem, b1, b2, hb1h, hb2g, ?_⟩
    have hseq : s(a, b) = s(eaOf e, ebOf e) := he_eq e
    rw [hb1c, hb2c]
    rcases Sym2.eq_iff.mp hseq with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
    · exact Or.inl ⟨ha1.symm, hb1.symm⟩
    · exact Or.inr ⟨hb1.symm, ha1.symm⟩
  have hHdeg_le2 : ∀ w : W, w ∉ Z → H.degree w ≤ 2 := by
    intro w hwZ
    cases w with
    | inl i => exact absurd (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)) hwZ
    | inr u => exact hH_deg2 u
  have htodo_disj : ∀ i1 i2 : Fin todo.length, i1 ≠ i2 → ∀ u, u ∈ todo[i1] → u ∉ todo[i2] := by
    intro i1 i2 hne u hu1 hu2
    have hi1_lt : i1.1 < eSub.length := by simpa [todo] using i1.2
    have hi2_lt : i2.1 < eSub.length := by simpa [todo] using i2.2
    let e1 := eSub[i1.1]'hi1_lt
    let e2 := eSub[i2.1]'hi2_lt
    have he12 : e1 ≠ e2 := fun h => hne (Fin.ext (by
      have hfin : (⟨i1.1, hi1_lt⟩ : Fin eSub.length) = ⟨i2.1, hi2_lt⟩ :=
        (List.nodup_iff_injective_getElem.mp heSub_nd) h
      exact Fin.mk.inj hfin))
    have hu_in_q1 : Sum.inr u ∈ qWOf e1 := by
      have h1 : todo[i1] = qUOf e1 := List.getElem_map ..
      rw [h1] at hu1
      have hmid : Sum.inr u ∈ (qWOf e1).tail.dropLast := by
        rw [hqW_mid e1]; exact List.mem_map_of_mem hu1
      exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hmid)
    have hu_in_q2 : Sum.inr u ∈ qWOf e2 := by
      have h2 : todo[i2] = qUOf e2 := List.getElem_map ..
      rw [h2] at hu2
      have hmid : Sum.inr u ∈ (qWOf e2).tail.dropLast := by
        rw [hqW_mid e2]; exact List.mem_map_of_mem hu2
      exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hmid)
    have huNotZ : Sum.inr u ∉ Z := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; exact Sum.inl_ne_inr h
    have huniq := zThread_unique_of_shared_nonterminal hHdeg_le2 (hqW_thr e1) (hqW_thr e2)
      huNotZ hu_in_q1 hu_in_q2
    apply he12
    apply Subtype.ext
    rw [he_eq e1, he_eq e2]
    rcases huniq with heq | hrev
    · have h1 : eaOf e1 = eaOf e2 := Sum.inl.inj (Option.some.inj ((hqW_hd e1).symm.trans (heq ▸ hqW_hd e2)))
      have h2 : ebOf e1 = ebOf e2 := Sum.inl.inj (Option.some.inj ((hqW_gl e1).symm.trans (heq ▸ hqW_gl e2)))
      rw [h1, h2]
    · have hhd_rev : (qWOf e2).reverse.head? = some (Sum.inl (ebOf e2)) := by
        simpa [List.head?_reverse] using hqW_gl e2
      have hgl_rev : (qWOf e2).reverse.getLast? = some (Sum.inl (eaOf e2)) := by
        simpa [List.getLast?_reverse] using hqW_hd e2
      have h1 : eaOf e1 = ebOf e2 := Sum.inl.inj (Option.some.inj ((hqW_hd e1).symm.trans (hrev ▸ hhd_rev)))
      have h2 : ebOf e1 = eaOf e2 := Sum.inl.inj (Option.some.inj ((hqW_gl e1).symm.trans (hrev ▸ hgl_rev)))
      rw [h1, h2, Sym2.eq_swap]
  have htodo_deg : ∀ q ∈ todo, ∀ u ∈ q, 0 < H.degree (Sum.inr u) := by
    intro q hq u hu
    rcases List.mem_map.mp hq with ⟨e, _, rfl⟩
    have hmid : Sum.inr u ∈ (qWOf e).tail.dropLast := by
      rw [hqW_mid e]; exact List.mem_map_of_mem hu
    have hqW_in : Sum.inr u ∈ qWOf e := List.mem_of_mem_tail (List.mem_of_mem_dropLast hmid)
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hqW_in
    have hsuf_ne : suf ≠ [] := by
      intro hemp
      subst hemp
      have hgl := hqW_gl e
      simp [hsplit] at hgl
    cases hsuf : suf with
    | nil => exact absurd hsuf hsuf_ne
    | cons v r =>
      have hch := (hqW_thr e).2.1
      rw [hsplit, hsuf] at hch
      have hright := hch.right_of_append (l₁ := pre)
      rw [List.isChain_cons_cons] at hright
      rw [← card_incidentEdges_eq_degree]
      exact Finset.card_pos.mpr ⟨s(Sum.inr u, v), Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hright.1, Sym2.mem_mk_left _ _⟩⟩
  obtain ⟨res, hres_len, hres_pure, hres_tree, hres_disj, hres_sub⟩ :=
    sequential_trim_block_paths hN todo [] htodo_len htodo_bp (fun _ h => by simp at h)
      htodo_conn htodo_disj
  refine ⟨res, hres_len, hres_pure, hres_tree, hres_disj, fun q hq u hu => ?_⟩
  obtain ⟨q0, hq0, hu0⟩ := hres_sub q hq u hu
  exact htodo_deg q0 hq0 u hu0

/-- Lift a pure block path `q` on `↥(extVerts P) ⊕ Btype` back to a simple core-to-core path in `H₀`
whose quotient projection equals `q`. -/
private theorem lift_pure_block_path
    {H₀ : SimpleGraph V} {N : ℕ} (P : Fin N → Finset V)
    {Btype : Type*} (blockCore : Btype → Fin N)
    (qmap : V → ↥(extVerts P : Set V) ⊕ Btype)
    (hqmap_ext : ∀ (v : V) (hv : v ∈ extVerts P), qmap v = Sum.inl ⟨v, hv⟩)
    (hqmap_inl_eq : ∀ {v : V} {ev : ↥(extVerts P : Set V)}, qmap v = Sum.inl ev → v = ev.1)
    (hqmap_inr_mem : ∀ {v : V} {b : Btype}, qmap v = Sum.inr b → v ∈ P (blockCore b))
    (q : List (↥(extVerts P : Set V) ⊕ Btype))
    (hq : IsPureBlockPath
      (fun w1 w2 => w1 ≠ w2 ∧ ∃ u v : V, H₀.Adj u v ∧ qmap u = w1 ∧ qmap v = w2)
      blockCore q) :
    ∃ p : List V, IsSimpleCorePath H₀ P p ∧ p.map qmap = q := by
  let E : Finset V := extVerts P
  let U := ↥(E : Set V) ⊕ Btype
  let AdjU : U → U → Prop := fun w1 w2 => w1 ≠ w2 ∧ ∃ u v : V, H₀.Adj u v ∧ qmap u = w1 ∧ qmap v = w2
  obtain ⟨⟨hqnd, hqch, hq2, b1, b2, hbne, hqhd, hqgl⟩, hqint⟩ := hq
  have hqne : q ≠ [] := by intro h; simp [h] at hq2
  have hqhd' : q.head hqne = Sum.inr b1 :=
    Option.some.inj ((List.head?_eq_some_head hqne).symm.trans hqhd)
  have hqgl' : q.getLast hqne = Sum.inr b2 :=
    Option.some.inj ((List.getLast?_eq_some_getLast hqne).symm.trans hqgl)
  have hqdec : q = Sum.inr b1 :: q.tail.dropLast ++ [Sum.inr b2] := by
    rw [← hqhd', ← hqgl']; exact list_decomp_of_two_le hq2
  have hmid_lift : ∀ l : List U, (∀ w ∈ l, ∃ ev : ↥(E : Set V), w = Sum.inl ev) →
      ∃ lV : List V, (∀ v ∈ lV, v ∈ E) ∧ lV.map qmap = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], fun _ h => by simp at h, rfl⟩
    | cons w t iht =>
      intro hall
      obtain ⟨ev, rfl⟩ := hall w List.mem_cons_self
      obtain ⟨tV, htE, htmap⟩ := iht (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      refine ⟨ev.1 :: tV, fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hvt
        · exact ev.2
        · exact htE v hvt
      · simp only [List.map_cons, htmap, hqmap_ext ev.1 ev.2, Subtype.coe_eta]
  obtain ⟨midV, hmidE, hmid_map⟩ := hmid_lift q.tail.dropLast hqint
  cases hmid : midV with
  | nil =>
    rw [hmid, List.map_nil] at hmid_map
    have hq_pair : q = [Sum.inr b1, Sum.inr b2] := by rw [hqdec, ← hmid_map]; rfl
    rw [hq_pair, List.isChain_cons_cons] at hqch
    obtain ⟨_, u1, u2, hadj12, hqu1, hqu2⟩ := hqch.1
    refine ⟨[u1, u2], ?_, by simp [hq_pair, hqu1, hqu2]⟩
    refine ⟨by simp [hadj12.ne], by simp [hadj12], le_rfl,
      ⟨blockCore b1, blockCore b2, hbne, ⟨u1, hqmap_inr_mem hqu1, rfl⟩,
        ⟨u2, hqmap_inr_mem hqu2, rfl⟩⟩, fun _ h => by simp at h⟩
  | cons e1 restV =>
    have hmid_ne : midV ≠ [] := by rw [hmid]; exact List.cons_ne_nil _ _
    let ek : V := midV.getLast hmid_ne
    have he1_E : e1 ∈ E := hmidE e1 (by rw [hmid]; exact List.mem_cons_self)
    have hek_E : ek ∈ E := hmidE ek (List.getLast_mem hmid_ne)
    have he1_q : qmap e1 = Sum.inl ⟨e1, he1_E⟩ := hqmap_ext e1 he1_E
    have hek_q : qmap ek = Sum.inl ⟨ek, hek_E⟩ := hqmap_ext ek hek_E
    have hadj_first : AdjU (Sum.inr b1) (Sum.inl ⟨e1, he1_E⟩) := by
      have h1 := hqdec ▸ hqch
      rw [← hmid_map, hmid, List.map_cons, he1_q, List.cons_append, List.cons_append,
        List.isChain_cons_cons] at h1
      exact h1.1
    obtain ⟨_, u1, e1', hadj_u1, hqu1, hqe1'⟩ := hadj_first
    have he1'_eq : e1' = e1 := hqmap_inl_eq hqe1'
    subst he1'_eq
    have hadj_last : AdjU (Sum.inl ⟨ek, hek_E⟩) (Sum.inr b2) := by
      have h1 := hqdec ▸ hqch
      have hdecomp_m : midV = midV.dropLast ++ [ek] := (List.dropLast_append_getLast hmid_ne).symm
      rw [← hmid_map, hdecomp_m, List.map_append, List.map_singleton, hek_q,
        List.cons_append, List.append_assoc] at h1
      have hr := h1.right_of_append (l₁ := Sum.inr b1 :: midV.dropLast.map qmap)
      exact ⟨Sum.inl_ne_inr, by simpa [List.isChain_cons_cons] using hr⟩
    obtain ⟨_, ek', u2, hadj_u2, hqek', hqu2⟩ := hadj_last
    have hek'_eq : ek' = ek := hqmap_inl_eq hqek'
    subst hek'_eq
    have hmid_ch : midV.IsChain H₀.Adj := by
      have h1 := hqdec ▸ hqch
      rw [← hmid_map, List.cons_append] at h1
      have hmid_Uch : (midV.map qmap).IsChain AdjU :=
        ((List.isChain_cons.mp h1).2).left_of_append
      have hgen : ∀ l : List V, (∀ v ∈ l, v ∈ E) → (l.map qmap).IsChain AdjU → l.IsChain H₀.Adj := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons a t iht =>
          cases t with
          | nil => intro _ _; simp
          | cons b r =>
            intro hlE hch
            simp only [List.map_cons, List.isChain_cons_cons] at hch ⊢
            have haE : a ∈ E := hlE a List.mem_cons_self
            have hbE : b ∈ E := hlE b (List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨_, a', b', hab', hqa', hqb'⟩ := hch.1
            have ha_eq : a' = a := hqmap_inl_eq (hqa'.trans (hqmap_ext a haE))
            have hb_eq : b' = b := hqmap_inl_eq (hqb'.trans (hqmap_ext b hbE))
            exact ⟨ha_eq ▸ hb_eq ▸ hab', iht (fun v hv => hlE v (List.mem_cons_of_mem _ hv)) hch.2⟩
      exact hgen midV hmidE hmid_Uch
    let p : List V := u1 :: (midV ++ [u2])
    have hp_map : p.map qmap = q := by
      simp only [p, List.map_cons, List.map_append, hqu1, hqu2, hmid_map]
      exact hqdec.symm
    have hp_nd : p.Nodup := (hp_map.symm ▸ hqnd).of_map
    have hp_ch : p.IsChain H₀.Adj := by
      have hpeq : p = (u1 :: midV) ++ [u2] := rfl
      rw [hpeq, List.isChain_append]
      refine ⟨?_, List.isChain_singleton _, ?_⟩
      · rw [hmid, List.isChain_cons_cons]
        exact ⟨hadj_u1, hmid ▸ hmid_ch⟩
      · intro x hx y hy
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hx_eq : x = ek := by
          have hgl : (u1 :: midV).getLast? = some ek := by
            rw [List.getLast?_cons_of_ne_nil hmid_ne, List.getLast?_eq_some_getLast hmid_ne]
          exact Option.some.inj ((Option.mem_def.mp hx).symm.trans hgl)
        rw [hx_eq]; exact hadj_u2
    have hp_td : p.tail.dropLast = midV := by
      simp only [p, List.tail_cons, List.dropLast_concat]
    refine ⟨p, ⟨hp_nd, hp_ch, by simp [p],
      ⟨blockCore b1, blockCore b2, hbne, ⟨u1, hqmap_inr_mem hqu1, by simp [p]⟩,
        ⟨u2, hqmap_inr_mem hqu2, by
          simp only [p, List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]⟩⟩,
      fun v hv => ?_⟩, hp_map⟩
    rw [hp_td] at hv
    exact (Finset.mem_sdiff.mp (hmidE v hv)).2

open Classical in
/-- **Theorem 4.2 (Universal Singleton-Block Tree Rounding & Degree-$\le 3$ $T$-Connector Lifting).**
Given `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`), `k ≥ 1`, `M_k = 6 * (c_conn * k + d_conn)`,
pairwise disjoint cores `P : Fin N → Finset V` (`N ≥ 2`), a partition of each `P i` into single-core
blocks via `blockOf`, and a nonnegative fractional core-to-core path assignment `y` with
bipartition crossing `≥ M_k`, exterior load `≤ 1`, and single-core block load `≤ 1`, there exist `k`
globally vertex-disjoint spanning trees of simple core-to-core paths in `H₀` hitting every block in
at most one vertex across all `k` trees. -/
theorem singleton_block_tree_rounding
    {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) (hpack : TConnectorPacker c_conn d_conn)
    {k : ℕ} (hk : 1 ≤ k)
    {H₀ : SimpleGraph V} {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    {BlockIdx : Type*} [Fintype BlockIdx] [DecidableEq BlockIdx]
    (blockOf : ↥(coreUnion P : Set V) → BlockIdx)
    (hblock_core : ∀ u v : ↥(coreUnion P : Set V), blockOf u = blockOf v →
      ∀ i : Fin N, u.1 ∈ P i → v.1 ∈ P i)
    {ι : Type*} [Fintype ι]
    (path : ι → List V) (hpath : ∀ r : ι, IsSimpleCorePath H₀ P (path r))
    (y : ι → ℝ) (hy_nonneg : ∀ r : ι, 0 ≤ y r)
    (hy_cut : ∀ A : Finset (Fin N), A.Nonempty → Aᶜ.Nonempty →
      ((6 * (c_conn * k + d_conn) : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r)
    (hy_ext : ∀ v ∈ extVerts P, ∑ r ∈ Finset.univ.filter (fun r => v ∈ path r), y r ≤ 1)
    (hy_block : ∀ b : BlockIdx,
      ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => blockOf v = b),
        ∑ r ∈ Finset.univ.filter (fun r => v.1 ∈ path r), y r ≤ 1) :
    ∃ T : Fin k → List (List V),
      (∀ j : Fin k,
        (∀ p ∈ T j, IsSimpleCorePath H₀ P p) ∧
        (T j).length = N - 1 ∧
        (coreEndpointGraph P (T j)).IsTree) ∧
      (∀ j1 j2 : Fin k, ∀ i1 : Fin (T j1).length, ∀ i2 : Fin (T j2).length,
        (j1, i1.1) ≠ (j2, i2.1) → ∀ v : V, v ∈ (T j1)[i1] → v ∉ (T j2)[i2]) ∧
      (∀ b : BlockIdx, ∀ j1 j2 : Fin k, ∀ i1 : Fin (T j1).length, ∀ i2 : Fin (T j2).length,
        ∀ u1 u2 : ↥(coreUnion P : Set V),
          blockOf u1 = b → blockOf u2 = b →
          u1.1 ∈ (T j1)[i1] → u2.1 ∈ (T j2)[i2] →
          j1 = j2 ∧ i1.1 = i2.1 ∧ u1 = u2) := by
  classical
  let C : Finset V := coreUnion P
  let E : Finset V := extVerts P
  let UsedBlocks : Finset BlockIdx := Finset.univ.image blockOf
  -- Unique core index of every core vertex and every active block.
  have hcore_exists : ∀ u : ↥(C : Set V), ∃ i : Fin N, u.1 ∈ P i := fun u => by
    have hu := Finset.mem_biUnion.mp u.2
    obtain ⟨i, _, hui⟩ := hu
    exact ⟨i, hui⟩
  choose coreOf hcoreOf using hcore_exists
  have hcoreOf_eq : ∀ (u : ↥(C : Set V)) (i : Fin N), u.1 ∈ P i → coreOf u = i := by
    intro u i hui
    by_contra hne
    exact Finset.disjoint_left.mp (hP_disj (coreOf u) i hne) (hcoreOf u) hui
  have hrep_exists : ∀ b : ↥UsedBlocks, ∃ u : ↥(C : Set V), blockOf u = b.1 := fun b => by
    rcases Finset.mem_image.mp b.2 with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  choose repOf hrepOf using hrep_exists
  let blockCore : ↥UsedBlocks → Fin N := fun b => coreOf (repOf b)
  have hblockCore_eq : ∀ (u : ↥(C : Set V)) (b : ↥UsedBlocks),
      blockOf u = b.1 → coreOf u = blockCore b := by
    intro u b hub
    have hmem : (repOf b).1 ∈ P (coreOf u) :=
      hblock_core u (repOf b) (hub.trans (hrepOf b).symm) (coreOf u) (hcoreOf u)
    exact (hcoreOf_eq (repOf b) (coreOf u) hmem).symm
  -- Nonterminal quotient map `qmap : V → ↥(E : Set V) ⊕ ↥UsedBlocks`.
  let U := ↥(E : Set V) ⊕ ↥UsedBlocks
  let qmap : V → U := fun v =>
    if hv : v ∈ C then
      Sum.inr ⟨blockOf ⟨v, hv⟩, Finset.mem_image_of_mem blockOf (Finset.mem_univ _)⟩
    else
      Sum.inl ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
  -- Auxiliary vertex type `W = Fin N ⊕ U` with terminals `Z = {Sum.inl i | i : Fin N}`.
  let W := Fin N ⊕ U
  let Z : Finset W := Finset.univ.image Sum.inl
  have hZcard : 2 ≤ Z.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact hN
  -- Auxiliary simple graph `Gplus` on `W`.
  let AdjU : U → U → Prop := fun w1 w2 =>
    w1 ≠ w2 ∧ ∃ u v : V, H₀.Adj u v ∧ qmap u = w1 ∧ qmap v = w2
  have hAdjU_symm : ∀ w1 w2, AdjU w1 w2 → AdjU w2 w1 := fun _ _ ⟨hne, u, v, hadj, hu, hv⟩ =>
    ⟨hne.symm, v, u, hadj.symm, hv, hu⟩
  let Gplus : SimpleGraph W :=
    { Adj := fun a b =>
        match a, b with
        | Sum.inl _, Sum.inl _ => False
        | Sum.inl _, Sum.inr (Sum.inl _) => False
        | Sum.inl i, Sum.inr (Sum.inr b) => blockCore b = i
        | Sum.inr (Sum.inl _), Sum.inl _ => False
        | Sum.inr (Sum.inr b), Sum.inl i => blockCore b = i
        | Sum.inr w1, Sum.inr w2 => AdjU w1 w2
      symm := ⟨by
        rintro (i | (e | b)) (j | (e' | b')) h <;> first | exact h | exact hAdjU_symm _ _ h⟩
      loopless := ⟨by
        rintro (i | (e | b)) h
        · exact h
        · exact h.1 rfl
        · exact h.1 rfl⟩ }
  -- Extend each fractional simple core-to-core path `path r` to a simple path `pExt r` in `Gplus`.
  have hp_ends : ∀ r : ι, ∃ a b : Fin N, a ≠ b ∧
      (∃ u ∈ P a, (path r).head? = some u) ∧ (∃ v ∈ P b, (path r).getLast? = some v) :=
    fun r => (hpath r).2.2.2.1
  choose startC endC hse_ne hse_hd hse_gl using hp_ends
  let pExt : ι → List W := fun r =>
    Sum.inl (startC r) :: ((path r).map (fun v => Sum.inr (qmap v)) ++ [Sum.inl (endC r)])
  have hpExt_props : ∀ r : ι,
      (pExt r).Nodup ∧ (pExt r).IsChain Gplus.Adj ∧ 2 ≤ (pExt r).length ∧
      (pExt r).head? = some (Sum.inl (startC r)) ∧
      (pExt r).getLast? = some (Sum.inl (endC r)) := by
    intro r
    have hpr := hpath r
    have hne_nil : path r ≠ [] := isSimpleCorePath_ne_nil hpr
    obtain ⟨u0, hu0P, hu0hd⟩ := hse_hd r
    obtain ⟨v0, hv0P, hv0gl⟩ := hse_gl r
    have hhead_eq : (path r).head hne_nil = u0 :=
      Option.some.inj ((List.head?_eq_some_head hne_nil).symm.trans hu0hd)
    have hlast_eq : (path r).getLast hne_nil = v0 :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne_nil).symm.trans hv0gl)
    have hu0C : u0 ∈ C := Finset.mem_biUnion.mpr ⟨startC r, Finset.mem_univ _, hu0P⟩
    have hv0C : v0 ∈ C := Finset.mem_biUnion.mpr ⟨endC r, Finset.mem_univ _, hv0P⟩
    have hqmap_inj : ∀ x ∈ path r, ∀ y ∈ path r, qmap x = qmap y → x = y := by
      intro x hx y hy hxy
      rw [isSimpleCorePath_mem_decomp hpr] at hx hy
      rw [hhead_eq, hlast_eq] at hx hy
      rcases hx with hxu | hxint | hxv <;> rcases hy with hyu | hyint | hyv
      · exact hxu.trans hyu.symm
      · exfalso
        have hyNotC : y ∉ C := hpr.2.2.2.2 y hyint
        rw [hxu] at hxy; simp [qmap, hu0C, hyNotC] at hxy
      · exfalso
        rw [hxu, hyv] at hxy
        have hbeq : blockOf ⟨u0, hu0C⟩ = blockOf ⟨v0, hv0C⟩ :=
          congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, hu0C, hv0C] using hxy))
        have hv0Pa : v0 ∈ P (startC r) := hblock_core ⟨u0, hu0C⟩ ⟨v0, hv0C⟩ hbeq (startC r) hu0P
        exact Finset.disjoint_left.mp (hP_disj (startC r) (endC r) (hse_ne r)) hv0Pa hv0P
      · exfalso
        have hxNotC : x ∉ C := hpr.2.2.2.2 x hxint
        rw [hyu] at hxy; simp [qmap, hxNotC, hu0C] at hxy
      · have hxNotC : x ∉ C := hpr.2.2.2.2 x hxint
        have hyNotC : y ∉ C := hpr.2.2.2.2 y hyint
        exact congrArg Subtype.val (Sum.inl.inj (by simpa [qmap, hxNotC, hyNotC] using hxy))
      · exfalso
        have hxNotC : x ∉ C := hpr.2.2.2.2 x hxint
        rw [hyv] at hxy; simp [qmap, hxNotC, hv0C] at hxy
      · exfalso
        rw [hxv, hyu] at hxy
        have hbeq : blockOf ⟨v0, hv0C⟩ = blockOf ⟨u0, hu0C⟩ :=
          congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, hv0C, hu0C] using hxy))
        have hu0Pb : u0 ∈ P (endC r) := hblock_core ⟨v0, hv0C⟩ ⟨u0, hu0C⟩ hbeq (endC r) hv0P
        exact Finset.disjoint_left.mp (hP_disj (startC r) (endC r) (hse_ne r)) hu0P hu0Pb
      · exfalso
        have hyNotC : y ∉ C := hpr.2.2.2.2 y hyint
        rw [hxv] at hxy; simp [qmap, hv0C, hyNotC] at hxy
      · exact hxv.trans hyv.symm
    have hmap_nd : ((path r).map (fun v => Sum.inr (qmap v) : V → W)).Nodup := by
      rw [List.nodup_map_iff_inj_on hpr.1]
      intro x hx y hy hxy
      exact hqmap_inj x hx y hy (Sum.inr.inj hxy)
    have hnd_ext : (pExt r).Nodup := by
      dsimp only [pExt]
      rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
        exact ⟨fun ⟨_, _, h⟩ => Sum.inl_ne_inr h.symm, fun h => hse_ne r (Sum.inl.inj h)⟩
      · rw [List.nodup_append]
        refine ⟨hmap_nd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst hxy
        rcases List.mem_map.mp hx with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
    have hGplus_inr : ∀ w1 w2 : U, Gplus.Adj (Sum.inr w1) (Sum.inr w2) ↔ AdjU w1 w2 := by
      rintro (e1 | b1) (e2 | b2) <;> rfl
    have hmid_ch : ((path r).map (fun v => Sum.inr (qmap v) : V → W)).IsChain Gplus.Adj := by
      have hgen : ∀ l : List V, (∀ x ∈ l, x ∈ path r) → l.IsChain H₀.Adj →
          (l.map (fun v => Sum.inr (qmap v) : V → W)).IsChain Gplus.Adj := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons a t iht =>
          cases t with
          | nil => intro _ _; simp
          | cons b rest =>
            intro hsub hch
            rw [List.isChain_cons_cons] at hch
            simp only [List.map_cons, List.isChain_cons_cons]
            refine ⟨?_, iht (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hch.2⟩
            rw [hGplus_inr]
            refine ⟨fun heq => hch.1.ne (hqmap_inj a (hsub a List.mem_cons_self)
              b (hsub b (List.mem_cons_of_mem _ List.mem_cons_self)) heq), a, b, hch.1, rfl, rfl⟩
      exact hgen (path r) (fun _ h => h) hpr.2.1
    have hch_ext : (pExt r).IsChain Gplus.Adj := by
      have hpeq : pExt r = (Sum.inl (startC r) :: (path r).map (fun v => Sum.inr (qmap v) : V → W)) ++
          [Sum.inl (endC r)] := rfl
      rw [hpeq, List.isChain_append]
      refine ⟨?_, List.isChain_singleton _, ?_⟩
      · cases hp_eq : path r with
        | nil => exact absurd hp_eq hne_nil
        | cons a t =>
          simp only [List.map_cons, List.isChain_cons_cons]
          have ha : a = u0 := by
            have h1 := hu0hd
            rw [hp_eq, List.head?_cons, Option.some.injEq] at h1
            exact h1
          have hmid_eq : (Sum.inr (qmap a) :: t.map (fun v => Sum.inr (qmap v) : V → W)).IsChain Gplus.Adj := by
            have := hmid_ch
            rwa [hp_eq, List.map_cons] at this
          refine ⟨?_, hmid_eq⟩
          rw [ha]
          simp only [Gplus, qmap, hu0C, ↓reduceDIte]
          have hc1 := hblockCore_eq ⟨u0, hu0C⟩
            ⟨blockOf ⟨u0, hu0C⟩, Finset.mem_image_of_mem blockOf (Finset.mem_univ _)⟩ rfl
          rw [← hc1, hcoreOf_eq ⟨u0, hu0C⟩ (startC r) hu0P]
      · intro x hx y hy
        rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
        subst hy
        have hxlast : x = Sum.inr (qmap v0) := by
          have hgl_map : (Sum.inl (startC r) :: (path r).map (fun v => Sum.inr (qmap v) : V → W)).getLast? =
              some (Sum.inr (qmap v0)) := by
            rw [List.getLast?_cons_of_ne_nil (by simp [hne_nil]), List.getLast?_map, hv0gl]
            rfl
          exact Option.some.inj ((Option.mem_def.mp hx).symm.trans hgl_map)
        rw [hxlast]
        simp only [Gplus, qmap, hv0C, ↓reduceDIte]
        have hc2 := hblockCore_eq ⟨v0, hv0C⟩
          ⟨blockOf ⟨v0, hv0C⟩, Finset.mem_image_of_mem blockOf (Finset.mem_univ _)⟩ rfl
        rw [← hc2, hcoreOf_eq ⟨v0, hv0C⟩ (endC r) hv0P]
    refine ⟨hnd_ext, hch_ext, ?_, ?_, ?_⟩
    · simp only [pExt, List.length_cons, List.length_append, List.length_map]; omega
    · simp [pExt]
    · simp only [pExt, List.getLast?_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
  -- Define fractional edge weights `x : Sym2 W → ℝ` on `Gplus` with scaling `1 / 6`.
  let R : ℕ := c_conn * k + d_conn
  have hR : 1 ≤ R := by
    have : 1 ≤ c_conn * k := Nat.mul_pos hc hk
    omega
  let x : Sym2 W → ℝ := fun e =>
    (1 / 6 : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : ι => e ∈ listEdges (pExt r)), y r
  -- Verify all hypotheses of Lemma 4.1 (`subcubic_terminal_cut_rounding`).
  have hx_nonneg : ∀ e : Sym2 W, 0 ≤ x e := fun e =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => hy_nonneg r)
  have hx_supp : ∀ e, e ∉ (letI := Classical.decRel Gplus.Adj; Gplus.edgeFinset) → x e = 0 := by
    intro e he
    dsimp only [x]
    suffices hflt : Finset.univ.filter (fun r : ι => e ∈ listEdges (pExt r)) = ∅ by
      rw [hflt, Finset.sum_empty, mul_zero]
    rw [Finset.filter_eq_empty_iff]
    intro r _ hmem
    apply he
    exact SimpleGraph.mem_edgeFinset.mpr (listEdges_mem_edgeSet (hpExt_props r).2.1 e hmem)
  -- Nonterminal degree bound: `∑ e ∈ incidentEdges Gplus w, x e ≤ 1 / 3` for every `w ∉ Z`.
  have hx_deg : ∀ w : W, w ∉ Z → ∑ e ∈ incidentEdges Gplus w, x e ≤ 1 / 3 := by
    intro w hwZ
    -- Since `w ∉ Z`, `w = Sum.inr u` for some `u : U`.
    cases w with
    | inl i => exact absurd (Finset.mem_image_of_mem Sum.inl (Finset.mem_univ i)) hwZ
    | inr u =>
      have hswap : ∑ e ∈ incidentEdges Gplus (Sum.inr u), x e =
          (1 / 6 : ℝ) * ∑ r : ι, y r *
            (((listEdges (pExt r)).toFinset.filter (fun e => Sum.inr u ∈ e)).card : ℝ) := by
        dsimp only [x]
        rw [← Finset.mul_sum]
        congr 1
        have h1 : ∀ e ∈ incidentEdges Gplus (Sum.inr u),
            ∑ r ∈ Finset.univ.filter (fun r : ι => e ∈ listEdges (pExt r)), y r =
              ∑ r : ι, if e ∈ listEdges (pExt r) then y r else 0 := fun e _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : (listEdges (pExt r)).toFinset.filter (fun e => Sum.inr u ∈ e) ⊆
            incidentEdges Gplus (Sum.inr u) := by
          intro e he
          obtain ⟨heL, hu_mem⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
            (listEdges_mem_edgeSet (hpExt_props r).2.1 e (List.mem_toFinset.mp heL)), hu_mem⟩
        have heq_f : (incidentEdges Gplus (Sum.inr u)).filter (fun e => e ∈ listEdges (pExt r)) =
            (listEdges (pExt r)).toFinset.filter (fun e => Sum.inr u ∈ e) := by
          ext e
          simp only [Finset.mem_filter, List.mem_toFinset]
          constructor
          · rintro ⟨hinc, hmem⟩
            exact ⟨hmem, (Finset.mem_filter.mp hinc).2⟩
          · rintro ⟨hmem, humem⟩
            exact ⟨hsub (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hmem, humem⟩), hmem⟩
        rw [← Finset.sum_filter, heq_f, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      have hcard2 : ∀ r : ι,
          ((listEdges (pExt r)).toFinset.filter (fun e => Sum.inr u ∈ e)).card =
            if Sum.inr u ∈ pExt r then 2 else 0 := by
        intro r
        have hp := hpExt_props r
        have h := card_listEdges_toFinset_incident (w := Sum.inr u) hp.1 hp.2.2.1
          (by rw [hp.2.2.2.1]; simp) (by rw [hp.2.2.2.2]; simp)
        rw [h]
        split_ifs <;> rfl
      simp_rw [hcard2]
      have hsimp : (1 / 6 : ℝ) * ∑ r : ι, y r * (((if Sum.inr u ∈ pExt r then (2 : ℕ) else 0) : ℕ) : ℝ) =
          (1 / 3 : ℝ) * ∑ r ∈ Finset.univ.filter (fun r : ι => Sum.inr u ∈ pExt r), y r := by
        rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · norm_num; ring
        · simp
      rw [hsimp]
      -- Bound `∑_{r : Sum.inr u ∈ pExt r} y r ≤ 1` using `hy_ext` or `hy_block`.
      have hload1 : ∑ r ∈ Finset.univ.filter (fun r : ι => Sum.inr u ∈ pExt r), y r ≤ 1 := by
        cases u with
        | inl ev =>
          have hiff : ∀ r : ι, Sum.inr (Sum.inl ev) ∈ pExt r ↔ ev.1 ∈ path r := by
            intro r
            simp only [pExt, List.mem_cons, List.mem_append, List.mem_map,
              List.not_mem_nil, Sum.inr.injEq, reduceCtorEq, false_or, or_false]
            constructor
            · rintro ⟨v, hv, hqv⟩
              have hvNotC : v ∉ C := by
                intro hvC
                simp [qmap, hvC] at hqv
              have hveq : v = ev.1 :=
                congrArg Subtype.val (Sum.inl.inj (by simpa [qmap, hvNotC] using hqv))
              exact hveq ▸ hv
            · intro hv
              have hevNotC : ev.1 ∉ C := (Finset.mem_sdiff.mp ev.2).2
              exact ⟨ev.1, hv, by simp [qmap, hevNotC]⟩
          have hflt : Finset.univ.filter (fun r : ι => Sum.inr (Sum.inl ev) ∈ pExt r) =
              Finset.univ.filter (fun r : ι => ev.1 ∈ path r) := by
            ext r; simp [hiff]
          rw [hflt]
          exact hy_ext ev.1 ev.2
        | inr b =>
          let Bset : Finset ↥(C : Set V) :=
            Finset.univ.filter (fun v : ↥(C : Set V) => blockOf v = b.1)
          have hsub_le : ∑ r ∈ Finset.univ.filter (fun r : ι => Sum.inr (Sum.inr b) ∈ pExt r), y r ≤
              ∑ v ∈ Bset, ∑ r ∈ Finset.univ.filter (fun r : ι => v.1 ∈ path r), y r := by
            have hswap_rhs : ∑ v ∈ Bset, ∑ r ∈ Finset.univ.filter (fun r : ι => v.1 ∈ path r), y r =
                ∑ r : ι, y r * ((Bset.filter (fun v => v.1 ∈ path r)).card : ℝ) := by
              have h1 : ∀ v ∈ Bset, ∑ r ∈ Finset.univ.filter (fun r : ι => v.1 ∈ path r), y r =
                  ∑ r : ι, if v.1 ∈ path r then y r else 0 := fun _ _ => Finset.sum_filter _ _
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hswap_rhs, Finset.sum_filter]
            refine Finset.sum_le_sum fun r _ => ?_
            by_cases hmem : Sum.inr (Sum.inr b) ∈ pExt r
            · rw [if_pos hmem]
              simp only [pExt, List.mem_cons, List.mem_append, List.mem_map,
                List.not_mem_nil, Sum.inr.injEq, reduceCtorEq, false_or, or_false] at hmem
              rcases hmem with ⟨v, hv, hqv⟩
              have hvC : v ∈ C := by
                by_contra hnot
                simp [qmap, hnot] at hqv
              have hbv : blockOf ⟨v, hvC⟩ = b.1 :=
                congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, hvC] using hqv))
              have hpos : 1 ≤ (Bset.filter (fun u : ↥(C : Set V) => u.1 ∈ path r)).card :=
                Finset.card_pos.mpr ⟨⟨v, hvC⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv⟩, hv⟩⟩
              have hposR : (1 : ℝ) ≤ ((Bset.filter (fun u : ↥(C : Set V) => u.1 ∈ path r)).card : ℝ) := by
                exact_mod_cast hpos
              nlinarith [hy_nonneg r]
            · rw [if_neg hmem]
              exact mul_nonneg (hy_nonneg r) (Nat.cast_nonneg _)
          exact le_trans hsub_le (hy_block b.1)
      linarith
  -- Every edge of `Gplus` has a nonterminal endpoint, so `x e ≤ 1 / 3 ≤ 1`!
  have hx_bounds : ∀ e : Sym2 W, 0 ≤ x e ∧ x e ≤ 1 := by
    intro e
    refine ⟨hx_nonneg e, ?_⟩
    by_cases he : e ∈ (letI := Classical.decRel Gplus.Adj; Gplus.edgeFinset)
    · have hex_u : ∃ w : W, w ∉ Z ∧ w ∈ e := by
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : Gplus.Adj a b := SimpleGraph.mem_edgeFinset.mp he
          cases a with
          | inl i =>
            cases b with
            | inl j => exact False.elim hadj
            | inr u =>
              refine ⟨Sum.inr u, ?_, Sym2.mem_mk_right _ _⟩
              intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; exact Sum.inl_ne_inr h
          | inr u =>
            refine ⟨Sum.inr u, ?_, Sym2.mem_mk_left _ _⟩
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; exact Sum.inl_ne_inr h
      obtain ⟨w, hwZ, hwe⟩ := hex_u
      have he_inc : e ∈ incidentEdges Gplus w := Finset.mem_filter.mpr ⟨he, hwe⟩
      have hle : x e ≤ ∑ e' ∈ incidentEdges Gplus w, x e' :=
        Finset.single_le_sum (fun e' _ => hx_nonneg e') he_inc
      linarith [hx_deg w hwZ]
    · rw [hx_supp e he]; norm_num
  -- Terminal cut lower bound: `∀ S, IsZSeparating Z S → R ≤ ∑ e ∈ cutEdges Gplus S, x e`.
  have hx_cut : ∀ S : Finset W, IsZSeparating Z S → (R : ℝ) ≤ ∑ e ∈ cutEdges Gplus S, x e := by
    intro S hS
    let A : Finset (Fin N) := Finset.univ.filter (fun i => Sum.inl i ∈ S)
    have hAne : A.Nonempty := by
      obtain ⟨z, hz⟩ := hS.1
      obtain ⟨hzS, hzZ⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_image.mp hzZ with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzS⟩⟩
    have hAcne : Aᶜ.Nonempty := by
      obtain ⟨z, hz⟩ := hS.2
      obtain ⟨hzSc, hzZ⟩ := Finset.mem_inter.mp hz
      rcases Finset.mem_image.mp hzZ with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_compl.mpr fun h => (Finset.mem_compl.mp hzSc) (Finset.mem_filter.mp h).2⟩
    have hswap : ∑ e ∈ cutEdges Gplus S, x e =
        (1 / 6 : ℝ) * ∑ r : ι, y r *
          (((listEdges (pExt r)).toFinset.filter (crosses S)).card : ℝ) := by
      dsimp only [x]
      rw [← Finset.mul_sum]
      congr 1
      have h1 : ∀ e ∈ cutEdges Gplus S,
          ∑ r ∈ Finset.univ.filter (fun r : ι => e ∈ listEdges (pExt r)), y r =
            ∑ r : ι, if e ∈ listEdges (pExt r) then y r else 0 := fun _ _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq_f : (cutEdges Gplus S).filter (fun e => e ∈ listEdges (pExt r)) =
          (listEdges (pExt r)).toFinset.filter (crosses S) := by
        ext e
        simp only [cutEdges, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨⟨_, hcr⟩, hmem⟩; exact ⟨hmem, hcr⟩
        · rintro ⟨hmem, hcr⟩
          exact ⟨⟨SimpleGraph.mem_edgeFinset.mpr (listEdges_mem_edgeSet (hpExt_props r).2.1 e hmem),
            hcr⟩, hmem⟩
      rw [← Finset.sum_filter, heq_f, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hsum_ge : ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r ≤
        ∑ r : ι, y r * (((listEdges (pExt r)).toFinset.filter (crosses S)).card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hcr : pathCrossesCut P A (path r)
      · rw [if_pos hcr]
        rcases hcr with ⟨a, b, hab, ⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩
        obtain ⟨u0, hu0P, hu0hd⟩ := hse_hd r
        obtain ⟨v0, hv0P, hv0gl⟩ := hse_gl r
        have hu_eq : u = u0 := Option.some.inj (huhd.symm.trans hu0hd)
        have hv_eq : v = v0 := Option.some.inj (hvgl.symm.trans hv0gl)
        have ha_eq : a = startC r := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj a (startC r) hne) huP (hu_eq ▸ hu0P)
        have hb_eq : b = endC r := by
          by_contra hne
          exact Finset.disjoint_left.mp (hP_disj b (endC r) hne) hvP (hv_eq ▸ hv0P)
        subst ha_eq; subst hb_eq
        have hSends : (Sum.inl (startC r) ∈ S ∧ Sum.inl (endC r) ∉ S) ∨
            (Sum.inl (startC r) ∉ S ∧ Sum.inl (endC r) ∈ S) := by
          simpa [A] using hab
        obtain ⟨e, he_list, he_cr⟩ :=
          exists_listEdge_crosses S (hpExt_props r).2.2.2.1 (hpExt_props r).2.2.2.2 hSends
        have hpos : 1 ≤ ((listEdges (pExt r)).toFinset.filter (crosses S)).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he_list, he_cr⟩⟩
        have hposR : (1 : ℝ) ≤ (((listEdges (pExt r)).toFinset.filter (crosses S)).card : ℝ) := by
          exact_mod_cast hpos
        nlinarith [hy_nonneg r]
      · rw [if_neg hcr]
        exact mul_nonneg (hy_nonneg r) (Nat.cast_nonneg _)
    have hcut_A := hy_cut A hAne hAcne
    have hMcast : ((6 * R : ℕ) : ℝ) = 6 * (R : ℝ) := by push_cast; ring
    dsimp only [R] at hMcast
    linarith
  -- Step 1: Apply Lemma 4.1 (`subcubic_terminal_cut_rounding`).
  obtain ⟨F, hFle, hFcut, hFdeg⟩ :=
    subcubic_terminal_cut_rounding Gplus Z hZcard R hR x hx_bounds hx_supp hx_cut hx_deg
  -- Step 2: Apply `TConnectorPacker` to obtain `k` edge-disjoint `Z`-connectors `H : Fin k → SimpleGraph W`.
  obtain ⟨H, hHconn, hHdisj⟩ := hpack.apply F Z hZcard k hk hFdeg hFcut
  -- Step 3: Subcubic degree dichotomy (`2ℤ ∩ [0, 3] = {0, 2}`) + cross-tree nonterminal disjointness.
  have hHdeg_cases : ∀ (j : Fin k) (u : U),
      (H j).degree (Sum.inr u) = 0 ∨ (H j).degree (Sum.inr u) = 2 := by
    intro j u
    have huNotZ : Sum.inr u ∉ Z := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; exact Sum.inl_ne_inr h
    have hleF : (H j).degree (Sum.inr u) ≤ F.degree (Sum.inr u) := by
      rw [← card_incidentEdges_eq_degree, ← card_incidentEdges_eq_degree]
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨heH, hum⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono (hHconn j).1 (SimpleGraph.mem_edgeFinset.mp heH)), hum⟩
    have hle3 : (H j).degree (Sum.inr u) ≤ 3 := le_trans hleF (hFdeg (Sum.inr u) huNotZ)
    obtain ⟨m, hm⟩ := (hHconn j).2.2 (Sum.inr u) huNotZ
    omega
  have hH_cross_disj : ∀ (j1 j2 : Fin k), j1 ≠ j2 → ∀ (u : U),
      ¬ (0 < (H j1).degree (Sum.inr u) ∧ 0 < (H j2).degree (Sum.inr u)) := by
    intro j1 j2 hne u ⟨h1, h2⟩
    have huNotZ : Sum.inr u ∉ Z := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩; exact Sum.inl_ne_inr h
    have hd1 : (H j1).degree (Sum.inr u) = 2 := (hHdeg_cases j1 u).resolve_left (by omega)
    have hd2 : (H j2).degree (Sum.inr u) = 2 := (hHdeg_cases j2 u).resolve_left (by omega)
    have hdisj_inc : Disjoint (incidentEdges (H j1) (Sum.inr u)) (incidentEdges (H j2) (Sum.inr u)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact Set.disjoint_left.mp (hHdisj j1 j2 hne)
        (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he1).1)
        (SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp he2).1)
    have hsub_F : incidentEdges (H j1) (Sum.inr u) ∪ incidentEdges (H j2) (Sum.inr u) ⊆
        incidentEdges F (Sum.inr u) := by
      intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨heH, hum⟩ := Finset.mem_filter.mp he1
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono (hHconn j1).1 (SimpleGraph.mem_edgeFinset.mp heH)), hum⟩
      · obtain ⟨heH, hum⟩ := Finset.mem_filter.mp he2
        exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
          (SimpleGraph.edgeSet_mono (hHconn j2).1 (SimpleGraph.mem_edgeFinset.mp heH)), hum⟩
    have hsum_le : (H j1).degree (Sum.inr u) + (H j2).degree (Sum.inr u) ≤ F.degree (Sum.inr u) := by
      rw [← card_incidentEdges_eq_degree, ← card_incidentEdges_eq_degree,
        ← card_incidentEdges_eq_degree, ← Finset.card_union_of_disjoint hdisj_inc]
      exact Finset.card_le_card hsub_F
    have hF3 := hFdeg (Sum.inr u) huNotZ
    omega
  -- Step 4: For each `j : Fin k`, extract a spanning tree of pure block paths on `U` inside `H j`.
  have htree_U : ∀ j : Fin k, ∃ res : List (List U),
      res.length = N - 1 ∧
      (∀ q ∈ res, IsPureBlockPath AdjU blockCore q) ∧
      (blockPathGraph blockCore res).IsTree ∧
      (∀ i1 i2 : Fin res.length, i1 ≠ i2 → ∀ u, u ∈ res[i1] → u ∉ res[i2]) ∧
      (∀ q ∈ res, ∀ u ∈ q, 0 < (H j).degree (Sum.inr u)) := by
    intro j
    refine extract_pure_block_tree hN AdjU blockCore Gplus (H j)
      ((hHconn j).1.trans hFle)
      (fun _ _ h => h)
      (fun i u h => by
        cases u with
        | inl _ => exact False.elim h
        | inr b => exact ⟨b, rfl, h⟩)
      (fun w1 w2 h => by rcases w1 with e1 | b1 <;> rcases w2 with e2 | b2 <;> exact h)
      (hHconn j).2.1
      (fun u => by rcases hHdeg_cases j u with h0 | h2 <;> omega)
  choose resU hres_len hres_pure hres_tree hres_disj hres_deg using htree_U
  -- Step 5: Lift each pure block path `q : List U` back to a simple core-to-core path in `H₀` with `q_lifted.map qmap = q`!
  have hqmap_ext : ∀ (v : V) (hv : v ∈ E), qmap v = Sum.inl ⟨v, hv⟩ := by
    intro v hv
    have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    simp [qmap, hvNotC]
  have hqmap_inl_eq : ∀ {v : V} {ev : ↥(E : Set V)}, qmap v = Sum.inl ev → v = ev.1 := by
    intro v ev hq
    have hvNotC : v ∉ C := by intro hvC; simp [qmap, hvC] at hq
    exact congrArg Subtype.val (Sum.inl.inj (by simpa [qmap, hvNotC] using hq))
  have hqmap_inr_mem : ∀ {v : V} {b : ↥UsedBlocks}, qmap v = Sum.inr b → v ∈ P (blockCore b) := by
    intro v b hq
    have hvC : v ∈ C := by by_contra hnot; simp [qmap, hnot] at hq
    have hbv : blockOf ⟨v, hvC⟩ = b.1 :=
      congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, hvC] using hq))
    have hce : coreOf ⟨v, hvC⟩ = blockCore b := hblockCore_eq ⟨v, hvC⟩ b hbv
    exact hce ▸ hcoreOf ⟨v, hvC⟩
  have hlift_one : ∀ q : List U, IsPureBlockPath AdjU blockCore q →
      ∃ p : List V, IsSimpleCorePath H₀ P p ∧ p.map qmap = q :=
    fun q hq => lift_pure_block_path P blockCore qmap hqmap_ext hqmap_inl_eq hqmap_inr_mem q hq
  -- Lift all `k` trees!
  have hlift_tree : ∀ j : Fin k, ∃ (Tj : List (List V)) (hlen : Tj.length = (resU j).length),
      ∀ i : Fin Tj.length,
        IsSimpleCorePath H₀ P Tj[i] ∧
        Tj[i].map qmap = (resU j)[i.1]'(by omega) := by
    intro j
    let L := resU j
    have hgen : ∀ l : List (List U), (∀ q ∈ l, IsPureBlockPath AdjU blockCore q) →
        ∃ (lV : List (List V)) (hlen : lV.length = l.length),
          ∀ i : Fin lV.length, IsSimpleCorePath H₀ P lV[i] ∧
            lV[i].map qmap = l[i.1]'(by omega) := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl, fun i => Fin.elim0 i⟩
      | cons q t iht =>
        intro hall
        obtain ⟨p, hp, hpmap⟩ := hlift_one q (hall q List.mem_cons_self)
        obtain ⟨tV, htlen, hti⟩ := iht (fun q' hq' => hall q' (List.mem_cons_of_mem _ hq'))
        refine ⟨p :: tV, by simp [htlen], fun i => ?_⟩
        rcases i with ⟨n, hn⟩
        cases n with
        | zero => exact ⟨hp, hpmap⟩
        | succ m =>
          have hm : m < tV.length := by simp at hn; omega
          exact hti ⟨m, hm⟩
    exact hgen L (hres_pure j)
  choose T hT_len_eq hT_elem using hlift_tree
  -- Verify all 3 conclusions of Theorem 4.2!
  refine ⟨T, fun j => ?_, ?_, ?_⟩
  · -- Conclusion 1: each `T j` has simple core paths, length `N - 1`, and `coreEndpointGraph` = `blockPathGraph` (`IsTree`).
    have hlenj : (T j).length = N - 1 := (hT_len_eq j).trans (hres_len j)
    refine ⟨fun p hp => ?_, hlenj, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      exact (hT_elem j ⟨i, hi⟩).1
    · -- Show `coreEndpointGraph P (T j) = blockPathGraph blockCore (resU j)`.
      have hgeq : coreEndpointGraph P (T j) = blockPathGraph blockCore (resU j) := by
        ext a b
        simp only [coreEndpointGraph, blockPathGraph]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨p, hpT, hdir⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpT
          have hiU : i < (resU j).length := by rw [← hT_len_eq j]; exact hi
          have hmap : ((T j)[i]'hi).map qmap = (resU j)[i]'hiU := (hT_elem j ⟨i, hi⟩).2
          refine ⟨(resU j)[i]'hiU, List.getElem_mem hiU, ?_⟩
          have hcore_end : ∀ (c : Fin N) (u : V), u ∈ P c →
              ∃ b : ↥UsedBlocks, qmap u = Sum.inr b ∧ blockCore b = c := by
            intro c u huP
            have huC : u ∈ C := Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, huP⟩
            let b : ↥UsedBlocks :=
              ⟨blockOf ⟨u, huC⟩, Finset.mem_image_of_mem blockOf (Finset.mem_univ _)⟩
            refine ⟨b, by simp [qmap, huC, b], ?_⟩
            rw [← hblockCore_eq ⟨u, huC⟩ b rfl, hcoreOf_eq ⟨u, huC⟩ c huP]
          rcases hdir with ⟨⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩ | ⟨⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩
          · obtain ⟨b1, hqu, hb1c⟩ := hcore_end a u huP
            obtain ⟨b2, hqv, hb2c⟩ := hcore_end b v hvP
            refine ⟨b1, b2, ?_, ?_, Or.inl ⟨hb1c, hb2c⟩⟩
            · rw [← hmap, List.head?_map, huhd]; simp [hqu]
            · rw [← hmap, List.getLast?_map, hvgl]; simp [hqv]
          · obtain ⟨b1, hqu, hb1c⟩ := hcore_end b u huP
            obtain ⟨b2, hqv, hb2c⟩ := hcore_end a v hvP
            refine ⟨b1, b2, ?_, ?_, Or.inr ⟨hb1c, hb2c⟩⟩
            · rw [← hmap, List.head?_map, huhd]; simp [hqu]
            · rw [← hmap, List.getLast?_map, hvgl]; simp [hqv]
        · rintro ⟨q, hqR, b1, b2, hqhd, hqgl, hdir⟩
          obtain ⟨i, hiU, rfl⟩ := List.mem_iff_getElem.mp hqR
          have hi : i < (T j).length := by rw [hT_len_eq j]; exact hiU
          have hmap : ((T j)[i]'hi).map qmap = (resU j)[i]'hiU := (hT_elem j ⟨i, hi⟩).2
          have hne_p : (T j)[i] ≠ [] := isSimpleCorePath_ne_nil (hT_elem j ⟨i, hi⟩).1
          let u := (T j)[i].head hne_p
          let v := (T j)[i].getLast hne_p
          have hqu : qmap u = Sum.inr b1 := by
            have h1 : (((T j)[i]'hi).map qmap).head? = some (qmap u) := by
              rw [List.head?_map, List.head?_eq_some_head hne_p]; rfl
            rw [hmap, hqhd, Option.some.injEq] at h1
            exact h1.symm
          have hqv : qmap v = Sum.inr b2 := by
            have h1 : (((T j)[i]'hi).map qmap).getLast? = some (qmap v) := by
              rw [List.getLast?_map, List.getLast?_eq_some_getLast hne_p]; rfl
            rw [hmap, hqgl, Option.some.injEq] at h1
            exact h1.symm
          have huP : u ∈ P (blockCore b1) := by
            have huC : u ∈ C := by by_contra hnot; simp [qmap, hnot] at hqu
            have hbu : blockOf ⟨u, huC⟩ = b1.1 :=
              congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, huC] using hqu))
            have hce := hblockCore_eq ⟨u, huC⟩ b1 hbu
            exact hce ▸ hcoreOf ⟨u, huC⟩
          have hvP : v ∈ P (blockCore b2) := by
            have hvC : v ∈ C := by by_contra hnot; simp [qmap, hnot] at hqv
            have hbv : blockOf ⟨v, hvC⟩ = b2.1 :=
              congrArg Subtype.val (Sum.inr.inj (by simpa [qmap, hvC] using hqv))
            have hce := hblockCore_eq ⟨v, hvC⟩ b2 hbv
            exact hce ▸ hcoreOf ⟨v, hvC⟩
          refine ⟨(T j)[i], List.getElem_mem hi, ?_⟩
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨⟨u, huP, List.head?_eq_some_head hne_p⟩,
              ⟨v, hvP, List.getLast?_eq_some_getLast hne_p⟩⟩
          · exact Or.inr ⟨⟨u, huP, List.head?_eq_some_head hne_p⟩,
              ⟨v, hvP, List.getLast?_eq_some_getLast hne_p⟩⟩
      rw [hgeq]
      exact hres_tree j
  · -- Conclusion 2: Global vertex-disjointness across all trees and path positions.
    intro j1 j2 i1 i2 hne v hv1 hv2
    have hq1 : qmap v ∈ (resU j1)[i1.1]'(by rw [← hT_len_eq j1]; exact i1.2) := by
      rw [← (hT_elem j1 i1).2]; exact List.mem_map_of_mem hv1
    have hq2 : qmap v ∈ (resU j2)[i2.1]'(by rw [← hT_len_eq j2]; exact i2.2) := by
      rw [← (hT_elem j2 i2).2]; exact List.mem_map_of_mem hv2
    by_cases hj : j1 = j2
    · subst hj
      have hi_ne : (⟨i1.1, by rw [← hT_len_eq j1]; exact i1.2⟩ : Fin (resU j1).length) ≠
          ⟨i2.1, by rw [← hT_len_eq j1]; exact i2.2⟩ := fun h =>
        hne (Prod.ext rfl (Fin.mk.inj h))
      exact hres_disj j1 _ _ hi_ne (qmap v) hq1 hq2
    · exact hH_cross_disj j1 j2 hj (qmap v)
        ⟨hres_deg j1 _ (List.getElem_mem _) (qmap v) hq1,
         hres_deg j2 _ (List.getElem_mem _) (qmap v) hq2⟩
  · -- Conclusion 3: Every block is hit in at most one vertex and one path across all `k` trees.
    intro b j1 j2 i1 i2 u1 u2 hb1 hb2 hu1 hu2
    let b' : ↥UsedBlocks := ⟨b, Finset.mem_image.mpr ⟨u1, Finset.mem_univ u1, hb1⟩⟩
    have hqu1 : qmap u1.1 = Sum.inr b' := by
      have hu1C : u1.1 ∈ C := u1.2
      simp [qmap, hu1C, b', hb1]
    have hqu2 : qmap u2.1 = Sum.inr b' := by
      have hu2C : u2.1 ∈ C := u2.2
      simp [qmap, hu2C, b', hb2]
    have h1 : Sum.inr b' ∈ (resU j1)[i1.1]'(by rw [← hT_len_eq j1]; exact i1.2) := by
      rw [← hqu1, ← (hT_elem j1 i1).2]; exact List.mem_map_of_mem hu1
    have h2 : Sum.inr b' ∈ (resU j2)[i2.1]'(by rw [← hT_len_eq j2]; exact i2.2) := by
      rw [← hqu2, ← (hT_elem j2 i2).2]; exact List.mem_map_of_mem hu2
    have hj_eq : j1 = j2 := by
      by_contra hne
      exact hH_cross_disj j1 j2 hne (Sum.inr b')
        ⟨hres_deg j1 _ (List.getElem_mem _) (Sum.inr b') h1,
         hres_deg j2 _ (List.getElem_mem _) (Sum.inr b') h2⟩
    subst hj_eq
    have hi_eq : i1.1 = i2.1 := by
      by_contra hne
      have hi_ne : (⟨i1.1, by rw [← hT_len_eq j1]; exact i1.2⟩ : Fin (resU j1).length) ≠
          ⟨i2.1, by rw [← hT_len_eq j1]; exact i2.2⟩ := fun h => hne (Fin.mk.inj h)
      exact hres_disj j1 _ _ hi_ne (Sum.inr b') h1 h2
    have hi_fin : i1 = i2 := Fin.ext hi_eq
    have hu2' : u2.1 ∈ (T j1)[i1] := hi_fin ▸ hu2
    have hnd_map : ((T j1)[i1].map qmap).Nodup := by
      rw [(hT_elem j1 i1).2]
      exact (hres_pure j1 _ (List.getElem_mem _)).1.1
    have hu_eq : u1.1 = u2.1 :=
      (List.nodup_map_iff_inj_on (hT_elem j1 i1).1.1).mp hnd_map u1.1 hu1 u2.1 hu2'
        (hqu1.trans hqu2.symm)
    exact ⟨rfl, hi_eq, Subtype.ext hu_eq⟩

end SingletonBlockTreeRounding

/-! ## Part 6: Core-Clone Preliminary $K$-Trees (Corollary 4.3) -/

section CoreClonePreliminaryTrees

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Corollary 4.3 (Core-Clone Preliminary $K$-Trees).**
Given `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`), `K ≥ 1`, `m ≥ 1`,
`M_K = 6 * (c_conn * K + d_conn)`, `a = ⌈8 * M_K / m⌉ = (8 * M_K + m - 1) / m`,
pairwise disjoint cores `P : Fin N → Finset V` (`N ≥ 2`), and a nonnegative fractional
core-to-core path assignment `y` satisfying:
- every partition `π` of `Fin N` has crossing weight `≥ π.parts.card - 1`;
- every core vertex `v ∈ coreUnion P` has load `≤ 8 / m`;
- every exterior vertex `v ∈ extVerts P` has load `≤ 1 / M_K`;

cloning each physical core vertex `a` times, splitting `M_K * y` uniformly across `a²` clone pairs,
and applying Theorem 4.2 (`singleton_block_tree_rounding`) with singleton blocks yields `K`
spanning trees of simple core-to-core paths in `G` whose exterior traces are pairwise
vertex-disjoint across all `K` trees and path positions, and where each physical core vertex
`v ∈ coreUnion P` appears in at most `a` path occurrences across all `K` trees. -/
theorem core_clone_preliminary_trees
    {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) (hpack : TConnectorPacker c_conn d_conn)
    {K : ℕ} (hK : 1 ≤ K) {m : ℕ} (hm : 1 ≤ m)
    {G : SimpleGraph V} {N : ℕ} (hN : 2 ≤ N)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    {ι : Type*} [Fintype ι]
    (path : ι → List V) (hpath : ∀ r : ι, IsSimpleCorePath G P (path r))
    (y : ι → ℝ) (hy_nonneg : ∀ r : ι, 0 ≤ y r)
    (hy_part : ∀ π : Finpartition (Finset.univ : Finset (Fin N)),
      ((π.parts.card : ℝ) - 1) ≤
        ∑ r ∈ Finset.univ.filter (fun r => pathCrossesPartition P π (path r)), y r)
    (hy_core : ∀ v ∈ coreUnion P,
      ∑ r ∈ Finset.univ.filter (fun r => v ∈ path r), y r ≤ 8 / (m : ℝ))
    (hy_ext : ∀ v ∈ extVerts P,
      ∑ r ∈ Finset.univ.filter (fun r => v ∈ path r), y r ≤
        1 / ((6 * (c_conn * K + d_conn) : ℕ) : ℝ)) :
    let M_K := 6 * (c_conn * K + d_conn)
    let a := (8 * M_K + m - 1) / m
    ∃ T : Fin K → List (List V),
      (∀ j : Fin K,
        (∀ p ∈ T j, IsSimpleCorePath G P p) ∧
        (T j).length = N - 1 ∧
        (coreEndpointGraph P (T j)).IsTree) ∧
      (∀ j1 j2 : Fin K, ∀ i1 : Fin (T j1).length, ∀ i2 : Fin (T j2).length,
        (j1, i1.1) ≠ (j2, i2.1) → ∀ v ∈ extVerts P, v ∈ (T j1)[i1] → v ∉ (T j2)[i2]) ∧
      (∀ v ∈ coreUnion P,
        ((Finset.univ : Finset ((j : Fin K) × Fin (T j).length)).filter
          (fun idx => v ∈ (T idx.1)[idx.2])).card ≤ a) := by
  classical
  dsimp only
  set M_K : ℕ := 6 * (c_conn * K + d_conn)
  set a : ℕ := (8 * M_K + m - 1) / m
  have hMK_pos : 1 ≤ M_K := by
    have h1 : 1 ≤ c_conn * K := Nat.mul_pos (by omega) (by omega)
    omega
  have ha_pos : 1 ≤ a := by
    change 1 ≤ (8 * M_K + m - 1) / m
    rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]
    omega
  have ha_mul : 8 * M_K ≤ a * m := by
    have hdiv : m * a + (8 * M_K + m - 1) % m = 8 * M_K + m - 1 :=
      Nat.div_add_mod (8 * M_K + m - 1) m
    have hmod := Nat.mod_lt (8 * M_K + m - 1) (by omega : 0 < m)
    have hma : m * a = a * m := Nat.mul_comm m a
    omega
  have hMK_Rpos : (0 : ℝ) < (M_K : ℝ) := by exact_mod_cast (by omega : 0 < M_K)
  have ha_Rpos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have ha_mul_R : (8 : ℝ) * (M_K : ℝ) ≤ (a : ℝ) * (m : ℝ) := by exact_mod_cast ha_mul
  -- Cloned vertex type `V_clone`, projection `proj`, graph `G_clone`, and cores `P_clone`.
  let C : Finset V := coreUnion P
  let E : Finset V := extVerts P
  let V_clone := ↥(E : Set V) ⊕ (↥(C : Set V) × Fin a)
  let proj : V_clone → V := fun x =>
    match x with
    | Sum.inl ev => ev.1
    | Sum.inr ⟨cv, _⟩ => cv.1
  let G_clone : SimpleGraph V_clone :=
    { Adj := fun x y => G.Adj (proj x) (proj y)
      symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
      loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩ }
  let P_clone : Fin N → Finset V_clone := fun i =>
    ((Finset.univ : Finset (↥(C : Set V) × Fin a)).filter (fun ct => ct.1.1 ∈ P i)).image Sum.inr
  have hmem_P_clone : ∀ (i : Fin N) (x : V_clone),
      x ∈ P_clone i ↔ ∃ (cv : ↥(C : Set V)) (t : Fin a), x = Sum.inr (cv, t) ∧ cv.1 ∈ P i := by
    intro i x
    simp only [P_clone, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨cv, t⟩, hmem, rfl⟩; exact ⟨cv, t, rfl, hmem⟩
    · rintro ⟨cv, t, rfl, hmem⟩; exact ⟨(cv, t), hmem, rfl⟩
  have hP_clone_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P_clone i) (P_clone j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨cv1, t1, rfl, h1⟩ := (hmem_P_clone i x).mp hxi
    obtain ⟨cv2, t2, heq, h2⟩ := (hmem_P_clone j _).mp hxj
    have hcv : cv1 = cv2 := congrArg Prod.fst (Sum.inr.inj heq)
    subst hcv
    exact Finset.disjoint_left.mp (hP_disj i j hne) h1 h2
  have hcoreUnion_clone : ∀ x : V_clone,
      x ∈ coreUnion P_clone ↔ ∃ (cv : ↥(C : Set V)) (t : Fin a), x = Sum.inr (cv, t) := by
    intro x
    simp only [coreUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨cv, t, rfl, _⟩ := (hmem_P_clone i x).mp hi
      exact ⟨cv, t, rfl⟩
    · rintro ⟨cv, t, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp cv.2
      exact ⟨i, (hmem_P_clone i _).mpr ⟨cv, t, rfl, hi⟩⟩
  have hextVerts_clone : ∀ x : V_clone,
      x ∈ extVerts P_clone ↔ ∃ ev : ↥(E : Set V), x = Sum.inl ev := by
    intro x
    simp only [extVerts, Finset.mem_sdiff, Finset.mem_univ, true_and, hcoreUnion_clone]
    cases x with
    | inl ev =>
      constructor
      · intro _; exact ⟨ev, rfl⟩
      · rintro _ ⟨_, _, h⟩; exact Sum.inl_ne_inr h
    | inr ct =>
      constructor
      · intro h; exfalso; exact h ⟨ct.1, ct.2, rfl⟩
      · rintro ⟨_, h⟩; exact absurd h Sum.inr_ne_inl
  -- Clone every fractional simple core-to-core path `path r` across all `(t1, t2) : Fin a × Fin a`.
  have hpath_ne : ∀ r : ι, path r ≠ [] := fun r => isSimpleCorePath_ne_nil (hpath r)
  let uHd : ι → V := fun r => (path r).head (hpath_ne r)
  let uGl : ι → V := fun r => (path r).getLast (hpath_ne r)
  have huHd_C : ∀ r : ι, uHd r ∈ C := by
    intro r
    obtain ⟨i, _, _, ⟨u, huP, huhd⟩, _⟩ := (hpath r).2.2.2.1
    have heq : uHd r = u := Option.some.inj ((List.head?_eq_some_head (hpath_ne r)).symm.trans huhd)
    rw [heq]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, huP⟩
  have huGl_C : ∀ r : ι, uGl r ∈ C := by
    intro r
    obtain ⟨_, j, _, _, ⟨v, hvP, hvgl⟩⟩ := (hpath r).2.2.2.1
    have heq : uGl r = v := Option.some.inj ((List.getLast?_eq_some_getLast (hpath_ne r)).symm.trans hvgl)
    rw [heq]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hvP⟩
  have huHd_ne_uGl : ∀ r : ι, uHd r ≠ uGl r := by
    intro r heq
    obtain ⟨i, j, hij, ⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩ := (hpath r).2.2.2.1
    have hu : uHd r = u := Option.some.inj ((List.head?_eq_some_head (hpath_ne r)).symm.trans huhd)
    have hv : uGl r = v := Option.some.inj ((List.getLast?_eq_some_getLast (hpath_ne r)).symm.trans hvgl)
    rw [hu, hv] at heq
    subst heq
    exact Finset.disjoint_left.mp (hP_disj i j hij) huP hvP
  let midClone : ι → List V_clone := fun r =>
    ((path r).tail.dropLast).attach.map fun x =>
      Sum.inl ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, (hpath r).2.2.2.2 x.1 x.2⟩⟩
  have hmidClone_proj : ∀ r : ι, (midClone r).map proj = (path r).tail.dropLast := by
    intro r
    simp only [midClone, List.map_map]
    have hcomp : proj ∘ (fun x : {v // v ∈ (path r).tail.dropLast} =>
        (Sum.inl ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, (hpath r).2.2.2.2 x.1 x.2⟩⟩ : V_clone)) =
        fun x => id x.1 := rfl
    rw [hcomp, List.attach_map_val, List.map_id]
  let ι_clone := ι × Fin a × Fin a
  let path_clone : ι_clone → List V_clone := fun ⟨r, t1, t2⟩ =>
    Sum.inr (⟨uHd r, huHd_C r⟩, t1) :: (midClone r ++ [Sum.inr (⟨uGl r, huGl_C r⟩, t2)])
  have hproj_clone : ∀ (r : ι) (t1 t2 : Fin a), (path_clone (r, t1, t2)).map proj = path r := by
    intro r t1 t2
    simp only [path_clone, List.map_cons, List.map_append, hmidClone_proj, proj]
    exact (list_decomp_of_two_le (hpath r).2.2.1).symm
  have hpath_clone : ∀ c : ι_clone, IsSimpleCorePath G_clone P_clone (path_clone c) := by
    rintro ⟨r, t1, t2⟩
    have hpr := hpath r
    have hnd : (path_clone (r, t1, t2)).Nodup :=
      ((hproj_clone r t1 t2).symm ▸ hpr.1).of_map
    have hch : (path_clone (r, t1, t2)).IsChain G_clone.Adj := by
      have h1 : ((path_clone (r, t1, t2)).map proj).IsChain G.Adj := by
        rw [hproj_clone]; exact hpr.2.1
      exact (List.isChain_map proj).mp h1
    have hlen : 2 ≤ (path_clone (r, t1, t2)).length := by simp [path_clone]
    obtain ⟨i, j, hij, ⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩ := hpr.2.2.2.1
    have hu : uHd r = u := Option.some.inj ((List.head?_eq_some_head (hpath_ne r)).symm.trans huhd)
    have hv : uGl r = v := Option.some.inj ((List.getLast?_eq_some_getLast (hpath_ne r)).symm.trans hvgl)
    have hends : ∃ i j : Fin N, i ≠ j ∧
        (∃ x ∈ P_clone i, (path_clone (r, t1, t2)).head? = some x) ∧
        (∃ y ∈ P_clone j, (path_clone (r, t1, t2)).getLast? = some y) := by
      refine ⟨i, j, hij,
        ⟨Sum.inr (⟨uHd r, huHd_C r⟩, t1), (hmem_P_clone i _).mpr ⟨⟨uHd r, huHd_C r⟩, t1, rfl, hu ▸ huP⟩, rfl⟩,
        ⟨Sum.inr (⟨uGl r, huGl_C r⟩, t2), (hmem_P_clone j _).mpr ⟨⟨uGl r, huGl_C r⟩, t2, rfl, hv ▸ hvP⟩, ?_⟩⟩
      simp only [path_clone, List.getLast?_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hint : ∀ x ∈ (path_clone (r, t1, t2)).tail.dropLast, x ∉ coreUnion P_clone := by
      intro x hx
      have htd : (path_clone (r, t1, t2)).tail.dropLast = midClone r := by
        simp only [path_clone, List.tail_cons, List.dropLast_concat]
      rw [htd] at hx
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      rw [hcoreUnion_clone]
      rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h
    exact ⟨hnd, hch, hlen, hends, hint⟩
  -- Scaled split fractional weights `y_clone`.
  let y_clone : ι_clone → ℝ := fun ⟨r, _, _⟩ => (M_K : ℝ) * y r / ((a : ℝ) * (a : ℝ))
  have hy_clone_nonneg : ∀ c : ι_clone, 0 ≤ y_clone c := by
    rintro ⟨r, _, _⟩
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hy_nonneg r))
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  -- Helper: summing a constant over `Fin a × Fin a` cancels `/ (a * a)`.
  have hsum_pair_cancel : ∀ r : ι,
      ∑ _ : Fin a × Fin a, ((M_K : ℝ) * y r / ((a : ℝ) * (a : ℝ))) = (M_K : ℝ) * y r := by
    intro r
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_Rpos
    field_simp [ha_ne]
  -- Check bipartition cut bound `hy_clone_cut`.
  have hy_clone_cut : ∀ A : Finset (Fin N), A.Nonempty → Aᶜ.Nonempty →
      ((6 * (c_conn * K + d_conn) : ℕ) : ℝ) ≤
        ∑ c ∈ Finset.univ.filter (fun c => pathCrossesCut P_clone A (path_clone c)), y_clone c := by
    intro A hAne hAcne
    have hcut_iff : ∀ (r : ι) (t1 t2 : Fin a),
        pathCrossesCut P_clone A (path_clone (r, t1, t2)) ↔ pathCrossesCut P A (path r) := by
      intro r t1 t2
      have hhd_c : (path_clone (r, t1, t2)).head? = some (Sum.inr (⟨uHd r, huHd_C r⟩, t1)) := rfl
      have hgl_c : (path_clone (r, t1, t2)).getLast? = some (Sum.inr (⟨uGl r, huGl_C r⟩, t2)) := by
        simp only [path_clone, List.getLast?_cons_of_ne_nil
          (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      have hhd_r : (path r).head? = some (uHd r) := List.head?_eq_some_head (hpath_ne r)
      have hgl_r : (path r).getLast? = some (uGl r) := List.getLast?_eq_some_getLast (hpath_ne r)
      constructor
      · rintro ⟨i, j, hside, ⟨x, hxP, hxhd⟩, ⟨z, hzP, hzgl⟩⟩
        have hx : x = Sum.inr (⟨uHd r, huHd_C r⟩, t1) := Option.some.inj (hxhd.symm.trans hhd_c)
        have hz : z = Sum.inr (⟨uGl r, huGl_C r⟩, t2) := Option.some.inj (hzgl.symm.trans hgl_c)
        subst hx; subst hz
        obtain ⟨cv1, _, heq1, h1P⟩ := (hmem_P_clone i _).mp hxP
        obtain ⟨cv2, _, heq2, h2P⟩ := (hmem_P_clone j _).mp hzP
        have hcv1 : cv1.1 = uHd r := congrArg (fun p => p.1.1) (Sum.inr.inj heq1.symm)
        have hcv2 : cv2.1 = uGl r := congrArg (fun p => p.1.1) (Sum.inr.inj heq2.symm)
        exact ⟨i, j, hside, ⟨uHd r, hcv1 ▸ h1P, hhd_r⟩, ⟨uGl r, hcv2 ▸ h2P, hgl_r⟩⟩
      · rintro ⟨i, j, hside, ⟨u, huP, huhd⟩, ⟨v, hvP, hvgl⟩⟩
        have hu : u = uHd r := Option.some.inj (huhd.symm.trans hhd_r)
        have hv : v = uGl r := Option.some.inj (hvgl.symm.trans hgl_r)
        subst hu; subst hv
        exact ⟨i, j, hside,
          ⟨Sum.inr (⟨uHd r, huHd_C r⟩, t1), (hmem_P_clone i _).mpr ⟨⟨uHd r, huHd_C r⟩, t1, rfl, huP⟩, hhd_c⟩,
          ⟨Sum.inr (⟨uGl r, huGl_C r⟩, t2), (hmem_P_clone j _).mpr ⟨⟨uGl r, huGl_C r⟩, t2, rfl, hvP⟩, hgl_c⟩⟩
    have hsum_eq : ∑ c ∈ Finset.univ.filter (fun c => pathCrossesCut P_clone A (path_clone c)), y_clone c =
        (M_K : ℝ) * ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [hcut_iff]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · exact hsum_pair_cancel r
      · simp
    rw [hsum_eq]
    have h1 : (1 : ℝ) ≤ ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r :=
      bipartition_of_finpartition P path y 1 (fun π => by simpa using hy_part π) A hAne hAcne
    calc ((6 * (c_conn * K + d_conn) : ℕ) : ℝ)
        = (M_K : ℝ) * 1 := by simp [M_K]
      _ ≤ (M_K : ℝ) * ∑ r ∈ Finset.univ.filter (fun r => pathCrossesCut P A (path r)), y r :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  -- Check exterior load bound `hy_clone_ext`.
  have hy_clone_ext : ∀ x ∈ extVerts P_clone,
      ∑ c ∈ Finset.univ.filter (fun c => x ∈ path_clone c), y_clone c ≤ 1 := by
    intro x hxE
    obtain ⟨ev, rfl⟩ := (hextVerts_clone x).mp hxE
    have hmem_iff : ∀ (r : ι) (t1 t2 : Fin a),
        Sum.inl ev ∈ path_clone (r, t1, t2) ↔ ev.1 ∈ path r := by
      intro r t1 t2
      constructor
      · intro hmem
        have h1 : proj (Sum.inl ev) ∈ (path_clone (r, t1, t2)).map proj := List.mem_map_of_mem hmem
        rw [hproj_clone] at h1
        exact h1
      · intro hmem
        have hevNotC : ev.1 ∉ C := (Finset.mem_sdiff.mp ev.2).2
        rcases (isSimpleCorePath_mem_decomp (hpath r)).mp hmem with hhd | hmid | hgl
        · exact absurd (hhd ▸ huHd_C r) hevNotC
        · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
          exact List.mem_map.mpr ⟨⟨ev.1, hmid⟩, List.mem_attach _ _, by simp⟩
        · exact absurd (hgl ▸ huGl_C r) hevNotC
    have hsum_eq : ∑ c ∈ Finset.univ.filter (fun c => Sum.inl ev ∈ path_clone c), y_clone c =
        (M_K : ℝ) * ∑ r ∈ Finset.univ.filter (fun r => ev.1 ∈ path r), y r := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [hmem_iff]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · exact hsum_pair_cancel r
      · simp
    rw [hsum_eq]
    calc (M_K : ℝ) * ∑ r ∈ Finset.univ.filter (fun r => ev.1 ∈ path r), y r
        ≤ (M_K : ℝ) * (1 / (M_K : ℝ)) :=
          mul_le_mul_of_nonneg_left (hy_ext ev.1 ev.2) (Nat.cast_nonneg _)
      _ = 1 := by field_simp [ne_of_gt hMK_Rpos]
  -- Check singleton-block load bound `hy_clone_block` (each clone vertex is its own singleton block).
  have hy_clone_block : ∀ b : ↥(coreUnion P_clone : Set V_clone),
      ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P_clone : Set V_clone)).filter (fun v => id v = b),
        ∑ c ∈ Finset.univ.filter (fun c => v.1 ∈ path_clone c), y_clone c ≤ 1 := by
    intro b
    have hfilt : (Finset.univ : Finset ↥(coreUnion P_clone : Set V_clone)).filter (fun v => id v = b) = {b} := by
      ext v; simp [id]
    rw [hfilt, Finset.sum_singleton]
    obtain ⟨cv, t, hb_eq⟩ := (hcoreUnion_clone b.1).mp b.2
    rw [hb_eq]
    have hmem_core : ∀ (r : ι) (t1 t2 : Fin a),
        Sum.inr (cv, t) ∈ path_clone (r, t1, t2) ↔
          (cv.1 = uHd r ∧ t = t1) ∨ (cv.1 = uGl r ∧ t = t2) := by
      intro r t1 t2
      simp only [path_clone, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      have hnot_mid : Sum.inr (cv, t) ∉ midClone r := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h
      constructor
      · rintro (h1 | (h2 | h3))
        · rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨hcveq, hteq⟩
          exact Or.inl ⟨congrArg Subtype.val hcveq, hteq⟩
        · exact absurd h2 hnot_mid
        · rcases Prod.mk.inj (Sum.inr.inj h3) with ⟨hcveq, hteq⟩
          exact Or.inr ⟨congrArg Subtype.val hcveq, hteq⟩
      · rintro (⟨hcveq, hteq⟩ | ⟨hcveq, hteq⟩)
        · exact Or.inl (by congr 1; exact Prod.ext (Subtype.ext hcveq) hteq)
        · exact Or.inr (Or.inr (by congr 1; exact Prod.ext (Subtype.ext hcveq) hteq))
    have hper_r : ∀ r : ι,
        ∑ p : Fin a × Fin a,
            (if Sum.inr (cv, t) ∈ path_clone (r, p.1, p.2) then y_clone (r, p.1, p.2) else 0) ≤
          if cv.1 ∈ path r then ((M_K : ℝ) / (a : ℝ)) * y r else 0 := by
      intro r
      simp_rw [hmem_core]
      by_cases hhd : cv.1 = uHd r
      · have hcv_in : cv.1 ∈ path r := by rw [hhd]; exact List.head_mem (hpath_ne r)
        rw [if_pos hcv_in]
        have hsum_eq : ∑ p : Fin a × Fin a,
              (if (cv.1 = uHd r ∧ t = p.1) ∨ (cv.1 = uGl r ∧ t = p.2) then y_clone (r, p.1, p.2) else 0) =
            ∑ _ : Fin a, ((M_K : ℝ) * y r / ((a : ℝ) * (a : ℝ))) := by
          rw [Fintype.sum_prod_type]
          simp only [hhd, huHd_ne_uGl r, true_and, false_and, or_false]
          rw [Finset.sum_eq_single t]
          · simp [y_clone]
          · intro t1 _ hne
            have hne' : t ≠ t1 := hne.symm
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ t) h
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_Rpos
        apply le_of_eq; field_simp [ha_ne]
      · by_cases hgl : cv.1 = uGl r
        · have hcv_in : cv.1 ∈ path r := by rw [hgl]; exact List.getLast_mem (hpath_ne r)
          rw [if_pos hcv_in]
          have hsum_eq : ∑ p : Fin a × Fin a,
                (if (cv.1 = uHd r ∧ t = p.1) ∨ (cv.1 = uGl r ∧ t = p.2) then y_clone (r, p.1, p.2) else 0) =
              ∑ _ : Fin a, ((M_K : ℝ) * y r / ((a : ℝ) * (a : ℝ))) := by
            rw [Fintype.sum_prod_type]
            simp only [hgl, (huHd_ne_uGl r).symm, false_and, true_and, false_or]
            refine Finset.sum_congr rfl fun t1 _ => ?_
            rw [Finset.sum_eq_single t]
            · simp [y_clone]
            · intro t2 _ hne
              have hne' : t ≠ t2 := hne.symm
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ t) h
          rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have ha_ne : (a : ℝ) ≠ 0 := ne_of_gt ha_Rpos
          apply le_of_eq; field_simp [ha_ne]
        · simp only [hhd, hgl, false_and, or_self, ↓reduceIte, Finset.sum_const_zero]
          split_ifs
          · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hy_nonneg r)
          · exact le_rfl
    have htotal_le : ∑ c ∈ Finset.univ.filter (fun c => Sum.inr (cv, t) ∈ path_clone c), y_clone c ≤
        ((M_K : ℝ) / (a : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r => cv.1 ∈ path r), y r := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      calc ∑ r : ι, ∑ p : Fin a × Fin a,
              (if Sum.inr (cv, t) ∈ path_clone (r, p.1, p.2) then y_clone (r, p.1, p.2) else 0)
          ≤ ∑ r : ι, (if cv.1 ∈ path r then ((M_K : ℝ) / (a : ℝ)) * y r else 0) :=
            Finset.sum_le_sum fun r _ => hper_r r
        _ = ((M_K : ℝ) / (a : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r => cv.1 ∈ path r), y r := by
            rw [Finset.mul_sum, Finset.sum_filter]
    calc ∑ c ∈ Finset.univ.filter (fun c => Sum.inr (cv, t) ∈ path_clone c), y_clone c
        ≤ ((M_K : ℝ) / (a : ℝ)) * ∑ r ∈ Finset.univ.filter (fun r => cv.1 ∈ path r), y r := htotal_le
      _ ≤ ((M_K : ℝ) / (a : ℝ)) * (8 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (hy_core cv.1 cv.2)
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ ≤ 1 := by
          have ham_pos : (0 : ℝ) < (a : ℝ) * (m : ℝ) := mul_pos ha_Rpos hm_Rpos
          rw [div_mul_div_comm, div_le_one ham_pos]
          linarith
  -- Apply Theorem 4.2 (`singleton_block_tree_rounding`) on the cloned instance!
  obtain ⟨Tc, hTc_tree, hTc_disj, _⟩ :=
    singleton_block_tree_rounding hc hpack hK hN P_clone hP_clone_disj
      (id : ↥(coreUnion P_clone : Set V_clone) → ↥(coreUnion P_clone : Set V_clone))
      (fun u v (huv : u = v) i hi => huv ▸ hi)
      path_clone hpath_clone y_clone hy_clone_nonneg hy_clone_cut
      (fun x hx => by
        refine le_trans (le_of_eq ?_) (hy_clone_ext x hx)
        congr 1; ext c; simp)
      (fun b => by
        refine le_trans (le_of_eq ?_) (hy_clone_block b)
        refine Finset.sum_congr (by ext v; simp) fun v _ => ?_
        congr 1; ext c; simp)
  -- Project each cloned tree back to `G` via `proj`.
  let T : Fin K → List (List V) := fun j => (Tc j).map (List.map proj)
  have hT_len : ∀ j : Fin K, (T j).length = (Tc j).length := fun j => List.length_map _
  refine ⟨T, fun j => ?_, ?_, ?_⟩
  · -- Conclusion 1: every `T j` is a spanning tree of `N - 1` simple core-to-core paths in `G`.
    refine ⟨?_, by rw [hT_len, (hTc_tree j).2.1], ?_⟩
    · intro p' hp'
      rcases List.mem_map.mp hp' with ⟨p, hpTc, rfl⟩
      have hp := (hTc_tree j).1 p hpTc
      have hpne : p ≠ [] := isSimpleCorePath_ne_nil hp
      obtain ⟨i, j', hij', ⟨x0, hx0P, hx0hd⟩, ⟨x1, hx1P, hx1gl⟩⟩ := hp.2.2.2.1
      have hhd_eq : p.head hpne = x0 :=
        Option.some.inj ((List.head?_eq_some_head hpne).symm.trans hx0hd)
      have hgl_eq : p.getLast hpne = x1 :=
        Option.some.inj ((List.getLast?_eq_some_getLast hpne).symm.trans hx1gl)
      obtain ⟨cv0, t0, rfl, hcv0P⟩ := (hmem_P_clone i x0).mp hx0P
      obtain ⟨cv1, t1, rfl, hcv1P⟩ := (hmem_P_clone j' x1).mp hx1P
      have hp_nd : (p.map proj).Nodup := by
        rw [List.nodup_map_iff_inj_on hp.1]
        intro a ha b hb hproj_eq
        have hmem_case : ∀ w ∈ p,
            (w = Sum.inr (cv0, t0) ∧ proj w ∈ P i) ∨
            (w = Sum.inr (cv1, t1) ∧ proj w ∈ P j') ∨
            (∃ ev : ↥(E : Set V), w = Sum.inl ev ∧ proj w ∉ C) := by
          intro w hw
          rcases (isSimpleCorePath_mem_decomp hp).mp hw with h1 | h2 | h3
          · exact Or.inl ⟨h1.trans hhd_eq, by rw [h1, hhd_eq]; exact hcv0P⟩
          · have hwE : w ∈ extVerts P_clone := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hp.2.2.2.2 w h2⟩
            obtain ⟨ev, rfl⟩ := (hextVerts_clone w).mp hwE
            exact Or.inr (Or.inr ⟨ev, rfl, (Finset.mem_sdiff.mp ev.2).2⟩)
          · exact Or.inr (Or.inl ⟨h3.trans hgl_eq, by rw [h3, hgl_eq]; exact hcv1P⟩)
        rcases hmem_case a ha with ⟨rfl, haP⟩ | ⟨rfl, haP⟩ | ⟨eva, rfl, haNotC⟩ <;>
          rcases hmem_case b hb with ⟨rfl, hbP⟩ | ⟨rfl, hbP⟩ | ⟨evb, rfl, hbNotC⟩
        · rfl
        · exfalso; exact Finset.disjoint_left.mp (hP_disj i j' hij') haP (hproj_eq ▸ hbP)
        · exfalso; exact hbNotC (hproj_eq ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, haP⟩)
        · exfalso; exact Finset.disjoint_left.mp (hP_disj i j' hij') (hproj_eq ▸ hbP) haP
        · rfl
        · exfalso; exact hbNotC (hproj_eq ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', haP⟩)
        · exfalso; exact haNotC (hproj_eq.symm ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hbP⟩)
        · exfalso; exact haNotC (hproj_eq.symm ▸ Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', hbP⟩)
        · congr 1; exact Subtype.ext hproj_eq
      have hp_ch : (p.map proj).IsChain G.Adj := (List.isChain_map proj).mpr hp.2.1
      have hp_len : 2 ≤ (p.map proj).length := by rw [List.length_map]; exact hp.2.2.1
      have hp_ends : ∃ i1 i2 : Fin N, i1 ≠ i2 ∧
          (∃ u ∈ P i1, (p.map proj).head? = some u) ∧
          (∃ v ∈ P i2, (p.map proj).getLast? = some v) :=
        ⟨i, j', hij',
          ⟨cv0.1, hcv0P, by rw [List.head?_map, hx0hd]; rfl⟩,
          ⟨cv1.1, hcv1P, by rw [List.getLast?_map, hx1gl]; rfl⟩⟩
      have hp_int : ∀ v ∈ (p.map proj).tail.dropLast, v ∉ coreUnion P := by
        intro v hv
        rw [← List.map_tail, ← List.map_dropLast] at hv
        rcases List.mem_map.mp hv with ⟨w, hw, rfl⟩
        have hwE : w ∈ extVerts P_clone := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hp.2.2.2.2 w hw⟩
        obtain ⟨ev, rfl⟩ := (hextVerts_clone w).mp hwE
        exact (Finset.mem_sdiff.mp ev.2).2
      exact ⟨hp_nd, hp_ch, hp_len, hp_ends, hp_int⟩
    · -- Show `coreEndpointGraph P (T j) = coreEndpointGraph P_clone (Tc j)`.
      have hgeq : coreEndpointGraph P (T j) = coreEndpointGraph P_clone (Tc j) := by
        ext c1 c2
        simp only [coreEndpointGraph]
        refine and_congr_right fun _ => ?_
        have hend_iff : ∀ (p : List V_clone), p ∈ Tc j → ∀ (c : Fin N),
            ((∃ u ∈ P c, (p.map proj).head? = some u) ↔ (∃ x ∈ P_clone c, p.head? = some x)) ∧
            ((∃ v ∈ P c, (p.map proj).getLast? = some v) ↔ (∃ y ∈ P_clone c, p.getLast? = some y)) := by
          intro p hpTc c
          have hp := (hTc_tree j).1 p hpTc
          have hpne : p ≠ [] := isSimpleCorePath_ne_nil hp
          obtain ⟨i1, i2, _, ⟨x0, hx0P, hx0hd⟩, ⟨x1, hx1P, hx1gl⟩⟩ := hp.2.2.2.1
          obtain ⟨cv0, t0, rfl, _⟩ := (hmem_P_clone i1 x0).mp hx0P
          obtain ⟨cv1, t1, rfl, _⟩ := (hmem_P_clone i2 x1).mp hx1P
          constructor
          · constructor
            · rintro ⟨u, huP, huhd⟩
              rw [List.head?_map, hx0hd, Option.map_some, Option.some.injEq] at huhd
              dsimp only [proj] at huhd
              exact ⟨Sum.inr (cv0, t0), (hmem_P_clone c _).mpr ⟨cv0, t0, rfl, huhd ▸ huP⟩, hx0hd⟩
            · rintro ⟨x, hxP, hxhd⟩
              obtain ⟨cv, t, rfl, hcvP⟩ := (hmem_P_clone c x).mp hxP
              exact ⟨cv.1, hcvP, by rw [List.head?_map, hxhd]; rfl⟩
          · constructor
            · rintro ⟨v, hvP, hvgl⟩
              rw [List.getLast?_map, hx1gl, Option.map_some, Option.some.injEq] at hvgl
              dsimp only [proj] at hvgl
              exact ⟨Sum.inr (cv1, t1), (hmem_P_clone c _).mpr ⟨cv1, t1, rfl, hvgl ▸ hvP⟩, hx1gl⟩
            · rintro ⟨y, hyP, hygl⟩
              obtain ⟨cv, t, rfl, hcvP⟩ := (hmem_P_clone c y).mp hyP
              exact ⟨cv.1, hcvP, by rw [List.getLast?_map, hygl]; rfl⟩
        constructor
        · rintro ⟨p', hp'T, hdir⟩
          rcases List.mem_map.mp hp'T with ⟨p, hpTc, rfl⟩
          refine ⟨p, hpTc, ?_⟩
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hend_iff p hpTc c1).1.mp h1, (hend_iff p hpTc c2).2.mp h2⟩
          · exact Or.inr ⟨(hend_iff p hpTc c2).1.mp h1, (hend_iff p hpTc c1).2.mp h2⟩
        · rintro ⟨p, hpTc, hdir⟩
          refine ⟨p.map proj, List.mem_map_of_mem hpTc, ?_⟩
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hend_iff p hpTc c1).1.mpr h1, (hend_iff p hpTc c2).2.mpr h2⟩
          · exact Or.inr ⟨(hend_iff p hpTc c2).1.mpr h1, (hend_iff p hpTc c1).2.mpr h2⟩
      rw [hgeq]
      exact (hTc_tree j).2.2
  · -- Conclusion 2: Exterior traces are pairwise vertex-disjoint across all `K` trees and path positions.
    intro j1 j2 i1 i2 hne v hvE hv1 hv2
    have hi1 : i1.1 < (Tc j1).length := by rw [← hT_len j1]; exact i1.2
    have hi2 : i2.1 < (Tc j2).length := by rw [← hT_len j2]; exact i2.2
    have hv1' : v ∈ ((Tc j1)[i1.1]'hi1).map proj := by
      simpa [T, List.getElem_map] using hv1
    have hv2' : v ∈ ((Tc j2)[i2.1]'hi2).map proj := by
      simpa [T, List.getElem_map] using hv2
    rcases List.mem_map.mp hv1' with ⟨x1, hx1, hpx1⟩
    rcases List.mem_map.mp hv2' with ⟨x2, hx2, hpx2⟩
    have hvNotC : v ∉ C := (Finset.mem_sdiff.mp hvE).2
    have hx1_eq : x1 = Sum.inl ⟨v, hvE⟩ := by
      cases x1 with
      | inl ev => congr 1; exact Subtype.ext hpx1
      | inr ct => exact absurd (hpx1 ▸ ct.1.2) hvNotC
    have hx2_eq : x2 = Sum.inl ⟨v, hvE⟩ := by
      cases x2 with
      | inl ev => congr 1; exact Subtype.ext hpx2
      | inr ct => exact absurd (hpx2 ▸ ct.1.2) hvNotC
    exact hTc_disj j1 j2 ⟨i1.1, hi1⟩ ⟨i2.1, hi2⟩ hne (Sum.inl ⟨v, hvE⟩)
      (hx1_eq ▸ hx1) (hx2_eq ▸ hx2)
  · -- Conclusion 3: Each physical core vertex `v ∈ coreUnion P` appears in at most `a` path occurrences across all `K` trees.
    intro v hvC
    let S_v : Finset ((j : Fin K) × Fin (T j).length) :=
      Finset.univ.filter (fun idx => v ∈ (T idx.1)[idx.2])
    have hex_clone : ∀ idx : ↥S_v, ∃ t : Fin a,
        Sum.inr (⟨v, hvC⟩, t) ∈ (Tc idx.1.1)[idx.1.2.1]'(by rw [← hT_len idx.1.1]; exact idx.1.2.2) := by
      intro idx
      have hv_in : v ∈ (T idx.1.1)[idx.1.2] := (Finset.mem_filter.mp idx.2).2
      have hi : idx.1.2.1 < (Tc idx.1.1).length := by rw [← hT_len idx.1.1]; exact idx.1.2.2
      have hv' : v ∈ ((Tc idx.1.1)[idx.1.2.1]'hi).map proj := by
        simpa [T, List.getElem_map] using hv_in
      rcases List.mem_map.mp hv' with ⟨x, hx, hpx⟩
      cases x with
      | inl ev => exact absurd hvC (hpx ▸ (Finset.mem_sdiff.mp ev.2).2)
      | inr ct =>
        rcases ct with ⟨cv, t⟩
        have hcv : cv = ⟨v, hvC⟩ := Subtype.ext hpx
        subst hcv
        exact ⟨t, hx⟩
    choose cloneOf hcloneOf using hex_clone
    have hclone_inj : Function.Injective cloneOf := by
      intro idx1 idx2 heq
      by_contra hne
      have hpair_ne : (idx1.1.1, idx1.1.2.1) ≠ (idx2.1.1, idx2.1.2.1) := by
        intro hp
        apply hne
        apply Subtype.ext
        rcases idx1 with ⟨⟨j1, i1⟩, _⟩
        rcases idx2 with ⟨⟨j2, i2⟩, _⟩
        have hj : j1 = j2 := congrArg Prod.fst hp
        have hi : i1.1 = i2.1 := congrArg Prod.snd hp
        subst hj
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
      have h1 := hcloneOf idx1
      have h2 := hcloneOf idx2
      rw [← heq] at h2
      exact hTc_disj idx1.1.1 idx2.1.1
        ⟨idx1.1.2.1, by rw [← hT_len idx1.1.1]; exact idx1.1.2.2⟩
        ⟨idx2.1.2.1, by rw [← hT_len idx2.1.1]; exact idx2.1.2.2⟩
        hpair_ne (Sum.inr (⟨v, hvC⟩, cloneOf idx1)) h1 h2
    calc S_v.card
        = Fintype.card ↥S_v := (Fintype.card_coe S_v).symm
      _ ≤ Fintype.card (Fin a) := Fintype.card_le_of_injective cloneOf hclone_inj
      _ = a := Fintype.card_fin a

end CoreClonePreliminaryTrees

end BoundedTreeAlphaToughness

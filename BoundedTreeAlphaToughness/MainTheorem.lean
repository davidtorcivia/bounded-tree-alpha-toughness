import BoundedTreeAlphaToughness.Defs
import BoundedTreeAlphaToughness.Params
import BoundedTreeAlphaToughness.ChvatalErdos
import BoundedTreeAlphaToughness.CorePacking
import BoundedTreeAlphaToughness.ReserveAndHall
import BoundedTreeAlphaToughness.FractionalTrees
import BoundedTreeAlphaToughness.SubcubicRounding
import BoundedTreeAlphaToughness.ShortcutAndMatroid
import BoundedTreeAlphaToughness.AlternatingComb
import BoundedTreeAlphaToughness.FlexibleAbsorption
import BoundedTreeAlphaToughness.Corollaries

/-!
# Master Theorem: Bounded Tree-Independence Toughness Implies Hamiltonicity

This module wires all ten verified pipeline modules together into the end-to-end main theorem
and its two corollaries:
- `bounded_treeAlpha_tough_hamiltonian`: Every `toughThreshold c_conn d_conn b`-tough graph on at
  least `3` vertices with `tree-α(G) ≤ b` (`b ≥ 1`) is Hamiltonian (parameterized by any
  `TConnectorPacker c_conn d_conn` with `1 ≤ c_conn`).
- `bounded_treeAlpha_tough_rHamiltonian`: `r`-Hamiltonicity corollary.
- `inducedTree_chvatal_erdos_hamiltonian`: Chvátal–Erdős-type Hamiltonicity corollary for graphs
  whose induced trees have order at most `t`.
-/

namespace BoundedTreeAlphaToughness

open SimpleGraph Finset

universe u

section BridgeLemmas

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Consecutive vertices along the support of a walk are adjacent in `G`. -/
private lemma walk_support_isChain {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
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
/-- A walk between distinct vertices has support length at least `2`. -/
private lemma two_le_walk_support_length {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : 2 ≤ w.support.length := by
  cases w with
  | nil => exact absurd rfl hne
  | cons _ q =>
    have hq : 1 ≤ q.support.length := List.length_pos_of_ne_nil (SimpleGraph.Walk.support_ne_nil q)
    simp only [SimpleGraph.Walk.support_cons, List.length_cons]
    omega

omit [Fintype V] in
/-- Convert a `FracCorePath G P` into an `IsSimpleCorePath G P` vertex list. -/
private lemma fracCorePath_isSimpleCorePath {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (p : FracCorePath G P) :
    IsSimpleCorePath G P p.path.1.support := by
  have hne_sv : p.startVert ≠ p.endVert := fun heq =>
    Finset.disjoint_left.mp (hP_disj p.startCore p.endCore p.cores_ne)
      p.startVert_mem (heq ▸ p.endVert_mem)
  have hlen : 2 ≤ p.path.1.support.length := two_le_walk_support_length p.path.1 hne_sv
  have hne : p.path.1.support ≠ [] := SimpleGraph.Walk.support_ne_nil p.path.1
  have hhd_val : p.path.1.support.head hne = p.startVert := SimpleGraph.Walk.head_support p.path.1
  have hgl_val : p.path.1.support.getLast hne = p.endVert := SimpleGraph.Walk.getLast_support p.path.1
  have hhd : p.path.1.support.head? = some p.startVert := by
    rw [List.head?_eq_some_head hne, hhd_val]
  have hgl : p.path.1.support.getLast? = some p.endVert := by
    rw [List.getLast?_eq_some_getLast hne, hgl_val]
  refine ⟨p.path.2.support_nodup, walk_support_isChain p.path.1, hlen,
    ⟨p.startCore, p.endCore, p.cores_ne, ⟨p.startVert, p.startVert_mem, hhd⟩,
      ⟨p.endVert, p.endVert_mem, hgl⟩⟩, ?_⟩
  intro v hv hvC
  have hdec := list_decomp_of_two_le hlen
  have hnd := p.path.2.support_nodup
  rw [hdec, List.nodup_cons] at hnd
  have hv_mem : v ∈ p.path.1.support := by
    rw [hdec]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
  have hv_ne_start : v ≠ p.startVert := by
    rw [← hhd_val]
    intro heq
    exact hnd.1 (heq ▸ List.mem_append_left _ hv)
  have hv_ne_end : v ≠ p.endVert := by
    rw [← hgl_val]
    have hnd_app := List.nodup_append.mp hnd.2
    intro heq
    exact hnd_app.2.2 v hv (p.path.1.support.getLast hne) (by simp) heq
  rcases p.interior_disjoint v hv_mem hvC with h | h
  · exact hv_ne_start h
  · exact hv_ne_end h

omit [Fintype V] in
/-- Partition crossing for `FracCorePath` matches `pathCrossesPartition` on its support. -/
private lemma pathCrossesPartition_fracCorePath_iff {G : SimpleGraph V} {N : ℕ}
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

/-- Every `IsSimpleCorePath G P p` is an `IsExteriorPath G (extVerts P) p`. -/
private lemma isExteriorPath_of_isSimpleCorePath {G : SimpleGraph V} {N : ℕ}
    {P : Fin N → Finset V} {p : List V} (hp : IsSimpleCorePath G P p) :
    IsExteriorPath G (extVerts P) p := by
  rcases hp with ⟨hnd, hch, hlen, ⟨a, b, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩, hint⟩
  refine ⟨hnd, hch, hlen, ?_, ?_, ?_⟩
  · intro hne
    have hhd : p.head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    rw [hhd]
    intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩)
  · intro hne
    have hgl : p.getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    rw [hgl]
    intro hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩)
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hint x hx⟩

omit [Fintype V] in
/-- Every `IsSimpleCorePath H₀ P p` transfers to `G` whenever `H₀ ≤ G`. -/
private lemma isSimpleCorePath_mono {H₀ G : SimpleGraph V} (hle : H₀ ≤ G)
    {N : ℕ} {P : Fin N → Finset V} {p : List V} (hp : IsSimpleCorePath H₀ P p) :
    IsSimpleCorePath G P p := by
  rcases hp with ⟨hnd, hch, hlen, hend, hint⟩
  exact ⟨hnd, hch.imp (fun _ _ h => hle h), hlen, hend, hint⟩

/-- Every `IsSimpleCorePath G P p` converts cleanly into an `AlternatingComb.CorePath`. -/
private def toCombCorePath {G : SimpleGraph V} {N : ℕ} {P : Fin N → Finset V}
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
    rw [hhd]
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hu⟩
  last_mem := by
    rcases hp.2.2.2.1 with ⟨_, b, _, _, ⟨v, hv, hhv⟩⟩
    have hne : p ≠ [] := isSimpleCorePath_ne_nil hp
    have hgl : p.getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    rw [hgl]
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, hv⟩
  internal_not_mem := hp.2.2.2.2

omit [Fintype V] [DecidableEq V] in
/-- Transfer `IsChain` to a subgraph containing all consecutive edges of `l`. -/
private lemma isChain_of_listEdges {G H : SimpleGraph V} {l : List V}
    (hch : l.IsChain G.Adj)
    (hH : ∀ u v, G.Adj u v → s(u, v) ∈ listEdges l → H.Adj u v) :
    l.IsChain H.Adj := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.isChain_cons_cons] at hch ⊢
      refine ⟨hH a b hch.1 (by simp [listEdges]),
        ih hch.2 (fun u v huv hmem => hH u v huv (by simp [listEdges, hmem]))⟩

omit [Fintype V] [DecidableEq V] in
/-- Every vertex in an `H`-chain of length `≥ 2` has at least one `H`-neighbor. -/
private lemma exists_adj_of_mem_isChain {H : SimpleGraph V} {p : List V}
    (hlen : 2 ≤ p.length) (hch : p.IsChain H.Adj) {v : V} (hv : v ∈ p) :
    ∃ w, H.Adj v w := by
  induction p with
  | nil => simp at hlen
  | cons a t ih =>
    cases t with
    | nil => simp at hlen
    | cons b r =>
      rw [List.isChain_cons_cons] at hch
      rcases List.mem_cons.mp hv with rfl | hvt
      · exact ⟨b, hch.1⟩
      · cases r with
        | nil =>
          have hvb : v = b := by simpa using hvt
          exact ⟨a, hvb ▸ hch.1.symm⟩
        | cons c s =>
          exact ih (by simp) hch.2 hvt

/-- In a connected graph, any nonempty proper vertex subset `A` has a crossing edge. -/
private lemma exists_cross_edge_of_connected {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hconn : H.Connected)
    {A : Finset W} (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) :
    ∃ u v : W, u ∈ A ∧ v ∉ A ∧ H.Adj u v := by
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hAcne
  have hbA : b ∉ A := Finset.mem_compl.mp hb
  obtain ⟨w⟩ := hconn a b
  have hwalk : ∀ {x y : W} (q : H.Walk x y), x ∈ A → y ∉ A →
      ∃ u v : W, u ∈ A ∧ v ∉ A ∧ H.Adj u v := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hx hy
    | @cons x z y hxz q' ih =>
      intro hx hy
      by_cases hz : z ∈ A
      · exact ih hz hy
      · exact ⟨x, z, hx, hz, hxz⟩
  exact hwalk w ha hbA

omit [Fintype V] in
/-- Injective image preserves `Disjoint` on `Finset`s. -/
private lemma disjoint_image_of_inj {W : Type*} [DecidableEq W] {f : W → V}
    (hf : Function.Injective f) {A B : Finset W} (h : Disjoint A B) :
    Disjoint (A.image f) (B.image f) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rcases Finset.mem_image.mp hvA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hvB with ⟨b, hb, hba⟩
  exact Finset.disjoint_left.mp h ha (hf hba ▸ hb)

omit [Fintype V] in
/-- The `AlternatingComb.coreDeg` count equals the `FlexibleAbsorption` endpoint degree sum
for pairwise vertex-disjoint `CorePath` lists. -/
private lemma coreDeg_eq_sum_endpoints
    {G : SimpleGraph V} {N : ℕ} (P : Fin N → Finset V)
    (𝒲 : List (CorePath G (Finset.univ.biUnion P)))
    (hpw : 𝒲.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (i : Fin N) :
    coreDeg P 𝒲 i =
      ((𝒲.map (fun p => p.verts)).map (fun p =>
        if hne : p ≠ [] then
          (if p.head hne ∈ P i then 1 else 0) + (if p.getLast hne ∈ P i then 1 else 0)
        else 0)).sum := by
  induction 𝒲 with
  | nil => simp [coreDeg, pathListEndpoints]
  | cons p L ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hdisj_pL, hpwL⟩
    have hdisj_ep : Disjoint (p.endpoints ∩ P i) (pathListEndpoints L ∩ P i) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have hvp : v ∈ p.vertSet := p.endpoints_sub_vertSet (Finset.mem_inter.mp hv1).1
      have hvL_ep : v ∈ pathListEndpoints L := (Finset.mem_inter.mp hv2).1
      have hex : ∃ q ∈ L, v ∈ q.vertSet := by
        clear hdisj_pL hpwL ih hv1 hv2 hvp
        induction L with
        | nil => simp [pathListEndpoints] at hvL_ep
        | cons q L' ihL =>
          simp only [pathListEndpoints, List.foldr_cons, Finset.mem_union] at hvL_ep
          rcases hvL_ep with hvq | hvL'
          · exact ⟨q, List.mem_cons_self, q.endpoints_sub_vertSet hvq⟩
          · obtain ⟨r, hr, hvr⟩ := ihL hvL'
            exact ⟨r, List.mem_cons_of_mem _ hr, hvr⟩
      obtain ⟨q, hqL, hvq⟩ := hex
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
          constructor
          · exact And.left
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, hs⟩
            · exact ⟨Or.inr rfl, he⟩
        rw [hsub, Finset.card_pair hne_se, if_pos hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.startVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd hv he
          · rintro rfl; exact ⟨Or.inl rfl, hs⟩
        rw [hsub, Finset.card_singleton, if_pos hs, if_neg he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = {p.endVert} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · exact absurd hv hs
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, he⟩
        rw [hsub, Finset.card_singleton, if_neg hs, if_pos he]
      · have hsub : ({p.startVert, p.endVert} : Finset V) ∩ P i = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) hv
          · exact hs hv
          · exact he hv
        rw [hsub, Finset.card_empty, if_neg hs, if_neg he]
    have hstep : coreDeg P (p :: L) i = (p.endpoints ∩ P i).card + coreDeg P L i := by
      unfold coreDeg
      have hpe : pathListEndpoints (p :: L) = p.endpoints ∪ pathListEndpoints L := rfl
      rw [hpe, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hdisj_ep]
    rw [hstep, hcard_p, ih hpwL]
    simp only [List.map_cons, List.sum_cons, dif_pos p.ne_nil]

omit [Fintype V] in
/-- Vertex-set union of `CorePath`s matches `listPathVerts` of their underlying vertex lists. -/
private lemma pathListVerts_eq_listPathVerts {G : SimpleGraph V} {C : Finset V}
    (L : List (CorePath G C)) :
    pathListVerts L = listPathVerts (L.map (fun p => p.verts)) := by
  induction L with
  | nil => simp [pathListVerts, listPathVerts]
  | cons p L ih =>
    simp only [pathListVerts_cons, List.map_cons, listPathVerts, List.foldr_cons]
    change p.vertSet ∪ pathListVerts L = p.verts.toFinset ∪ listPathVerts (L.map (fun q => q.verts))
    rw [ih]
    rfl

/-- Convert a list-indexed family of `IsSimpleCorePath` spanning trees into `IsSpanningTree`s on
the sigma edge index type `(j : Fin M) × Fin (T j).length`. -/
private lemma sigma_trees_isSpanningTree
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
    let hpaths_ext : ∀ e : α, IsExteriorPath G (extVerts P) (paths e) := fun e =>
      isExteriorPath_of_isSimpleCorePath ((hT e.1).1 (paths e) (List.getElem_mem e.2.2))
    let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
    let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
    IsSpanningTree src dst (Finset.univ.filter (fun e : α => e.1 = j)) := by
  dsimp only
  set α := (t : Fin M) × Fin (T t).length
  set paths : α → List V := fun e => (T e.1)[e.2]
  have hpaths_simple : ∀ e : α, IsSimpleCorePath G P (paths e) := fun e =>
    (hT e.1).1 (paths e) (List.getElem_mem e.2.2)
  have hpaths_ext : ∀ e : α, IsExteriorPath G (extVerts P) (paths e) := fun e =>
    isExteriorPath_of_isSimpleCorePath (hpaths_simple e)
  set src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
  set dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
  have hmem : ∀ e : α,
      (paths e).head (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (src e) ∧
      (paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (dst e) := by
    intro e
    rcases (hpaths_simple e).2.2.2.1 with ⟨a₀, b₀, _, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hne := isExteriorPath_ne_nil (hpaths_ext e)
    have hhd : (paths e).head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    have hgl : (paths e).getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    have hs : src e = a₀ := by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu
    have hd : dst e = b₀ := by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv
    exact ⟨by rw [hhd, hs]; exact hu, by rw [hgl, hd]; exact hv⟩
  refine ⟨?_, ?_⟩
  · have hcard_eq : (Finset.univ.filter (fun e : α => e.1 = j)).card =
        (Finset.univ : Finset (Fin (T j).length)).card := by
      refine Finset.card_bij (fun (e : α) (he : e ∈ Finset.univ.filter (fun e : α => e.1 = j)) =>
          (⟨e.2.1, by
            have hje : e.1 = j := (Finset.mem_filter.mp he).2
            exact hje ▸ e.2.2⟩ : Fin (T j).length)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro e₁ he₁ e₂ he₂ heq
        have h1 : e₁.1 = j := (Finset.mem_filter.mp he₁).2
        have h2 : e₂.1 = j := (Finset.mem_filter.mp he₂).2
        cases e₁ with | mk j₁ i₁ =>
        cases e₂ with | mk j₂ i₂ =>
        dsimp at h1 h2 heq
        subst h1; subst h2
        congr 1
      · intro idx _
        exact ⟨⟨j, idx⟩, by simp, rfl⟩
    rw [hcard_eq, Finset.card_fin, (hT j).2.1, Fintype.card_fin]
    omega
  · have hgraph_eq :
        edgeGraph src dst (Finset.univ.filter (fun e : α => e.1 = j)) = coreEndpointGraph P (T j) := by
      ext x y
      simp only [edgeGraph, coreEndpointGraph]
      constructor
      · rintro ⟨hne, e, heT, hdir⟩
        have hej : e.1 = j := (Finset.mem_filter.mp heT).2
        have hpe_mem : paths e ∈ T j := by
          dsimp only [paths]
          cases e with | mk j' i' =>
          dsimp only at hej ⊢
          subst hej
          exact List.getElem_mem i'.2
        refine ⟨hne, paths e, hpe_mem, ?_⟩
        have hne_p := isExteriorPath_ne_nil (hpaths_ext e)
        rcases hdir with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · left
          exact ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head hne_p⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast hne_p⟩⟩
        · right
          exact ⟨⟨_, hs ▸ (hmem e).1, List.head?_eq_some_head hne_p⟩,
            ⟨_, hd ▸ (hmem e).2, List.getLast?_eq_some_getLast hne_p⟩⟩
      · rintro ⟨hne, p, hp, hdir⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hp
        let e : α := ⟨j, ⟨idx, hidx_lt⟩⟩
        refine ⟨hne, e, by simp [e], ?_⟩
        have hne_p := isExteriorPath_ne_nil (hpaths_ext e)
        rcases hdir with ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩ | ⟨⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
        · left
          have hhd : (paths e).head hne_p = u :=
            Option.some.inj ((List.head?_eq_some_head hne_p).symm.trans hhu)
          have hgl : (paths e).getLast hne_p = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne_p).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
        · right
          have hhd : (paths e).head hne_p = u :=
            Option.some.inj ((List.head?_eq_some_head hne_p).symm.trans hhu)
          have hgl : (paths e).getLast hne_p = v :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne_p).symm.trans hhv)
          exact ⟨by dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu,
            by dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv⟩
    rw [hgraph_eq]
    exact (hT j).2.2.connected

/-- Common finale: given cores `P`, chosen reserve halves `R i = ⋃ j, D_chosen i j` of `2b + 4`
pairwise disjoint CDSs, two vertex-disjoint core-spanning path families `T1, T2` hitting each
`R i` in `≤ 1` vertex, and disjoint child sets `S x` (`|S x| ≥ 2`) avoiding `T1 ++ T2` and `R`,
runs `alternatingComb_master_reduction` + `flexible_absorption_hamiltonian` to conclude
`G.IsHamiltonian`. -/
private lemma finish_from_two_trees
    {G : SimpleGraph V} {N b : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (D_chosen : Fin N → Fin (2 * b + 4) → Finset V)
    (hD_pw : ∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_chosen i j₁) (D_chosen i j₂)))
    (hD_cds : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D_chosen i j))
    (ordComb : V → ℕ)
    (T1 T2 : List (CorePath G (Finset.univ.biUnion P)))
    (hT1_pw : T1.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT2_pw : T2.Pairwise (fun p q => Disjoint p.vertSet q.vertSet))
    (hT12_disj : Disjoint (pathListVerts T1) (pathListVerts T2))
    (hT1_conn : (coreGraph hN P T1).Connected)
    (hT2_conn : (coreGraph hN P T2).Connected)
    (hT12_R : ∀ i : Fin N, (pathListVerts (T1 ++ T2) ∩ Finset.univ.biUnion (D_chosen i)).card ≤ 1)
    (S : V → Finset V)
    (hS_card : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), 2 ≤ (S x).card)
    (hS_adj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ y ∈ S x, G.Adj x y)
    (hS_ord : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ S x, y ∈ (Finset.univ \ Finset.univ.biUnion P) → ordComb y < ordComb x)
    (hS_disj : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      ∀ y ∈ (Finset.univ \ Finset.univ.biUnion P), x ≠ y → Disjoint (S x) (S y))
    (hS_disj_W : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P),
      Disjoint (S x) (pathListVerts (T1 ++ T2)))
    (hS_disj_R : ∀ x ∈ (Finset.univ \ Finset.univ.biUnion P), ∀ i : Fin N,
      Disjoint (S x) (Finset.univ.biUnion (D_chosen i))) :
    G.IsHamiltonian := by
  classical
  let R : Fin N → Finset V := fun i => Finset.univ.biUnion (D_chosen i)
  have hR_sub : ∀ i : Fin N, R i ⊆ P i := by
    intro i v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact (hD_cds i j).1 hvj
  obtain ⟨𝒲, h𝒲_pw, h𝒲_int, h𝒲_conn, h𝒲_even, h𝒲_R⟩ :=
    alternatingComb_master_reduction G N hN P R hP_disj hR_sub ordComb
      T1 T2 hT1_pw hT2_pw hT12_disj hT1_conn hT2_conn hT12_R
      S hS_card hS_adj hS_ord hS_disj hS_disj_W hS_disj_R
  let 𝒲_lists : List (List V) := 𝒲.map (fun p => p.verts)
  have hCE : ∀ U : Finset V, IsKConnected (G.induce (U : Set V)) (b + 1) →
      IndepNumLe (G.induce (U : Set V)) b → IsHamiltonConnected (G.induce (U : Set V)) := by
    intro U hUconn hUind
    have hcardU : 3 ≤ Fintype.card (U : Set V) := by
      have := hUconn.1
      omega
    exact chvatal_erdos_hamiltonConnected hcardU hUconn hUind
  have h𝒲_lists_conn : (pathCoreGraph P 𝒲_lists).Connected := by
    have hle : coreGraph hN P 𝒲 ≤ pathCoreGraph P 𝒲_lists := by
      intro i j ⟨hne, p, hp, hdir⟩
      refine ⟨hne, p.verts, List.mem_map_of_mem hp, p.ne_nil, ?_⟩
      rcases hdir with ⟨hs, he⟩ | ⟨hs, he⟩
      · left
        have h1 : p.startVert ∈ P i := hs ▸ mem_core_coreOf hN p.startVert_mem_C
        have h2 : p.endVert ∈ P j := he ▸ mem_core_coreOf hN p.endVert_mem_C
        exact ⟨h1, h2⟩
      · right
        have h1 : p.startVert ∈ P j := hs ▸ mem_core_coreOf hN p.startVert_mem_C
        have h2 : p.endVert ∈ P i := he ▸ mem_core_coreOf hN p.endVert_mem_C
        exact ⟨h1, h2⟩
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.Connected.mk fun a b => (h𝒲_conn a b).mono hle
  refine flexible_absorption_hamiltonian G N hN b P hP_disj hP_ind hCE 𝒲_lists
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h𝒲_lists_conn ?_ ?_
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact q.two_le_length
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact q.nodup
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact q.chain
  · intro p hp hne
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact ⟨q.head_mem, q.last_mem⟩
  · intro p hp v hv
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    exact q.internal_not_mem v hv
  · exact h𝒲_pw.map _ (fun _ _ h => h)
  · intro v hv
    have hvE : v ∈ Finset.univ \ Finset.univ.biUnion P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    rw [← h𝒲_int] at hvE
    have hex : ∃ q ∈ 𝒲, v ∈ q.vertSet := by
      clear h𝒲_int h𝒲_pw h𝒲_conn h𝒲_even h𝒲_R h𝒲_lists_conn
      induction 𝒲 with
      | nil => simp [pathListInternals] at hvE
      | cons q L ih =>
        simp only [pathListInternals_cons, Finset.mem_union] at hvE
        rcases hvE with hvq | hvL
        · exact ⟨q, List.mem_cons_self, q.internalSet_sub_vertSet hvq⟩
        · obtain ⟨r, hr, hvr⟩ := ih hvL
          exact ⟨r, List.mem_cons_of_mem _ hr, hvr⟩
    obtain ⟨q, hq, hvq⟩ := hex
    rw [← pathListVerts_eq_listPathVerts]
    exact mem_pathListVerts.mpr ⟨q, hq, hvq⟩
  · intro i
    rw [← coreDeg_eq_sum_endpoints P 𝒲 h𝒲_pw i]
    exact h𝒲_even i
  · intro i
    let good : Finset (Fin (2 * b + 4)) :=
      Finset.univ.filter (fun j => Disjoint (D_chosen i j) (pathListVerts 𝒲))
    let bad : Finset (Fin (2 * b + 4)) :=
      Finset.univ.filter (fun j => ¬ Disjoint (D_chosen i j) (pathListVerts 𝒲))
    have hbad_le : bad.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
      have h1 : ¬ Disjoint (D_chosen i j₁) (pathListVerts 𝒲) := (Finset.mem_filter.mp hj₁).2
      have h2 : ¬ Disjoint (D_chosen i j₂) (pathListVerts 𝒲) := (Finset.mem_filter.mp hj₂).2
      rcases Finset.not_disjoint_iff.mp h1 with ⟨v₁, hv₁D, hv₁W⟩
      rcases Finset.not_disjoint_iff.mp h2 with ⟨v₂, hv₂D, hv₂W⟩
      have hv₁R : v₁ ∈ pathListVerts 𝒲 ∩ R i :=
        Finset.mem_inter.mpr ⟨hv₁W, Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hv₁D⟩⟩
      have hv₂R : v₂ ∈ pathListVerts 𝒲 ∩ R i :=
        Finset.mem_inter.mpr ⟨hv₂W, Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, hv₂D⟩⟩
      have hv_eq : v₁ = v₂ := Finset.card_le_one.mp (h𝒲_R i) v₁ hv₁R v₂ hv₂R
      by_contra hne
      exact Finset.disjoint_left.mp (hD_pw i hne) hv₁D (hv_eq ▸ hv₂D)
    have hsum_card : good.card + bad.card = 2 * b + 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * b + 4))))
        (p := fun j => Disjoint (D_chosen i j) (pathListVerts 𝒲))
      simpa [good, bad] using h
    refine ⟨good.toList.map (D_chosen i), ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, Finset.length_toList]
      omega
    · exact List.pairwise_map.mpr (good.nodup_toList.imp fun hne => hD_pw i hne)
    · intro D hD
      rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
      exact hD_cds i j
    · intro D hD
      rcases List.mem_map.mp hD with ⟨j, hj, rfl⟩
      rw [← pathListVerts_eq_listPathVerts]
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2

/-- Steps 4–5: Fractional core-tree packing followed by core-cloning rounding into `K` preliminary
core spanning trees with disjoint exterior traces and core multiplicity at most `a`. -/
private lemma stage1_prelim_trees
    {G : SimpleGraph V} {b c_conn d_conn N : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hN2 : 2 ≤ N)
    (hPack : TConnectorPacker c_conn d_conn)
    (htough : IsTough G (toughThreshold c_conn d_conn b))
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_conn : ∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) (mParam c_conn d_conn b)) :
    ∃ T_prelim : Fin (KParam c_conn d_conn b) → List (List V),
      (∀ j : Fin (KParam c_conn d_conn b),
        (∀ p ∈ T_prelim j, IsSimpleCorePath G P p) ∧
        (T_prelim j).length = N - 1 ∧
        (coreEndpointGraph P (T_prelim j)).IsTree) ∧
      (∀ j1 j2 : Fin (KParam c_conn d_conn b),
        ∀ i1 : Fin (T_prelim j1).length, ∀ i2 : Fin (T_prelim j2).length,
        (j1, i1.1) ≠ (j2, i2.1) → ∀ v ∈ extVerts P, v ∈ (T_prelim j1)[i1] → v ∉ (T_prelim j2)[i2]) ∧
      (∀ v ∈ coreUnion P,
        ((Finset.univ : Finset ((j : Fin (KParam c_conn d_conn b)) × Fin (T_prelim j).length)).filter
          (fun idx => v ∈ (T_prelim idx.1)[idx.2])).card ≤ aParam c_conn d_conn b) := by
  classical
  have hN : 1 ≤ N := by omega
  set m : ℕ := mParam c_conn d_conn b
  set K : ℕ := KParam c_conn d_conn b
  set MK : ℕ := MKParam c_conn d_conn b
  set τ : ℝ := toughThreshold c_conn d_conn b
  have hm_pos : 1 ≤ m := mParam_pos c_conn d_conn b
  have hK_pos : 1 ≤ K := KParam_pos hc
  have hP_card : ∀ i : Fin N, m ≤ (P i).card := by
    intro i
    have hlt := (hP_conn i).1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hlt
    omega
  obtain ⟨y_frac, hy_nonneg, hy_part, hy_core, hy_ext⟩ :=
    exists_fractional_core_tree_packing htough hm_pos (mParam_le_toughThreshold hb)
      hN P hP_disj hP_card 1
  have hpath_frac : ∀ r : FracCorePath G P, IsSimpleCorePath G P r.path.1.support :=
    fun r => fracCorePath_isSimpleCorePath hP_disj r
  have hy_part' : ∀ π : Finpartition (Finset.univ : Finset (Fin N)),
      ((π.parts.card : ℝ) - 1) ≤
        ∑ r ∈ Finset.univ.filter (fun r : FracCorePath G P =>
          pathCrossesPartition P π r.path.1.support), y_frac r := by
    intro π
    have hflt : Finset.univ.filter (fun r : FracCorePath G P =>
          pathCrossesPartition P π r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath G P =>
          π.part r.startCore ≠ π.part r.endCore) := by
      ext r; simp [pathCrossesPartition_fracCorePath_iff hP_disj π r]
    rw [hflt]
    simpa using hy_part π
  have hy_core' : ∀ v ∈ coreUnion P,
      ∑ r ∈ Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.path.1.support), y_frac r ≤
        8 / (m : ℝ) := by
    intro v hv
    have hflt : Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.verts) := by
      ext r; simp [FracCorePath.mem_verts_iff]
    rw [hflt]
    simpa using hy_core v hv
  have hy_ext' : ∀ v ∈ extVerts P,
      ∑ r ∈ Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.path.1.support), y_frac r ≤
        1 / ((6 * (c_conn * K + d_conn) : ℕ) : ℝ) := by
    intro v hv
    have hflt : Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.path.1.support) =
        Finset.univ.filter (fun r : FracCorePath G P => v ∈ r.verts) := by
      ext r; simp [FracCorePath.mem_verts_iff]
    rw [hflt]
    have h1 := hy_ext v hv
    have h2 : (4 * ((1 : ℕ) : ℝ)) / τ ≤ 1 / (MK : ℝ) := by
      simpa using four_div_toughThreshold_le (c_conn := c_conn) (d_conn := d_conn) (b := b) hc
    exact le_trans h1 h2
  exact core_clone_preliminary_trees hc hPack hK_pos hm_pos hN2 P hP_disj
    (fun r : FracCorePath G P => r.path.1.support) hpath_frac
    y_frac hy_nonneg hy_part' hy_core' hy_ext'

/-- Multi-core Stage 1 extraction (Steps 6–7): given `N ≥ 2` cores with exterior tree decomposition
`< w`, chosen reserves `R i` (`|R i| ≤ B`), and Hall pools `Q` (`|Q x| = D`), constructs a routing
subgraph `H₀ ≤ G` supported on a vertex set `V_H₀` with bounded exterior footprint on every
`Q x ∩ E` together with `16` globally vertex-disjoint spanning trees `T16` of simple core-to-core
paths in `H₀` hitting each `R i` in at most one vertex. -/
private lemma stage1_extract_16_trees
    {G : SimpleGraph V} {b c_conn d_conn N : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hN2 : 2 ≤ N)
    (hPack : TConnectorPacker c_conn d_conn)
    (htough : IsTough G (toughThreshold c_conn d_conn b))
    (P R : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_conn : ∀ i : Fin N, IsKConnected (G.induce (P i : Set V)) (mParam c_conn d_conn b))
    (hR_sub : ∀ i : Fin N, R i ⊆ P i)
    (hR_card : ∀ i : Fin N, (R i).card ≤ BParam b)
    (D_E : TreeDecomposition (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)))
    (hDE_bag : ∀ t : D_E.I, (D_E.bag t).card < wParam c_conn d_conn b)
    (Q : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V) → Finset V)
    (hQ_card : ∀ x, (Q x).card = DParam c_conn d_conn b)
    (hQ_adj : ∀ x, ∀ y ∈ Q x, G.Adj x.1 y)
    (hQ_disj : Pairwise (fun x y => Disjoint (Q x) (Q y))) :
    ∃ (H₀ : SimpleGraph V) (V_H₀ : Finset V) (T16 : Fin 16 → List (List V)),
      H₀ ≤ G ∧
      (∀ u v : V, H₀.Adj u v → u ∈ V_H₀ ∧ v ∈ V_H₀) ∧
      (∀ x : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
        ((V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card : ℝ) ≤
          ((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
            (DParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
          5 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4) ∧
      (∀ j : Fin 16,
        (∀ p ∈ T16 j, IsSimpleCorePath H₀ P p) ∧
        (T16 j).length = N - 1 ∧
        (coreEndpointGraph P (T16 j)).IsTree) ∧
      (∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
        (j1, i1.1) ≠ (j2, i2.1) → ∀ v : V, v ∈ (T16 j1)[i1] → v ∉ (T16 j2)[i2]) ∧
      (∀ i : Fin N, ∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
        ∀ u1 u2 : V, u1 ∈ R i → u2 ∈ R i →
          u1 ∈ (T16 j1)[i1] → u2 ∈ (T16 j2)[i2] → u1 = u2) := by
  classical
  have hN : 1 ≤ N := by omega
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set B : ℕ := BParam b
  set Mq : ℕ := MqParam c_conn d_conn
  set w : ℕ := wParam c_conn d_conn b
  set D : ℕ := DParam c_conn d_conn b
  set J : ℕ := JParam c_conn d_conn b
  set K : ℕ := KParam c_conn d_conn b
  set a : ℕ := aParam c_conn d_conn b
  have hB_pos : 1 ≤ B := BParam_pos hb
  have hJ_pos : 1 ≤ J := JParam_pos hc
  have hJK : J ≤ K := JParam_le_KParam c_conn d_conn b
  have hK_pos : 1 ≤ K := KParam_pos hc
  let C : Finset V := coreUnion P
  let E : Finset V := extVerts P
  obtain ⟨T_prelim, hT_prelim, hT_ext_disj, hT_core_mult⟩ :=
    stage1_prelim_trees hc hb hN2 hPack htough P hP_disj hP_conn
  -- Step 6: Stage 1 bounded-treewidth shortcutting + `J`-fold matroid base rounding.
  let α := (j : Fin K) × Fin (T_prelim j).length
  let paths : α → List V := fun e => (T_prelim e.1)[e.2]
  have hpaths_simple : ∀ e : α, IsSimpleCorePath G P (paths e) := fun e =>
    (hT_prelim e.1).1 (paths e) (List.getElem_mem e.2.2)
  have hpaths_ext : ∀ e : α, IsExteriorPath G E (paths e) := fun e =>
    isExteriorPath_of_isSimpleCorePath (hpaths_simple e)
  let src : α → Fin N := fun e => coreOf hN P ((paths e).head (isExteriorPath_ne_nil (hpaths_ext e)))
  let dst : α → Fin N := fun e => coreOf hN P ((paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)))
  have hsrc_dst_mem : ∀ e : α,
      (paths e).head (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (src e) ∧
      (paths e).getLast (isExteriorPath_ne_nil (hpaths_ext e)) ∈ P (dst e) ∧
      src e ≠ dst e := by
    intro e
    rcases (hpaths_simple e).2.2.2.1 with ⟨a₀, b₀, hab, ⟨u, hu, hhu⟩, ⟨v, hv, hhv⟩⟩
    have hne := isExteriorPath_ne_nil (hpaths_ext e)
    have hhd : (paths e).head hne = u := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hhu)
    have hgl : (paths e).getLast hne = v := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hhv)
    have hsrc_eq : src e = a₀ := by
      dsimp [src]; rw [hhd]; exact coreOf_eq_of_mem hN hP_disj hu
    have hdst_eq : dst e = b₀ := by
      dsimp [dst]; rw [hgl]; exact coreOf_eq_of_mem hN hP_disj hv
    exact ⟨by rw [hhd, hsrc_eq]; exact hu, by rw [hgl, hdst_eq]; exact hv, by rw [hsrc_eq, hdst_eq]; exact hab⟩
  let T_sets : Fin K → Finset α := fun j => Finset.univ.filter (fun e : α => e.1 = j)
  have hT_sets_disj : Pairwise (fun j₁ j₂ => Disjoint (T_sets j₁) (T_sets j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hT_sets_cover : Finset.univ.biUnion T_sets = Finset.univ := by
    ext e; simp [T_sets]
  have hT_sets_tree : ∀ j : Fin K, IsSpanningTree src dst (T_sets j) := fun j =>
    sigma_trees_isSpanningTree hN hP_disj T_prelim hT_prelim j
  have hpath_ext_disj : Pairwise (fun e₁ e₂ : α => Disjoint (extTrace E (paths e₁)) (extTrace E (paths e₂))) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hpair_ne : (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) := by
      intro heq
      apply hne
      cases e₁ with | mk j₁ i₁ =>
      cases e₂ with | mk j₂ i₂ =>
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hi⟩
      congr 1
      exact Fin.ext hi
    have hvE : v ∈ extVerts P := (Finset.mem_inter.mp hv1).2
    have hv1' : v ∈ (T_prelim e₁.1)[e₁.2] := List.mem_toFinset.mp (Finset.mem_inter.mp hv1).1
    have hv2' : v ∈ (T_prelim e₂.1)[e₂.2] := List.mem_toFinset.mp (Finset.mem_inter.mp hv2).1
    exact hT_ext_disj e₁.1 e₂.1 e₁.2 e₂.2 hpair_ne v hvE hv1' hv2'
  -- Reserve-and-singleton port classes for Stage 1 and `singleton_block_tree_rounding`.
  let BlockIdx := Fin N ⊕ ↥(C : Set V)
  let blockOf : ↥(C : Set V) → BlockIdx := fun u =>
    if u.1 ∈ R (coreOf hN P u.1) then Sum.inl (coreOf hN P u.1) else Sum.inr u
  let portClass : BlockIdx → Finset V := fun c =>
    match c with
    | Sum.inl i => R i
    | Sum.inr u => if u.1 ∈ R (coreOf hN P u.1) then ∅ else {u.1}
  have hblock_iff : ∀ (c : BlockIdx) (v : ↥(C : Set V)), blockOf v = c ↔ v.1 ∈ portClass c := by
    intro c v
    cases c with
    | inl i =>
      by_cases hvR : v.1 ∈ R (coreOf hN P v.1)
      · simp only [BlockIdx, blockOf, portClass, if_pos hvR, Sum.inl.injEq]
        exact ⟨fun h => h ▸ hvR, fun hvi => coreOf_eq_of_mem hN hP_disj (hR_sub i hvi)⟩
      · simp only [BlockIdx, blockOf, portClass, if_neg hvR, reduceCtorEq, false_iff]
        intro hvi
        have hi : coreOf hN P v.1 = i := coreOf_eq_of_mem hN hP_disj (hR_sub i hvi)
        exact hvR (hi ▸ hvi)
    | inr u =>
      by_cases hvR : v.1 ∈ R (coreOf hN P v.1) <;> by_cases huR : u.1 ∈ R (coreOf hN P u.1)
      · simp [BlockIdx, blockOf, portClass, hvR, huR]
      · simp only [BlockIdx, blockOf, portClass, if_pos hvR, if_neg huR, reduceCtorEq,
          Finset.mem_singleton, false_iff]
        intro hvu
        have hveq : v = u := Subtype.ext hvu
        exact huR (hveq ▸ hvR)
      · simp only [BlockIdx, blockOf, portClass, if_neg hvR, if_pos huR, Sum.inr.injEq,
          Finset.notMem_empty, iff_false]
        intro hveq
        exact hvR (hveq ▸ huR)
      · simp only [BlockIdx, blockOf, portClass, if_neg hvR, if_neg huR, Sum.inr.injEq,
          Finset.mem_singleton]
        exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hport_sub_C : ∀ c : BlockIdx, portClass c ⊆ C := by
    intro c v hv
    cases c with
    | inl i => exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hR_sub i hv⟩
    | inr u =>
      dsimp only [portClass] at hv
      split_ifs at hv
      · simp at hv
      · have hvu : v = u.1 := Finset.mem_singleton.mp hv
        exact hvu ▸ u.2
  have hport_disj : Pairwise (fun c₁ c₂ : BlockIdx => Disjoint (portClass c₁) (portClass c₂)) := by
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvC : v ∈ C := hport_sub_C c₁ hv1
    exact hne (((hblock_iff c₁ ⟨v, hvC⟩).mpr hv1).symm.trans ((hblock_iff c₂ ⟨v, hvC⟩).mpr hv2))
  have hport_card : ∀ c : BlockIdx, (portClass c).card ≤ B := by
    intro c
    cases c with
    | inl i => exact hR_card i
    | inr u =>
      dsimp only [portClass]
      split_ifs
      · simp
      · simpa using hB_pos
  have hblock_core : ∀ u v : ↥(coreUnion P : Set V), blockOf u = blockOf v →
      ∀ i : Fin N, u.1 ∈ P i → v.1 ∈ P i := by
    intro u v huv i hui
    have hu_core : coreOf hN P u.1 = i := coreOf_eq_of_mem hN hP_disj hui
    by_cases huR : u.1 ∈ R (coreOf hN P u.1) <;> by_cases hvR : v.1 ∈ R (coreOf hN P v.1)
    · simp only [BlockIdx, blockOf, if_pos huR, if_pos hvR, Sum.inl.injEq] at huv
      have hv_core : coreOf hN P v.1 = i := huv.symm.trans hu_core
      exact hv_core ▸ mem_core_coreOf hN v.2
    · simp [BlockIdx, blockOf, huR, hvR] at huv
    · simp [BlockIdx, blockOf, huR, hvR] at huv
    · simp only [BlockIdx, blockOf, if_neg huR, if_neg hvR, Sum.inr.injEq] at huv
      exact huv ▸ hui
  -- Invoke Stage 1 (`stage1_routing_subgraph`).
  obtain ⟨paths', hpaths', S_trees, hends', hS_trees_disj, hS_trees_tree, hZ_ext_Q, hZ_ext_load,
      hZ_port_load⟩ :=
    stage1_routing_subgraph D_E hDE_bag Q (fun x => le_of_eq (hQ_card x))
      hQ_adj hQ_disj hK_pos hJK src dst T_sets hT_sets_disj hT_sets_cover hT_sets_tree
      paths hpaths_ext hpath_ext_disj portClass hport_disj
  let Z : Finset α := Finset.univ.biUnion S_trees
  -- Step 7: Build the routing subgraph `H₀ ≤ G` on `V` and apply `singleton_block_tree_rounding` (`k = 16`).
  let H₀ : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ∃ e ∈ Z, s(u, v) ∈ listEdges (paths' e)
      symm := ⟨fun _ _ ⟨hadj, e, he, hmem⟩ => ⟨hadj.symm, e, he, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨hadj, _⟩ => G.loopless.irrefl u hadj⟩ }
  have hH₀_le : H₀ ≤ G := fun _ _ h => h.1
  have hpaths'_simple : ∀ e ∈ Z, IsSimpleCorePath H₀ P (paths' e) := by
    intro e heZ
    have hpe := hpaths' e
    have hne := isExteriorPath_ne_nil hpe
    have hhd_eq := (hends' e).1
    have hgl_eq := (hends' e).2
    have hmem := hsrc_dst_mem e
    refine ⟨hpe.1, ?_, hpe.2.2.1, ?_, ?_⟩
    · exact isChain_of_listEdges hpe.2.1 (fun u v huv hmem_e => ⟨huv, e, heZ, hmem_e⟩)
    · refine ⟨src e, dst e, hmem.2.2, ?_, ?_⟩
      · exact ⟨(paths' e).head hne, hhd_eq ▸ hmem.1, List.head?_eq_some_head hne⟩
      · exact ⟨(paths' e).getLast hne, hgl_eq ▸ hmem.2.1, List.getLast?_eq_some_getLast hne⟩
    · intro v hv
      exact (Finset.mem_sdiff.mp (hpe.2.2.2.2.2 v hv)).2
  have hJ_Rpos : (0 : ℝ) < (J : ℝ) := by
    exact_mod_cast (by omega : 0 < J)
  let y_stage1 : ↥(Z : Set α) → ℝ := fun _ => (Mq : ℝ) / (J : ℝ)
  have hy1_nonneg : ∀ e : ↥(Z : Set α), 0 ≤ y_stage1 e := fun _ => by positivity
  have hy1_cut : ∀ A : Finset (Fin N), A.Nonempty → Aᶜ.Nonempty →
      ((6 * (c_conn * 16 + d_conn) : ℕ) : ℝ) ≤
        ∑ r ∈ Finset.univ.filter (fun r : ↥(Z : Set α) => pathCrossesCut P A (paths' r.1)),
          y_stage1 r := by
    intro A hAne hAcne
    have hex_j : ∀ j : Fin J, ∃ e ∈ S_trees j, pathCrossesCut P A (paths' e) := by
      intro j
      obtain ⟨u, v, huA, hvA, hadj⟩ := exists_cross_edge_of_connected (hS_trees_tree j).2 hAne hAcne
      rcases hadj.2 with ⟨e, heS, hdir⟩
      refine ⟨e, heS, ?_⟩
      have hne := isExteriorPath_ne_nil (hpaths' e)
      have hmem := hsrc_dst_mem e
      have hhd : (paths' e).head hne ∈ P (src e) := (hends' e).1 ▸ hmem.1
      have hgl : (paths' e).getLast hne ∈ P (dst e) := (hends' e).2 ▸ hmem.2.1
      refine ⟨src e, dst e, ?_,
        ⟨_, hhd, List.head?_eq_some_head hne⟩,
        ⟨_, hgl, List.getLast?_eq_some_getLast hne⟩⟩
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨huA, hvA⟩
      · exact Or.inr ⟨hvA, huA⟩
    choose f hfS hfCross using hex_j
    let g : Fin J → ↥(Z : Set α) := fun j =>
      ⟨f j, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hfS j⟩⟩
    have hg_inj : Function.Injective g := by
      intro j₁ j₂ heq
      by_contra hne
      have hf_eq : f j₁ = f j₂ := congrArg Subtype.val heq
      exact Finset.disjoint_left.mp (hS_trees_disj hne) (hfS j₁) (hf_eq ▸ hfS j₂)
    have hcard_ge : J ≤
        (Finset.univ.filter (fun r : ↥(Z : Set α) => pathCrossesCut P A (paths' r.1))).card := by
      calc J = (Finset.univ : Finset (Fin J)).card := by simp
        _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
        _ ≤ (Finset.univ.filter (fun r : ↥(Z : Set α) => pathCrossesCut P A (paths' r.1))).card := by
            refine Finset.card_le_card fun r hr => ?_
            rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfCross j⟩
    have hcard_R : (J : ℝ) ≤
        ((Finset.univ.filter (fun r : ↥(Z : Set α) => pathCrossesCut P A (paths' r.1))).card : ℝ) := by
      exact_mod_cast hcard_ge
    rw [Finset.sum_const, nsmul_eq_mul]
    have hMq_eq : ((6 * (c_conn * 16 + d_conn) : ℕ) : ℝ) = (Mq : ℝ) := rfl
    rw [hMq_eq]
    calc (Mq : ℝ) = (J : ℝ) * ((Mq : ℝ) / (J : ℝ)) := by field_simp [ne_of_gt hJ_Rpos]
      _ ≤ ((Finset.univ.filter (fun r : ↥(Z : Set α) => pathCrossesCut P A (paths' r.1))).card : ℝ) *
            ((Mq : ℝ) / (J : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_R (by positivity)
  have hy1_ext : ∀ v ∈ extVerts P,
      ∑ r ∈ Finset.univ.filter (fun r : ↥(Z : Set α) => v ∈ paths' r.1), y_stage1 r ≤ 1 := by
    intro v hvE
    have hcard_eq :
        (Finset.univ.filter (fun r : ↥(Z : Set α) => v ∈ paths' r.1)).card =
        (Z.filter (fun e : α => v ∈ (paths' e).toFinset)).card := by
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨r.2, List.mem_toFinset.mpr (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_filter.mp he with ⟨heZ, hve⟩
        exact ⟨⟨e, heZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hve⟩, rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
    have hle_nat : (Z.filter (fun e : α => v ∈ (paths' e).toFinset)).card ≤ D + 1 :=
      hZ_ext_load ⟨v, hvE⟩
    have hle_R : ((Z.filter (fun e : α => v ∈ (paths' e).toFinset)).card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_nat
    exact le_trans (mul_le_mul_of_nonneg_right hle_R (by positivity)) (ext_load_le_one hc)
  have hy1_block : ∀ c : BlockIdx,
      ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => blockOf v = c),
        ∑ r ∈ Finset.univ.filter (fun r : ↥(Z : Set α) => v.1 ∈ paths' r.1), y_stage1 r ≤ 1 := by
    intro c
    have hport_disj_E : Disjoint (portClass c) E :=
      Finset.disjoint_sdiff.mono_left (hport_sub_C c)
    have hdouble_sum :
        ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => blockOf v = c),
          ∑ r ∈ Finset.univ.filter (fun r : ↥(Z : Set α) => v.1 ∈ paths' r.1), y_stage1 r =
        ((Mq : ℝ) / (J : ℝ)) *
          ∑ e ∈ Z, (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ) := by
      have h1 :
          ∑ v ∈ (Finset.univ : Finset ↥(coreUnion P : Set V)).filter (fun v => blockOf v = c),
            ∑ r ∈ Finset.univ.filter (fun r : ↥(Z : Set α) => v.1 ∈ paths' r.1), y_stage1 r =
          ∑ r : ↥(Z : Set α),
            (((Finset.univ : Finset ↥(coreUnion P : Set V)).filter
              (fun v => blockOf v = c ∧ v.1 ∈ paths' r.1)).card : ℝ) * ((Mq : ℝ) / (J : ℝ)) := by
        rw [Finset.sum_filter]
        simp_rw [Finset.sum_filter]
        have hterm : ∀ v : ↥(coreUnion P : Set V),
            (if blockOf v = c then ∑ r : ↥(Z : Set α), if v.1 ∈ paths' r.1 then y_stage1 r else 0 else 0) =
            ∑ r : ↥(Z : Set α), if blockOf v = c ∧ v.1 ∈ paths' r.1 then y_stage1 r else 0 := by
          intro v
          by_cases hbc : blockOf v = c <;> simp [hbc]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hbc : blockOf v = c <;> by_cases hvr : v.1 ∈ paths' r.1 <;> simp [hbc, hvr, y_stage1]
      rw [h1, ← Finset.sum_mul, mul_comm]
      congr 1
      have hcard_r : ∀ r : ↥(Z : Set α),
          ((Finset.univ : Finset ↥(coreUnion P : Set V)).filter
            (fun v => blockOf v = c ∧ v.1 ∈ paths' r.1)).card =
          endMult (portClass c) (paths' r.1) (isExteriorPath_ne_nil (hpaths' r.1)) := by
        intro r
        rw [← card_inter_core_eq_endMult hport_disj_E (hpaths' r.1)]
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv
          rcases (Finset.mem_filter.mp hv).2 with ⟨hbc, hvr⟩
          exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hvr, (hblock_iff c v).mp hbc⟩
        · intro v₁ _ v₂ _ heq; exact Subtype.ext heq
        · intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hwr, hwc⟩
          have hwC : w ∈ C := hport_sub_C c hwc
          exact ⟨⟨w, hwC⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hblock_iff c ⟨w, hwC⟩).mpr hwc, List.mem_toFinset.mp hwr⟩, rfl⟩
      simp_rw [hcard_r]
      exact Finset.sum_attach Z (fun e => (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ))
    have hprelim_port :
        ∑ e : α, (endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths_ext e)) : ℝ) ≤
          (B : ℝ) * (a : ℝ) := by
      have hnat : ∑ e : α, endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths_ext e)) ≤ B * a := by
        have hswap :
            ∑ e : α, endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths_ext e)) =
            ∑ v ∈ portClass c, (Finset.univ.filter (fun e : α => v ∈ paths e)).card := by
          have hstep : ∀ e : α,
              endMult (portClass c) (paths e) (isExteriorPath_ne_nil (hpaths_ext e)) =
              ∑ v ∈ portClass c, if v ∈ paths e then 1 else 0 := by
            intro e
            rw [← card_inter_core_eq_endMult hport_disj_E (hpaths_ext e)]
            have : (paths e).toFinset ∩ portClass c = (portClass c).filter (fun v => v ∈ paths e) := by
              ext v; simp [and_comm]
            rw [this, Finset.card_filter]
          simp_rw [hstep]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
        rw [hswap]
        calc ∑ v ∈ portClass c, (Finset.univ.filter (fun e : α => v ∈ paths e)).card
            ≤ ∑ _v ∈ portClass c, a := Finset.sum_le_sum fun v hv => hT_core_mult v (hport_sub_C c hv)
          _ = (portClass c).card * a := by simp
          _ ≤ B * a := Nat.mul_le_mul_right a (hport_card c)
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    rw [hdouble_sum]
    have hstage1_c := hZ_port_load c
    have hJK_nonneg : (0 : ℝ) ≤ (J : ℝ) / (K : ℝ) := by positivity
    have hbound1 :
        ∑ e ∈ Z, (endMult (portClass c) (paths' e) (isExteriorPath_ne_nil (hpaths' e)) : ℝ) ≤
        ((J : ℝ) / (K : ℝ)) * ((B : ℝ) * (a : ℝ)) + 4 * (w : ℝ) * ((8 * w : ℕ) : ℝ) + 4 := by
      have hmul := mul_le_mul_of_nonneg_left hprelim_port hJK_nonneg
      linarith
    have hMqJ_nonneg : (0 : ℝ) ≤ (Mq : ℝ) / (J : ℝ) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_left hbound1 hMqJ_nonneg) (block_load_le_one hc hb)
  obtain ⟨T16, hT16_tree, hT16_vdisj, hT16_block⟩ :=
    singleton_block_tree_rounding hc hPack (k := 16) (by omega) hN2 P hP_disj
      blockOf hblock_core (fun r : ↥(Z : Set α) => paths' r.1)
      (fun r => hpaths'_simple r.1 r.2) y_stage1 hy1_nonneg hy1_cut hy1_ext hy1_block
  let V_H₀ : Finset V := Z.biUnion (fun e' => (paths' e').toFinset)
  refine ⟨H₀, V_H₀, T16, hH₀_le, ?_, ?_, hT16_tree, hT16_vdisj, ?_⟩
  · intro u v hadj
    rcases hadj.2 with ⟨e', he'Z, hmem_e'⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨e', he'Z, List.mem_toFinset.mpr (mem_of_mem_listEdges hmem_e' (Sym2.mem_mk_left u v))⟩,
      Finset.mem_biUnion.mpr ⟨e', he'Z, List.mem_toFinset.mpr (mem_of_mem_listEdges hmem_e' (Sym2.mem_mk_right u v))⟩⟩
  · intro x
    have hsub :
        V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P)) ⊆
        Z.biUnion (fun e' => (paths' e').toFinset ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))) := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvV, hvQE⟩
      rcases Finset.mem_biUnion.mp hvV with ⟨e', he'Z, hve'⟩
      exact Finset.mem_biUnion.mpr ⟨e', he'Z, Finset.mem_inter.mpr ⟨hve', hvQE⟩⟩
    have hnat :
        (V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card ≤
        ∑ e' ∈ Z, ((paths' e').toFinset ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hR_le :
        ((V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card : ℝ) ≤
        ∑ e' ∈ Z, (((paths' e').toFinset ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hnat
    exact le_trans hR_le (hZ_ext_Q x)
  · intro i j1 j2 i1 i2 u1 u2 hu1R hu2R hu1p hu2p
    have hu1C : u1 ∈ coreUnion P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hR_sub i hu1R⟩
    have hu2C : u2 ∈ coreUnion P := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hR_sub i hu2R⟩
    have hb1 : blockOf ⟨u1, hu1C⟩ = Sum.inl i := (hblock_iff (Sum.inl i) ⟨u1, hu1C⟩).mpr hu1R
    have hb2 : blockOf ⟨u2, hu2C⟩ = Sum.inl i := (hblock_iff (Sum.inl i) ⟨u2, hu2C⟩).mpr hu2R
    have heq := hT16_block (Sum.inl i) j1 j2 i1 i2 ⟨u1, hu1C⟩ ⟨u2, hu2C⟩ hb1 hb2 hu1p hu2p
    exact congrArg Subtype.val heq.2.2

/-- Multi-core Stage 2 + Alternating Comb + Flexible Absorption (Steps 8–9). -/
private lemma stage2_and_finish_from_16_trees
    {G H₀ : SimpleGraph V} {V_H₀ : Finset V} {b c_conn d_conn N : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b) (hN : 1 ≤ N)
    (hH₀_le : H₀ ≤ G)
    (hH₀_verts : ∀ u v : V, H₀.Adj u v → u ∈ V_H₀ ∧ v ∈ V_H₀)
    (P : Fin N → Finset V)
    (hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j))
    (hP_ind : ∀ i : Fin N, IndepNumLe (G.induce (P i : Set V)) b)
    (D_chosen : Fin N → Fin (2 * b + 4) → Finset V)
    (hD_pw : ∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_chosen i j₁) (D_chosen i j₂)))
    (hD_cds : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D_chosen i j))
    (ordComb : V → ℕ)
    (Q : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V) → Finset V)
    (hQ_card : ∀ x, (Q x).card = DParam c_conn d_conn b)
    (hQ_adj : ∀ x, ∀ y ∈ Q x, G.Adj x.1 y)
    (hQ_ordComb : ∀ x, ∀ y ∈ Q x, y ∈ Finset.univ \ Finset.univ.biUnion P → ordComb y < ordComb x.1)
    (hQ_disj : Pairwise (fun x y => Disjoint (Q x) (Q y)))
    (hQ_disj_R : ∀ x, ∀ i : Fin N, Disjoint (Q x) (Finset.univ.biUnion (D_chosen i)))
    (hH₀_ext_Q : ∀ x : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
      ((V_H₀ ∩ (Q x ∩ (Finset.univ \ Finset.univ.biUnion P))).card : ℝ) ≤
        ((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
          (DParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
        5 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4)
    (T16 : Fin 16 → List (List V))
    (hT16_tree : ∀ j : Fin 16,
      (∀ p ∈ T16 j, IsSimpleCorePath H₀ P p) ∧
      (T16 j).length = N - 1 ∧
      (coreEndpointGraph P (T16 j)).IsTree)
    (hT16_vdisj : ∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
      (j1, i1.1) ≠ (j2, i2.1) → ∀ v : V, v ∈ (T16 j1)[i1] → v ∉ (T16 j2)[i2])
    (hT16_R : ∀ i : Fin N, ∀ j1 j2 : Fin 16, ∀ i1 : Fin (T16 j1).length, ∀ i2 : Fin (T16 j2).length,
      ∀ u1 u2 : V, u1 ∈ Finset.univ.biUnion (D_chosen i) → u2 ∈ Finset.univ.biUnion (D_chosen i) →
        u1 ∈ (T16 j1)[i1] → u2 ∈ (T16 j2)[i2] → u1 = u2) :
    G.IsHamiltonian := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let E : Finset V := Finset.univ \ Finset.univ.biUnion P
  set D : ℕ := DParam c_conn d_conn b
  set w : ℕ := wParam c_conn d_conn b
  set J : ℕ := JParam c_conn d_conn b
  set K : ℕ := KParam c_conn d_conn b
  let α₂ := (j : Fin 16) × Fin (T16 j).length
  let paths₂ : α₂ → List V := fun e => (T16 e.1)[e.2]
  have hpaths₂_H₀ : ∀ e : α₂, IsSimpleCorePath H₀ P (paths₂ e) := fun e =>
    (hT16_tree e.1).1 (paths₂ e) (List.getElem_mem e.2.2)
  have hpaths₂_G : ∀ e : α₂, IsSimpleCorePath G P (paths₂ e) := fun e =>
    isSimpleCorePath_mono hH₀_le (hpaths₂_H₀ e)
  have hpaths₂_ext : ∀ e : α₂, IsExteriorPath G E (paths₂ e) := fun e =>
    isExteriorPath_of_isSimpleCorePath (hpaths₂_G e)
  let src₂ : α₂ → Fin N := fun e => coreOf hN P ((paths₂ e).head (isExteriorPath_ne_nil (hpaths₂_ext e)))
  let dst₂ : α₂ → Fin N := fun e => coreOf hN P ((paths₂ e).getLast (isExteriorPath_ne_nil (hpaths₂_ext e)))
  let T_sets₂ : Fin 16 → Finset α₂ := fun j => Finset.univ.filter (fun e : α₂ => e.1 = j)
  have hT_sets₂_disj : Pairwise (fun j₁ j₂ => Disjoint (T_sets₂ j₁) (T_sets₂ j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hne ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2)
  have hT_sets₂_cover : Finset.univ.biUnion T_sets₂ = Finset.univ := by
    ext e; simp [T_sets₂]
  have hT_sets₂_tree : ∀ j : Fin 16, IsSpanningTree src₂ dst₂ (T_sets₂ j) := fun j =>
    sigma_trees_isSpanningTree hN hP_disj T16
      (fun t => ⟨fun p hp => isSimpleCorePath_mono hH₀_le ((hT16_tree t).1 p hp), (hT16_tree t).2⟩) j
  have hpath₂_vdisj : Pairwise (fun e₁ e₂ : α₂ => Disjoint (paths₂ e₁).toFinset (paths₂ e₂).toFinset) := by
    intro e₁ e₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hpair_ne : (e₁.1, e₁.2.1) ≠ (e₂.1, e₂.2.1) := by
      intro heq
      apply hne
      cases e₁ with | mk j₁ i₁ =>
      cases e₂ with | mk j₂ i₂ =>
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, hi⟩
      congr 1
      exact Fin.ext hi
    exact hT16_vdisj e₁.1 e₂.1 e₁.2 e₂.2 hpair_ne v (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
  obtain ⟨T₁, T₂, hT₁₂_disj, hT₁_tree, hT₂_tree, hStage2_core⟩ :=
    stage2_select_two_trees_16 Q (fun x => le_of_eq (hQ_card x)) hQ_disj
      src₂ dst₂ T_sets₂ hT_sets₂_disj hT_sets₂_cover hT_sets₂_tree
      paths₂ hpaths₂_ext hpath₂_vdisj
  let mkCP : α₂ → CorePath G (Finset.univ.biUnion P) := fun e =>
    toCombCorePath (paths₂ e) (hpaths₂_G e)
  let T1_list : List (CorePath G (Finset.univ.biUnion P)) := T₁.toList.map mkCP
  let T2_list : List (CorePath G (Finset.univ.biUnion P)) := T₂.toList.map mkCP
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
  have hT12_R : ∀ i : Fin N,
      (pathListVerts (T1_list ++ T2_list) ∩ Finset.univ.biUnion (D_chosen i)).card ≤ 1 := by
    intro i
    rw [hT12_verts]
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ => ?_
    rcases Finset.mem_inter.mp hv₁ with ⟨hv₁U, hv₁R⟩
    rcases Finset.mem_inter.mp hv₂ with ⟨hv₂U, hv₂R⟩
    rcases Finset.mem_biUnion.mp hv₁U with ⟨e₁, _, hv₁p⟩
    rcases Finset.mem_biUnion.mp hv₂U with ⟨e₂, _, hv₂p⟩
    exact hT16_R i e₁.1 e₂.1 e₁.2 e₂.2 v₁ v₂ hv₁R hv₂R
      (List.mem_toFinset.mp hv₁p) (List.mem_toFinset.mp hv₂p)
  let W_used : Finset V := pathListVerts (T1_list ++ T2_list)
  let S : V → Finset V := fun x =>
    if hx : x ∈ Finset.univ \ Finset.univ.biUnion P then Q ⟨x, hx⟩ \ W_used else ∅
  refine finish_from_two_trees hN hb P hP_disj hP_ind D_chosen hD_pw hD_cds
    ordComb T1_list T2_list hT1_pw hT2_pw hT12_disj hT1_conn hT2_conn hT12_R
    S ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, dif_pos hx]
    let xE : ↥(E : Set V) := ⟨x, hx⟩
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
    have hcore_hit : ((W_used ∩ (Q xE \ E)).card : ℝ) ≤ (D : ℝ) / 8 + 4 := by
      rw [show W_used = (T₁ ∪ T₂).biUnion (fun e => (paths₂ e).toFinset) from hT12_verts]
      exact hStage2_core xE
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
      linarith [stage1_stage2_children_margin (c_conn := c_conn) (d_conn := d_conn) (b := b) hc]
    have hhit_nat : (Q xE ∩ W_used).card + 2 ≤ D := by exact_mod_cast hhit_R
    have hcard_sdiff : (Q xE \ W_used).card + (Q xE ∩ W_used).card = (Q xE).card :=
      Finset.card_sdiff_add_card_inter (Q xE) W_used
    have hQeq : (Q xE).card = D := hQ_card xE
    change 2 ≤ (Q xE \ W_used).card
    omega
  · intro x hx y hy
    simp only [S, dif_pos hx] at hy
    exact hQ_adj ⟨x, hx⟩ y (Finset.mem_sdiff.mp hy).1
  · intro x hx y hy hyE
    simp only [S, dif_pos hx] at hy
    exact hQ_ordComb ⟨x, hx⟩ y (Finset.mem_sdiff.mp hy).1 hyE
  · intro x hx y hy hxy
    simp only [S, dif_pos hx, dif_pos hy]
    exact (hQ_disj (fun h => hxy (congrArg Subtype.val h))).mono Finset.sdiff_subset Finset.sdiff_subset
  · intro x hx
    simp only [S, dif_pos hx]
    exact Finset.sdiff_disjoint
  · intro x hx i
    simp only [S, dif_pos hx]
    exact (hQ_disj_R ⟨x, hx⟩ i).mono_left Finset.sdiff_subset

end BridgeLemmas

section MainTheorems

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Main Theorem (Bounded Tree-Independence Toughness Implies Hamiltonicity):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `1 ≤ b`, every
`toughThreshold c_conn d_conn b`-tough graph on at least `3` vertices with tree-independence
number at most `b` is Hamiltonian. -/
theorem bounded_treeAlpha_tough_hamiltonian
    {G : SimpleGraph V} {b c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b)) :
    G.IsHamiltonian := by
  classical
  -- Case 1: `G` is complete.
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · exact isHamiltonian_of_complete hcomp hcard
  push Not at hcomp
  obtain ⟨u₀, v₀, huv₀, hnadj₀⟩ := hcomp
  have hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := ⟨u₀, v₀, huv₀, hnadj₀⟩
  set B : ℕ := BParam b
  set m : ℕ := mParam c_conn d_conn b
  set w : ℕ := wParam c_conn d_conn b
  set D : ℕ := DParam c_conn d_conn b
  have hB_pos : 1 ≤ B := BParam_pos hb
  have hm_pos : 1 ≤ m := mParam_pos c_conn d_conn b
  have hBm : B < m := BParam_lt_mParam hc hb
  have hw_pos : 1 ≤ w := wParam_pos hb
  have hD_ge : 100 ≤ D := DParam_ge c_conn d_conn b
  -- Step 1: Maximal `m`-connected core packing with exterior treewidth `< w = 2bm`.
  obtain ⟨N, P, hN, hP_pw, hP_ind, hP_conn, hE_tw⟩ :=
    exists_core_packing_of_tough hb hm_pos htree htough hnc (wParam_le_two_toughThreshold hb)
  have hP_disj : ∀ i j : Fin N, i ≠ j → Disjoint (P i) (P j) := fun i j hij => hP_pw hij
  -- Step 2: Double-reserve extraction inside every core `P i`.
  have hdouble : ∀ i : Fin N,
      ∃ D0 D1 : Fin (2 * b + 4) → Finset V,
        Pairwise (fun j₁ j₂ => Disjoint (D0 j₁) (D0 j₂)) ∧
        Pairwise (fun j₁ j₂ => Disjoint (D1 j₁) (D1 j₂)) ∧
        (∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D0 j)) ∧
        (∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D1 j)) ∧
        Disjoint (Finset.univ.biUnion D0) (Finset.univ.biUnion D1) ∧
        (Finset.univ.biUnion D0 ∪ Finset.univ.biUnion D1).card ≤ B := by
    intro i
    obtain ⟨D0', D1', hD0_pw, hD1_pw, _, hD0_cds, hD1_cds, hU_disj, hU_card⟩ :=
      exists_double_reserve hb (hP_conn i) (hP_ind i) hBm
    let D0 : Fin (2 * b + 4) → Finset V := fun j => (D0' j).image Subtype.val
    let D1 : Fin (2 * b + 4) → Finset V := fun j => (D1' j).image Subtype.val
    have hbi0 : Finset.univ.biUnion D0 = (Finset.univ.biUnion D0').image Subtype.val := by
      ext v; simp only [D0, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact exists_comm
    have hbi1 : Finset.univ.biUnion D1 = (Finset.univ.biUnion D1').image Subtype.val := by
      ext v; simp only [D1, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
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
  choose D0 D1 hD0_pw hD1_pw hD0_cds hD1_cds hR_disj hR_card using hdouble
  let R0 : Fin N → Finset V := fun i => Finset.univ.biUnion (D0 i)
  let R1 : Fin N → Finset V := fun i => Finset.univ.biUnion (D1 i)
  have hR0_sub : ∀ i : Fin N, R0 i ⊆ P i := fun i v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact (hD0_cds i j).1 hvj
  have hR1_sub : ∀ i : Fin N, R1 i ⊆ P i := fun i v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    exact (hD1_cds i j).1 hvj
  -- Step 3: Exterior acyclic ordering + Hall `D`-neighbor pools avoiding one reserve half per core.
  obtain ⟨ord, hin, _, hcol_raw⟩ := hasTreewidthLt_exists_acyclic_orient hE_tw hw_pos
  have hcol : ∀ X : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V), X.Nonempty →
      ∃ I : Finset ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V), I ⊆ X ∧
        (G.induce ((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)).IsIndepSet (I : Set _) ∧
        X.card ≤ w * I.card := by
    intro X hX
    obtain ⟨I, hIX, _, hIind, hIcard⟩ := hcol_raw X hX
    exact ⟨I, hIX, hIind, hIcard⟩
  obtain ⟨Q, choice, hQ_disj, hQ_card, hQ_adj_ord, hQ_disj_R⟩ :=
    exists_hall_pools_disjoint_reserves (D := D) hB_pos hw_pos hP_pw hR0_sub hR1_sub
      hR_disj hR_card ord hin hcol htough hnc (hall_threshold_le_toughThreshold hb)
  let D_chosen : Fin N → Fin (2 * b + 4) → Finset V :=
    fun i => if choice i then D0 i else D1 i
  let R : Fin N → Finset V := fun i => Finset.univ.biUnion (D_chosen i)
  have hR_eq_choice : ∀ i : Fin N, R i = if choice i then R0 i else R1 i := by
    intro i; cases hc_i : choice i <;> simp [R, D_chosen, R0, R1, hc_i]
  have hD_chosen_pw : ∀ i : Fin N, Pairwise (fun j₁ j₂ => Disjoint (D_chosen i j₁) (D_chosen i j₂)) := by
    intro i; cases hc_i : choice i <;> simp [D_chosen, hc_i, hD0_pw i, hD1_pw i]
  have hD_chosen_cds : ∀ i : Fin N, ∀ j : Fin (2 * b + 4), IsCoreCDS G (P i) (D_chosen i j) := by
    intro i j; cases hc_i : choice i <;> simp [D_chosen, hc_i, hD0_cds i j, hD1_cds i j]
  have hR_sub : ∀ i : Fin N, R i ⊆ P i := by
    intro i; rw [hR_eq_choice i]; cases choice i <;> simp [hR0_sub i, hR1_sub i]
  have hR_card_le : ∀ i : Fin N, (R i).card ≤ B := by
    intro i
    rw [hR_eq_choice i]
    cases choice i
    · exact le_trans (Finset.card_le_card Finset.subset_union_right) (hR_card i)
    · exact le_trans (Finset.card_le_card Finset.subset_union_left) (hR_card i)
  have hQ_disj_R' : ∀ x, ∀ i : Fin N, Disjoint (Q x) (R i) := by
    intro x i; rw [hR_eq_choice i]; exact hQ_disj_R x i
  -- Reversed acyclic ordering `ordComb : V → ℕ` for `AlternatingComb`.
  let nE : ℕ := Fintype.card ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V)
  let ordComb : V → ℕ := fun v =>
    if hv : v ∈ Finset.univ \ Finset.univ.biUnion P then nE - (ord ⟨v, hv⟩).1 else 0
  have hQ_ordComb : ∀ x : ↥((Finset.univ \ Finset.univ.biUnion P : Finset V) : Set V),
      ∀ y ∈ Q x, y ∈ Finset.univ \ Finset.univ.biUnion P → ordComb y < ordComb x.1 := by
    intro x y hyQ hyE
    have hxE : x.1 ∈ Finset.univ \ Finset.univ.biUnion P := x.2
    rcases (hQ_adj_ord x y hyQ).2 with hyC | ⟨hyE', hlt⟩
    · exact absurd hyC (Finset.mem_sdiff.mp hyE).2
    · have hlt_val : (ord ⟨x.1, hxE⟩).1 < (ord ⟨y, hyE⟩).1 := hlt
      have hbd : (ord ⟨y, hyE⟩).1 < nE := (ord ⟨y, hyE⟩).2
      simp only [ordComb, dif_pos hyE, dif_pos hxE]
      omega
  -- Case 2a/2b: Single core (`N = 1`).
  by_cases hN1 : N = 1
  · have hconn_empty : (coreGraph (G := G) hN P []).Connected := by
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      refine SimpleGraph.Connected.mk fun i j => ?_
      have hij : i = j := by ext; omega
      rw [hij]
    let S : V → Finset V := fun x =>
      if hx : x ∈ Finset.univ \ Finset.univ.biUnion P then Q ⟨x, hx⟩ else ∅
    refine finish_from_two_trees hN hb P hP_disj hP_ind D_chosen hD_chosen_pw hD_chosen_cds
      ordComb [] [] List.Pairwise.nil List.Pairwise.nil (by simp) hconn_empty hconn_empty
      (fun i => by simp) S ?_ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, dif_pos hx, hQ_card ⟨x, hx⟩]
      omega
    · intro x hx y hy
      simp only [S, dif_pos hx] at hy
      exact (hQ_adj_ord ⟨x, hx⟩ y hy).1
    · intro x hx y hy hyE
      simp only [S, dif_pos hx] at hy
      exact hQ_ordComb ⟨x, hx⟩ y hy hyE
    · intro x hx y hy hxy
      simp only [S, dif_pos hx, dif_pos hy]
      exact hQ_disj (fun h => hxy (congrArg Subtype.val h))
    · intro x _; simp
    · intro x hx i
      simp only [S, dif_pos hx]
      exact hQ_disj_R' ⟨x, hx⟩ i
  -- Case 2c: Multiple cores (`2 ≤ N`).
  have hN2 : 2 ≤ N := by omega
  obtain ⟨D_E, hDE_bag⟩ := hE_tw
  obtain ⟨H₀, V_H₀, T16, hH₀_le, hH₀_verts, hH₀_ext_Q, hT16_tree, hT16_vdisj, hT16_R⟩ :=
    stage1_extract_16_trees hc hb hN2 hPack htough P R hP_disj hP_conn hR_sub hR_card_le
      D_E hDE_bag Q hQ_card (fun x y hy => (hQ_adj_ord x y hy).1) hQ_disj
  exact stage2_and_finish_from_16_trees hc hb hN hH₀_le hH₀_verts P hP_disj hP_ind
    D_chosen hD_chosen_pw hD_chosen_cds ordComb Q hQ_card
    (fun x y hy => (hQ_adj_ord x y hy).1) hQ_ordComb hQ_disj hQ_disj_R'
    hH₀_ext_Q T16 hT16_tree hT16_vdisj hT16_R

/-- **Corollary 1 (`r`-Hamiltonicity):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `1 ≤ b`, every
`(toughThreshold c_conn d_conn b + r / 2)`-tough graph on at least `r + 3` vertices with
`tree-α(G) ≤ b` is `r`-Hamiltonian. -/
theorem bounded_treeAlpha_tough_rHamiltonian
    {G : SimpleGraph V} {b r c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (hb : 1 ≤ b)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : r + 3 ≤ Fintype.card V)
    (htree : HasTreeAlphaLe G b)
    (htough : IsTough G (toughThreshold c_conn d_conn b + (r : ℝ) / 2)) :
    IsRHamiltonian G r :=
  rHamiltonian_of_main (toughThreshold c_conn d_conn)
    (fun _ hHcard hHtree hHtough =>
      bounded_treeAlpha_tough_hamiltonian hc hb hPack hHcard hHtree hHtough)
    hcard htree htough

/-- **Corollary 2 (Induced-Tree Chvátal–Erdős):**
Given any `TConnectorPacker c_conn d_conn` (`1 ≤ c_conn`) and `2 ≤ t`, every `k`-connected graph on
at least `3` vertices whose induced trees have order at most `t` and whose connectivity satisfies
`(t - 1) * toughThreshold c_conn d_conn (t.choose 2) ≤ k` is Hamiltonian. -/
theorem inducedTree_chvatal_erdos_hamiltonian
    {G : SimpleGraph V} {t k c_conn d_conn : ℕ}
    (hc : 1 ≤ c_conn) (ht : 2 ≤ t)
    (hPack : TConnectorPacker c_conn d_conn)
    (hcard : 3 ≤ Fintype.card V)
    (hTree : MaxInducedTreeLe G t)
    (hConn : IsKConnected G k)
    (hk : ((t - 1 : ℕ) : ℝ) * toughThreshold c_conn d_conn (t.choose 2) ≤ (k : ℝ)) :
    G.IsHamiltonian :=
  inducedTree_chvatal_erdos_of_main (toughThreshold c_conn d_conn)
    (fun _ hHcard hHtree hHtough =>
      bounded_treeAlpha_tough_hamiltonian hc (Nat.choose_pos ht) hPack hHcard hHtree hHtough)
    ht hcard hTree hConn hk

end MainTheorems

end BoundedTreeAlphaToughness

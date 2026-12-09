import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Explicit Parameter Hierarchy for Bounded Tree-Independence Toughness

This module defines the explicit, strictly acyclic parameter hierarchy
`(s, B, q, M_q, m, w, D, J, K, M_K, a, toughThreshold)` parameterized by
`(c_conn d_conn b : ℕ)` (`1 ≤ c_conn`, `1 ≤ b`), and proves all arithmetic
inequalities required by `MainTheorem.lean`, including the polynomial upper bound
`toughThreshold c_conn d_conn b ≤ C * (b : ℝ) ^ 16`.
-/

namespace BoundedTreeAlphaToughness

section Params

/-- Double-reserve parameter `s = 2(2b + 4)` matching `ReserveAndHall.exists_double_reserve`. -/
def sParam (b : ℕ) : ℕ :=
  2 * (2 * b + 4)

/-- Combined double-reserve size bound `B = (2b - 1) s (s + 1)`. -/
def BParam (b : ℕ) : ℕ :=
  (2 * b - 1) * sParam b * (sParam b + 1)

/-- Number of globally vertex-disjoint spanning trees extracted in Stage 2 (`q = 16`). -/
def qParam : ℕ := 16

/-- Subcubic `T`-connector cut multiplier for `q = 16` trees: `M_q = 6 (16 c_conn + d_conn)`. -/
def MqParam (c_conn d_conn : ℕ) : ℕ :=
  6 * (c_conn * qParam + d_conn)

/-- Core connectivity parameter `m`, chosen so `B < m` and `48 M_q c_conn B / m < 1 / 4`. -/
def mParam (c_conn d_conn b : ℕ) : ℕ :=
  200 * MqParam c_conn d_conn * (c_conn + 1) * BParam b + 1

/-- Exterior treewidth bound `w = 2bm` matching `CorePacking.exists_core_packing`. -/
def wParam (c_conn d_conn b : ℕ) : ℕ :=
  2 * b * mParam c_conn d_conn b

/-- Hall out-neighbor pool size `D`, leaving comfortable margin over `40 w² + 10` and `D / 8`. -/
def DParam (c_conn d_conn b : ℕ) : ℕ :=
  100 * (wParam c_conn d_conn b) ^ 2 + 100

/-- Number of routing trees `J` selected in Stage 1. -/
def JParam (c_conn d_conn b : ℕ) : ℕ :=
  4 * MqParam c_conn d_conn *
    (DParam c_conn d_conn b + 32 * (wParam c_conn d_conn b) ^ 2 + 5)

/-- Number of preliminary core-cloned trees `K`. -/
def KParam (c_conn d_conn b : ℕ) : ℕ :=
  32 * JParam c_conn d_conn b * (DParam c_conn d_conn b + 1) +
    400 * MqParam c_conn d_conn * (d_conn + 1) * BParam b

/-- Subcubic `T`-connector cut multiplier for `K` preliminary trees: `M_K = 6 (c_conn K + d_conn)`. -/
def MKParam (c_conn d_conn b : ℕ) : ℕ :=
  6 * (c_conn * KParam c_conn d_conn b + d_conn)

/-- Core-cloning multiplicity `a = ⌈8 M_K / m⌉` matching `core_clone_preliminary_trees`. -/
def aParam (c_conn d_conn b : ℕ) : ℕ :=
  (8 * MKParam c_conn d_conn b + mParam c_conn d_conn b - 1) / mParam c_conn d_conn b

/-- Explicit toughness threshold `g(b)` forcing Hamiltonicity when `tree-α(G) ≤ b`. -/
def toughThreshold (c_conn d_conn b : ℕ) : ℝ :=
  max (4 * (MKParam c_conn d_conn b : ℝ))
    ((wParam c_conn d_conn b - 1 +
      BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b : ℕ) : ℝ)

/-! ### Basic positivity and monotonicity bounds -/

lemma sParam_pos (b : ℕ) : 8 ≤ sParam b := by
  unfold sParam; omega

lemma BParam_pos {b : ℕ} (hb : 1 ≤ b) : 1 ≤ BParam b := by
  unfold BParam sParam
  have h1 : 1 ≤ 2 * b - 1 := by omega
  have h2 : 1 ≤ 2 * (2 * b + 4) := by omega
  have h3 : 1 ≤ 2 * (2 * b + 4) + 1 := by omega
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ (2 * b - 1) * (2 * (2 * b + 4)) * (2 * (2 * b + 4) + 1) := by gcongr

lemma MqParam_ge {c_conn d_conn : ℕ} (hc : 1 ≤ c_conn) : 96 ≤ MqParam c_conn d_conn := by
  unfold MqParam qParam
  nlinarith

lemma BParam_lt_mParam {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    BParam b < mParam c_conn d_conn b := by
  unfold mParam
  have hMq : 1 ≤ MqParam c_conn d_conn := by have := MqParam_ge (d_conn := d_conn) hc; omega
  have hc1 : 1 ≤ c_conn + 1 := by omega
  have hcoef : 1 ≤ 200 * MqParam c_conn d_conn * (c_conn + 1) := by
    calc 1 = 1 * 1 * 1 := by norm_num
      _ ≤ 200 * MqParam c_conn d_conn * (c_conn + 1) := by gcongr; omega
  have hB : BParam b ≤ 200 * MqParam c_conn d_conn * (c_conn + 1) * BParam b :=
    Nat.le_mul_of_pos_left (BParam b) hcoef
  have _ := BParam_pos hb
  omega

lemma mParam_pos (c_conn d_conn b : ℕ) : 1 ≤ mParam c_conn d_conn b := by
  unfold mParam; omega

lemma b_le_mParam {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    b ≤ mParam c_conn d_conn b := by
  have hB_lt := BParam_lt_mParam (d_conn := d_conn) hc hb
  have hbB : b ≤ BParam b := by
    unfold BParam sParam
    have h1 : 1 ≤ 2 * b - 1 := by omega
    have h2 : b ≤ 2 * (2 * b + 4) := by omega
    have h3 : 1 ≤ 2 * (2 * b + 4) + 1 := by omega
    calc b = 1 * b * 1 := by ring
      _ ≤ (2 * b - 1) * (2 * (2 * b + 4)) * (2 * (2 * b + 4) + 1) := by gcongr
  omega

lemma wParam_pos {c_conn d_conn b : ℕ} (hb : 1 ≤ b) : 1 ≤ wParam c_conn d_conn b := by
  unfold wParam
  have hm := mParam_pos c_conn d_conn b
  calc 1 = 1 * 1 * 1 := by norm_num
    _ ≤ 2 * b * mParam c_conn d_conn b := by gcongr; omega

lemma DParam_ge (c_conn d_conn b : ℕ) : 100 ≤ DParam c_conn d_conn b := by
  unfold DParam; omega

lemma JParam_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) : 1 ≤ JParam c_conn d_conn b := by
  unfold JParam
  have hMq := MqParam_ge (d_conn := d_conn) hc
  have h1 : 1 ≤ 4 * MqParam c_conn d_conn := by omega
  have h2 : 1 ≤ DParam c_conn d_conn b + 32 * (wParam c_conn d_conn b) ^ 2 + 5 := by omega
  exact Nat.mul_pos h1 h2

lemma JParam_le_KParam (c_conn d_conn b : ℕ) :
    JParam c_conn d_conn b ≤ KParam c_conn d_conn b := by
  unfold KParam
  have h1 : JParam c_conn d_conn b ≤ 32 * JParam c_conn d_conn b * (DParam c_conn d_conn b + 1) := by
    have hpos : 1 ≤ DParam c_conn d_conn b + 1 := by omega
    calc JParam c_conn d_conn b
        = 1 * JParam c_conn d_conn b * 1 := by ring
      _ ≤ 32 * JParam c_conn d_conn b * (DParam c_conn d_conn b + 1) := by gcongr; omega
  omega

lemma KParam_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) : 1 ≤ KParam c_conn d_conn b :=
  le_trans (JParam_pos hc) (JParam_le_KParam c_conn d_conn b)

lemma MKParam_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) : 1 ≤ MKParam c_conn d_conn b := by
  unfold MKParam
  have hK := KParam_pos (d_conn := d_conn) (b := b) hc
  have h1 : 1 ≤ c_conn * KParam c_conn d_conn b := Nat.mul_pos hc hK
  omega

/-! ### Toughness threshold comparison lemmas -/

lemma hall_threshold_le_toughThreshold {c_conn d_conn b : ℕ} (hb : 1 ≤ b) :
    ((wParam c_conn d_conn b : ℝ) - 1 +
      (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ)) ≤
      toughThreshold c_conn d_conn b := by
  have hw : 1 ≤ wParam c_conn d_conn b := wParam_pos hb
  have hcast :
      ((wParam c_conn d_conn b - 1 +
        BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b : ℕ) : ℝ) =
      (wParam c_conn d_conn b : ℝ) - 1 +
        (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hw, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
  rw [← hcast]
  exact le_max_right _ _

lemma four_MK_le_toughThreshold (c_conn d_conn b : ℕ) :
    4 * (MKParam c_conn d_conn b : ℝ) ≤ toughThreshold c_conn d_conn b :=
  le_max_left _ _

lemma toughThreshold_pos {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    0 < toughThreshold c_conn d_conn b := by
  have hMK : (0 : ℝ) < (MKParam c_conn d_conn b : ℝ) := by
    exact_mod_cast (by have := MKParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < MKParam c_conn d_conn b)
  linarith [four_MK_le_toughThreshold c_conn d_conn b]

lemma wParam_le_toughThreshold {c_conn d_conn b : ℕ} (hb : 1 ≤ b) :
    (wParam c_conn d_conn b : ℝ) ≤ toughThreshold c_conn d_conn b := by
  have hw := wParam_pos (c_conn := c_conn) (d_conn := d_conn) hb
  have hB := BParam_pos hb
  have hD := DParam_ge c_conn d_conn b
  have hnat : wParam c_conn d_conn b ≤
      wParam c_conn d_conn b - 1 + BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b := by
    have hprod : wParam c_conn d_conn b ≤ BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b := by
      calc wParam c_conn d_conn b
          = 1 * wParam c_conn d_conn b * 1 := by ring
        _ ≤ BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b := by gcongr; omega
    omega
  have hR : (wParam c_conn d_conn b : ℝ) ≤
      ((wParam c_conn d_conn b - 1 +
        BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact le_trans hR (le_max_right _ _)

lemma wParam_le_two_toughThreshold {c_conn d_conn b : ℕ} (hb : 1 ≤ b) :
    ((2 * b * mParam c_conn d_conn b : ℕ) : ℝ) ≤ 2 * toughThreshold c_conn d_conn b := by
  change (wParam c_conn d_conn b : ℝ) ≤ 2 * toughThreshold c_conn d_conn b
  have hw0 : (0 : ℝ) ≤ (wParam c_conn d_conn b : ℝ) := Nat.cast_nonneg _
  linarith [wParam_le_toughThreshold (c_conn := c_conn) (d_conn := d_conn) hb]

lemma mParam_le_toughThreshold {c_conn d_conn b : ℕ} (hb : 1 ≤ b) :
    (mParam c_conn d_conn b : ℝ) ≤ toughThreshold c_conn d_conn b := by
  have hm_le_w : mParam c_conn d_conn b ≤ wParam c_conn d_conn b := by
    unfold wParam
    calc mParam c_conn d_conn b = 1 * 1 * mParam c_conn d_conn b := by ring
      _ ≤ 2 * b * mParam c_conn d_conn b := by gcongr; omega
  have hm_le_wR : (mParam c_conn d_conn b : ℝ) ≤ (wParam c_conn d_conn b : ℝ) := by
    exact_mod_cast hm_le_w
  exact le_trans hm_le_wR (wParam_le_toughThreshold hb)

lemma four_div_toughThreshold_le {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    4 / toughThreshold c_conn d_conn b ≤ 1 / (MKParam c_conn d_conn b : ℝ) := by
  have hMK : (0 : ℝ) < (MKParam c_conn d_conn b : ℝ) := by
    exact_mod_cast (by have := MKParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < MKParam c_conn d_conn b)
  have hτ : 0 < toughThreshold c_conn d_conn b := toughThreshold_pos hc
  rw [div_le_div_iff₀ hτ hMK]
  linarith [four_MK_le_toughThreshold c_conn d_conn b]

/-! ### Stage 1 & Stage 2 load and child-protection inequalities -/

/-- Exterior load in Stage 1 routing subgraph fits inside `singleton_block_tree_rounding` for `q = 16`. -/
lemma ext_load_le_one {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    ((DParam c_conn d_conn b + 1 : ℕ) : ℝ) *
      ((MqParam c_conn d_conn : ℝ) / (JParam c_conn d_conn b : ℝ)) ≤ 1 := by
  have hJpos : (0 : ℝ) < (JParam c_conn d_conn b : ℝ) := by
    exact_mod_cast (by have := JParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < JParam c_conn d_conn b)
  rw [mul_div_assoc', div_le_one hJpos]
  have hnat : (DParam c_conn d_conn b + 1) * MqParam c_conn d_conn ≤ JParam c_conn d_conn b := by
    unfold JParam
    nlinarith
  exact_mod_cast hnat

/-- Core block load in Stage 1 routing subgraph fits inside `singleton_block_tree_rounding` for `q = 16`. -/
lemma block_load_le_one {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) (hb : 1 ≤ b) :
    ((MqParam c_conn d_conn : ℝ) / (JParam c_conn d_conn b : ℝ)) *
      (((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
          ((BParam b : ℝ) * (aParam c_conn d_conn b : ℝ)) +
        4 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4) ≤ 1 := by
  set Mq := MqParam c_conn d_conn
  set m := mParam c_conn d_conn b
  set w := wParam c_conn d_conn b
  set D := DParam c_conn d_conn b
  set J := JParam c_conn d_conn b
  set K := KParam c_conn d_conn b
  set MK := MKParam c_conn d_conn b
  set B := BParam b
  set a := aParam c_conn d_conn b
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by have := mParam_pos c_conn d_conn b; omega : 0 < m)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by
    exact_mod_cast (by have := JParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < J)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast (by have := KParam_pos (d_conn := d_conn) (b := b) hc; omega : 0 < K)
  have _ := BParam_pos hb
  -- Bound `a * m ≤ 8 * MK + m` from integer division.
  have ham_nat : a * m ≤ 8 * MK + m := by
    have h1 : (8 * MK + m - 1) / m * m ≤ 8 * MK + m - 1 := Nat.div_mul_le_self _ _
    change (8 * MK + m - 1) / m * m ≤ 8 * MK + m
    omega
  have ham_R : (a : ℝ) * (m : ℝ) ≤ 8 * (MK : ℝ) + (m : ℝ) := by
    exact_mod_cast ham_nat
  have ha_le : (a : ℝ) ≤ 8 * (MK : ℝ) / (m : ℝ) + 1 := by
    have hdiv : (a : ℝ) ≤ (8 * (MK : ℝ) + (m : ℝ)) / (m : ℝ) := by
      rwa [le_div_iff₀ hm_pos]
    have hsplit : (8 * (MK : ℝ) + (m : ℝ)) / (m : ℝ) = 8 * (MK : ℝ) / (m : ℝ) + 1 := by
      field_simp [ne_of_gt hm_pos]
    linarith
  -- Split LHS into Term 1 + Term 2.
  have hLHS :
      ((Mq : ℝ) / (J : ℝ)) *
        (((J : ℝ) / (K : ℝ)) * ((B : ℝ) * (a : ℝ)) +
          4 * (w : ℝ) * ((8 * w : ℕ) : ℝ) + 4) =
      ((Mq : ℝ) * (B : ℝ) * (a : ℝ)) / (K : ℝ) +
        ((Mq : ℝ) * (32 * (w : ℝ) ^ 2 + 4)) / (J : ℝ) := by
    push_cast
    field_simp [ne_of_gt hJ_pos, ne_of_gt hK_pos]
    ring
  rw [hLHS]
  -- Bound Term 2 ≤ 1 / 4.
  have hTerm2 : ((Mq : ℝ) * (32 * (w : ℝ) ^ 2 + 4)) / (J : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hJ_pos (by norm_num : (0 : ℝ) < 4)]
    have hnat : 4 * (Mq * (32 * w ^ 2 + 4)) ≤ J := by
      show 4 * (MqParam c_conn d_conn * (32 * (wParam c_conn d_conn b) ^ 2 + 4)) ≤
        JParam c_conn d_conn b
      unfold JParam
      nlinarith
    have hR : (4 : ℝ) * ((Mq : ℝ) * (32 * (w : ℝ) ^ 2 + 4)) ≤ (J : ℝ) := by
      exact_mod_cast hnat
    linarith
  -- Bound Term 1 ≤ 3 / 4.
  have hTerm1 : ((Mq : ℝ) * (B : ℝ) * (a : ℝ)) / (K : ℝ) ≤ 3 / 4 := by
    have hstep1 :
        ((Mq : ℝ) * (B : ℝ) * (a : ℝ)) / (K : ℝ) ≤
          ((Mq : ℝ) * (B : ℝ) * (8 * (MK : ℝ) / (m : ℝ) + 1)) / (K : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hK_pos)
      exact mul_le_mul_of_nonneg_left ha_le (by positivity)
    have hMK_eq : (MK : ℝ) = 6 * ((c_conn : ℝ) * (K : ℝ) + (d_conn : ℝ)) := by
      show (MKParam c_conn d_conn b : ℝ) = _
      unfold MKParam
      push_cast
      ring
    have hstep2 :
        ((Mq : ℝ) * (B : ℝ) * (8 * (MK : ℝ) / (m : ℝ) + 1)) / (K : ℝ) =
          (48 * (Mq : ℝ) * (c_conn : ℝ) * (B : ℝ)) / (m : ℝ) +
          (48 * (Mq : ℝ) * (d_conn : ℝ) * (B : ℝ)) / ((m : ℝ) * (K : ℝ)) +
          ((Mq : ℝ) * (B : ℝ)) / (K : ℝ) := by
      rw [hMK_eq]
      field_simp [ne_of_gt hm_pos, ne_of_gt hK_pos]
      ring
    have h1a : (48 * (Mq : ℝ) * (c_conn : ℝ) * (B : ℝ)) / (m : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]
      have hnat : 4 * (48 * Mq * c_conn * B) ≤ m := by
        show 4 * (48 * MqParam c_conn d_conn * c_conn * BParam b) ≤ mParam c_conn d_conn b
        unfold mParam
        have hmul : 192 * MqParam c_conn d_conn * c_conn * BParam b ≤
            200 * MqParam c_conn d_conn * (c_conn + 1) * BParam b := by
          gcongr <;> omega
        calc 4 * (48 * MqParam c_conn d_conn * c_conn * BParam b)
            = 192 * MqParam c_conn d_conn * c_conn * BParam b := by ring
          _ ≤ 200 * MqParam c_conn d_conn * (c_conn + 1) * BParam b := hmul
          _ ≤ 200 * MqParam c_conn d_conn * (c_conn + 1) * BParam b + 1 := Nat.le_succ _
      have hR : (4 : ℝ) * (48 * (Mq : ℝ) * (c_conn : ℝ) * (B : ℝ)) ≤ (m : ℝ) := by
        exact_mod_cast hnat
      linarith
    have h1b : (48 * (Mq : ℝ) * (d_conn : ℝ) * (B : ℝ)) / ((m : ℝ) * (K : ℝ)) ≤ 1 / 4 := by
      have hmK_pos : (0 : ℝ) < (m : ℝ) * (K : ℝ) := mul_pos hm_pos hK_pos
      rw [div_le_div_iff₀ hmK_pos (by norm_num : (0 : ℝ) < 4)]
      have hnat : 4 * (48 * Mq * d_conn * B) ≤ K := by
        show 4 * (48 * MqParam c_conn d_conn * d_conn * BParam b) ≤ KParam c_conn d_conn b
        unfold KParam
        have hmul : 192 * MqParam c_conn d_conn * d_conn * BParam b ≤
            400 * MqParam c_conn d_conn * (d_conn + 1) * BParam b := by
          gcongr <;> omega
        calc 4 * (48 * MqParam c_conn d_conn * d_conn * BParam b)
            = 192 * MqParam c_conn d_conn * d_conn * BParam b := by ring
          _ ≤ 400 * MqParam c_conn d_conn * (d_conn + 1) * BParam b := hmul
          _ ≤ _ := Nat.le_add_left _ _
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast mParam_pos c_conn d_conn b
      have hR : (4 : ℝ) * (48 * (Mq : ℝ) * (d_conn : ℝ) * (B : ℝ)) ≤ (K : ℝ) := by
        exact_mod_cast hnat
      nlinarith
    have h1c : ((Mq : ℝ) * (B : ℝ)) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 4)]
      have hnat : 4 * (Mq * B) ≤ K := by
        show 4 * (MqParam c_conn d_conn * BParam b) ≤ KParam c_conn d_conn b
        unfold KParam
        have hmul : 4 * MqParam c_conn d_conn * 1 * BParam b ≤
            400 * MqParam c_conn d_conn * (d_conn + 1) * BParam b := by
          gcongr <;> omega
        calc 4 * (MqParam c_conn d_conn * BParam b)
            = 4 * MqParam c_conn d_conn * 1 * BParam b := by ring
          _ ≤ 400 * MqParam c_conn d_conn * (d_conn + 1) * BParam b := hmul
          _ ≤ _ := Nat.le_add_left _ _
      have hR : (4 : ℝ) * ((Mq : ℝ) * (B : ℝ)) ≤ (K : ℝ) := by
        exact_mod_cast hnat
      linarith
    linarith
  linarith

/-- Combined Stage 1 exterior footprint + Stage 2 core-child usage leaves at least `2` unused
children in `Q x` for every exterior vertex `x`. -/
lemma stage1_stage2_children_margin {c_conn d_conn b : ℕ} (hc : 1 ≤ c_conn) :
    (((JParam c_conn d_conn b : ℝ) / (KParam c_conn d_conn b : ℝ)) *
        (DParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
      5 * (wParam c_conn d_conn b : ℝ) * ((8 * wParam c_conn d_conn b : ℕ) : ℝ) + 4) +
    ((DParam c_conn d_conn b : ℝ) / 8 + 4) + 2 ≤ (DParam c_conn d_conn b : ℝ) := by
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

/-! ### Polynomial upper bound `toughThreshold c_conn d_conn b ≤ C * b ^ 16` -/

/-- The explicit toughness threshold grows at most polynomially (`O(b ^ 16)`) in `b`. -/
theorem toughThreshold_le_poly (c_conn d_conn : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 1 ≤ b →
      toughThreshold c_conn d_conn b ≤ C * (b : ℝ) ^ 16 := by
  set Mq : ℝ := (MqParam c_conn d_conn : ℝ)
  set cR : ℝ := (c_conn : ℝ)
  set dR : ℝ := (d_conn : ℝ)
  set cB : ℝ := 312
  set cm : ℝ := 200 * Mq * (cR + 1) * cB + 1
  set cw : ℝ := 2 * cm
  set cD : ℝ := 100 * cw ^ 2 + 100
  set cJ : ℝ := 4 * Mq * (cD + 32 * cw ^ 2 + 5)
  set cK : ℝ := 32 * cJ * (cD + 1) + 400 * Mq * (dR + 1) * cB
  set cMK : ℝ := 6 * (cR * cK + dR)
  set C : ℝ := max (4 * cMK) (cw + cB * cw * cD)
  have hMq0 : 0 ≤ Mq := Nat.cast_nonneg _
  have hcR0 : 0 ≤ cR := Nat.cast_nonneg _
  have hdR0 : 0 ≤ dR := Nat.cast_nonneg _
  have hcB0 : 0 ≤ cB := by positivity
  have hcm0 : 0 ≤ cm := by positivity
  have hcw0 : 0 ≤ cw := by positivity
  have hcD0 : 0 ≤ cD := by positivity
  have hcJ0 : 0 ≤ cJ := by positivity
  have hcK0 : 0 ≤ cK := by positivity
  have hcMK0 : 0 ≤ cMK := by positivity
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, hC0, fun b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := by linarith
  have hpow : ∀ {i j : ℕ}, i ≤ j → (b : ℝ) ^ i ≤ (b : ℝ) ^ j := fun hij =>
    pow_le_pow_right₀ hb1 hij
  have h1b3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := by simpa using hpow (by omega : 0 ≤ 3)
  have h1b8 : (1 : ℝ) ≤ (b : ℝ) ^ 8 := by simpa using hpow (by omega : 0 ≤ 8)
  have h1b16 : (1 : ℝ) ≤ (b : ℝ) ^ 16 := by simpa using hpow (by omega : 0 ≤ 16)
  have hs_le : (sParam b : ℝ) ≤ 12 * (b : ℝ) := by
    unfold sParam; push_cast; linarith
  have hs1_le : ((sParam b + 1 : ℕ) : ℝ) ≤ 13 * (b : ℝ) := by
    unfold sParam; push_cast; linarith
  have hB_le : (BParam b : ℝ) ≤ cB * (b : ℝ) ^ 3 := by
    have h2b : ((2 * b - 1 : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * b)]; push_cast; linarith
    have hB_eq : (BParam b : ℝ) = ((2 * b - 1 : ℕ) : ℝ) * (sParam b : ℝ) * ((sParam b + 1 : ℕ) : ℝ) := by
      unfold BParam; push_cast; ring
    rw [hB_eq]
    calc ((2 * b - 1 : ℕ) : ℝ) * (sParam b : ℝ) * ((sParam b + 1 : ℕ) : ℝ)
        ≤ (2 * (b : ℝ)) * (12 * (b : ℝ)) * (13 * (b : ℝ)) := by gcongr
      _ = cB * (b : ℝ) ^ 3 := by dsimp [cB]; ring
  have hm_le : (mParam c_conn d_conn b : ℝ) ≤ cm * (b : ℝ) ^ 3 := by
    have hm_eq : (mParam c_conn d_conn b : ℝ) =
        200 * Mq * (cR + 1) * (BParam b : ℝ) + 1 := by
      unfold mParam; dsimp [Mq, cR]; push_cast; ring
    rw [hm_eq]
    calc 200 * Mq * (cR + 1) * (BParam b : ℝ) + 1
        ≤ 200 * Mq * (cR + 1) * (cB * (b : ℝ) ^ 3) + (b : ℝ) ^ 3 := by gcongr
      _ = cm * (b : ℝ) ^ 3 := by dsimp [cm]; ring
  have hw_le : (wParam c_conn d_conn b : ℝ) ≤ cw * (b : ℝ) ^ 4 := by
    have hw_eq : (wParam c_conn d_conn b : ℝ) = 2 * (b : ℝ) * (mParam c_conn d_conn b : ℝ) := by
      unfold wParam; push_cast; ring
    rw [hw_eq]
    calc 2 * (b : ℝ) * (mParam c_conn d_conn b : ℝ)
        ≤ 2 * (b : ℝ) * (cm * (b : ℝ) ^ 3) := by gcongr
      _ = cw * (b : ℝ) ^ 4 := by dsimp [cw]; ring
  have hw2_le : (wParam c_conn d_conn b : ℝ) ^ 2 ≤ cw ^ 2 * (b : ℝ) ^ 8 := by
    calc (wParam c_conn d_conn b : ℝ) ^ 2
        ≤ (cw * (b : ℝ) ^ 4) ^ 2 := by gcongr
      _ = cw ^ 2 * (b : ℝ) ^ 8 := by ring
  have hD_le : (DParam c_conn d_conn b : ℝ) ≤ cD * (b : ℝ) ^ 8 := by
    have hD_eq : (DParam c_conn d_conn b : ℝ) = 100 * (wParam c_conn d_conn b : ℝ) ^ 2 + 100 := by
      unfold DParam; push_cast; ring
    rw [hD_eq]
    calc 100 * (wParam c_conn d_conn b : ℝ) ^ 2 + 100
        ≤ 100 * (cw ^ 2 * (b : ℝ) ^ 8) + 100 * (b : ℝ) ^ 8 := by gcongr; linarith
      _ = cD * (b : ℝ) ^ 8 := by dsimp [cD]; ring
  have hJ_le : (JParam c_conn d_conn b : ℝ) ≤ cJ * (b : ℝ) ^ 8 := by
    have hJ_eq : (JParam c_conn d_conn b : ℝ) =
        4 * Mq * ((DParam c_conn d_conn b : ℝ) + 32 * (wParam c_conn d_conn b : ℝ) ^ 2 + 5) := by
      unfold JParam; dsimp [Mq]; push_cast; ring
    rw [hJ_eq]
    have hinner : (DParam c_conn d_conn b : ℝ) + 32 * (wParam c_conn d_conn b : ℝ) ^ 2 + 5 ≤
        (cD + 32 * cw ^ 2 + 5) * (b : ℝ) ^ 8 := by
      calc (DParam c_conn d_conn b : ℝ) + 32 * (wParam c_conn d_conn b : ℝ) ^ 2 + 5
          ≤ cD * (b : ℝ) ^ 8 + 32 * (cw ^ 2 * (b : ℝ) ^ 8) + 5 * (b : ℝ) ^ 8 := by gcongr; linarith
        _ = (cD + 32 * cw ^ 2 + 5) * (b : ℝ) ^ 8 := by ring
    calc 4 * Mq * ((DParam c_conn d_conn b : ℝ) + 32 * (wParam c_conn d_conn b : ℝ) ^ 2 + 5)
        ≤ 4 * Mq * ((cD + 32 * cw ^ 2 + 5) * (b : ℝ) ^ 8) := by gcongr
      _ = cJ * (b : ℝ) ^ 8 := by dsimp [cJ]; ring
  have hK_le : (KParam c_conn d_conn b : ℝ) ≤ cK * (b : ℝ) ^ 16 := by
    have hK_eq : (KParam c_conn d_conn b : ℝ) =
        32 * (JParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
        400 * Mq * (dR + 1) * (BParam b : ℝ) := by
      unfold KParam; dsimp [Mq, dR]; push_cast; ring
    rw [hK_eq]
    have hD1 : (DParam c_conn d_conn b : ℝ) + 1 ≤ (cD + 1) * (b : ℝ) ^ 8 := by
      calc (DParam c_conn d_conn b : ℝ) + 1
          ≤ cD * (b : ℝ) ^ 8 + (b : ℝ) ^ 8 := add_le_add hD_le h1b8
        _ = (cD + 1) * (b : ℝ) ^ 8 := by ring
    have hB16 : (BParam b : ℝ) ≤ cB * (b : ℝ) ^ 16 :=
      le_trans hB_le (mul_le_mul_of_nonneg_left (hpow (by omega : 3 ≤ 16)) hcB0)
    calc 32 * (JParam c_conn d_conn b : ℝ) * ((DParam c_conn d_conn b : ℝ) + 1) +
          400 * Mq * (dR + 1) * (BParam b : ℝ)
        ≤ 32 * (cJ * (b : ℝ) ^ 8) * ((cD + 1) * (b : ℝ) ^ 8) +
          400 * Mq * (dR + 1) * (cB * (b : ℝ) ^ 16) := by gcongr
      _ = cK * (b : ℝ) ^ 16 := by dsimp [cK]; ring
  have hMK_le : (MKParam c_conn d_conn b : ℝ) ≤ cMK * (b : ℝ) ^ 16 := by
    have hMK_eq : (MKParam c_conn d_conn b : ℝ) = 6 * (cR * (KParam c_conn d_conn b : ℝ) + dR) := by
      unfold MKParam; dsimp [cR, dR]; push_cast; ring
    rw [hMK_eq]
    have hd16 : dR ≤ dR * (b : ℝ) ^ 16 := by
      simpa using mul_le_mul_of_nonneg_left h1b16 hdR0
    have hinner : cR * (KParam c_conn d_conn b : ℝ) + dR ≤ (cR * cK + dR) * (b : ℝ) ^ 16 := by
      calc cR * (KParam c_conn d_conn b : ℝ) + dR
          ≤ cR * (cK * (b : ℝ) ^ 16) + dR * (b : ℝ) ^ 16 := by gcongr
        _ = (cR * cK + dR) * (b : ℝ) ^ 16 := by ring
    calc 6 * (cR * (KParam c_conn d_conn b : ℝ) + dR)
        ≤ 6 * ((cR * cK + dR) * (b : ℝ) ^ 16) := by gcongr
      _ = cMK * (b : ℝ) ^ 16 := by dsimp [cMK]; ring
  have hhall_le :
      ((wParam c_conn d_conn b - 1 +
        BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b : ℕ) : ℝ) ≤
      (cw + cB * cw * cD) * (b : ℝ) ^ 16 := by
    have hw1 : 1 ≤ wParam c_conn d_conn b := wParam_pos hb
    rw [Nat.cast_add, Nat.cast_sub hw1, Nat.cast_one, Nat.cast_mul, Nat.cast_mul]
    have hw16 : (wParam c_conn d_conn b : ℝ) ≤ cw * (b : ℝ) ^ 16 :=
      le_trans hw_le (mul_le_mul_of_nonneg_left (hpow (by omega : 4 ≤ 16)) hcw0)
    have hprod : (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ) ≤
        (cB * cw * cD) * (b : ℝ) ^ 16 := by
      calc (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ)
          ≤ (cB * (b : ℝ) ^ 3) * (cw * (b : ℝ) ^ 4) * (cD * (b : ℝ) ^ 8) := by gcongr
        _ = (cB * cw * cD) * (b : ℝ) ^ 15 := by ring
        _ ≤ (cB * cw * cD) * (b : ℝ) ^ 16 := by
            exact mul_le_mul_of_nonneg_left (hpow (by omega : 15 ≤ 16)) (by positivity)
    have hsum : (wParam c_conn d_conn b : ℝ) - 1 +
        (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ) ≤
        (wParam c_conn d_conn b : ℝ) +
        (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ) := by
      linarith
    calc (wParam c_conn d_conn b : ℝ) - 1 +
          (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ)
        ≤ (wParam c_conn d_conn b : ℝ) +
          (BParam b : ℝ) * (wParam c_conn d_conn b : ℝ) * (DParam c_conn d_conn b : ℝ) := hsum
      _ ≤ cw * (b : ℝ) ^ 16 + (cB * cw * cD) * (b : ℝ) ^ 16 := add_le_add hw16 hprod
      _ = (cw + cB * cw * cD) * (b : ℝ) ^ 16 := by ring
  unfold toughThreshold
  have hb16_0 : (0 : ℝ) ≤ (b : ℝ) ^ 16 := by positivity
  apply max_le
  · calc 4 * (MKParam c_conn d_conn b : ℝ)
        ≤ 4 * (cMK * (b : ℝ) ^ 16) := by gcongr
      _ = (4 * cMK) * (b : ℝ) ^ 16 := by ring
      _ ≤ C * (b : ℝ) ^ 16 := mul_le_mul_of_nonneg_right (le_max_left _ _) hb16_0
  · calc ((wParam c_conn d_conn b - 1 +
            BParam b * wParam c_conn d_conn b * DParam c_conn d_conn b : ℕ) : ℝ)
        ≤ (cw + cB * cw * cD) * (b : ℝ) ^ 16 := hhall_le
      _ ≤ C * (b : ℝ) ^ 16 := mul_le_mul_of_nonneg_right (le_max_right _ _) hb16_0

end Params

end BoundedTreeAlphaToughness

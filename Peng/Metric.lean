import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Exterior metric functions in areal radius. All claims involving division
    or a square root are made on their physical domains. -/
noncomputable section
namespace Peng

def F (r : ℝ) : ℝ := (r - 9) * (r - 5) / r^2
def H (b r : ℝ) : ℝ := 1 + b / (1 + (r - 15)^4)
def A (b r : ℝ) : ℝ := F r * H b r
def V (b r : ℝ) : ℝ := A b r / r^2
def period (b r : ℝ) : ℝ := 2 * Real.pi / Real.sqrt (V b r)
def circumference (r : ℝ) : ℝ := 2 * Real.pi * r
def ratio (b : ℝ) : ℝ := period b 15 / circumference 15

variable {b r : ℝ}

theorem F_pos (hr : 9 < r) : 0 < F r := by
  have hr0 : 0 < r := by linarith
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

theorem H_pos (hb : 0 < b) (r : ℝ) : 0 < H b r := by
  unfold H
  positivity

theorem V_pos (hb : 0 < b) (hr : 9 < r) : 0 < V b r := by
  have hr0 : 0 < r := by linarith
  exact div_pos (mul_pos (F_pos hr) (H_pos hb r)) (by positivity)

theorem H_max (hb : 0 < b) (r : ℝ) : H b r ≤ 1 + b := by
  have h : 0 ≤ (r - 15)^4 := by positivity
  unfold H
  apply add_le_add_left
  exact div_le_self hb.le (by linarith)

theorem at_ring (b : ℝ) : V b 15 = (4 / 3375) * (1 + b) := by
  norm_num [V, A, F, H]
  ring

/-- An algebraic global certificate, avoiding any assumption on the number of rings. -/
theorem gap_identity (hr : 9 < r) :
    4 / 3375 - F r / r^2 =
    (r - 15)^2 * (4*r^2 + 120*r - 675) / (3375*r^4) := by
  have hr0 : 0 < r := by linarith
  unfold F
  field_simp
  ring

/-- At every other exterior radius the geometric gap stays strict
    after multiplication by any positive factor bounded by its ring value. -/
theorem strict_max_of_bound {h : ℝ} (hh : 0 < h) (hle : h ≤ 1+b)
    (hr : 9 < r) (hne : r ≠ 15) : F r * h / r^2 < 4 / 3375 * (1+b) := by
  have hr0 : 0 < r := by linarith
  have hg : F r / r^2 < 4 / 3375 := by
    apply sub_pos.mp
    rw [gap_identity hr]
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hq : 0 < 4*r^2 + 120*r - 675 := by nlinarith [sq_nonneg r]
    exact div_pos (mul_pos hsq hq) (by positivity)
  rw [← div_mul_eq_mul_div]
  exact (mul_lt_mul_of_pos_right hg hh).trans_le
    (mul_le_mul_of_nonneg_left hle (by norm_num))

theorem strict_max (hb : 0 < b) (hr : 9 < r) (hne : r ≠ 15) : V b r < V b 15 := by
  rw [at_ring]
  exact strict_max_of_bound (H_pos hb r) (H_max hb r) hr hne

theorem le_at_ring (hb : 0 < b) (hr : 9 < r) : V b r ≤ V b 15 := by
  by_cases h : r = 15
  · rw [h]
  · exact (strict_max hb hr h).le

theorem fastest (hb : 0 < b) (hr : 9 < r) (hne : r ≠ 15) :
    period b 15 < period b r := by
  apply div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr (V_pos hb hr))
  exact Real.sqrt_lt_sqrt (V_pos hb hr).le (strict_max hb hr hne)

/-- The angular-speed bound uses only the maximum of the potential. -/
theorem causal_period_of_bound {a v ω : ℝ} (hr : 9 < r) (hw : ω ≠ 0)
    (hc : r^2 * ω^2 ≤ a) (hv : a / r^2 ≤ v) :
    2 * Real.pi / Real.sqrt v ≤ 2 * Real.pi / |ω| := by
  have hr0 : 0 < r := by linarith
  apply div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hw)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_trans ((le_div_iff₀ (by positivity : 0 < r^2)).mpr (by rwa [mul_comm])) hv

/-- Both profiles give this ratio when evaluated at the same ring. -/
def ringRatio (b : ℝ) : ℝ := Real.sqrt (15 / (4 * (1 + b)))

theorem ratio_from_potential (b : ℝ) :
    2 * Real.pi / Real.sqrt (4 / 3375 * (1 + b)) / circumference 15 = ringRatio b := by
  have he : 4 * (1+b) / 15 = (4 / 3375 * (1+b)) * 15^2 := by ring
  rw [circumference, div_div, mul_left_comm, ← div_div, div_self (by positivity : 2*Real.pi ≠ 0),
    one_div, ringRatio, ← inv_div (4 * (1+b)) 15, he, Real.sqrt_inv,
    Real.sqrt_mul' _ (by norm_num : (0:ℝ) ≤ 15^2), Real.sqrt_sq (by norm_num)]

theorem ringRatio_pos (hb : 0 < b) : 0 < ringRatio b := by
  unfold ringRatio
  positivity

theorem ringRatio_sq (hb : 0 < b) : ringRatio b ^ 2 = 15 / (4 * (1+b)) :=
  Real.sq_sqrt (by positivity)

theorem ringRatio_lt_one (hb : 0 < b) : ringRatio b < 1 ↔ 11 / 4 < b := by
  rw [ringRatio, Real.sqrt_lt' zero_lt_one, div_lt_iff₀ (by positivity)]
  constructor <;> intro t <;> linarith

theorem ringRatio_four : ringRatio 4 = Real.sqrt 3 / 2 := by
  rw [ringRatio, show (15:ℝ) / (4 * (1+4)) = 3/2^2 by norm_num,
    Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

theorem ringRatio_small (ε : ℝ) (hε : 0 < ε) : ∃ b : ℝ, 0 < b ∧ ringRatio b < ε := by
  let b := 15 / (4 * ε^2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, hb, ?_⟩
  rw [ringRatio, Real.sqrt_lt' hε, div_lt_iff₀ (by positivity)]
  have hid : b * (4 * ε^2) = 15 := div_mul_cancel₀ _ (by positivity)
  nlinarith [sq_pos_of_pos hε]

theorem ratio_formula (b : ℝ) : ratio b = ringRatio b := by
  rw [ratio, period, at_ring, ratio_from_potential]

theorem ratio_pos (hb : 0 < b) : 0 < ratio b := by
  rw [ratio_formula]
  exact ringRatio_pos hb

theorem ratio_sq (hb : 0 < b) : ratio b ^ 2 = 15 / (4 * (1 + b)) := by
  rw [ratio_formula]
  exact ringRatio_sq hb

theorem violation_iff (hb : 0 < b) : ratio b < 1 ↔ 11 / 4 < b := by
  rw [ratio_formula]
  exact ringRatio_lt_one hb

end Peng

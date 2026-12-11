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

theorem strict_max (hb : 0 < b) (hr : 9 < r) (hne : r ≠ 15) : V b r < V b 15 := by
  have hr0 : 0 < r := by linarith
  have hg : F r / r^2 < 4 / 3375 := by
    apply sub_pos.mp
    rw [gap_identity hr]
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hq : 0 < 4*r^2 + 120*r - 675 := by nlinarith [sq_nonneg r]
    exact div_pos (mul_pos hsq hq) (by positivity)
  rw [at_ring]
  calc
    V b r = F r / r^2 * H b r := by unfold V A; ring
    _ < 4 / 3375 * H b r := mul_lt_mul_of_pos_right hg (H_pos hb r)
    _ ≤ 4 / 3375 * (1 + b) := mul_le_mul_of_nonneg_left (H_max hb r) (by norm_num)

theorem fastest (hb : 0 < b) (hr : 9 < r) (hne : r ≠ 15) :
    period b 15 < period b r := by
  apply div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr (V_pos hb hr))
  exact Real.sqrt_lt_sqrt (V_pos hb hr).le (strict_max hb hr hne)

theorem ratio_pos (hb : 0 < b) : 0 < ratio b := by
  have hv := V_pos hb (show (9 : ℝ) < 15 by norm_num)
  unfold ratio period circumference
  positivity

theorem ratio_sq (hb : 0 < b) : ratio b ^ 2 = 15 / (4 * (1 + b)) := by
  have hv := V_pos hb (show (9 : ℝ) < 15 by norm_num)
  unfold ratio period circumference
  rw [div_pow, div_pow, Real.sq_sqrt hv.le, at_ring]
  have hpi := Real.pi_pos
  field_simp
  ring

theorem violation_iff (hb : 0 < b) : ratio b < 1 ↔ 11 / 4 < b := by
  have h := ratio_pos hb
  have hi : ratio b < 1 ↔ ratio b ^ 2 < 1 := by
    constructor <;> intro t <;> nlinarith
  rw [hi, ratio_sq hb, div_lt_iff₀ (by positivity)]
  constructor <;> intro t <;> linarith

end Peng

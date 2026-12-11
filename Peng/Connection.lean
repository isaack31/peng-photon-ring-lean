import Peng.Chart

/-! The inverse metric and all Levi-Civita coefficients of the smooth shell
    in the static chart. Every coordinate derivative is certified with
    HasDerivAt before using the total function deriv. -/
noncomputable section
namespace Peng.Chart

open Ix

variable {b R d : ℝ} {p : Point}

theorem diag_ne_zero (hb : 0 < b) (hr : 9 < p.r) (hs : Real.sin p.th ≠ 0) (i : Ix) :
    diag b R d i p ≠ 0 := by
  have hp : 0 < p.r := by linarith
  have hf := F_pos hr
  have ha : 0 < Shell.A b R d p.r := mul_pos hf (Shell.H_pos hb R d p.r)
  cases i with
  | t => exact neg_ne_zero.mpr ha.ne'
  | r => exact inv_ne_zero hf.ne'
  | th => exact pow_ne_zero _ hp.ne'
  | ph => exact mul_ne_zero (pow_ne_zero _ hp.ne') (pow_ne_zero _ hs)

theorem contract_inverse (b R d : ℝ) (i : Ix) (p : Point) (f : Ix → ℝ) :
    sum4 (fun l => inverse b R d i l p * f l) = (diag b R d i p)⁻¹ * f i := by
  cases i <;> simp [sum4, inverse]

theorem inverse_metric (hb : 0 < b) (hr : 9 < p.r) (hs : Real.sin p.th ≠ 0) (i j : Ix) :
    sum4 (fun l => inverse b R d i l p * metric b R d l j p) =
      if i = j then 1 else 0 := by
  rw [contract_inverse]
  by_cases h : i = j
  · simp [metric, h, diag_ne_zero hb hr hs]
  · simp [metric, h]

theorem metric_inverse (hb : 0 < b) (hr : 9 < p.r) (hs : Real.sin p.th ≠ 0) (i j : Ix) :
    sum4 (fun l => metric b R d i l p * inverse b R d l j p) =
      if i = j then 1 else 0 := by
  rw [← inverse_metric (b := b) (R := R) (d := d) hb hr hs i j]
  congr 1
  funext l
  by_cases h : i = l
  · subst l
    by_cases h' : i = j <;> simp [metric, inverse, h', mul_comm]
  · simp [metric, inverse, h]

/-- First index is the coordinate direction, second the diagonal entry. -/
def diagDeriv (b R d : ℝ) (k i : Ix) (p : Point) : ℝ :=
  match k, i with
  | r, t => -Shell.dA b R d p.r
  | r, r => -dF p.r / F p.r ^ 2
  | r, th => 2 * p.r
  | r, ph => 2 * p.r * Real.sin p.th ^ 2
  | th, ph => p.r ^ 2 * (2 * Real.sin p.th * Real.cos p.th)
  | _, _ => 0

def metricDeriv (b R d : ℝ) (k : Ix) : Tensor :=
  fun i j p => if i = j then diagDeriv b R d k i p else 0

theorem metric_deriv (hr : 9 < p.r) (k i j : Ix) :
    HasDerivAt (fun x => metric b R d i j (replaceCoord p k x))
      (metricDeriv b R d k i j p) (coord p k) := by
  by_cases h : i = j
  · subst j
    simp only [metric, metricDeriv, ↓reduceIte]
    cases k <;> cases i <;> simp only [diag, diagDeriv, replaceCoord, coord] <;>
      try exact hasDerivAt_const _ _
    · exact (Shell.A_deriv b R d hr).fun_neg
    · exact (F_deriv hr).fun_inv (F_pos hr).ne'
    · simpa using (hasDerivAt_id' p.r).fun_pow 2
    · simpa using ((hasDerivAt_id' p.r).fun_pow 2).mul_const (Real.sin p.th ^ 2)
    · simpa using ((Real.hasDerivAt_sin p.th).fun_pow 2).const_mul (p.r ^ 2)
  · simp only [metric, metricDeriv, h, ↓reduceIte]
    exact hasDerivAt_const _ _

theorem part_metric (hr : 9 < p.r) (k i j : Ix) :
    part k (metric b R d i j) p = metricDeriv b R d k i j p :=
  (metric_deriv hr k i j).deriv

private theorem sum4_div_two (f : Ix → ℝ) :
    sum4 (fun l => f l / 2) = sum4 f / 2 := by
  simp only [sum4, add_div]

/-- The coordinate formula itself gives the sparse table used for Ricci. -/
theorem christoffel_eq (hb : 0 < b) (hr : 9 < p.r) (hs : Real.sin p.th ≠ 0) (k i j : Ix) :
    christoffel (metric b R d) (inverse b R d) k i j p = symbols b R d k i j p := by
  have hp : 0 < p.r := by linarith
  have hf := F_pos hr
  have ha : 0 < Shell.A b R d p.r := mul_pos hf (Shell.H_pos hb R d p.r)
  unfold christoffel
  rw [sum4_div_two, contract_inverse, part_metric hr, part_metric hr, part_metric hr]
  cases k <;> cases i <;> cases j <;>
    simp [metricDeriv, diagDeriv, diag, symbols] <;> field_simp

end Peng.Chart

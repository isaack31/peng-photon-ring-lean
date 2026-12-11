import Peng.Metric
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Explicit differentiability certificates. dA is proved to be the
    derivative on the entire exterior before its own derivative is used. -/
noncomputable section
namespace Peng

def dF (r : ℝ) : ℝ := (14*r - 90) / r^3
def dH (b r : ℝ) : ℝ := -4*b*(r-15)^3 / (1 + (r-15)^4)^2
def dA (b r : ℝ) : ℝ := dF r * H b r + F r * dH b r

variable {b r : ℝ}

theorem F_deriv (hr : 9 < r) : HasDerivAt F (dF r) r := by
  have hp : 0 < r := by linarith
  have hi := hasDerivAt_id' r
  have hz : (fun x : ℝ => x^2) r ≠ 0 := by dsimp; positivity
  have h := ((hi.sub_const 9).mul (hi.sub_const 5)).div (hi.pow 2) hz
  convert h using 1
  norm_num [dF]
  field_simp
  ring

theorem H_deriv (b r : ℝ) : HasDerivAt (H b) (dH b r) r := by
  have ht := (((hasDerivAt_id' r).sub_const 15).pow 4).const_add 1
  have hz : (1:ℝ) + (r-15)^4 ≠ 0 := by positivity
  have h := ((hasDerivAt_const r b).div ht hz).const_add 1
  convert h using 1
  norm_num [dH]
  ring

theorem A_deriv (b : ℝ) (hr : 9 < r) : HasDerivAt (A b) (dA b r) r :=
  (F_deriv hr).mul (H_deriv b r)

theorem dF_ring : HasDerivAt dF (-2/675) 15 := by
  have hi := hasDerivAt_id' (15:ℝ)
  have hz : (fun x : ℝ => x^3) 15 ≠ 0 := by norm_num
  have h := ((hi.const_mul 14).sub_const 90).div (hi.pow 3) hz
  convert h using 1
  norm_num

theorem dH_ring (b : ℝ) : HasDerivAt (dH b) 0 15 := by
  have hi := (hasDerivAt_id' (15:ℝ)).sub_const 15
  have hz : ((1:ℝ) + (15-15)^4)^2 ≠ 0 := by norm_num
  have h := ((hi.pow 3).const_mul (-4*b)).div (((hi.pow 4).const_add 1).pow 2) hz
  convert h using 1
  norm_num

theorem dA_ring (b : ℝ) : HasDerivAt (dA b) ((-2/675)*(1+b)) 15 := by
  have hf := F_deriv (show (9:ℝ) < 15 by norm_num)
  have h := (dF_ring.mul (H_deriv b 15)).add (hf.mul (dH_ring b))
  convert h using 1
  norm_num [dH, H]

theorem ring_stationary (b : ℝ) : HasDerivAt (V b) 0 15 := by
  have hi := hasDerivAt_id' (15:ℝ)
  have hz : (fun x : ℝ => x^2) 15 ≠ 0 := by norm_num
  have h := (A_deriv b (show (9:ℝ) < 15 by norm_num)).div (hi.pow 2) hz
  convert h using 1
  norm_num [A, dA, F, H, dF, dH]
  ring

theorem dH_negative (hb : 0 < b) (hr : 15 < r) : dH b r < 0 := by
  have hp : 0 < r - 15 := by linarith
  unfold dH
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hb) (by positivity))
    (by positivity)

end Peng

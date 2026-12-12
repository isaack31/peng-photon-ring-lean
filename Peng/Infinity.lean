import Peng.Jets
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FunProp

/-! Regularity on the exterior and normalization of the time coordinate
    via smooth coefficients at reciprocal radius x = 0. -/
noncomputable section
namespace Peng

open Filter Topology

theorem exterior_regular (b r : ℝ) (hr : 9 < r) :
    ContDiffAt ℝ 2 F r ∧ ContDiffAt ℝ 2 (A b) r ∧ DifferentiableAt ℝ (dA b) r := by
  have hp : 0 < r := by linarith
  unfold dA A F H dF dH
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := positivity)

def fInf (x : ℝ) := (1 - 9*x) * (1 - 5*x)
def hInf (b x : ℝ) := 1 + b*x^4 / (x^4 + (1 - 15*x)^4)

theorem fInf_inv {r : ℝ} (hr : 0 < r) : fInf r⁻¹ = F r := by
  unfold fInf F
  field_simp

theorem inv_coords (b r : ℝ) (hr : 0 < r) :
    fInf r⁻¹ = F r ∧ hInf b r⁻¹ = H b r := by
  refine ⟨fInf_inv hr, ?_⟩
  unfold hInf H
  have h : 0 < (r⁻¹)^4 + (1-15*r⁻¹)^4 := by positivity
  have hk : 0 < 1+(r-15)^4 := by positivity
  congr 1
  field_simp

theorem F_at_infinity : Tendsto F atTop (𝓝 1) := by
  have f : ContinuousAt fInf 0 := by unfold fInf; fun_prop
  rw [← show fInf 0 = 1 by norm_num [fInf]]
  apply (f.tendsto.comp tendsto_inv_atTop_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact fInf_inv hr

theorem at_infinity (b : ℝ) :
    Tendsto F atTop (𝓝 1) ∧ Tendsto (A b) atTop (𝓝 1) := by
  have h : ContinuousAt (hInf b) 0 := by unfold hInf; fun_prop (disch := norm_num)
  have h₁ : Tendsto (H b) atTop (𝓝 1) := by
    have e : hInf b 0 = 1 := by norm_num [hInf]
    rw [← e]
    apply (h.tendsto.comp tendsto_inv_atTop_zero).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact (inv_coords b r hr).2
  exact ⟨F_at_infinity, by simpa only [one_mul] using F_at_infinity.mul h₁⟩

end Peng

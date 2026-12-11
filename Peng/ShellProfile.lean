import Peng.Metric
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp

/-! A smooth, finite radial transition. The two boundary points are included
    in the plateaux, including the first two derivatives used by Ricci. -/
noncomputable section
namespace Peng.Shell

open Set ContDiff

def H (b R d r : ℝ) : ℝ := 1 + b * Real.smoothTransition ((R + d - r) / d)

variable {b R d r : ℝ}

theorem smooth (b R d : ℝ) : ContDiff ℝ ∞ (H b R d) := by
  have ht : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hx : ContDiff ℝ ∞ (fun r : ℝ => (R + d - r) / d) := by
    fun_prop (disch := positivity)
  exact contDiff_const.add (contDiff_const.mul (ht.comp hx))

theorem bounds (hb : 0 < b) (R d r : ℝ) : 1 ≤ H b R d r ∧ H b R d r ≤ 1 + b := by
  unfold H
  exact ⟨le_add_of_nonneg_right (mul_nonneg hb.le (Real.smoothTransition.nonneg _)),
    add_le_add_left (mul_le_of_le_one_right hb.le (Real.smoothTransition.le_one _)) _⟩

theorem H_pos (hb : 0 < b) (R d r : ℝ) : 0 < H b R d r :=
  zero_lt_one.trans_le (bounds hb R d r).1

theorem inner (b : ℝ) (hd : 0 < d) (hr : r ≤ R) : H b R d r = 1 + b := by
  have h : 1 ≤ (R + d - r) / d := (le_div_iff₀ hd).mpr (by linarith)
  rw [H, Real.smoothTransition.one_of_one_le h, mul_one]

theorem outer (b : ℝ) (hd : 0 < d) (hr : R + d ≤ r) : H b R d r = 1 := by
  have h : (R + d - r) / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  rw [H, Real.smoothTransition.zero_of_nonpos h, mul_zero, add_zero]

private theorem flat_on {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hu : UniqueDiffOn ℝ s) (hc : ∀ x ∈ s, f x = c) (hr : r ∈ s) :
    deriv f r = 0 := by
  have h : HasDerivWithinAt f 0 s r :=
    (hasDerivAt_const r c).hasDerivWithinAt.congr hc (hc r hr)
  exact h.deriv_eq_zero (hu r hr)

private theorem flat_two {f : ℝ → ℝ} {c : ℝ} {s : Set ℝ}
    (hu : UniqueDiffOn ℝ s) (hc : ∀ x ∈ s, f x = c) (hr : r ∈ s) :
    deriv f r = 0 ∧ deriv (deriv f) r = 0 :=
  ⟨flat_on hu hc hr, flat_on hu (fun _ hx => flat_on hu hc hx) hr⟩

theorem flat (b : ℝ) (hd : 0 < d) (hr : r ≤ R ∨ R + d ≤ r) :
    deriv (H b R d) r = 0 ∧ deriv (deriv (H b R d)) r = 0 := by
  rcases hr with h | h
  · exact flat_two (uniqueDiffOn_Iic R) (fun _ hx => inner b hd hx) h
  · exact flat_two (uniqueDiffOn_Ici (R + d)) (fun _ hx => outer b hd hx) h

private theorem glue_deriv (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- Strict positivity needs the derivative, not just monotonicity of the cutoff. -/
private theorem transition_pos {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    0 < deriv Real.smoothTransition x := by
  have hg := glue_deriv x
  have hk : HasDerivAt (fun t : ℝ => expNegInvGlue (1 - t))
      ((1-x)⁻¹ ^ 2 * expNegInvGlue (1-x) * (-1)) x :=
    (glue_deriv (1-x)).comp x ((hasDerivAt_id' x).const_sub 1)
  have he := hg.div (hg.add hk) (Real.smoothTransition.pos_denom x).ne'
  have hg0 := expNegInvGlue.pos_of_pos hx
  have hy : 0 < 1-x := by linarith
  have hk0 := expNegInvGlue.pos_of_pos hy
  unfold Real.smoothTransition
  rw [show deriv (fun t => expNegInvGlue t / (expNegInvGlue t + expNegInvGlue (1-t))) x =
      _ from he.deriv]
  apply div_pos _ (pow_pos (Real.smoothTransition.pos_denom x) 2)
  dsimp
  have hp : 0 < (x⁻¹ ^ 2 + (1-x)⁻¹ ^ 2) * expNegInvGlue x * expNegInvGlue (1-x) :=
    by positivity
  linarith only [hp]

theorem falling (hb : 0 < b) (hd : 0 < d) (hr : R < r ∧ r < R + d) :
    deriv (H b R d) r < 0 := by
  let x := (R+d-r)/d
  have hx : 0 < x := div_pos (by linarith [hr.2]) hd
  have hx' : x < 1 := (div_lt_iff₀ hd).mpr (by linarith [hr.1])
  have ht := (contDiff_infty_iff_deriv.mp
    (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff)).1 x
  have h : HasDerivAt (H b R d) (b * (deriv Real.smoothTransition x * (-1 / d))) r :=
    ((ht.hasDerivAt.comp (h := fun t : ℝ => (R + d - t) / d) (h₂ := Real.smoothTransition) r (((hasDerivAt_id' r).const_sub (R+d)).div_const d)).const_mul b).const_add 1
  rw [h.deriv]
  exact mul_neg_of_pos_of_neg hb (mul_neg_of_pos_of_neg (transition_pos hx hx')
    (div_neg_of_neg_of_pos (by norm_num) hd))

end Peng.Shell

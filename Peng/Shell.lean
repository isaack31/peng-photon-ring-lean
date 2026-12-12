import Peng.ShellMatter
import Peng.Infinity
import Peng.Horizon

/-! The two plateaux and the shell belong to one spacetime. The clock
    is fixed at infinity before any orbital period is computed. -/
noncomputable section
namespace Peng.Shell

open Filter Topology Set

def V (b R d r : ℝ) : ℝ := A b R d r / r^2
def period (b R d r : ℝ) : ℝ := 2 * Real.pi / Real.sqrt (V b R d r)
def ratio (b R d : ℝ) : ℝ := period b R d 15 / circumference 15
def speed (b R d r : ℝ) : ℝ := F r * Real.sqrt (H b R d r) / 2

variable {b R d r : ℝ}

theorem normalized (b R : ℝ) (hd : 0 < d) :
    Tendsto F atTop (𝓝 1) ∧ Tendsto (A b R d) atTop (𝓝 1) := by
  refine ⟨F_at_infinity, F_at_infinity.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (R+d)] with x hx
  rw [A, outer b hd hx, mul_one]

open scoped ContDiff in
theorem regular (b R d : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ ∞ F r ∧ ContDiffAt ℝ ∞ (A b R d) r := by
  have hf : ContDiffAt ℝ ∞ F r := by unfold F; fun_prop (disch := positivity)
  exact ⟨hf, hf.mul (smooth b R d).contDiffAt⟩

theorem horizon (hb : 0 < b) (R d : ℝ) :
    speed b R d 9 = 0 ∧ -(H b R d 9) < 0 ∧
      ∀ r : ℝ, 9 < r → 0 < speed b R d r := by
  refine ⟨by norm_num [speed, F], neg_neg_of_pos (H_pos hb R d 9), ?_⟩
  intro r hr
  exact div_pos (mul_pos (F_pos hr) (Real.sqrt_pos.mpr (H_pos hb R d r))) (by norm_num)

/-- g(X,N) ≤ 0 and g(X,K) ≤ 0 for the two future radial null fields
    in the ingoing chart. These are necessary for future causality. -/
def cone (b R d r dv dr : ℝ) : Prop :=
  -Real.sqrt (H b R d r) * dv ≤ 0 ∧
  -A b R d r * dv + Real.sqrt (H b R d r) * (dr + speed b R d r * dv) ≤ 0

theorem no_exit {t₀ t₁ : ℝ} (hb : 0 < b) (ht : t₀ ≤ t₁)
    (x v dx dv : ℝ → ℝ) (hx : Continuous x) (hv : Continuous v)
    (hc : ∀ t ∈ Ioo t₀ t₁, HasDerivAt x (dx t) t ∧ HasDerivAt v (dv t) t ∧
        cone b R d (x t) (dv t) (dx t))
    (hstart : x t₀ ≤ 9) : x t₁ ≤ 9 := by
  apply no_exit_of_bound (b := b) (a := speed b R d)
    (fun r hr => speed_bound_of_le hb (H_pos hb R d r) (bounds hb R d r).2 hr)
    ht x v dx dv hx hv _ hstart
  intro t hh
  obtain ⟨h₁, h₂, hn, hk⟩ := hc t hh
  have hp := Real.sqrt_pos.mpr (H_pos hb R d (x t))
  have ha : A b R d (x t) = 2 * Real.sqrt (H b R d (x t)) * speed b R d (x t) := by
    unfold A speed
    have hs := Real.sq_sqrt (H_pos hb R d (x t)).le
    linear_combination -F (x t) * hs
  rw [ha] at hk
  refine ⟨h₁, h₂, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right (by linarith only [hn]) hp
  · apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ hp
    linarith only [hk]

theorem V_pos (hb : 0 < b) (R d : ℝ) (hr : 9 < r) : 0 < V b R d r := by
  have hp : 0 < r := by linarith
  exact div_pos (mul_pos (F_pos hr) (H_pos hb R d r)) (by positivity)

theorem at_ring (b : ℝ) (hR : 15 < R) (hd : 0 < d) :
    V b R d 15 = (4 / 3375) * (1 + b) := by
  rw [V, A, inner b hd hR.le]
  norm_num [F]
  ring

theorem V_deriv (b R d : ℝ) (hr : 9 < r) :
    HasDerivAt (V b R d)
      ((-2*(r-6)*(r-15)/r^5) * H b R d r + F r / r^2 * deriv (H b R d) r) r := by
  have hp : 0 < r := by linarith
  have hz : (fun x : ℝ => x^2) r ≠ 0 := by dsimp; positivity
  apply ((A_deriv b R d hr).div ((hasDerivAt_id' r).pow 2) hz).congr_deriv
  norm_num [A, dA, F, dF]
  field_simp
  ring

/-- Excludes even additional stationary points below the global maximum. -/
theorem derivative_sign (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) :
    (r < 15 → 0 < deriv (V b R d) r) ∧ (r = 15 → deriv (V b R d) r = 0) ∧
    (15 < r → deriv (V b R d) r < 0) := by
  rw [(V_deriv b R d hr).deriv]
  have hp : 0 < r := by linarith
  have h6 : 0 < r-6 := by linarith
  have hn : -2*(r-6) < 0 := mul_neg_of_neg_of_pos (by norm_num) h6
  have hh := H_pos hb R d r
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [(flat b hd (Or.inl (h.trans hR).le)).1, mul_zero, add_zero]
    exact mul_pos (div_pos (mul_pos_of_neg_of_neg hn (by linarith)) (by positivity)) hh
  · rw [(flat b hd (Or.inl (show r ≤ R by linarith))).1, h]
    ring
  · have hn' : deriv (H b R d) r ≤ 0 := by
      by_cases ho : r ≤ R ∨ R + d ≤ r
      · exact (flat b hd ho).1.le
      · push Not at ho
        exact (falling hb hd ho).le
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hn (by linarith)) (by positivity)) hh)
      (mul_nonpos_of_nonneg_of_nonpos (div_pos (F_pos hr) (by positivity)).le hn')

theorem stationary_iff (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) :
    deriv (V b R d) r = 0 ↔ r = 15 := by
  obtain ⟨left, at15, right⟩ := derivative_sign hb hR hd hr
  exact ⟨fun h => le_antisymm (le_of_not_gt fun hg => (right hg).ne h)
    (le_of_not_gt fun hl => (left hl).ne' h), at15⟩

theorem geodesic (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) :
    let ω := Real.sqrt (V b R d 15)
    0 < ω ∧ -A b R d 15 + 15^2 * ω^2 = 0 ∧ dA b R d 15 = 2*15*ω^2 := by
  have hr : (9:ℝ) < 15 := by norm_num
  exact circular_of_stationary hr (A_deriv b R d hr) (V_pos hb R d hr)
    ((stationary_iff hb hR hd hr).mpr rfl)

theorem strict_max (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) (hne : r ≠ 15) :
    V b R d r < V b R d 15 := by
  rw [at_ring b hR hd]
  exact strict_max_of_bound (H_pos hb R d r) (bounds hb R d r).2 hr hne

theorem le_at_ring (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) :
    V b R d r ≤ V b R d 15 := by
  by_cases h : r = 15
  · rw [h]
  · exact (strict_max hb hR hd hr h).le

theorem fastest (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) (hne : r ≠ 15) :
    period b R d 15 < period b R d r := by
  apply div_lt_div_of_pos_left (by positivity) (Real.sqrt_pos.mpr (V_pos hb R d hr))
  exact Real.sqrt_lt_sqrt (V_pos hb R d hr).le (strict_max hb hR hd hr hne)

theorem causal_period (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (r ω : ℝ) (hr : 9 < r)
    (hw : ω ≠ 0) (hc : r^2 * ω^2 ≤ A b R d r) : period b R d 15 ≤ 2*Real.pi/|ω| :=
  causal_period_of_bound hr hw hc (le_at_ring hb hR hd hr)

theorem ratio_formula (b : ℝ) (hR : 15 < R) (hd : 0 < d) : ratio b R d = ringRatio b := by
  rw [ratio, period, at_ring b hR hd, ratio_from_potential]

/-- Equality of the physical period ratios follows from the actual potentials. -/
theorem ratio_eq (b : ℝ) (hR : 15 < R) (hd : 0 < d) : ratio b R d = Peng.ratio b := by
  rw [ratio_formula b hR hd, Peng.ratio_formula]

end Peng.Shell

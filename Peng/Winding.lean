import Peng.Overlap

/-! A lower bound on the actual elapsed coordinate time for a lift of
    one equatorial winding. The radius and angular speed may vary. -/
noncomputable section
namespace Peng.Chart

open Set MeasureTheory

def equatorial (x φ : ℝ → ℝ) (s : ℝ) : Point :=
  ⟨s, x s, Real.pi / 2, φ s⟩

variable {b R d a c : ℝ} {x φ : ℝ → ℝ}

theorem equatorial_speed (hb : 0 < b) (hR : 15 < R) (hd : 0 < d)
    (hr : 9 < x a) (hc : normSq (metric b R d) (equatorial x φ) a ≤ 0) :
    |deriv φ a| ≤ Real.sqrt (Shell.V b R d 15) := by
  let w := deriv φ a
  change pair (metric b R d) (equatorial x φ a) (fun i => velocity (equatorial x φ) i a)
    (fun i => velocity (equatorial x φ) i a) ≤ 0 at hc
  rw [pair_formula] at hc
  simp [velocity, coord, equatorial] at hc
  have hf := F_pos hr
  have hrad : 0 ≤ (F (x a))⁻¹ * (deriv x a)^2 := by positivity
  have hω : (x a)^2 * w^2 ≤ Shell.A b R d (x a) := by
    unfold w
    linarith only [hc, hrad]
  have hw := Real.sqrt_pos.mpr (Shell.V_pos hb R d (show (9:ℝ) < 15 by norm_num))
  change |w| ≤ _
  by_cases hz : w = 0
  · simp [hz]
  have h := Shell.causal_period hb hR hd _ w hr hz hω
  unfold Shell.period at h
  have hi := (div_le_div_iff₀ hw (abs_pos.mpr hz)).mp h
  exact le_of_mul_le_mul_left hi (by positivity)

structure Circuit (b R d a c : ℝ) (x φ : ℝ → ℝ) : Prop where
  ordered : a ≤ c
  exterior : ∀ t ∈ Icc a c, 9 < x t
  radial : AbsolutelyContinuousOnInterval x a c
  angle : AbsolutelyContinuousOnInterval φ a c
  causal : ∀ᵐ t : ℝ, t ∈ Ioo a c → normSq (metric b R d) (equatorial x φ) t ≤ 0
  winding : 2 * Real.pi ≤ |φ c - φ a|

/-- Both senses of rotation, allowing stops and reversals. -/
theorem winding_period (hb : 0 < b) (hR : 15 < R) (hd : 0 < d)
    (h : Circuit b R d a c x φ) : Shell.period b R d 15 ≤ c - a := by
  let w := Real.sqrt (Shell.V b R d 15)
  have hw : 0 < w := Real.sqrt_pos.mpr (Shell.V_pos hb R d (by norm_num))
  have hs : ∀ᵐ t : ℝ, t ∈ Ioo a c → |deriv φ t| ≤ w := by
    filter_upwards [h.causal] with t ht ht'
    exact equatorial_speed hb hR hd (h.exterior t (Ioo_subset_Icc_self ht')) (ht ht')
  have ht : AbsolutelyContinuousOnInterval (fun t => t) a c :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have ha := Shell.ac_ae_deriv h.ordered h.angle
  have he : |φ c - φ a| ≤ (c-a)*w := by
    apply abs_le.mpr
    constructor
    · have hu : -φ c - w*c ≤ -φ a - w*a := by
        apply Shell.ac_nonincrease h.ordered (h.angle.fun_neg.fun_sub (ht.const_mul w))
        filter_upwards [hs, ha] with t h₁ h₂ h₃
        refine ⟨_, ?_, (h₂ h₃).neg.sub ((hasDerivAt_id' t).const_mul w)⟩
        linarith [(abs_le.mp (h₁ h₃)).1]
      linarith
    · have hu : φ c - w*c ≤ φ a - w*a := by
        apply Shell.ac_nonincrease h.ordered (h.angle.fun_sub (ht.const_mul w))
        filter_upwards [hs, ha] with t h₁ h₂ h₃
        refine ⟨_, ?_, (h₂ h₃).sub ((hasDerivAt_id' t).const_mul w)⟩
        linarith [(abs_le.mp (h₁ h₃)).2]
      linarith
  exact (div_le_iff₀ hw).mpr (h.winding.trans he)

/-- Elapsed static time for at least one full net winding. -/
def durations (b R d : ℝ) : Set ℝ :=
  {T | ∃ a c x φ, Circuit b R d a c x φ ∧ T = c-a}

/-- A genuine attained minimum over the curve class, including variable
    radius. The witness is the null geodesic of orbit_at_ring. -/
theorem least_period (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) :
    IsLeast (durations b R d) (Shell.period b R d 15) := by
  constructor
  · let w := Real.sqrt (Shell.V b R d 15)
    let T := Shell.period b R d 15
    have hw : 0 < w := Real.sqrt_pos.mpr (Shell.V_pos hb R d (by norm_num))
    have ht : 0 < T := div_pos (by positivity) hw
    have hlin : AbsolutelyContinuousOnInterval (fun s => s) 0 T :=
      LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
    have hconst (y : ℝ) : AbsolutelyContinuousOnInterval (fun _ => y) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    refine ⟨0, T, fun _ => 15, fun s => 0 + w*s, ?_, (sub_zero T).symm⟩
    refine ⟨ht.le, fun _ _ => by norm_num, hconst _, (hconst _).fun_add (hlin.const_mul w), ?_, ?_⟩
    · filter_upwards with s _
      exact ((orbit_at_ring hb hR hd 0).2.1 s).2.2.2.2.1.le
    · have h : w*T = 2*Real.pi := mul_div_cancel₀ _ hw.ne'
      simp only [h, mul_zero, add_zero, zero_add, sub_zero]
      exact le_abs_self _
  · rintro _ ⟨a,c,x,φ,h,rfl⟩
    exact winding_period hb hR hd h

end Peng.Chart

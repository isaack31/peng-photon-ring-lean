import Peng.Shell
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Exterior outgoing radial light rays, with the same retarded coordinate
    for every starting point. The angular coordinates are held fixed. -/
noncomputable section
namespace Peng.Shell

open Filter Topology Set ContDiff

/-- Twice the tortoise coordinate, based at 15. Its geometric domain is r > 9. -/
def delay (b R d r : ℝ) : ℝ := ∫ t in (15:ℝ)..r, (speed b R d t)⁻¹

def retarded (b R d v r : ℝ) : ℝ := v - delay b R d r

def outgoing (b R d v₀ r₀ r : ℝ) : ℝ := retarded b R d v₀ r₀ + delay b R d r

variable {b R d r r₀ : ℝ}

theorem inv_speed_smooth (hb : 0 < b) (R d : ℝ) (hr : 9 < r) :
    ContDiffAt ℝ ∞ (fun t => (speed b R d t)⁻¹) r := by
  have hh := (smooth b R d).contDiffAt.sqrt (H_pos hb R d r).ne'
  have hf := (regular b R d (show 0 < r by linarith)).1
  exact ((hf.mul hh).div_const 2).inv ((horizon hb R d).2.2 r hr).ne'

theorem delay_deriv (hb : 0 < b) (R d : ℝ) (hr : 9 < r) :
    HasDerivAt (delay b R d) (speed b R d r)⁻¹ r := by
  have hc : ContinuousOn (fun t => (speed b R d t)⁻¹) (Ioi 9) :=
    fun _ ht => (inv_speed_smooth hb R d ht).continuousAt.continuousWithinAt
  have hu : uIcc 15 r ⊆ Ioi 9 :=
    fun _ ht => lt_of_lt_of_le (lt_min (by norm_num) hr) ht.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono hu).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (inv_speed_smooth hb R d hr).continuousAt

theorem outgoing_deriv (hb : 0 < b) (R d v₀ r₀ : ℝ) (hr : 9 < r) :
    HasDerivAt (outgoing b R d v₀ r₀) (speed b R d r)⁻¹ r :=
  (delay_deriv hb R d hr).const_add _

theorem outgoing_smooth (hb : 0 < b) (R d v₀ r₀ : ℝ) :
    ContDiffOn ℝ ∞ (outgoing b R d v₀ r₀) (Ioi 9) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun _ h => (outgoing_deriv hb R d v₀ r₀ h).differentiableAt.differentiableWithinAt, ?_⟩
  have hc : ContDiffOn ℝ ∞ (fun t => (speed b R d t)⁻¹) (Ioi 9) :=
    fun _ ht => (inv_speed_smooth hb R d ht).contDiffWithinAt
  exact hc.congr fun _ h => (outgoing_deriv hb R d v₀ r₀ h).deriv

theorem outgoing_retarded (b R d v₀ r₀ r : ℝ) :
    retarded b R d (outgoing b R d v₀ r₀ r) r = retarded b R d v₀ r₀ :=
  add_sub_cancel_right _ _

/-- Positive multiples of the outgoing null field in the ingoing chart. -/
theorem outgoing_future_null (hb : 0 < b) (R d : ℝ) (r : ℝ) {dv dr : ℝ}
    (hv : 0 < dv) (hk : speed b R d r * dv = dr) :
    cone b R d r dv dr ∧
    -A b R d r * dv^2 + 2 * Real.sqrt (H b R d r) * dv * dr = 0 := by
  have hs : A b R d r = 2 * Real.sqrt (H b R d r) * speed b R d r := by
    unfold A speed
    linear_combination -F r * Real.sq_sqrt (H_pos hb R d r).le
  rw [← hk, cone, hs]
  refine ⟨⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hv.le, ?_⟩, ?_⟩
  · exact le_of_eq (by ring)
  · ring

/-- The parameter is the areal radius itself. Thus the ray passes through
    every radius r ≥ r₀, with radial velocity one. -/
structure Escapes (b R d v₀ r₀ : ℝ) (v : ℝ → ℝ) : Prop where
  start : v r₀ = v₀
  deriv : ∀ r, r₀ ≤ r → HasDerivAt v (speed b R d r)⁻¹ r
  future : ∀ r, r₀ ≤ r → cone b R d r (speed b R d r)⁻¹ 1
  null : ∀ r, r₀ ≤ r →
    -A b R d r * ((speed b R d r)⁻¹)^2 + 2 * Real.sqrt (H b R d r) * (speed b R d r)⁻¹ * 1 = 0
  constant : ∀ r, r₀ ≤ r → retarded b R d (v r) r = retarded b R d v₀ r₀
  endpoint : Tendsto (fun r => (retarded b R d (v r) r, r⁻¹)) atTop
    (𝓝 (retarded b R d v₀ r₀, (0:ℝ)))

theorem escape (hb : 0 < b) (R d v₀ : ℝ) (hr₀ : 9 < r₀) :
    Escapes b R d v₀ r₀ (outgoing b R d v₀ r₀) := by
  have h (r : ℝ) (hr : r₀ ≤ r) :=
    let hp := (horizon hb R d).2.2 r (hr₀.trans_le hr)
    outgoing_future_null hb R d r (inv_pos.mpr hp) (mul_inv_cancel₀ hp.ne')
  refine ⟨sub_add_cancel _ _, fun _ hr => outgoing_deriv hb R d v₀ r₀ (hr₀.trans_le hr),
    fun r hr => (h r hr).1, fun r hr => (h r hr).2, fun _ _ => outgoing_retarded .., ?_⟩
  simp only [outgoing_retarded]
  exact tendsto_const_nhds.prodMk_nhds tendsto_inv_atTop_zero

/-! ### Affine parametrization

We use the globally defined function H to invert the affine clock on the
real line. Only λ ≥ 0 (hence r ≥ r₀ > 9) is used as a physical ray. -/

variable {E : ℝ}

def affineTime (b R d r₀ E r : ℝ) : ℝ :=
  (∫ t in r₀..r, Real.sqrt (H b R d t)) / E

theorem affineTime_deriv (b R d r₀ E r : ℝ) :
    HasDerivAt (affineTime b R d r₀ E) (Real.sqrt (H b R d r) / E) r := by
  have hc := (smooth b R d).continuous.sqrt
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable r₀ r)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).div_const E

theorem affineTime_start (b R d r₀ E : ℝ) : affineTime b R d r₀ E r₀ = 0 := by
  rw [affineTime, intervalIntegral.integral_same, zero_div]

theorem affineTime_bound (hb : 0 < b) (R d r₀ : ℝ) (hE : 0 < E)
    {x y : ℝ} (hxy : x ≤ y) :
    (y - x) / E ≤ affineTime b R d r₀ E y - affineTime b R d r₀ E x := by
  rw [show (y - x) / E = (1 / E) * (y - x) by ring]
  apply mul_sub_le_image_sub_of_le_deriv _ _ hxy
  · intro t
    exact (affineTime_deriv ..).differentiableAt
  · intro t
    rw [(affineTime_deriv ..).deriv]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr (bounds hb R d t).1) hE.le

theorem affineTime_infinite (hb : 0 < b) (R d r₀ : ℝ) (hE : 0 < E) :
    Tendsto (affineTime b R d r₀ E) atTop atTop := by
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop (r₀ + a * E)] with r hr h
  have hi := affineTime_bound hb R d r₀ hE hr
  rw [affineTime_start, sub_zero] at hi
  exact le_trans ((le_div_iff₀ hE).mpr (by linarith)) hi

/-- Inverse of the physical affine clock, with a mathematical extension
    below the initial radius solely for differentiation at the start. -/
def affineRadius (hb : 0 < b) (R d r₀ : ℝ) (hE : 0 < E) : ℝ ≃o ℝ := by
  have hm : StrictMono (affineTime b R d r₀ E) := by
    intro x y hxy
    exact sub_pos.mp ((div_pos (sub_pos.mpr hxy) hE).trans_le
      (affineTime_bound hb R d r₀ hE hxy.le))
  have hl : Tendsto (affineTime b R d r₀ E) atBot atBot := by
    refine tendsto_atBot.mpr fun a => ?_
    filter_upwards [eventually_le_atBot r₀, eventually_le_atBot (r₀ + a * E)] with r hr h
    have hi := affineTime_bound hb R d r₀ hE hr
    rw [affineTime_start] at hi
    have hx : -a ≤ (r₀ - r) / E := (le_div_iff₀ hE).mpr (by linarith)
    linarith
  have hc : Continuous (affineTime b R d r₀ E) :=
    continuous_iff_continuousAt.mpr fun _ => (affineTime_deriv ..).continuousAt
  exact (hm.orderIsoOfSurjective _ (hc.surjective (affineTime_infinite hb R d r₀ hE) hl)).symm

theorem affineRadius_start (hb : 0 < b) (R d r₀ : ℝ) (hE : 0 < E) :
    affineRadius hb R d r₀ hE 0 = r₀ := by
  apply (affineRadius hb R d r₀ hE).symm.injective
  rw [OrderIso.symm_apply_apply]
  exact (affineTime_start b R d r₀ E).symm

theorem affineRadius_deriv (hb : 0 < b) (R d r₀ : ℝ) (hE : 0 < E) (s : ℝ) :
    HasDerivAt (affineRadius hb R d r₀ hE)
      (E / Real.sqrt (H b R d (affineRadius hb R d r₀ hE s))) s := by
  let x := affineRadius hb R d r₀ hE
  have hp := Real.sqrt_pos.mpr (H_pos hb R d (x s))
  rw [← inv_div]
  exact HasDerivAt.of_local_left_inverse x.continuous.continuousAt
    (affineTime_deriv b R d r₀ E (x s)) (div_pos hp hE).ne'
    (Eventually.of_forall x.symm_apply_apply)


/-- The two Euler–Lagrange equations for the radial Lagrangian
    L = -A(r) v'²/2 + √H(r) v' r'. The Killing energy is -∂L/∂v'.
    Here x denotes areal radius as a function of affine parameter s. -/
structure AffineGeodesicAt (b R d E : ℝ) (v x : ℝ → ℝ) (s : ℝ) : Prop where
  radial : HasDerivAt x (E / Real.sqrt (H b R d (x s))) s
  advanced : HasDerivAt v (2 * E / A b R d (x s)) s
  future : cone b R d (x s) (deriv v s) (deriv x s)
  null : -A b R d (x s) * (deriv v s)^2 +
    2 * Real.sqrt (H b R d (x s)) * deriv v s * deriv x s = 0
  energy : A b R d (x s) * deriv v s - Real.sqrt (H b R d (x s)) * deriv x s = E
  timeEquation : HasDerivAt (fun t => A b R d (x t) * deriv v t -
    Real.sqrt (H b R d (x t)) * deriv x t) 0 s
  radialEquation : HasDerivAt (fun t => Real.sqrt (H b R d (x t)) * deriv v t)
    (-dA b R d (x s) / 2 * (deriv v s)^2 +
      deriv (fun r => Real.sqrt (H b R d r)) (x s) * deriv v s * deriv x s) s

private theorem affine_geodesic_at (hb : 0 < b) (R d v₀ r₀ : ℝ) (hE : 0 < E)
    {x : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (E / Real.sqrt (H b R d (x t))) t)
    {s : ℝ} (hs : 9 < x s) :
    AffineGeodesicAt b R d E (outgoing b R d v₀ r₀ ∘ x) x s := by
  let v := outgoing b R d v₀ r₀ ∘ x
  have hc (t : ℝ) (ht : 9 < x t) := (outgoing_deriv hb R d v₀ r₀ ht).comp t (hx t)
  have hv (t : ℝ) (ht : 9 < x t) : HasDerivAt v (2 * E / A b R d (x t)) t := by
    have hh := H_pos hb R d (x t)
    have hp := Real.sqrt_pos.mpr hh
    have hf := F_pos ht
    apply (hc t ht).congr_deriv
    unfold speed A
    field_simp
    rw [Real.sq_sqrt hh.le]
  have he (t : ℝ) (ht : 9 < x t) :
      A b R d (x t) * deriv v t - Real.sqrt (H b R d (x t)) * deriv x t = E := by
    have ha : 0 < A b R d (x t) := mul_pos (F_pos ht) (H_pos hb R d (x t))
    have hp := Real.sqrt_pos.mpr (H_pos hb R d (x t))
    rw [(hv t ht).deriv, (hx t).deriv]
    field_simp
    ring
  have ha : 0 < A b R d (x s) := mul_pos (F_pos hs) (H_pos hb R d (x s))
  have hp := Real.sqrt_pos.mpr (H_pos hb R d (x s))
  have hpos : 0 < deriv v s := by rw [(hv s hs).deriv]; positivity
  have hk : speed b R d (x s) * deriv v s = deriv x s := by
    have hspeed := (horizon hb R d).2.2 _ hs
    rw [show deriv v s = _ from (hc s hs).deriv, (hx s).deriv, ← mul_assoc,
      mul_inv_cancel₀ hspeed.ne', one_mul]
  have hn := outgoing_future_null hb R d (x s) hpos hk
  have hnbr : ∀ᶠ t in 𝓝 s, 9 < x t := (hx s).continuousAt (Ioi_mem_nhds hs)
  refine ⟨hx s, hv s hs, hn.1, hn.2, he s hs, ?_, ?_⟩
  · exact (hasDerivAt_const s E).congr_of_eventuallyEq (hnbr.mono he)
  · have hB := ((H_deriv b R d (x s)).sqrt
      (H_pos hb R d (x s)).ne').differentiableAt.hasDerivAt
    have hV := (hasDerivAt_const s (2 * E)).div ((A_deriv b R d hs).comp s (hx s)) ha.ne'
    have hVE : deriv v =ᶠ[𝓝 s] (fun t => 2 * E) / (A b R d ∘ x) :=
      hnbr.mono fun t ht => (hv t ht).deriv
    apply ((hB.comp s (hx s)).mul (hV.congr_of_eventuallyEq hVE)).congr_deriv
    dsimp only [Function.comp_apply]
    rw [(hx s).deriv, (hv s hs).deriv]
    field_simp
    ring

/-- A ray on all nonnegative affine parameters, linked both to the initial
    radial parametrization and to its endpoint in the conformal chart. -/
structure AffineEscapes (b R d v₀ r₀ E : ℝ) (v x : ℝ → ℝ) : Prop where
  start : v 0 = v₀ ∧ x 0 = r₀
  exterior : ∀ s, 0 ≤ s → 9 < x s
  clock : ∀ s, 0 ≤ s → affineTime b R d r₀ E (x s) = s
  infinite : Tendsto (affineTime b R d r₀ E) atTop atTop
  trajectory : ∀ s, 0 ≤ s → v s = outgoing b R d v₀ r₀ (x s)
  geodesic : ∀ s, 0 ≤ s → AffineGeodesicAt b R d E v x s
  unbounded : Tendsto x atTop atTop
  endpoint : Tendsto (fun s => (retarded b R d (v s) (x s), (x s)⁻¹)) atTop
    (𝓝 (retarded b R d v₀ r₀, (0:ℝ)))

theorem affine_escape (hb : 0 < b) (R d v₀ : ℝ) (hr₀ : 9 < r₀) (hE : 0 < E) :
    ∃ v x : ℝ → ℝ, AffineEscapes b R d v₀ r₀ E v x := by
  let x := affineRadius hb R d r₀ hE
  have h0 : x 0 = r₀ := affineRadius_start hb R d r₀ hE
  have he (s : ℝ) (hs : 0 ≤ s) : 9 < x s :=
    (hr₀.trans_le (le_of_eq h0.symm)).trans_le (x.monotone hs)
  have h := escape hb R d v₀ hr₀
  refine ⟨outgoing b R d v₀ r₀ ∘ x, x, ⟨?_, h0⟩, he, fun s _ => x.symm_apply_apply s,
    affineTime_infinite hb R d r₀ hE, fun _ _ => rfl, ?_, x.tendsto_atTop,
    h.endpoint.comp x.tendsto_atTop⟩
  · rw [Function.comp_apply, h0, h.start]
  · exact fun s hs => affine_geodesic_at hb R d v₀ r₀ hE
      (affineRadius_deriv hb R d r₀ hE) (he s hs)

end Peng.Shell

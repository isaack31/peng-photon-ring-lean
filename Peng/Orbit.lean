import Peng.Connection

/-! Equatorial circles in the exterior chart, with unwrapped azimuth.
    The coordinate time is the proposed affine parameter. -/
noncomputable section
namespace Peng.Chart

open Ix

def velocity (c : ℝ → Point) (i : Ix) (s : ℝ) : ℝ :=
  deriv (fun u => coord (c u) i) s

def normSq (g : Tensor) (c : ℝ → Point) (s : ℝ) : ℝ :=
  sum4 fun i => sum4 fun j => g i j (c s) * velocity c i s * velocity c j s

def geodesicLHS (Γ : Connection) (c : ℝ → Point) (k : Ix) (s : ℝ) : ℝ :=
  deriv (velocity c k) s +
    sum4 fun i => sum4 fun j => Γ k i j (c s) * velocity c i s * velocity c j s

/-- A twice differentiable curve in the regular exterior chart with positive
    time derivative, null tangent and vanishing covariant acceleration. -/
def futureNullGeodesic (b R d : ℝ) (c : ℝ → Point) : Prop :=
  ∀ s, 9 < (c s).r ∧ Real.sin (c s).th ≠ 0 ∧
    (∀ i, DifferentiableAt ℝ (fun u => coord (c u) i) s ∧
      DifferentiableAt ℝ (velocity c i) s) ∧
    0 < velocity c t s ∧ normSq (metric b R d) c s = 0 ∧
    ∀ k, geodesicLHS (christoffel (metric b R d) (inverse b R d)) c k s = 0

def circle (radius ω φ₀ s : ℝ) : Point :=
  ⟨s, radius, Real.pi / 2, φ₀ + ω * s⟩

def circleVelocity (ω : ℝ) : Ix → ℝ
  | t => 1
  | ph => ω
  | _ => 0

variable {b R d radius ω φ₀ s : ℝ}

theorem circle_deriv (i : Ix) :
    HasDerivAt (fun u => coord (circle radius ω φ₀ u) i) (circleVelocity ω i) s := by
  cases i with
  | t => exact hasDerivAt_id' s
  | r => exact hasDerivAt_const s radius
  | th => exact hasDerivAt_const s (Real.pi / 2)
  | ph =>
    simpa [circle, coord, circleVelocity] using ((hasDerivAt_id' s).const_mul ω).const_add φ₀

theorem velocity_circle (i : Ix) :
    velocity (circle radius ω φ₀) i s = circleVelocity ω i :=
  (circle_deriv i).deriv

theorem circle_second (i : Ix) :
    HasDerivAt (velocity (circle radius ω φ₀) i) 0 s := by
  have h : velocity (circle radius ω φ₀) i = fun _ => circleVelocity ω i :=
    funext fun _ => velocity_circle i
  rw [h]
  exact hasDerivAt_const _ _

theorem normSq_circle :
    normSq (metric b R d) (circle radius ω φ₀) s =
      -Shell.A b R d radius + radius ^ 2 * ω ^ 2 := by
  simp only [normSq, velocity_circle]
  simp [sum4, metric, diag, circle, circleVelocity]
  ring

theorem geodesicLHS_circle (hb : 0 < b) (hr : 9 < radius) (k : Ix) :
    geodesicLHS (christoffel (metric b R d) (inverse b R d)) (circle radius ω φ₀) k s =
      if k = r then F radius / 2 * (Shell.dA b R d radius - 2 * radius * ω ^ 2) else 0 := by
  have hp : 9 < (circle radius ω φ₀ s).r := hr
  have hs : Real.sin (circle radius ω φ₀ s).th ≠ 0 := by simp [circle]
  simp only [geodesicLHS, (circle_second k).deriv, velocity_circle, christoffel_eq hb hp hs]
  cases k <;> simp [sum4, symbols, circle, circleVelocity]
  ring

/-- All four geodesic equations and nullity reduce to these two identities. -/
theorem circle_iff (hb : 0 < b) (hr : 9 < radius) :
    futureNullGeodesic b R d (circle radius ω φ₀) ↔
      -Shell.A b R d radius + radius ^ 2 * ω ^ 2 = 0 ∧
      Shell.dA b R d radius = 2 * radius * ω ^ 2 := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, hn, hg⟩ := h 0
    rw [normSq_circle] at hn
    specialize hg r
    rw [geodesicLHS_circle hb hr, if_pos rfl] at hg
    have hp : 0 < F radius / 2 := half_pos (F_pos hr)
    exact ⟨hn, sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hp.ne')⟩
  · rintro ⟨hn, hg⟩ s
    refine ⟨hr, by simp [circle], fun i => ⟨(circle_deriv i).differentiableAt,
      (circle_second i).differentiableAt⟩, ?_, ?_, ?_⟩
    · simp [velocity_circle, circleVelocity]
    · rwa [normSq_circle]
    · intro k
      simp [geodesicLHS_circle hb hr, hg]

/-- Every exterior equatorial circle in this family has the specified
    radius and angular speed if and only if it is a future null geodesic. -/
theorem circle_unique (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < radius) :
    futureNullGeodesic b R d (circle radius ω φ₀) ↔
      radius = 15 ∧ ω ^ 2 = Shell.V b R d 15 := by
  rw [circle_iff hb hr]
  constructor
  · rintro ⟨hn, hg⟩
    have hp : 0 < radius := by linarith
    have hz : (fun x : ℝ => x ^ 2) radius ≠ 0 := by dsimp; positivity
    have ha : Shell.A b R d radius = radius ^ 2 * ω ^ 2 := by linarith
    have hv : deriv (Shell.V b R d) radius = 0 := by
      unfold Shell.V
      rw [((Shell.A_deriv b R d hr).fun_div ((hasDerivAt_id' radius).fun_pow 2) hz).deriv]
      rw [hg, ha, div_eq_zero_iff]
      left
      norm_num
      ring
    obtain ⟨hlt, _, hgt⟩ := Shell.derivative_sign hb hR hd hr
    have he : radius = 15 := by
      rcases lt_trichotomy radius 15 with h|h|h
      · exact False.elim ((hlt h).ne' hv)
      · exact h
      · exact False.elim ((hgt h).ne hv)
    subst radius
    exact ⟨rfl, (eq_div_iff hz).mpr (by rw [ha, mul_comm])⟩
  · rintro ⟨rfl, hω⟩
    obtain ⟨_, hn, hg⟩ := Shell.geodesic hb hR hd
    rw [Real.sq_sqrt (Shell.V_pos hb R d hr).le] at hn hg
    rw [hω]
    exact ⟨hn, hg⟩

/-- The prograde null geodesic at 15 advances by exactly 2π in the
    normalized period. The azimuth here is a real lift of the angle. -/
theorem orbit_at_ring (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (φ₀ : ℝ) :
    let ω := Real.sqrt (Shell.V b R d 15)
    0 < ω ∧ futureNullGeodesic b R d (circle 15 ω φ₀) ∧
      ∀ s, (circle 15 ω φ₀ (s + Shell.period b R d 15)).ph =
        (circle 15 ω φ₀ s).ph + 2 * Real.pi := by
  have hr : (9 : ℝ) < 15 := by norm_num
  have hv := Shell.V_pos hb R d hr
  have hw := Real.sqrt_pos.mpr hv
  refine ⟨hw, (circle_unique hb hR hd hr).mpr ⟨rfl, Real.sq_sqrt hv.le⟩, ?_⟩
  intro s
  simp only [circle, Shell.period]
  field_simp
  ring

end Peng.Chart

import Peng.Global
import Peng.Observers
import Peng.Orbit

/-! Compatibility of the exterior and global descriptions, including
    derivatives of spherical coordinates into the ambient unit sphere. -/
noncomputable section
namespace Peng.Chart

open Ix

def polar (θ φ : ℝ) : Shell.Sky :=
  ⟨(Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ), by
    dsimp
    linear_combination Real.sin θ^2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ⟩

theorem polar_periodic (θ φ : ℝ) : polar θ (φ + 2 * Real.pi) = polar θ φ := by
  simp [polar]

theorem angular_polar {θ φ : ℝ → ℝ} {a Dθ Dφ : ℝ}
    (hθ : HasDerivAt θ Dθ a) (hφ : HasDerivAt φ Dφ a) :
    Shell.angular (fun s => polar (θ s) (φ s)) a =
      Dθ ^ 2 + Real.sin (θ a)^2 * Dφ ^ 2 := by
  unfold Shell.angular polar
  dsimp only
  rw [(hθ.sin.fun_mul hφ.cos).deriv, (hθ.sin.fun_mul hφ.sin).deriv, hθ.cos.deriv]
  linear_combination
    ((Real.cos (θ a) * Dθ)^2 + (Real.sin (θ a) * Dφ)^2) *
      Real.sin_sq_add_cos_sq (φ a) + Dθ^2 * Real.sin_sq_add_cos_sq (θ a)

def staticLift (b R d : ℝ) (v x θ φ : ℝ → ℝ) (a : ℝ) : Point :=
  ⟨Shell.staticTime b R d (v a) (x a), x a, θ a, φ a⟩

/-- The pullback uses actual coordinate derivatives along an arbitrary
    differentiable curve in the overlap of the two regular charts. -/
theorem metric_overlap {b a dv dr Dθ Dφ : ℝ} {v x θ φ : ℝ → ℝ}
    (hb : 0 < b) (R d : ℝ) (hv : HasDerivAt v dv a) (hx : HasDerivAt x dr a)
    (hθ : HasDerivAt θ Dθ a) (hφ : HasDerivAt φ Dφ a) (hr : 9 < x a) :
    normSq (metric b R d) (staticLift b R d v x θ φ) a =
      Shell.ingoing b R d (x a) dv dr (Shell.angular (fun s => polar (θ s) (φ s)) a) := by
  let c := staticLift b R d v x θ φ
  have ht := (Shell.transition_deriv hb R d hx hv hr).1
  change pair (metric b R d) (c a) (fun i => velocity c i a) (fun i => velocity c i a) = _
  rw [pair_formula, angular_polar hθ hφ, ← Shell.static_ingoing hb R d hr]
  simp only [c, velocity, staticLift, coord, ht.deriv, hx.deriv, hθ.deriv, hφ.deriv, div_eq_mul_inv]
  ring

/-- The azimuthal lift of the null orbit returns to the same point on the
    sphere. The time coordinate advances by the period. -/
theorem one_turn {b R d : ℝ} (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (φ₀ : ℝ) :
    let c := circle 15 (Real.sqrt (Shell.V b R d 15)) φ₀
    futureNullGeodesic b R d c ∧ ∀ s,
      (c (s + Shell.period b R d 15)).t = (c s).t + Shell.period b R d 15 ∧
      polar (c (s + Shell.period b R d 15)).th (c (s + Shell.period b R d 15)).ph =
      polar (c s).th (c s).ph := by
  obtain ⟨_,hg,hφ⟩ := orbit_at_ring hb hR hd φ₀
  refine ⟨hg, fun s => ⟨rfl, ?_⟩⟩
  rw [hφ, polar_periodic]
  rfl

end Peng.Chart

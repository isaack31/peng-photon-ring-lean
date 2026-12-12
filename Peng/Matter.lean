import Peng.Jets

/-! Spherical reduction, signature (-+++), G = 8π T.
    The input formulas are the diagonal mixed Ricci tensor of
    -a dt² + dr²/f + r² dΩ². See the accompanying independent derivation
    from the Christoffel symbols. All stress components below include 8π. -/
noncomputable section
namespace Peng

structure Stress where
  rho : ℝ
  radial : ℝ
  angular : ℝ

def einstein (r f df a da dda : ℝ) : Stress :=
  let c := -f*dda/(2*a) - df*da/(4*a) + f*da^2/(4*a^2)
  let rt := c - f*da/(r*a)
  let rr := c - df/r
  let rs := (1-f)/r^2 - df/(2*r) - f*da/(2*r*a)
  let half := (rt + rr + 2*rs)/2
  ⟨half - rt, rr - half, rs - half⟩

def matter (b r : ℝ) : Stress :=
  einstein r (F r) (dF r) (A b r) (dA b r) (deriv (dA b) r)

namespace Stress

def energy (s : Stress) (t x y z : ℝ) : ℝ :=
  s.rho*t^2 + s.radial*x^2 + s.angular*(y^2+z^2)

def usualConditions (s : Stress) : Prop :=
  0 ≤ s.rho ∧ 0 ≤ s.rho + s.radial ∧ 0 ≤ s.rho + s.angular ∧
  0 ≤ s.rho + s.radial + 2*s.angular ∧
  |s.radial| ≤ s.rho ∧ |s.angular| ≤ s.rho

end Stress

variable {b r : ℝ}

/-- Cancellation of the lapse terms in the density. -/
theorem density_reduction (f df a da dda : ℝ) (hr : 0 < r) (ha : 0 < a) :
    (einstein r f df a da dda).rho = (1 - f - r*df)/r^2 := by
  simp only [einstein]
  field_simp
  ring

/-- The density of the common radial metric is independent of the lapse. -/
theorem density_of_F {a : ℝ} (da dda : ℝ) (hr : 9 < r) (ha : 0 < a) :
    (einstein r (F r) (dF r) a da dda).rho = 45/r^4 := by
  have hp : 0 < r := by linarith
  rw [density_reduction _ _ _ _ _ hp ha]
  unfold F dF
  field_simp
  ring

/-- For A = F h only the first derivative of h enters the radial null sum. -/
theorem radial_sum_of_product {h : ℝ} (dh dda : ℝ) (hr : 9 < r) (hh : 0 < h) :
    let s := einstein r (F r) (dF r) (F r * h) (dF r * h + F r * dh) dda
    s.rho + s.radial = F r * dh / (r * h) := by
  have hp : 0 < r := by linarith
  have hf := F_pos hr
  simp only [einstein]
  field_simp
  ring

theorem density (hb : 0 < b) (hr : 9 < r) :
    (matter b r).rho = 45/r^4 :=
  density_of_F _ _ hr (mul_pos (F_pos hr) (H_pos hb r))

theorem radial_sum (hb : 0 < b) (hr : 9 < r) :
    (matter b r).rho + (matter b r).radial = F r * dH b r / (r * H b r) :=
  radial_sum_of_product _ _ hr (H_pos hb r)

theorem outside_nec_fails (hb : 0 < b) (hr : 15 < r) :
    (matter b r).rho + (matter b r).radial < 0 := by
  have he : 9 < r := by linarith
  rw [radial_sum hb he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (F_pos he) (dH_negative hb hr))
    (mul_pos (by linarith) (H_pos hb r))

/-- A positive, constant time rescaling leaves the Maxwell stress unchanged.
    Only the value and the first two derivatives at the chosen point enter. -/
theorem maxwell_of_flat {h : ℝ} (hr : 9 < r) (hh : 0 < h) :
    einstein r (F r) (dF r) (F r * h) (dF r * h) ((270 - 28*r)/r^4 * h) =
      ⟨45/r^4, -(45/r^4), 45/r^4⟩ := by
  have hp : 0 < r := by linarith
  have h9 : 0 < r-9 := by linarith
  have h5 : 0 < r-5 := by linarith
  simp only [einstein, Stress.mk.injEq, F, dF]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem ring_matter (hb : 0 < b) :
    matter b 15 = ⟨1/1125, -1/1125, 1/1125⟩ := by
  unfold matter
  rw [(dA_ring b).deriv]
  have h := maxwell_of_flat (show (9:ℝ) < 15 by norm_num) (H_pos hb 15)
  norm_num [A, dA, H, dH] at h ⊢
  exact h

theorem ring_conditions (hb : 0 < b) : (matter b 15).usualConditions := by
  rw [ring_matter hb]
  norm_num [Stress.usualConditions, abs_of_nonneg]

/-- Timelike observers in any orthonormal direction at the ring.
    No choice of a preferred comoving frame is needed. -/
theorem every_observer (hb : 0 < b) (t x y z : ℝ)
    (hu : -t^2 + x^2 + y^2 + z^2 = -1) :
    0 < (matter b 15).energy t x y z := by
  rw [ring_matter hb]
  simp only [Stress.energy]
  nlinarith [sq_nonneg y, sq_nonneg z]

end Peng

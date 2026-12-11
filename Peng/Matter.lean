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

theorem density (hb : 0 < b) (hr : 9 < r) :
    (matter b r).rho = 45/r^4 := by
  have hp : 0 < r := by linarith
  have ha : 0 < A b r := mul_pos (F_pos hr) (H_pos hb r)
  unfold matter
  rw [density_reduction _ _ _ _ _ hp ha]
  unfold F dF
  field_simp
  ring

theorem radial_sum (hb : 0 < b) (hr : 9 < r) :
    (matter b r).rho + (matter b r).radial = F r * dH b r / (r * H b r) := by
  have hp : 0 < r := by linarith
  have hf := F_pos hr
  have hh := H_pos hb r
  simp only [matter, einstein, A, dA]
  field_simp
  ring

theorem outside_nec_fails (hb : 0 < b) (hr : 15 < r) :
    (matter b r).rho + (matter b r).radial < 0 := by
  have he : 9 < r := by linarith
  rw [radial_sum hb he]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (F_pos he) (dH_negative hb hr))
    (mul_pos (by linarith) (H_pos hb r))

theorem ring_matter (hb : 0 < b) :
    matter b 15 = ⟨1/1125, -1/1125, 1/1125⟩ := by
  unfold matter
  rw [(dA_ring b).deriv]
  norm_num [einstein, A, dA, H, F, dF, dH]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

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

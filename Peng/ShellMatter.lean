import Peng.ShellProfile
import Peng.Matter

/-! The Ricci reduction of Peng.Matter, now evaluated on the smooth shell.
    All stress components include 8π. No surface stress is inserted. -/
noncomputable section
namespace Peng.Shell

open ContDiff

def A (b R d r : ℝ) : ℝ := F r * H b R d r
def dA (b R d r : ℝ) : ℝ :=
  dF r * H b R d r + F r * deriv (H b R d) r
def matter (b R d r : ℝ) : Stress :=
  einstein r (F r) (dF r) (A b R d r) (dA b R d r) (deriv (dA b R d) r)

variable {b R d r : ℝ}

theorem H_deriv (b R d r : ℝ) : HasDerivAt (H b R d) (deriv (H b R d) r) r :=
  ((contDiff_infty_iff_deriv.mp (smooth b R d)).1 r).hasDerivAt

theorem A_deriv (b R d : ℝ) (hr : 9 < r) : HasDerivAt (A b R d) (dA b R d r) r :=
  (F_deriv hr).mul (H_deriv b R d r)

theorem second (b R d : ℝ) (hr : 9 < r) :
    HasDerivAt (dA b R d)
      ((270-28*r)/r^4 * H b R d r + 2*dF r*deriv (H b R d) r +
        F r * deriv (deriv (H b R d)) r) r := by
  have hp : 0 < r := by linarith
  have i := hasDerivAt_id' r
  have f₂ : HasDerivAt dF ((270 - 28*r)/r^4) r := by
    have hz : (fun y : ℝ => y^3) r ≠ 0 := by dsimp; positivity
    apply (((i.const_mul 14).sub_const 90).div (i.pow 3) hz).congr_deriv
    norm_num
    field_simp
    ring
  have h₂ := ((contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (smooth b R d)).2).1 r).hasDerivAt
  apply ((f₂.mul (H_deriv b R d r)).add ((F_deriv hr).mul h₂)).congr_deriv
  ring

theorem density (hb : 0 < b) (R d : ℝ) (hr : 9 < r) :
    (matter b R d r).rho = 45/r^4 := by
  have hp : 0 < r := by linarith
  have ha : 0 < A b R d r := mul_pos (F_pos hr) (H_pos hb R d r)
  unfold matter
  rw [density_reduction _ _ _ _ _ hp ha]
  unfold F dF
  field_simp
  ring

theorem radial_sum (hb : 0 < b) (R d : ℝ) (hr : 9 < r) :
    (matter b R d r).rho + (matter b R d r).radial =
      F r * deriv (H b R d) r / (r * H b R d r) := by
  have hp : 0 < r := by linarith
  have hf := F_pos hr
  have hh := H_pos hb R d r
  simp only [matter, einstein, A, dA]
  field_simp
  ring

theorem inside_shell (hb : 0 < b) (hR : 15 < R) (hd : 0 < d)
    (hi : R < r ∧ r < R + d) :
    (matter b R d r).rho + (matter b R d r).radial < 0 := by
  have hr : 9 < r := by linarith [hi.1]
  rw [radial_sum hb R d hr]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (F_pos hr) (falling hb hd hi))
    (mul_pos (by linarith) (H_pos hb R d r))

/-- The static frame stress is exactly the Maxwell stress, including both joins. -/
theorem off_shell (hb : 0 < b) (hd : 0 < d) (hr : 9 < r) (ho : r ≤ R ∨ R + d ≤ r) :
    matter b R d r = ⟨45/r^4, -(45/r^4), 45/r^4⟩ := by
  have hp : 0 < r := by linarith
  have hh := H_pos hb R d r
  have hf := F_pos hr
  obtain ⟨h₁, h₂⟩ := flat b hd ho
  unfold matter
  rw [(second b R d hr).deriv]
  simp only [A, dA, h₁, h₂, mul_zero, add_zero, einstein, Stress.mk.injEq]
  have h9 : 0 < r-9 := by linarith
  have h5 : 0 < r-5 := by linarith
  unfold F dF
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem conditions_iff (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hr : 9 < r) :
    (matter b R d r).usualConditions ↔ r ≤ R ∨ R + d ≤ r := by
  constructor
  · intro hc
    by_contra! h
    exact (not_lt.mpr hc.2.1) (inside_shell hb hR hd h)
  · intro ho
    have hq : 0 ≤ 45/r^4 := by positivity
    rw [off_shell hb hd hr ho]
    simp only [Stress.usualConditions, abs_neg, abs_of_nonneg hq]
    exact ⟨hq, by linarith, by linarith, by linarith, le_rfl, le_rfl⟩

theorem observers (hb : 0 < b) (hd : 0 < d) (hr : 9 < r) (ho : r ≤ R ∨ R + d ≤ r)
    (t x y z : ℝ) (hu : -t^2 + x^2 + y^2 + z^2 = -1) :
    0 < (matter b R d r).energy t x y z := by
  have hp : 0 < r := by linarith
  rw [off_shell hb hd hr ho]
  have hq : 0 < t^2 - x^2 + (y^2+z^2) := by nlinarith [sq_nonneg y, sq_nonneg z]
  simp only [Stress.energy]
  convert mul_pos (show 0 < 45/r^4 by positivity) hq using 1
  ring

end Peng.Shell

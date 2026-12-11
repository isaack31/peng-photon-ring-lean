import Peng.Causal
import Peng.Escape

/-! Regularity of the radial charts and the conformal null end.
    q is the squared speed on the unit round sphere (without r²).
    All norm identities are polynomial identities in the angular term. -/
noncomputable section
namespace Peng.Shell

open Filter Topology Set ContDiff

def ingoing (b R d r dv dr q : ℝ) : ℝ :=
  radialPair b R d r dv dr dv dr + r^2*q

def staticTime (b R d v r : ℝ) := v - delay b R d r / 2

def compactCoeff (x : ℝ) := -x^2 * fInf x

/-- Bilinear form of the conformal radial block, including x = 0. -/
def compactPair (x du dx eu ex : ℝ) : ℝ :=
  compactCoeff x * du * eu + du * ex + dx * eu

variable {b R d r : ℝ}

theorem incoming_regular (hb : 0 < b) (R d r : ℝ) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (fun x => -A b R d x) r ∧
    ContDiffAt ℝ ∞ (fun x => Real.sqrt (H b R d x)) r ∧
    -A b R d r * 0 - (Real.sqrt (H b R d r))^2 = -H b R d r ∧
    -H b R d r < 0 := by
  have hp := H_pos hb R d r
  exact ⟨(regular b R d hr).2.neg, (smooth b R d).contDiffAt.sqrt hp.ne',
    by rw [Real.sq_sqrt hp.le]; ring, by linarith⟩

/-- Differential of the exterior transition from v to static t. -/
theorem transition_deriv {v x : ℝ → ℝ} {a dv dr : ℝ}
    (hb : 0 < b) (R d : ℝ) (hx : HasDerivAt x dr a) (hv : HasDerivAt v dv a)
    (hr : 9 < x a) :
    HasDerivAt (fun s => staticTime b R d (v s) (x s))
      (dv - (speed b R d (x a))⁻¹ * dr / 2) a ∧
    HasDerivAt (fun s => retarded b R d (v s) (x s))
      (dv - (speed b R d (x a))⁻¹ * dr) a ∧
    HasDerivAt (fun s => (x s)⁻¹) (-dr / (x a)^2) a := by
  have h := (delay_deriv hb R d hr).comp a hx
  exact ⟨hv.sub (h.div_const 2), hv.sub h, hx.fun_inv (by linarith)⟩

theorem static_ingoing (hb : 0 < b) (R d : ℝ) (hr : 9 < r) (dv dr q : ℝ) :
    -A b R d r * (dv - (speed b R d r)⁻¹ * dr / 2)^2 + dr^2 / F r + r^2*q =
      ingoing b R d r dv dr q := by
  have hf := F_pos hr
  have hh := H_pos hb R d r
  have hp := Real.sqrt_pos.mpr hh
  unfold ingoing radialPair A speed
  field_simp
  ring_nf
  simp only [show Real.sqrt (H b R d r) ^ 3 = H b R d r * Real.sqrt (H b R d r) by
    rw [pow_succ, Real.sq_sqrt hh.le], Real.sq_sqrt hh.le]
  ring

/-- At every point beyond the shell, this is the pullback of the
    conformally rescaled ingoing metric under (v,r) ↦ (u,1/r). -/
theorem conformal_pullback (b : ℝ) (hd : 0 < d) (hr : 9 < r) (ho : R+d ≤ r)
    (dv dr q : ℝ) :
    let du := dv - (speed b R d r)⁻¹ * dr
    let dx := -dr / r^2
    (r⁻¹)^2 * ingoing b R d r dv dr q = compactPair r⁻¹ du dx du dx + q := by
  have hp : 0 < r := by linarith
  have hf := F_pos hr
  dsimp only [ingoing, radialPair, A, speed, compactPair, compactCoeff]
  rw [outer b hd ho, Real.sqrt_one, (inv_coords b r hp).1]
  field_simp
  ring

theorem compact_smooth : ContDiff ℝ ∞ compactCoeff := by
  unfold compactCoeff fInf
  fun_prop

theorem compact_slope : HasDerivAt compactCoeff 0 0 := by
  have hi := hasDerivAt_id' (0 : ℝ)
  have he := ((hi.pow 2).neg).mul (((hi.const_mul 9).const_sub 1).mul
    ((hi.const_mul 5).const_sub 1))
  apply he.congr_deriv
  norm_num

/-- The determinant is -1. At x=0, grad x is the nonzero vector ∂u:
    pairing with it evaluates dx, and it is both tangent and null. -/
theorem null_end :
    (∀ x, compactPair x 1 0 1 0 * compactPair x 0 1 0 1 -
      compactPair x 1 0 0 1 * compactPair x 0 1 1 0 = -1) ∧
    (∀ du dx, compactPair 0 1 0 du dx = dx) ∧
    compactPair 0 1 0 1 0 = 0 ∧ HasDerivAt (fun x : ℝ => x) 1 0 := by
  refine ⟨fun x => ?_, fun du dx => ?_, ?_, hasDerivAt_id' _⟩ <;>
    simp [compactPair, compactCoeff]

/-- Every point of the chosen null end is approached from the physical
    region by fixing u and taking x ↓ 0. -/
theorem end_limit (b R d u : ℝ) :
    Tendsto (fun x : ℝ => (retarded b R d (u + delay b R d x⁻¹) x⁻¹, (x⁻¹)⁻¹))
      (𝓝[>] 0) (𝓝 (u, (0:ℝ))) ∧
    (∀ᶠ x in 𝓝[>] (0:ℝ), 9 < x⁻¹ ∧ R+d < x⁻¹) := by
  constructor
  · simp only [retarded, add_sub_cancel_right, inv_inv]
    exact tendsto_const_nhds.prodMk_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))
  · exact tendsto_inv_nhdsGT_zero.eventually
      ((eventually_gt_atTop 9).and (eventually_gt_atTop (R+d)))

end Peng.Shell

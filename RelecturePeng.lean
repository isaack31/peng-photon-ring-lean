import Peng
import Lean.Util.CollectAxioms

/- Supplementary, independent checks for commit 3a80f8eb.
   The original definitions are imported, not duplicated. As in Peng.Matter,
   the stress components below include the factor 8π. -/
noncomputable section
namespace PengReview

open Peng Set Filter Topology

theorem second_A (b r : ℝ) (hr : 9 < r) :
    deriv (dA b) r = (270 - 28*r)/r^4 * H b r + 2*dF r*dH b r +
      F r * (4*b*(r-15)^2*(5*(r-15)^4-3)/(1+(r-15)^4)^3) := by
  have hp : 0 < r := by linarith
  have i := hasDerivAt_id' r
  have x := i.sub_const 15
  have f₂ : HasDerivAt dF ((270 - 28*r)/r^4) r := by
    have hz : (fun y : ℝ => y^3) r ≠ 0 := by dsimp; positivity
    apply (((i.const_mul 14).sub_const 90).div (i.pow 3) hz).congr_deriv
    norm_num
    field_simp
    ring
  have h₂ : HasDerivAt (dH b) (4*b*(r-15)^2*(5*(r-15)^4-3)/(1+(r-15)^4)^3) r := by
    have hz : ((1:ℝ)+(r-15)^4)^2 ≠ 0 := by positivity
    apply (((x.pow 3).const_mul (-4*b)).div (((x.pow 4).const_add 1).pow 2) hz).congr_deriv
    norm_num
    field_simp
    ring
  apply HasDerivAt.deriv
  apply ((f₂.mul (H_deriv b r)).add ((F_deriv hr).mul h₂)).congr_deriv
  ring

/-- At r = 14.5, between the horizon and the orbit, a tangential null
    direction violates NEC for *every* member that violates Peng's bound. -/
theorem inside_nec {b : ℝ} (hb : 11/4 < b) :
    (matter b (29/2)).rho + (matter b (29/2)).angular < 0 := by
  have hp : 0 < b := by linarith
  have h : (matter b (29/2)).rho + (matter b (29/2)).angular =
      -32*(474898816*b^2 + 477138048*b - 3758445)/(204404209*(16*b+17)^2) := by
    unfold matter
    rw [second_A b _ (by norm_num)]
    norm_num [einstein, A, F, H, dA, dF, dH]
    field_simp
    ring
  rw [h]
  have hnum : 0 < 474898816*b^2 + 477138048*b - 3758445 := by
    nlinarith [sq_nonneg b]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hnum) (by positivity)

theorem simultaneous {b : ℝ} (hp : 0 < b) (h : ratio b < 1) :
    (matter b 15).usualConditions ∧
    (matter b (29/2)).rho + (matter b (29/2)).angular < 0 ∧
    (∀ r : ℝ, 15 < r → (matter b r).rho + (matter b r).radial < 0) :=
  ⟨ring_conditions hp, inside_nec ((violation_iff hp).mp h), fun _ hr => outside_nec_fails hp hr⟩

/-- Ingoing metric, with angular squared norm q and time orientation
    fixed by the timelike vector N + K = (1, speed b r - 1, 0, 0). -/
def futureCausal (b r dv dr q : ℝ) : Prop :=
  0 ≤ q ∧
  -A b r * dv^2 + 2 * Real.sqrt (H b r) * dv * dr + q ≤ 0 ∧
  -A b r * dv + Real.sqrt (H b r) * (dr + (speed b r - 1) * dv) ≤ 0

theorem cone {b r dv dr q : ℝ} (hb : 0 < b) (h : futureCausal b r dv dr q) :
    0 ≤ dv ∧ dr ≤ speed b r * dv := by
  let m := Real.sqrt (H b r)
  have hm : 0 < m := Real.sqrt_pos.mpr (H_pos hb r)
  have ha : A b r = 2 * m * speed b r := by
    change F r * H b r = 2 * m * (F r * m / 2)
    have hsq : m^2 = H b r := Real.sq_sqrt (H_pos hb r).le
    rw [← hsq]
    ring
  obtain ⟨hq, hn, hf⟩ := h
  rw [ha] at hn hf
  let p := dr - speed b r * dv
  have hprod : dv * p ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hm
    change - (2*m*speed b r)*dv^2 + 2*m*dv*dr + q ≤ 0 at hn
    unfold p
    linarith only [hn, hq]
  have hle : p ≤ dv := by
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_right _ hm
    change - (2*m*speed b r)*dv + m*(dr + (speed b r - 1)*dv) ≤ 0 at hf
    unfold p
    linarith only [hf]
  constructor
  · by_contra! hneg
    exact (not_lt.mpr hprod) (mul_pos_of_neg_of_neg hneg (lt_of_le_of_lt hle hneg))
  · by_contra! hbad
    have ht : 0 < p := sub_pos.mpr hbad
    exact (not_lt.mpr hprod) (mul_pos (lt_of_lt_of_le ht hle) ht)

theorem no_exit_from_metric {b t₀ t₁ : ℝ} (hb : 0 < b) (ht : t₀ ≤ t₁)
    (R v dR dv q : ℝ → ℝ) (hR : Continuous R) (hv : Continuous v)
    (hc : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R (dR t) t ∧ HasDerivAt v (dv t) t ∧
        futureCausal b (R t) (dv t) (dR t) (q t))
    (hstart : R t₀ ≤ 9) : R t₁ ≤ 9 := by
  apply no_exit hb ht R v dR dv hR hv _ hstart
  intro t hh
  obtain ⟨hr, hv', h⟩ := hc t hh
  exact ⟨hr, hv', cone hb h⟩

/-- A sufficient repair for static spherical metrics: H → 1 at infinity,
    positive F and H, nonnegative Misner-Sharp mass at the ring R
    (F(R) ≤ 1) and radial NEC throughout (R,∞). The last hypothesis uses
    the reduced expression for 8π(ρ+p_r). This is not a rotating theorem. -/
theorem exterior_condition_suffices {R : ℝ} {f h dh : ℝ → ℝ}
    (hR : 0 < R) (hf : ∀ r ∈ Ici R, 0 < f r) (hh : ∀ r ∈ Ici R, 0 < h r)
    (hmass : f R ≤ 1) (hlim : Tendsto h atTop (𝓝 1))
    (hc : ContinuousOn h (Ici R))
    (hd : ∀ r ∈ Ioi R, HasDerivAt h (dh r) r)
    (hne : ∀ r ∈ Ioi R, 0 ≤ f r * dh r / (r * h r)) :
    1 ≤ 1 / Real.sqrt (f R * h R) := by
  have mono : MonotoneOn h (Ici R) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := dh) (convex_Ici R) hc
    · rw [interior_Ici]
      exact fun r hr => (hd r hr).hasDerivWithinAt
    · rw [interior_Ici]
      intro r hr
      have hrr : R < r := hr
      have hi : r ∈ Ici R := hrr.le
      by_contra! hdneg
      exact (not_lt.mpr (hne r hr)) (div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (hf r hi) hdneg)
        (mul_pos (hR.trans hrr) (hh r hi)))
  have ht : h R ≤ 1 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop R] with r hr
    exact mono (le_refl R) hr hr
  have hp := mul_pos (hf R (le_refl R)) (hh R (le_refl R))
  apply (one_le_div (Real.sqrt_pos.mpr hp)).mpr
  rw [Real.sqrt_le_iff, one_pow]
  exact ⟨zero_le_one, (mul_le_of_le_one_left (hh R (le_refl R)).le hmass).trans ht⟩

end PengReview

#print axioms PengReview.simultaneous
#print axioms PengReview.no_exit_from_metric
#print axioms PengReview.exterior_condition_suffices

open Lean in
run_cmd do
  for name in [``PengReview.simultaneous, ``PengReview.no_exit_from_metric,
      ``PengReview.exterior_condition_suffices] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"

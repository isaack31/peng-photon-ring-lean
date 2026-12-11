import Peng.Metric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp

/-! A no-escape lemma for differentiable curves satisfying the future-cone
    inequalities in ingoing coordinates. The causal interpretation and
    extension to locally Lipschitz curves are given in the note. -/
noncomputable section
namespace Peng

open Set

def speed (b r : ℝ) : ℝ := F r * Real.sqrt (H b r) / 2

/-- This comparison only needs an upper bound on the positive lapse factor. -/
theorem speed_bound_of_le {b h r : ℝ} (hb : 0 < b) (hh0 : 0 < h) (hle : h ≤ 1+b)
    (hr : 9 < r) : F r * Real.sqrt h / 2 ≤ (1+b) * (r-9) := by
  have hp : 0 < r := by linarith
  have hf : F r ≤ r - 9 := by
    unfold F
    apply (div_le_iff₀ (by positivity)).mpr
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (r-1)]) (by linarith)
  have hh : Real.sqrt h ≤ 1+b :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hmul := mul_le_mul hf hh (Real.sqrt_nonneg _) (by linarith)
  have h0 := mul_pos (F_pos hr) (Real.sqrt_pos.mpr hh0)
  nlinarith

theorem speed_bound {b r : ℝ} (hb : 0 < b) (hr : 9 < r) :
    speed b r ≤ (1+b) * (r-9) :=
  speed_bound_of_le hb (H_pos hb r) (H_max hb r) hr

theorem horizon_regular (b : ℝ) (hb : 0 < b) :
    speed b 9 = 0 ∧ -(H b 9) < 0 ∧ ∀ r : ℝ, 9 < r → 0 < speed b r := by
  refine ⟨by norm_num [speed, F], neg_neg_of_pos (H_pos hb 9), ?_⟩
  intro r hr
  exact div_pos (mul_pos (F_pos hr) (Real.sqrt_pos.mpr (H_pos hb r))) (by norm_num)

/-- A finite parameter interval, with no division by the advanced-time
    derivative. This also covers ingoing radial light at constant v. -/
theorem no_exit_of_bound {b t₀ t₁ : ℝ} {a : ℝ → ℝ}
    (hbound : ∀ r : ℝ, 9 < r → a r ≤ (1+b) * (r-9)) (ht : t₀ ≤ t₁)
    (R v dR dv : ℝ → ℝ) (hR : Continuous R) (hv : Continuous v)
    (hc : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R (dR t) t ∧ HasDerivAt v (dv t) t ∧
        0 ≤ dv t ∧ dR t ≤ a (R t) * dv t)
    (hstart : R t₀ ≤ 9) : R t₁ ≤ 9 := by
  let S := Icc t₀ t₁ ∩ {t | R t ≤ 9}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hR continuous_const)
  obtain ⟨s, hs, hlast⟩ := hS.exists_isGreatest ⟨t₀, ⟨le_rfl, ht⟩, hstart⟩
  let w := fun t => (R t - 9) * Real.exp (-(1+b) * v t)
  have hw : Continuous w := by unfold w; fun_prop
  have hmono : AntitoneOn w (Icc s t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      dR t * Real.exp (-(1+b) * v t) +
      (R t - 9) * (Real.exp (-(1+b) * v t) * (-(1+b) * dv t)))
      (convex_Icc s t₁) hw.continuousOn
    · rw [interior_Icc]
      intro t h
      obtain ⟨dr, d, _, _⟩ := hc t ⟨lt_of_le_of_lt hs.1.1 h.1, h.2⟩
      exact ((dr.sub_const 9).mul (d.const_mul (-(1+b))).exp).hasDerivWithinAt
    · rw [interior_Icc]
      intro t h
      have ht' : t ∈ Ioo t₀ t₁ := ⟨lt_of_le_of_lt hs.1.1 h.1, h.2⟩
      have hout : 9 < R t := by
        by_contra! hle
        exact (not_le.mpr h.1) (hlast (show t ∈ S from ⟨⟨ht'.1.le, ht'.2.le⟩, hle⟩))
      obtain ⟨_, _, hdt, hcone⟩ := hc t ht'
      have hder := hcone.trans (mul_le_mul_of_nonneg_right (hbound _ hout) hdt)
      have he := mul_le_mul_of_nonneg_right hder (Real.exp_pos (-(1+b) * v t)).le
      linarith only [he]
  have hfin := hmono (left_mem_Icc.mpr hs.1.2) (right_mem_Icc.mpr hs.1.2) hs.1.2
  have hzero : w s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (Real.exp_pos _).le
  by_contra! hbad
  exact (not_lt.mpr (hfin.trans hzero)) (mul_pos (sub_pos.mpr hbad) (Real.exp_pos _))

theorem no_exit {b t₀ t₁ : ℝ} (hb : 0 < b) (ht : t₀ ≤ t₁)
    (R v dR dv : ℝ → ℝ) (hR : Continuous R) (hv : Continuous v)
    (hc : ∀ t ∈ Ioo t₀ t₁, HasDerivAt R (dR t) t ∧ HasDerivAt v (dv t) t ∧
        0 ≤ dv t ∧ dR t ≤ speed b (R t) * dv t)
    (hstart : R t₀ ≤ 9) : R t₁ ≤ 9 :=
  no_exit_of_bound (fun _ hr => speed_bound hb hr) ht R v dR dv hR hv hc hstart

end Peng

import Peng.Shell
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Future causality and the horizon barrier for absolutely continuous
    coordinate curves. No smoothness of the angular velocity is needed. -/
noncomputable section
namespace Peng.Shell

open Filter Set MeasureTheory Topology
open scoped ENNReal NNReal

variable {b R d r dv dr q : ℝ}

/-- Radial pairing in the regular ingoing chart. -/
def radialPair (b R d r dv dr wv wr : ℝ) : ℝ :=
  -A b R d r * dv * wv + Real.sqrt (H b R d r) * (dv * wr + dr * wv)

/-- The angular term is the full nonnegative contribution r² |ω'|².
    Orient time with N + K = (1, speed - 1), including zero tangents. -/
def futureCausal (b R d r dv dr q : ℝ) : Prop :=
  0 ≤ q ∧ radialPair b R d r dv dr dv dr + q ≤ 0 ∧
  radialPair b R d r dv dr 1 (speed b R d r - 1) ≤ 0

theorem lapse_factor (hb : 0 < b) (R d r : ℝ) :
    A b R d r = 2 * Real.sqrt (H b R d r) * speed b R d r := by
  unfold A speed
  have hs := Real.sq_sqrt (H_pos hb R d r).le
  linear_combination -F r * hs

/-- N and K are null, with negative mutual pairing, and N + K is timelike. -/
theorem radial_frame (hb : 0 < b) (R d r : ℝ) :
    let a := speed b R d r
    let g := radialPair b R d r
    g 0 (-1) 0 (-1) = 0 ∧ g 1 a 1 a = 0 ∧
    g 0 (-1) 1 a = -Real.sqrt (H b R d r) ∧ g 1 (a-1) 1 (a-1) < 0 := by
  dsimp [radialPair]
  rw [lapse_factor hb]
  refine ⟨by ring, by ring, by ring, ?_⟩
  linarith only [Real.sqrt_pos.mpr (H_pos hb R d r)]

/-- A causal, future-oriented tangent has both null coefficients nonnegative.
    The product and sum tests also cover the ingoing branch dv = 0. -/
theorem futureCausal.bounds (h : futureCausal b R d r dv dr q) (hb : 0 < b) :
    0 ≤ dv ∧ dr ≤ speed b R d r * dv := by
  obtain ⟨hq, hn, ht⟩ := h
  unfold radialPair at hn ht
  rw [lapse_factor hb] at hn ht
  have hp := Real.sqrt_pos.mpr (H_pos hb R d r)
  have hsum : 0 ≤ dv + (speed b R d r * dv - dr) := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [ht]
  have hprod : 0 ≤ dv * (speed b R d r * dv - dr) := by
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [hn, hq]
  constructor
  · by_contra! hneg
    exact (not_lt.mpr hprod) (mul_neg_of_neg_of_pos hneg (by linarith only [hsum, hneg]))
  · by_contra! hneg
    exact (not_lt.mpr hprod)
      (mul_neg_of_pos_of_neg (by linarith only [hsum, hneg]) (sub_neg.mpr hneg))

theorem futureCausal.cone (h : futureCausal b R d r dv dr q) (hb : 0 < b) :
    Peng.Shell.cone b R d r dv dr := by
  obtain ⟨hv, hr⟩ := h.bounds hb
  have hp := Real.sqrt_nonneg (H b R d r)
  unfold Peng.Shell.cone
  rw [lapse_factor hb]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hv,
    by linarith only [mul_le_mul_of_nonneg_left hr hp]⟩

/-- All nonnegative multiples of K are future causal with zero angular part. -/
theorem futureCausal.of_outgoing (hb : 0 < b) (hdv : 0 ≤ dv)
    (h : dr = speed b R d r * dv) : futureCausal b R d r dv dr 0 := by
  unfold futureCausal radialPair
  rw [h, lapse_factor hb]
  refine ⟨le_rfl, ?_, ?_⟩
  · linarith only
  · linarith only [mul_nonneg (Real.sqrt_nonneg (H b R d r)) hdv]

/-- At each positive radius the outgoing generator is future null. -/
theorem outgoing_future (hb : 0 < b) (R d r : ℝ) :
    futureCausal b R d r 1 (speed b R d r) 0 :=
  futureCausal.of_outgoing hb zero_le_one (mul_one _).symm

section AbsoluteContinuity

open AbsolutelyContinuousOnInterval

variable {a c x y η : ℝ} {f : ℝ → ℝ} {U : Set ℝ}

/-- The increase up to x is controlled by a small slope and the variation
    on a finite disjoint family of subintervals of the exceptional open set. -/
private def Reached (f : ℝ → ℝ) (U : Set ℝ) (a η x : ℝ) : Prop :=
  ∃ E, E ∈ disjWithin a x ∧
    (∀ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2 ⊆ U) ∧
    f x - f a ≤ η * (x-a) + ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)

private theorem Reached.step (h : Reached f U a η x) (hax : a ≤ x) (hxy : x ≤ y)
    (hη : 0 < η) (hstep : f y - f x ≤ η * (y-x) ∨ Ioc x y ⊆ U) :
    Reached f U a η y := by
  obtain ⟨⟨n, e⟩, he, hu, hf⟩ := h
  change (n, e) ∈ disjWithin a x at he
  have hall := disjWithin_mono (a := a) (b := y) (c := a) (d := x)
    (by rw [uIcc_of_le hax, uIcc_of_le (hax.trans hxy)]; exact Icc_subset_Icc_right hxy) he
  rcases hstep with hgood | hbad
  · exact ⟨(n, e), hall, hu, by dsimp at hf ⊢; linarith only [hf, hgood]⟩
  let e' := Function.update e n (x,y)
  have hsame : ∀ i ∈ Finset.range n, e' i = e i :=
    fun i hi => Function.update_of_ne (Finset.mem_range.mp hi).ne _ _
  have hend : e' n = (x,y) := Function.update_self ..
  refine ⟨(n+1,e'), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
    · change (e' i).1 ∈ uIcc a y ∧ (e' i).2 ∈ uIcc a y
      rw [hsame i (Finset.mem_range.mpr hlt)]
      exact hall.1 _ (Finset.mem_range.mpr hlt)
    · change (e' i).1 ∈ uIcc a y ∧ (e' i).2 ∈ uIcc a y
      rw [hend, uIcc_of_le (hax.trans hxy)]
      exact ⟨⟨hax, hxy⟩, hax.trans hxy, le_rfl⟩
  · change (↑(Finset.range (n+1)) : Set ℕ).PairwiseDisjoint (fun i => uIoc (e' i).1 (e' i).2)
    rw [Finset.range_add_one, Finset.coe_insert, Set.pairwiseDisjoint_insert]
    constructor
    · intro i hi j hj hij
      dsimp [Function.onFun]
      rw [hsame i hi, hsame j hj]
      exact he.2 hi hj hij
    · intro j hj _
      rw [hend, hsame j hj]
      have h := he.1 j hj
      have hsub := uIcc_subset_uIcc h.1 h.2
      rw [uIcc_of_le hax] at hsub
      rw [uIoc_of_le hxy]
      exact Set.disjoint_left.mpr fun _ hy' hx' => hy'.1.not_ge (hsub (uIoc_subset_uIcc hx')).2
  · intro i hi
    change uIoc (e' i).1 (e' i).2 ⊆ U
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with hlt | rfl
    · rw [hsame i (Finset.mem_range.mpr hlt)]
      exact hu _ (Finset.mem_range.mpr hlt)
    · rw [hend]
      exact (uIoc_of_le hxy).subset.trans hbad
  · dsimp only at hf ⊢
    rw [Finset.sum_range_succ, hend,
      Finset.sum_congr (s₂ := Finset.range n)
        (g := fun i => dist (f (e i).1) (f (e i).2)) rfl (fun i hi => by rw [hsame i hi])]
    have hdist : f y - f x ≤ dist (f x) (f y) := by
      rw [dist_comm, Real.dist_eq]
      exact le_abs_self _
    dsimp
    linarith only [hf, hdist, mul_nonneg hη.le (sub_nonneg.mpr hxy)]

/-- The supremum of reachable points itself is reachable from the left.
    If it is short of c, the same local estimate extends it to the right. -/
private theorem reach_end (hac : a ≤ c) (hη : 0 < η) (ho : IsOpen U)
    (hd : ∀ t ∈ Icc a c, t ∉ U → ∃ z ≤ 0, HasDerivAt f z t) :
    Reached f U a η c := by
  let S := {t | t ∈ Icc a c ∧ Reached f U a η t}
  have ha : a ∈ S := by
    refine ⟨⟨le_rfl, hac⟩, (0, fun _ => (a,a)), ?_⟩
    simp [disjWithin]
  have hne : S.Nonempty := ⟨a, ha⟩
  have hbdd : BddAbove S := ⟨c, fun _ h => h.1.2⟩
  let t := sSup S
  have ht : t ∈ Icc a c := ⟨le_csSup hbdd ha, csSup_le hne fun _ h => h.1.2⟩
  have hlocal : ∀ᶠ u in 𝓝 t,
      (u < t → f t - f u ≤ η * (t-u) ∨ Ioc u t ⊆ U) ∧
      (t < u → f u - f t ≤ η * (u-t) ∨ Ioc t u ⊆ U) := by
    by_cases h : t ∈ U
    · obtain ⟨l, r, htr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds h)
      filter_upwards [Ioo_mem_nhds htr.1 htr.2] with u hu
      exact ⟨fun _ => Or.inr (Ioc_subset_Icc_self.trans ((Icc_subset_Ioo hu.1 htr.2).trans hsub)),
        fun _ => Or.inr (Ioc_subset_Icc_self.trans ((Icc_subset_Ioo htr.1 hu.2).trans hsub))⟩
    obtain ⟨z, hz, hder⟩ := hd t ht h
    have hs := (hasDerivAt_iff_tendsto_slope.mp hder).eventually
      (gt_mem_nhds (hz.trans_lt hη))
    filter_upwards [eventually_nhdsWithin_iff.mp hs] with u hu
    constructor
    · intro hut
      have hh : slope f t u < η := hu hut.ne
      rw [slope_comm, slope_def_field] at hh
      exact Or.inl ((div_lt_iff₀ (sub_pos.mpr hut)).mp hh).le
    · intro htu
      have hh : slope f t u < η := hu htu.ne'
      rw [slope_def_field] at hh
      exact Or.inl ((div_lt_iff₀ (sub_pos.mpr htu)).mp hh).le
  have hreach : Reached f U a η t := by
    obtain ⟨u, hstep, hu⟩ :=
      mem_closure_iff_nhds.mp (csSup_mem_closure hne hbdd) _ hlocal
    rcases (show u ≤ t from le_csSup hbdd hu).eq_or_lt with heq | hlt
    · exact heq ▸ hu.2
    exact hu.2.step hu.1.1 hlt.le hη (hstep.1 hlt)
  rcases ht.2.eq_or_lt with heq | hlt
  · exact heq ▸ hreach
  obtain ⟨l, r, ht', hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hlocal
  obtain ⟨u, htu, hu⟩ := exists_between (lt_min ht'.2 hlt)
  have hstep := (hsub (show u ∈ Ioo l r from ⟨ht'.1.trans htu, (lt_min_iff.mp hu).1⟩)).2 htu
  have hus : u ∈ S :=
    ⟨⟨ht.1.trans htu.le, (lt_min_iff.mp hu).2.le⟩, hreach.step ht.1 htu.le hη hstep⟩
  exact False.elim (htu.not_ge (le_csSup hbdd hus))

private theorem total_length_lt {δ : ℝ} (hδ : 0 < δ) (hvol : volume U < ENNReal.ofReal δ)
    {E : ℕ × (ℕ → ℝ × ℝ)} (he : E ∈ disjWithin a c)
    (hu : ∀ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2 ⊆ U) :
    ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ := by
  have hlen (u v : ℝ) : volume (uIoc u v) = ENNReal.ofReal (dist u v) := by
    change volume (Ioc (min u v) (max u v)) = _
    rw [Real.volume_Ioc, max_sub_min_eq_abs, Real.dist_eq, abs_sub_comm]
  apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  simp_rw [← hlen]
  rw [← measure_biUnion_finset he.2 (fun _ _ => measurableSet_Ioc)]
  exact (measure_mono (iUnion₂_subset hu)).trans_lt hvol

/-- Comparison for absolutely continuous real functions, proved from the
    ε–δ definition. Cover the exceptional null set by an open set U of
    small length. On U the sum of absolute changes is small, and elsewhere
    the derivative gives secant slopes below any prescribed positive η. -/
theorem ac_nonincrease (hac : a ≤ c) (hf : AbsolutelyContinuousOnInterval f a c)
    (hd : ∀ᵐ t : ℝ, t ∈ Ioo a c → ∃ z ≤ 0, HasDerivAt f z t) :
    f c ≤ f a := by
  have hd' : ∀ᵐ t : ℝ, t ∈ Icc a c → ∃ z ≤ 0, HasDerivAt f z t := by
    filter_upwards [hd, Ioo_ae_eq_Icc (a := a) (b := c) (μ := volume)] with t h heq ht
    exact h (heq.mpr ht)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ :=
    (absolutelyContinuousOnInterval_iff f a c).mp hf (ε/2) (by positivity)
  have hnull := ae_iff.mp hd'
  obtain ⟨U, hU, ho, hvol⟩ :=
    Set.exists_isOpen_lt_of_lt (μ := volume)
      {t | ¬ (t ∈ Icc a c → ∃ z ≤ 0, HasDerivAt f z t)} (ENNReal.ofReal δ)
      (by rw [hnull]; exact ENNReal.ofReal_pos.mpr hδ)
  have hden : 0 < c-a+1 := by linarith
  let η := ε/2 / (c-a+1)
  have hη : 0 < η := by unfold η; positivity
  have heq : η * (c-a+1) = ε/2 := div_mul_cancel₀ _ hden.ne'
  obtain ⟨E, he, hu, hsum⟩ := reach_end (f := f) hac hη ho (by
    intro t ht hout
    exact (not_not.mp (fun h => hout (hU h))) ht)
  have hsmall := hcontrol E he (total_length_lt hδ hvol he hu)
  linarith only [hsum, heq, hsmall, hη]

theorem ac_ae_deriv (hac : a ≤ c) (hf : AbsolutelyContinuousOnInterval f a c) :
    ∀ᵐ t : ℝ, t ∈ Ioo a c → HasDerivAt f (deriv f t) t := by
  have hv := hf.boundedVariationOn.locallyBoundedVariationOn
  rw [uIcc_of_le hac] at hv
  filter_upwards [hv.ae_differentiableWithinAt_of_mem] with t ht ht'
  exact ((ht (Ioo_subset_Icc_self ht')).differentiableAt
    (Icc_mem_nhds ht'.1 ht'.2)).hasDerivAt

private theorem ac_exp (hf : AbsolutelyContinuousOnInterval f a c) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a c := by
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hle : ∀ t ∈ uIcc a c, f t ≤ M := fun t ht => (le_abs_self _).trans (hM t ht)
  have hLip : ∀ x ≤ M, ∀ y ≤ M,
      dist (Real.exp x) (Real.exp y) ≤ Real.exp M * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    apply (convex_Iic M).norm_image_sub_le_of_norm_deriv_le
      (fun _ _ => Real.differentiableAt_exp) _ hy hx
    intro z hz
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hz
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hf (ε / Real.exp M) (by positivity)
  refine ⟨δ, hδ, fun E he hsum => ?_⟩
  have hbound := (lt_div_iff₀' (Real.exp_pos M)).mp (hδ' E he hsum)
  refine lt_of_le_of_lt ?_ hbound
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi =>
    hLip _ (hle _ (he.1 i hi).1) _ (hle _ (he.1 i hi).2))

end AbsoluteContinuity

/-- On any compact parameter interval, even with corners and a null
    exceptional set, no future causal curve can emerge from r ≤ 9.
    This argument uses only the radial and advanced-time coordinates
    and allows arbitrary nonnegative angular contribution q. -/
theorem no_exit_ac {t₀ t₁ : ℝ} (hb : 0 < b) (ht : t₀ ≤ t₁) (x v q : ℝ → ℝ)
    (hx : AbsolutelyContinuousOnInterval x t₀ t₁)
    (hv : AbsolutelyContinuousOnInterval v t₀ t₁)
    (hc : ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ →
      futureCausal b R d (x t) (deriv v t) (deriv x t) (q t))
    (hstart : x t₀ ≤ 9) : x t₁ ≤ 9 := by
  let S := Icc t₀ t₁ ∩ x ⁻¹' Iic 9
  have hx' := hx.continuousOn
  rw [uIcc_of_le ht] at hx'
  have hS : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hx'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      inter_subset_left
  obtain ⟨s, hs, hlast⟩ := hS.exists_isGreatest ⟨t₀, ⟨le_rfl, ht⟩, hstart⟩
  let w := fun t => (x t - 9) * Real.exp (-(1+b) * v t)
  have hcst : AbsolutelyContinuousOnInterval (fun _ => (9 : ℝ)) t₀ t₁ :=
    ((LipschitzWith.const (9 : ℝ)).lipschitzOnWith).absolutelyContinuousOnInterval
  have hw : AbsolutelyContinuousOnInterval w s t₁ := by
    apply ((hx.fun_sub hcst).fun_mul (ac_exp (hv.const_mul (-(1+b))))).mono
    rw [uIcc_of_le ht, uIcc_of_le hs.1.2]
    exact Icc_subset_Icc_left hs.1.1
  have hfin : w t₁ ≤ w s := by
    apply ac_nonincrease hs.1.2 hw
    filter_upwards [hc, ac_ae_deriv ht hx, ac_ae_deriv ht hv] with t hcone hdx hdv h
    have ht' : t ∈ Ioo t₀ t₁ := ⟨hs.1.1.trans_lt h.1, h.2⟩
    have hout : 9 < x t := by
      by_contra! hle
      exact h.1.not_ge (hlast (show t ∈ S from ⟨⟨ht'.1.le, ht'.2.le⟩, hle⟩))
    obtain ⟨hdt, hrad⟩ := (hcone ht').bounds hb
    have hbound : speed b R d (x t) ≤ (1+b) * (x t-9) :=
      speed_bound_of_le hb (H_pos hb R d _) (bounds hb R d _).2 hout
    have hder := hrad.trans (mul_le_mul_of_nonneg_right hbound hdt)
    refine ⟨_, ?_, ((hdx ht').sub_const 9).mul ((hdv ht').const_mul (-(1+b))).exp⟩
    have he := mul_le_mul_of_nonneg_right hder (Real.exp_pos (-(1+b) * v t)).le
    linarith only [he]
  have hzero : w s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2) (Real.exp_pos _).le
  by_contra! hbad
  exact (not_lt.mpr (hfin.trans hzero)) (mul_pos (sub_pos.mpr hbad) (Real.exp_pos _))

/-- Compactness gives a single short-distance Lipschitz bound, which suffices
    for absolute continuity. The local bounds are relative to the interval. -/
theorem ac_of_locallyLipschitz {a c : ℝ} {f : ℝ → ℝ}
    (hf : LocallyLipschitzOn (uIcc a c) f) : AbsolutelyContinuousOnInterval f a c := by
  let I := uIcc a c
  let P := fun s : Set ℝ => ∃ K : ℝ, 0 < K ∧ ∃ r : ℝ, 0 < r ∧
    ∀ x ∈ s, ∀ y ∈ I, dist x y < r → dist (f x) (f y) ≤ K * dist x y
  have hp : P I := by
    refine (isCompact_uIcc (a := a) (b := c)).induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 1, one_pos, by simp⟩
    · rintro s t hst ⟨K, hK, r, hr, h⟩
      exact ⟨K, hK, r, hr, fun x hx => h x (hst hx)⟩
    · rintro s t ⟨K, hK, r, hr, hs⟩ ⟨L, _, ρ, hρ, ht⟩
      refine ⟨max K L, hK.trans_le (le_max_left ..), min r ρ, lt_min hr hρ, ?_⟩
      intro x hx y hy hxy
      rcases hx with hx | hx
      · exact (hs x hx y hy (lt_min_iff.mp hxy).1).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      · exact (ht x hx y hy (lt_min_iff.mp hxy).2).trans
          (mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg)
    · intro z hz
      obtain ⟨K, t, ht, hLip⟩ := hf hz
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
      have hh : 0 < r / 2 := by positivity
      refine ⟨I ∩ Metric.ball z (r/2), inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z hh),
        (K : ℝ) + 1, by positivity, r/2, hh, ?_⟩
      intro x hx y hy hxy
      have hx' := Metric.mem_ball.mp hx.2
      have hxt : x ∈ t := hsub ⟨Metric.mem_ball.mpr (by linarith), hx.1⟩
      have hyt : y ∈ t := by
        apply hsub
        refine ⟨Metric.mem_ball.mpr ?_, hy⟩
        rw [dist_comm x y] at hxy
        linarith only [dist_triangle y x z, hx', hxy]
      exact (hLip.dist_le_mul x hxt y hyt).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  obtain ⟨K, hK, r, hr, h⟩ := hp
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  refine ⟨min r (ε / K), lt_min hr (by positivity), ?_⟩
  intro E he hsum
  obtain ⟨hs, hε'⟩ := lt_min_iff.mp hsum
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀' hK).mp hε')
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  apply h _ (he.1 i hi).1 _ (he.1 i hi).2
  exact lt_of_le_of_lt (Finset.single_le_sum (f := fun j => dist (E.2 j).1 (E.2 j).2)
    (fun _ _ => dist_nonneg) hi) hs

theorem no_exit_locallyLipschitz {t₀ t₁ : ℝ} (hb : 0 < b) (ht : t₀ ≤ t₁) (x v q : ℝ → ℝ)
    (hx : LocallyLipschitzOn (Icc t₀ t₁) x) (hv : LocallyLipschitzOn (Icc t₀ t₁) v)
    (hc : ∀ᵐ t : ℝ, t ∈ Ioo t₀ t₁ →
      futureCausal b R d (x t) (deriv v t) (deriv x t) (q t))
    (hstart : x t₀ ≤ 9) : x t₁ ≤ 9 := by
  rw [← uIcc_of_le ht] at hx hv
  exact no_exit_ac hb ht x v q (ac_of_locallyLipschitz hx) (ac_of_locallyLipschitz hv) hc hstart

end Peng.Shell

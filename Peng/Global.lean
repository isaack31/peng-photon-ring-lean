import Peng.Conformal

/-! The causal past of this conformal end in the ingoing model.
    Physical events have v ∈ ℝ, r > 0 and a unit direction n ∈ S².
    Directions use ambient Cartesian coordinates to avoid polar defects.
    We use the product topology, with locally absolutely continuous
    paths and the future Lorentzian cone almost everywhere. -/
noncomputable section
namespace Peng.Shell

open Filter Set Topology MeasureTheory
open scoped NNReal

abbrev Sky := {z : ℝ × ℝ × ℝ // z.1^2 + z.2.1^2 + z.2.2^2 = 1}
abbrev Event := ℝ × Ioi (0 : ℝ) × Sky

def radius (p : Event) : ℝ := p.2.1.val

def angular (n : ℝ → Sky) (s : ℝ) : ℝ :=
  (deriv (fun t => (n t).val.1) s)^2 + (deriv (fun t => (n t).val.2.1) s)^2 +
    (deriv (fun t => (n t).val.2.2) s)^2

/-- This predicate has no radial escape or horizon assumption. -/
structure FuturePath (b R d a : ℝ) (v x : ℝ → ℝ) (n : ℝ → Sky) : Prop where
  positive : ∀ s, a ≤ s → 0 < x s
  radial : ∀ c, a ≤ c → AbsolutelyContinuousOnInterval x a c
  advanced : ∀ c, a ≤ c → AbsolutelyContinuousOnInterval v a c
  sphere : ∀ c, a ≤ c → AbsolutelyContinuousOnInterval (fun s => (n s).val) a c
  causal : ∀ᵐ s : ℝ, a < s →
    futureCausal b R d (x s) (deriv v s) (deriv x s) ((x s)^2 * angular n s)

/-- Convergence to a finite retarded time and direction at x = 1/r = 0.
    Positive physical radius forces approach from the physical side.
    The asymptotic chart and its null boundary are checked in Conformal. -/
def EndsAtScri (b R d : ℝ) (v x : ℝ → ℝ) (n : ℝ → Sky) : Prop :=
  ∃ (u : ℝ) (z : Sky), Tendsto
    (fun s => (retarded b R d (v s) (x s), (x s)⁻¹, n s)) atTop (𝓝 (u, (0:ℝ), z))

def causalPast (b R d : ℝ) : Set Event :=
  {p | ∃ (a : ℝ) (v x : ℝ → ℝ) (n : ℝ → Sky),
    v a = p.1 ∧ x a = radius p ∧ n a = p.2.2 ∧
    FuturePath b R d a v x n ∧ EndsAtScri b R d v x n}

variable {b R d a : ℝ} {v x : ℝ → ℝ} {n : ℝ → Sky}

/-- The limit condition forces eventual residence in the exterior chart.
    No choice of extension of the primitive to r ≤ 9 can create endpoints. -/
theorem radial_limit (h : FuturePath b R d a v x n)
    (endpt : EndsAtScri b R d v x n) : Tendsto x atTop atTop := by
  obtain ⟨u,z,ht⟩ := endpt
  have hlim : Tendsto (fun s => (x s)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds.fst_nhds, ?_⟩
    filter_upwards [eventually_ge_atTop a] with s hs
    exact inv_pos.mpr (h.positive s hs)
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hlim

theorem past_only_exterior (hb : 0 < b) (h : FuturePath b R d a v x n)
    (endpt : EndsAtScri b R d v x n) : 9 < x a := by
  obtain ⟨c,hc,hnear⟩ := ((eventually_ge_atTop a).and
    ((radial_limit h endpt).eventually (eventually_gt_atTop 9))).exists
  by_contra! hstart
  have hbar : x c ≤ 9 := by
    refine no_exit_ac (R := R) (d := d) hb hc x v (fun s => (x s)^2 * angular n s)
      (h.radial c hc) (h.advanced c hc) ?_ hstart
    filter_upwards [h.causal] with s hs hsc
    exact hs hsc.1
  exact (not_lt.mpr hbar) hnear

/-- On every finite segment of an exterior ray the advanced coordinate is
    Lipschitz, with a bound depending on that segment. -/
theorem ray_ac (hb : 0 < b) (R d v₀ : ℝ) (ha : 9 < a) {c : ℝ} (hc : a ≤ c) :
    AbsolutelyContinuousOnInterval (outgoing b R d v₀ a) a c := by
  have hi : ∀ t ∈ uIcc a c, 9 < t := by
    rw [uIcc_of_le hc]
    exact fun _ ht => ha.trans_le ht.1
  have hcont : ContinuousOn (fun t => (speed b R d t)⁻¹) (uIcc a c) :=
    fun t ht => (inv_speed_smooth hb R d (hi t ht)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
  have hlip : LipschitzOnWith (Real.toNNReal M) (outgoing b R d v₀ a) (uIcc a c) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht => (outgoing_deriv hb R d v₀ a (hi t ht)).differentiableAt) _ (convex_Icc _ _)
    intro t ht
    rw [(outgoing_deriv hb R d v₀ a (hi t ht)).deriv]
    exact NNReal.coe_le_coe.mp ((hM t ht).trans (Real.le_coe_toNNReal _))
  exact hlip.absolutelyContinuousOnInterval

theorem exterior_in_past (hb : 0 < b) (R d : ℝ) {p : Event} (hp : 9 < radius p) :
    p ∈ causalPast b R d := by
  have ray := escape hb R d p.1 hp
  refine ⟨radius p, outgoing b R d p.1 (radius p), id, fun _ => p.2.2,
    ray.start, rfl, rfl, ?_, ?_⟩
  · refine ⟨fun _ h => lt_trans (by norm_num : (0:ℝ) < 9) (hp.trans_le h),
      fun _ _ => LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ h => ray_ac hb R d p.1 hp h,
      fun _ _ => (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
    filter_upwards with s hs
    have hpos := (horizon hb R d).2.2 s (hp.trans hs)
    simp only [id_eq, deriv_id, angular, deriv_const', sq, add_zero, mul_zero, (ray.deriv s hs.le).deriv]
    exact futureCausal.of_outgoing hb (inv_pos.mpr hpos).le (mul_inv_cancel₀ hpos.ne').symm
  · exact ⟨retarded b R d p.1 (radius p), p.2.2, ray.endpoint.fst_nhds.prodMk_nhds
      (ray.endpoint.snd_nhds.prodMk_nhds tendsto_const_nhds)⟩

theorem past_eq (hb : 0 < b) (R d : ℝ) :
    causalPast b R d = {p : Event | 9 < radius p} := by
  ext p
  constructor
  · rintro ⟨a,v,x,n,_,hr,_,h,hend⟩
    exact (past_only_exterior hb h hend).trans_eq hr
  · exact exterior_in_past hb R d

/-- Topological boundary in the full product of time, positive radius and
    direction. In particular every v and every direction at r = 9 occurs. -/
theorem horizon_eq (hb : 0 < b) (R d : ℝ) :
    frontier (causalPast b R d) = {p : Event | radius p = 9} := by
  rw [past_eq hb]
  have hc : Continuous radius := continuous_subtype_val.comp (continuous_snd.fst)
  have hopen : IsOpen {p : Event | 9 < radius p} := isOpen_lt continuous_const hc
  have hclosed : IsClosed {p : Event | 9 ≤ radius p} := isClosed_le continuous_const hc
  rw [frontier, hopen.interior_eq]
  ext p
  constructor
  · rintro ⟨hcl,hnot⟩
    have hh : 9 ≤ radius p := closure_minimal
      (fun q (hq : 9 < radius q) => hq.le) hclosed hcl
    exact le_antisymm (not_lt.mp hnot) hh
  · intro hp
    change radius p = 9 at hp
    refine ⟨?_, not_lt.mpr hp.le⟩
    let shift : ℝ → Event := fun y => (p.1,
      ⟨radius p + max y 0, show 0 < radius p + max y 0 from
        add_pos_of_pos_of_nonneg (show 0 < radius p from p.2.1.property) (le_max_right y 0)⟩, p.2.2)
    have hcont : Continuous shift := by unfold shift; fun_prop
    have hz : shift 0 = p := by
      simp [shift, radius]
    have hlim : Tendsto shift (𝓝[>] 0) (𝓝 p) := by
      simpa only [hz] using (hcont.continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    apply mem_closure_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with y hy
    change (0:ℝ) < y at hy
    change 9 < radius p + max y 0
    rw [hp, max_eq_left hy.le]
    exact lt_add_of_pos_right _ hy

end Peng.Shell

import Peng.Global

/-! A single open embedding for the entire ingoing model. The shifted time
    is v on r ≤ 10 and retarded time on r ≥ 11. Thus the image has a
    genuine topological boundary, independent of the test for escape. -/
noncomputable section
namespace Peng.Shell

open Filter Set Topology ContDiff

abbrev Ambient := ℝ × ℝ × Sky

def shiftTime (b R d r : ℝ) : ℝ :=
  Real.smoothTransition (r - 10) * delay b R d r

def embedCoords (b R d v r : ℝ) (n : Sky) : Ambient :=
  (v - shiftTime b R d r, r⁻¹, n)

def embedEvent (b R d : ℝ) (p : Event) : Ambient :=
  embedCoords b R d p.1 (radius p) p.2.2

variable {b R d r : ℝ}

theorem shift_near (b R d : ℝ) (hr : r ≤ 10) : shiftTime b R d r = 0 := by
  rw [shiftTime, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr), zero_mul]

theorem shift_far (b R d : ℝ) (hr : 11 ≤ r) : shiftTime b R d r = delay b R d r := by
  rw [shiftTime, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ r - 10), one_mul]

theorem shift_smooth (hb : 0 < b) (R d : ℝ) : ContDiff ℝ ∞ (shiftTime b R d) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hh : 9 < y
  · have h : ContDiffAt ℝ ∞ (delay b R d) y := by
      have hy : Ioi (9:ℝ) ∈ 𝓝 y := lt_mem_nhds hh
      have hw := (outgoing_smooth hb R d 0 15).contDiffAt hy
      apply hw.congr_of_eventuallyEq
      exact Eventually.of_forall fun z => by simp [outgoing, retarded, delay]
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    exact (hs.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)).mul h
  · apply (show ContDiffAt ℝ ∞ (fun _ : ℝ => (0:ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show y < 10 by linarith)] with z hz
    exact shift_near _ _ _ hz.le

/-- Global change of variables onto all positive reciprocal radii. -/
def swapRadius (hb : 0 < b) (R d : ℝ) : Event ≃ₜ Event where
  toFun p := (p.1 - shiftTime b R d (radius p),
    ⟨(radius p)⁻¹, inv_pos.mpr (show 0 < radius p from p.2.1.property)⟩, p.2.2)
  invFun q := (q.1 + shiftTime b R d (radius q)⁻¹,
    ⟨(radius q)⁻¹, inv_pos.mpr (show 0 < radius q from q.2.1.property)⟩, q.2.2)
  left_inv p := by simp [radius]
  right_inv q := by simp [radius]
  continuous_toFun := by
    have hs := (shift_smooth hb R d).continuous
    unfold radius
    have hn : ∀ p : Event, p.2.1.val ≠ 0 := fun p => (show 0 < p.2.1.val from p.2.1.property).ne'
    fun_prop (disch := exact hn)
  continuous_invFun := by
    have hs := (shift_smooth hb R d).continuous
    unfold radius
    have hn : ∀ p : Event, p.2.1.val ≠ 0 := fun p => (show 0 < p.2.1.val from p.2.1.property).ne'
    fun_prop (disch := exact hn)

theorem open_embedding (hb : 0 < b) (R d : ℝ) : IsOpenEmbedding (embedEvent b R d) := by
  have hj : IsOpenEmbedding (fun p : Event => (p.1, radius p, p.2.2)) :=
    IsOpenEmbedding.id.prodMap (isOpen_Ioi.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  exact hj.comp (swapRadius hb R d).isOpenEmbedding

theorem physical_image (b R d : ℝ) :
    range (embedEvent b R d) = {q : Ambient | 0 < q.2.1} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact inv_pos.mpr (show 0 < radius p from p.2.1.property)
  · intro h
    change 0 < q.2.1 at h
    refine ⟨(q.1 + shiftTime b R d q.2.1⁻¹, ⟨q.2.1⁻¹, inv_pos.mpr h⟩, q.2.2), ?_⟩
    simp [embedEvent, embedCoords, radius]

theorem scri_eq (hb : 0 < b) (R d : ℝ) :
    frontier (range (embedEvent b R d)) = {q : Ambient | q.2.1 = 0} := by
  rw [frontier, (open_embedding hb R d).isOpen_range.interior_eq, physical_image]
  have hc : IsClosed {q : Ambient | 0 ≤ q.2.1} :=
    isClosed_le continuous_const continuous_snd.fst
  ext q
  constructor
  · rintro ⟨hcl,hnot⟩
    have h : 0 ≤ q.2.1 := closure_minimal
      (show {p : Ambient | 0 < p.2.1} ⊆ {p | 0 ≤ p.2.1} from
        fun p hp => (show (0:ℝ) < p.2.1 from hp).le) hc hcl
    exact le_antisymm (not_lt.mp hnot) h
  · intro hz
    change q.2.1 = 0 at hz
    refine ⟨?_, not_lt.mpr hz.le⟩
    have hlim : Tendsto (fun x : ℝ => (q.1,x,q.2.2)) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous (fun x : ℝ => (q.1,x,q.2.2)) := by fun_prop
      have he : (q.1,(0:ℝ),q.2.2) = q := by rw [← hz]
      simpa only [he] using (hc.continuousAt (x := 0)).continuousWithinAt
        (s := Ioi 0) |>.tendsto
    apply mem_closure_of_tendsto hlim
    exact self_mem_nhdsWithin

/-- Curves with endpoints on the actual frontier of the embedded interior. -/
def boundaryPast (b R d : ℝ) : Set Event :=
  {p | ∃ (a : ℝ) (v x : ℝ → ℝ) (n : ℝ → Sky),
    v a = p.1 ∧ x a = radius p ∧ n a = p.2.2 ∧ FuturePath b R d a v x n ∧
    ∃ q ∈ frontier (range (embedEvent b R d)),
      Tendsto (fun s => embedCoords b R d (v s) (x s) (n s)) atTop (𝓝 q)}

theorem boundary_iff (hb : 0 < b) {a : ℝ} {v x : ℝ → ℝ} {n : ℝ → Sky}
    (h : FuturePath b R d a v x n) :
    (∃ q ∈ frontier (range (embedEvent b R d)),
      Tendsto (fun s => embedCoords b R d (v s) (x s) (n s)) atTop (𝓝 q)) ↔
      EndsAtScri b R d v x n := by
  rw [scri_eq hb]
  constructor
  · rintro ⟨⟨u,y,z⟩,hy,ht⟩
    change y = 0 at hy
    subst y
    have hlim : Tendsto (fun s => (x s)⁻¹) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht.snd_nhds.fst_nhds, ?_⟩
      filter_upwards [eventually_ge_atTop a] with s hs
      exact inv_pos.mpr (h.positive s hs)
    have hrad : Tendsto x atTop atTop := by
      simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp hlim
    refine ⟨u,z,ht.congr' ?_⟩
    filter_upwards [hrad.eventually (eventually_ge_atTop 11)] with s hs
    simp only [embedCoords, shift_far b R d hs, retarded]
  · intro hend
    have hrad := radial_limit h hend
    obtain ⟨u,z,ht⟩ := hend
    refine ⟨(u,0,z),rfl,ht.congr' ?_⟩
    filter_upwards [hrad.eventually (eventually_ge_atTop 11)] with s hs
    simp only [embedCoords, shift_far b R d hs, retarded]

theorem boundary_past_eq (hb : 0 < b) (R d : ℝ) : boundaryPast b R d = causalPast b R d := by
  ext p
  constructor
  · rintro ⟨a,v,x,n,hv,hx,hn,h,ht⟩
    exact ⟨a,v,x,n,hv,hx,hn,h,(boundary_iff hb h).mp ht⟩
  · rintro ⟨a,v,x,n,hv,hx,hn,h,ht⟩
    exact ⟨a,v,x,n,hv,hx,hn,h,(boundary_iff hb h).mpr ht⟩

theorem event_horizon (hb : 0 < b) (R d : ℝ) :
    frontier (boundaryPast b R d) = {p : Event | radius p = 9} := by
  rw [boundary_past_eq hb, horizon_eq hb]

end Peng.Shell

import Peng.Horizon
import Peng.Matter
import Peng.Infinity
import Peng.Shell
import Peng.Winding
import Peng.Completion

/-! The first two certificates record the spherical reductions. The main
    theorems in Peng.Verified below also include the coordinate calculation
    of curvature, causal geometry and the attained winding period. -/
noncomputable section
namespace Peng

open Filter Topology

variable {b : ℝ}

/-- The circular null condition and the radial geodesic equation with
    coordinate time as parameter, on the equator. -/
theorem circular_null (hb : 0 < b) :
    let ω := Real.sqrt (V b 15)
    0 < ω ∧ -A b 15 + 15^2 * ω^2 = 0 ∧ dA b 15 = 2*15*ω^2 := by
  have hp := V_pos hb (show (9:ℝ) < 15 by norm_num)
  refine ⟨Real.sqrt_pos.mpr hp, ?_, ?_⟩
  · rw [Real.sq_sqrt hp.le]
    unfold V
    ring
  · rw [Real.sq_sqrt hp.le, at_ring]
    norm_num [dA, dF, H, F, dH]
    ring

/-- This lower bound on periods also covers slower (timelike) circular
    trajectories, with either sign of nonzero angular velocity. -/
theorem causal_period (hb : 0 < b) (r ω : ℝ) (hr : 9 < r) (hw : ω ≠ 0)
    (hc : r^2 * ω^2 ≤ A b r) : period b 15 ≤ 2 * Real.pi / |ω| := by
  have hr0 : 0 < r := by linarith
  have hω : |ω| ≤ Real.sqrt (V b r) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_div_iff₀ (by positivity : 0 < r^2)).mpr (by rwa [mul_comm])
  have hmin : period b 15 ≤ period b r := by
    by_cases h : r = 15
    · rw [h]
    · exact (fastest hb hr h).le
  exact hmin.trans (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hw) hω)

/-- All quantities refer to a single value of b. This includes actual
    derivatives, global minimization and the exterior energy caveat. -/
structure RingCertificate (b : ℝ) : Prop where
  positive : 0 < b
  normalized : Tendsto F atTop (𝓝 1) ∧ Tendsto (A b) atTop (𝓝 1)
  regular : ∀ r : ℝ, 9 < r → ContDiffAt ℝ 2 F r ∧ ContDiffAt ℝ 2 (A b) r ∧
    DifferentiableAt ℝ (dA b) r
  horizon : speed b 9 = 0 ∧ -(H b 9) < 0 ∧ ∀ r : ℝ, 9 < r → 0 < speed b r
  first : ∀ r : ℝ, 9 < r → HasDerivAt F (dF r) r ∧ HasDerivAt (A b) (dA b r) r
  second : HasDerivAt (dA b) ((-2/675)*(1+b)) 15
  stationary : HasDerivAt (V b) 0 15
  geodesic : let ω := Real.sqrt (V b 15)
             0 < ω ∧ -A b 15 + 15^2 * ω^2 = 0 ∧ dA b 15 = 2*15*ω^2
  unique : ∀ r : ℝ, 9 < r → r ≠ 15 → period b 15 < period b r
  minimal : ∀ r ω : ℝ, 9 < r → ω ≠ 0 → r^2 * ω^2 ≤ A b r → period b 15 ≤ 2 * Real.pi / |ω|
  density_positive : ∀ r : ℝ, 9 < r → 0 < (matter b r).rho
  local_conditions : (matter b 15).usualConditions
  observers : ∀ t x y z : ℝ, -t^2 + x^2 + y^2 + z^2 = -1 → 0 < (matter b 15).energy t x y z
  exotic : ∀ r : ℝ, 15 < r → (matter b r).rho + (matter b r).radial < 0

theorem certificate (hb : 0 < b) : RingCertificate b where
  positive := hb
  normalized := at_infinity b
  regular := exterior_regular b
  horizon := horizon_regular b hb
  first := fun _ h => ⟨F_deriv h, A_deriv b h⟩
  second := dA_ring b
  stationary := ring_stationary b
  geodesic := circular_null hb
  unique := fun _ h ne => fastest hb h ne
  minimal := causal_period hb
  density_positive := by
    intro r hr
    rw [density hb hr]
    have hr0 : 0 < r := by linarith
    positivity
  local_conditions := ring_conditions hb
  observers := every_observer hb
  exotic := fun _ h => outside_nec_fails hb h

theorem counterexample :
    RingCertificate 4 ∧ ratio 4 = Real.sqrt 3 / 2 ∧ period 4 15 < circumference 15 := by
  have hb : (0 : ℝ) < 4 := by norm_num
  have h : ratio 4 < 1 := (violation_iff hb).mpr (by norm_num)
  refine ⟨certificate hb, ?_, ?_⟩
  · have hs := ratio_sq hb
    have hp := ratio_pos hb
    have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h0 := Real.sqrt_nonneg 3
    nlinarith
  · exact (div_lt_one (by unfold circumference; positivity : 0 < circumference 15)).mp h

/-- In particular, replacing 1 in the proposed lower bound with a smaller
    positive universal constant cannot repair it in this reduced model. -/
theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, RingCertificate b ∧ 0 < ratio b ∧ ratio b < ε := by
  let b := 15 / (4 * ε^2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b, certificate hb, ratio_pos hb, ?_⟩
  have hs : ratio b ^ 2 < ε^2 := by
    rw [ratio_sq hb, div_lt_iff₀ (by positivity)]
    have hid : b * (4 * ε^2) = 15 := div_mul_cancel₀ _ (by positivity)
    nlinarith [sq_pos_of_pos hε]
  nlinarith [ratio_pos hb]

namespace Shell

open scoped ContDiff in
/-- All conclusions use the same b, inner radius R and areal width d.
    The stress statements are in the static region r > 9. -/
structure Certificate (b R d : ℝ) : Prop where
  domain : 0 < b ∧ 15 < R ∧ 0 < d
  profile : ContDiff ℝ ∞ (H b R d)
  inner : ∀ r : ℝ, r ≤ R → H b R d r = 1+b
  outer : ∀ r : ℝ, R+d ≤ r → H b R d r = 1
  smooth : ∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ F r ∧ ContDiffAt ℝ ∞ (A b R d) r
  normalized : Tendsto F atTop (𝓝 1) ∧ Tendsto (A b R d) atTop (𝓝 1)
  horizon : speed b R d 9 = 0 ∧ -(H b R d 9) < 0 ∧ ∀ r : ℝ, 9 < r → 0 < speed b R d r
  jets : ∀ r : ℝ, 9 < r → HasDerivAt F (dF r) r ∧ HasDerivAt (A b R d) (dA b R d r) r ∧
    DifferentiableAt ℝ (dA b R d) r
  geodesic : let w := Real.sqrt (V b R d 15)
             0 < w ∧ -A b R d 15 + 15^2 * w^2 = 0 ∧ dA b R d 15 = 2*15*w^2
  stationary : ∀ r : ℝ, 9 < r → (deriv (V b R d) r = 0 ↔ r = 15)
  unique : ∀ r : ℝ, 9 < r → r ≠ 15 → period b R d 15 < period b R d r
  minimal : ∀ r w : ℝ, 9 < r → w ≠ 0 → r^2*w^2 ≤ A b R d r → period b R d 15 ≤ 2*Real.pi/|w|
  density : ∀ r : ℝ, 9 < r → (matter b R d r).rho = 45/r^4 ∧ 0 < (matter b R d r).rho
  conditions : ∀ r : ℝ, 9 < r → ((matter b R d r).usualConditions ↔ r ≤ R ∨ R+d ≤ r)
  observers : ∀ r : ℝ, 9 < r → (r ≤ R ∨ R+d ≤ r) → ∀ t x y z : ℝ,
    -t^2+x^2+y^2+z^2 = -1 → 0 < (matter b R d r).energy t x y z
  exotic : ∀ r : ℝ, R < r ∧ r < R+d → (matter b R d r).rho + (matter b R d r).radial < 0
  ratio_sq : ratio b R d ^ 2 = 15 / (4 * (1+b))
  threshold : ratio b R d < 1 ↔ 11/4 < b

variable {b R d : ℝ}

theorem certificate (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) : Certificate b R d where
  domain := ⟨hb, hR, hd⟩
  profile := smooth b R d
  inner := fun _ h => inner b hd h
  outer := fun _ h => outer b hd h
  smooth := fun _ h => regular b R d h
  normalized := normalized b R hd
  horizon := horizon hb R d
  jets := fun _ h => ⟨F_deriv h, A_deriv b R d h, (second b R d h).differentiableAt⟩
  geodesic := geodesic hb hR hd
  stationary := by
    intro r hr
    obtain ⟨left, at15, right⟩ := derivative_sign hb hR hd hr
    refine ⟨fun h => ?_, at15⟩
    rcases lt_trichotomy r 15 with hl | he | hg
    · exact False.elim ((left hl).ne' h)
    · exact he
    · exact False.elim ((right hg).ne h)
  unique := fun _ h ne => fastest hb hR hd h ne
  minimal := causal_period hb hR hd
  density := by
    intro r hr
    have hp : 0 < r := by linarith
    rw [density hb R d hr]
    exact ⟨rfl, by positivity⟩
  conditions := fun _ hr => conditions_iff hb hR hd hr
  observers := fun _ hr ho => observers hb hd hr ho
  exotic := fun _ hi => inside_shell hb hR hd hi
  ratio_sq := by rw [ratio_eq b hR hd, Peng.ratio_sq hb]
  threshold := by rw [ratio_eq b hR hd, violation_iff hb]

theorem counterexample (hR : 15 < R) (hd : 0 < d) :
    Certificate 4 R d ∧ (matter 4 R d 15).usualConditions ∧
    ratio 4 R d = Real.sqrt 3 / 2 ∧ period 4 R d 15 < circumference 15 := by
  have hc := certificate (show (0:ℝ) < 4 by norm_num) hR hd
  have h := hc.threshold.mpr (by norm_num)
  exact ⟨hc, (hc.conditions 15 (by norm_num)).mpr (Or.inl hR.le),
    (ratio_eq 4 hR hd).trans Peng.counterexample.2.1,
    (div_lt_one (by unfold circumference; positivity : 0 < circumference 15)).mp h⟩

/-- A single amplitude works for every admissible position and width. -/
theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ R d : ℝ, 15 < R → 0 < d →
      Certificate b R d ∧ (matter b R d 15).usualConditions ∧
      0 < ratio b R d ∧ ratio b R d < ε := by
  obtain ⟨b, hc, hp, hs⟩ := Peng.arbitrarily_small ε hε
  refine ⟨b, hc.positive, fun R d hR hd => ?_⟩
  have cert := certificate hc.positive hR hd
  rw [ratio_eq b hR hd]
  exact ⟨cert, (cert.conditions 15 (by norm_num)).mpr (Or.inl hR.le), hp, hs⟩

end Shell

namespace Verified

open Chart Shell Set
open scoped ContDiff

/-- All conclusions in the coordinate model refer to one choice of parameters.
    These include a universal causal bound and an orbit attaining it,
    the matter read from the computed tensor, and the specified null end. -/
structure Evidence (b R d : ℝ) : Prop where
  model : Shell.Certificate b R d
  tensor : ∀ p : Point, Chart.regular p → ∀ i j,
    gEin (metric b R d) (inverse b R d) i j p = mixedStress (Shell.matter b R d p.r) i j
  density : ∀ p : Point, Chart.regular p →
    let U := rest b R d p
    0 < U Ix.t ∧ pair (metric b R d) p U U = -1 ∧
    (∀ i, act b R d p U i = -(45 / p.r^4) * U i) ∧ measured b R d p U = 45 / p.r^4
  ring : ∀ p : Point, p.r = 15 → Real.sin p.th ≠ 0 →
    (source b R d p).usualConditions ∧ measured b R d p (rest b R d p) = 1/1125 ∧
    ∀ X, pair (metric b R d) p X X = -1 → 0 < measured b R d p X
  violation : ∀ p : Point, Real.sin p.th ≠ 0 → R < p.r ∧ p.r < R + d →
    let K := radialNull b R d p
    0 < K Ix.t ∧ pair (metric b R d) p K K = 0 ∧ measured b R d p K < 0
  circles : ∀ r w φ₀ : ℝ, 9 < r →
    (futureNullGeodesic b R d (circle r w φ₀) ↔ r = 15 ∧ w^2 = Shell.V b R d 15)
  attained : IsLeast (durations b R d) (Shell.period b R d 15)
  ingoing_chart : ∀ r : ℝ, 0 < r →
    ContDiffAt ℝ ∞ (fun x => -Shell.A b R d x) r ∧
    ContDiffAt ℝ ∞ (fun x => Real.sqrt (Shell.H b R d x)) r ∧
    -Shell.A b R d r * 0 - (Real.sqrt (Shell.H b R d r))^2 = -Shell.H b R d r ∧
    -Shell.H b R d r < 0
  overlap : ∀ (v x θ φ : ℝ → ℝ) (s dv dr Dθ Dφ : ℝ), HasDerivAt v dv s →
    HasDerivAt x dr s → HasDerivAt θ Dθ s → HasDerivAt φ Dφ s → 9 < x s →
    normSq (metric b R d) (staticLift b R d v x θ φ) s =
      Shell.ingoing b R d (x s) dv dr (angular (fun t => polar (θ t) (φ t)) s)
  compactification : ∀ r : ℝ, 9 < r → R+d ≤ r → ∀ dv dr q : ℝ,
    let du := dv - (Shell.speed b R d r)⁻¹ * dr
    let dx := -dr / r^2
    (r⁻¹)^2 * Shell.ingoing b R d r dv dr q = compactPair r⁻¹ du dx du dx + q
  boundary : ContDiff ℝ ∞ compactCoeff ∧
    (∀ x, compactPair x 1 0 1 0 * compactPair x 0 1 0 1 -
      compactPair x 1 0 0 1 * compactPair x 0 1 1 0 = -1) ∧
    (∀ du dx, compactPair 0 1 0 du dx = dx) ∧
    compactPair 0 1 0 1 0 = 0 ∧ HasDerivAt (fun x : ℝ => x) 1 0
  rays : ∀ v₀ r₀ E : ℝ, 9 < r₀ → 0 < E → ∃ v x, AffineEscapes b R d v₀ r₀ E v x
  embedding : Topology.IsOpenEmbedding (embedEvent b R d)
  scri : frontier (range (embedEvent b R d)) = {q : Ambient | q.2.1 = 0}
  endpoints : boundaryPast b R d = causalPast b R d
  past : causalPast b R d = {p : Event | 9 < radius p}
  horizon : frontier (boundaryPast b R d) = {p : Event | radius p = 9}

variable {b R d : ℝ}

theorem evidence (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) : Evidence b R d where
  model := Shell.certificate hb hR hd
  tensor := fun _ h => metric_einstein hb R d h.1 h.2
  density := fun _ h => comoving hb R d h
  ring := by
    intro p hr hs
    have hp : Chart.regular p := ⟨by linarith, hs⟩
    have ho : p.r ≤ R ∨ R + d ≤ p.r := Or.inl (by linarith)
    rw [source_eq hb R d hp.1 hs]
    refine ⟨(conditions_iff hb hR hd hp.1).mpr ho, ?_, all_observers hb hd hp ho⟩
    rw [(comoving hb R d hp).2.2.2, hr]
    norm_num
  violation := fun _ hs hi => null_violation hb hR hd ⟨by linarith [hi.1], hs⟩ hi
  circles := fun _ _ _ hr => circle_unique hb hR hd hr
  attained := least_period hb hR hd
  ingoing_chart := incoming_regular hb R d
  overlap := fun _ _ _ _ _ _ _ _ _ => metric_overlap hb R d
  compactification := fun _ hr ho => conformal_pullback b hd hr ho
  boundary := ⟨compact_smooth, null_end⟩
  rays := fun v₀ _ _ => affine_escape hb R d v₀
  embedding := open_embedding hb R d
  scri := scri_eq hb R d
  endpoints := boundary_past_eq hb R d
  past := past_eq hb R d
  horizon := event_horizon hb R d

/-- The measured source comes from the actual metric. The period is the least
    elapsed time for equatorial windings in that metric. -/
theorem counterexample (hR : 15 < R) (hd : 0 < d) :
    Evidence 4 R d ∧ Shell.ratio 4 R d = Real.sqrt 3 / 2 ∧
    Shell.period 4 R d 15 < circumference 15 := by
  exact ⟨evidence (by norm_num) hR hd, (Shell.counterexample hR hd).2.2⟩

theorem arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ R d : ℝ, 15 < R → 0 < d →
      Evidence b R d ∧ 0 < Shell.ratio b R d ∧ Shell.ratio b R d < ε := by
  obtain ⟨b,hb,h⟩ := Shell.arbitrarily_small ε hε
  exact ⟨b, hb, fun R d hR hd => ⟨evidence hb hR hd, (h R d hR hd).2.2⟩⟩

end Verified
end Peng

import Peng.Connection

/-! Coordinate Ricci tensor. The differential operator acts on the
    connection functions, not on independent formal second-jet variables.
    Indices of `gRic` and `gEin` are one up, one down. -/
noncomputable section
namespace Peng.Chart

open Ix Filter Topology

def ricci (Γ : Connection) : Tensor := fun i j p =>
  sum4 fun k =>
    (part k (Γ k i j) p - part j (Γ k i k) p) +
    sum4 fun l => Γ l k l p * Γ k i j p - Γ k j l p * Γ l i k p

def raiseFirst (gi q : Tensor) : Tensor := fun i j p =>
  sum4 fun k => gi i k p * q k j p

def gRic (g gi : Tensor) : Tensor := raiseFirst gi (ricci (christoffel g gi))

def trace (q : Tensor) (p : Point) : ℝ := sum4 fun i => q i i p

def gEin (g gi : Tensor) : Tensor := fun i j p =>
  gRic g gi i j p - if i = j then trace (gRic g gi) p / 2 else 0

def regular (p : Point) : Prop := 9 < p.r ∧ Real.sin p.th ≠ 0

theorem regular_near {p : Point} (hp : regular p) (i : Ix) :
    ∀ᶠ x in 𝓝 (coord p i), regular (replaceCoord p i x) := by
  obtain ⟨hr, hs⟩ := hp
  cases i with
  | t | ph => exact Eventually.of_forall fun _ => ⟨hr, hs⟩
  | r =>
    filter_upwards [lt_mem_nhds hr] with x hx
    exact ⟨hx, hs⟩
  | th =>
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne hs] with x hx
    exact ⟨hr, hx⟩

theorem ricci_congr {Γ Δ : Connection} {p : Point} (hp : regular p)
    (h : ∀ q : Point, regular q → ∀ k i j, Γ k i j q = Δ k i j q) (i j : Ix) :
    ricci Γ i j p = ricci Δ i j p := by
  have he (k a u v : Ix) : part k (Γ a u v) p = part k (Δ a u v) p := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [regular_near hp k] with x hx
    exact h _ hx a u v
  simp only [ricci, sum4, he, h p hp]

/-- The diagonal mixed components used in the original reduction. -/
def reduced (x f df a da dda : ℝ) (i : Ix) : ℝ :=
  let c := -f*dda/(2*a) - df*da/(4*a) + f*da^2/(4*a^2)
  match i with
  | t => c - f*da/(x*a)
  | r => c - df/x
  | th | ph => (1-f)/x^2 - df/(2*x) - f*da/(2*x*a)

variable {b R d : ℝ} {p : Point}

private theorem diff_tt (b R d : ℝ) (hr : 9 < p.r) :
    deriv (fun x => F x * Shell.dA b R d x / 2) p.r =
      (dF p.r * Shell.dA b R d p.r + F p.r * deriv (Shell.dA b R d) p.r) / 2 :=
  (((F_deriv hr).mul (Shell.second b R d hr).differentiableAt.hasDerivAt).div_const 2).deriv

private theorem diff_tr (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r) :
    deriv (fun x => Shell.dA b R d x / (2 * Shell.A b R d x)) p.r =
      (deriv (Shell.dA b R d) p.r * (2 * Shell.A b R d p.r) -
        Shell.dA b R d p.r * (2 * Shell.dA b R d p.r)) / (2 * Shell.A b R d p.r)^2 := by
  have ha : 0 < Shell.A b R d p.r := mul_pos (F_pos hr) (Shell.H_pos hb R d p.r)
  have hn : (fun x => 2 * Shell.A b R d x) p.r ≠ 0 := by dsimp; positivity
  exact ((Shell.second b R d hr).differentiableAt.hasDerivAt.div
    ((Shell.A_deriv b R d hr).const_mul 2) hn).deriv

private theorem diff_sphere (hr : 9 < p.r) :
    deriv (fun x => -x * F x) p.r = -1 * F p.r + -p.r * dF p.r :=
  (((hasDerivAt_id' p.r).neg).mul (F_deriv hr)).deriv

private theorem diff_azimuth (hr : 9 < p.r) :
    deriv (fun x => -x * F x * Real.sin p.th ^ 2) p.r =
      (-1 * F p.r + -p.r * dF p.r) * Real.sin p.th ^ 2 :=
  ((((hasDerivAt_id' p.r).neg).mul (F_deriv hr)).mul_const _).deriv

private theorem diff_cot (hs : Real.sin p.th ≠ 0) :
    deriv (fun x => Real.cos x / Real.sin x) p.th =
      (-Real.sin p.th * Real.sin p.th - Real.cos p.th * Real.cos p.th) / Real.sin p.th ^ 2 :=
  ((Real.hasDerivAt_cos p.th).div (Real.hasDerivAt_sin p.th) hs).deriv

private theorem diff_polar (x : ℝ) :
    deriv (fun y => -Real.sin y * Real.cos y) x =
      -Real.cos x * Real.cos x + -Real.sin x * -Real.sin x :=
  ((Real.hasDerivAt_sin x).neg.mul (Real.hasDerivAt_cos x)).deriv

private theorem diff_inv {x : ℝ} (hx : 0 < x) :
    deriv (fun y : ℝ => y⁻¹) x = -1 / x^2 :=
  ((hasDerivAt_id' x).inv hx.ne').deriv

set_option maxHeartbeats 1500000 in
/-- All sixteen mixed components, at every regular angular coordinate.
    No precomputed formula for Ricci is assumed. -/
theorem ricci_of_symbols (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r)
    (hs : Real.sin p.th ≠ 0) (i j : Ix) :
    (diag b R d i p)⁻¹ * ricci (symbols b R d) i j p =
      if i = j then reduced p.r (F p.r) (dF p.r) (Shell.A b R d p.r)
        (Shell.dA b R d p.r) (deriv (Shell.dA b R d) p.r) i else 0 := by
  have hx : 0 < p.r := by linarith
  have hf := F_pos hr
  have ha : 0 < Shell.A b R d p.r := mul_pos hf (Shell.H_pos hb R d p.r)
  cases i <;> cases j <;>
    simp only [ricci, sum4, part, symbols, coord, replaceCoord, diag, reduced,
      diff_tt b R d hr, diff_tr hb R d hr, diff_sphere hr, diff_azimuth hr,
      diff_polar, diff_cot hs, diff_inv hx] <;>
    simp <;>
    field_simp <;> ring_nf
  all_goals simp

set_option maxHeartbeats 1700000 in
/-- The nonzero angular and radial entries are genuinely differentiable.
    In particular an identically cancelling term in Ricci never uses the
    fallback value of Lean's total derivative on a nonsmooth function. -/
theorem symbols_differentiable (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r)
    (hs : Real.sin p.th ≠ 0) (l k i j : Ix) :
    DifferentiableAt ℝ (fun x => symbols b R d k i j (replaceCoord p l x)) (coord p l) := by
  have hx : 0 < p.r := by linarith
  have hf := F_pos hr
  have ha : 0 < Shell.A b R d p.r := mul_pos hf (Shell.H_pos hb R d p.r)
  have f₁ := (F_deriv hr).differentiableAt
  have f₂ : DifferentiableAt ℝ dF p.r := by unfold dF; fun_prop (disch := positivity)
  have a₁ := (Shell.A_deriv b R d hr).differentiableAt
  have a₂ := (Shell.second b R d hr).differentiableAt
  cases k <;> cases i <;> cases j <;> simp only [symbols] <;>
      try exact differentiableAt_const _
  all_goals cases l <;> simp only [replaceCoord, coord] <;>
    fun_prop (disch := first | exact hs | positivity)

theorem christoffel_deriv (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r)
    (hs : Real.sin p.th ≠ 0) (l k i j : Ix) :
    let Γ := christoffel (metric b R d) (inverse b R d)
    HasDerivAt (fun x => Γ k i j (replaceCoord p l x)) (part l (Γ k i j) p) (coord p l) := by
  apply DifferentiableAt.hasDerivAt
  apply (symbols_differentiable hb R d hr hs l k i j).congr_of_eventuallyEq
  filter_upwards [regular_near (p := p) ⟨hr,hs⟩ l] with x hx
  exact christoffel_eq hb hx.1 hx.2 k i j

theorem metric_ricci (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r)
    (hs : Real.sin p.th ≠ 0) (i j : Ix) :
    gRic (metric b R d) (inverse b R d) i j p =
      if i = j then reduced p.r (F p.r) (dF p.r) (Shell.A b R d p.r)
        (Shell.dA b R d p.r) (deriv (Shell.dA b R d) p.r) i else 0 := by
  unfold gRic raiseFirst
  rw [contract_inverse]
  have h : ∀ q : Point, regular q → ∀ k a c,
      christoffel (metric b R d) (inverse b R d) k a c q = symbols b R d k a c q :=
    fun _ h => christoffel_eq hb h.1 h.2
  rw [ricci_congr (p := p) ⟨hr,hs⟩ h]
  exact ricci_of_symbols hb R d hr hs i j

/-- For a diagonal stress, the mixed time component is minus the density. -/
def mixedStress (s : Stress) : Ix → Ix → ℝ := fun i j =>
  if i = j then match i with
  | t => -s.rho
  | r => s.radial
  | th | ph => s.angular
  else 0

/-- The full mixed Einstein tensor computed from the chart metric agrees
    with the earlier stress formula, including all off-diagonal entries. -/
theorem metric_einstein (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r)
    (hs : Real.sin p.th ≠ 0) (i j : Ix) :
    gEin (metric b R d) (inverse b R d) i j p =
      mixedStress (Shell.matter b R d p.r) i j := by
  cases i <;> cases j <;>
    simp [gEin, trace, sum4, metric_ricci hb R d hr hs, mixedStress,
      Shell.matter, einstein, reduced] <;> ring

def source (b R d : ℝ) (p : Point) : Stress :=
  let e := gEin (metric b R d) (inverse b R d)
  ⟨-e t t p, e r r p, e th th p⟩

theorem source_eq (hb : 0 < b) (R d : ℝ) (hr : 9 < p.r) (hs : Real.sin p.th ≠ 0) :
    source b R d p = Shell.matter b R d p.r := by
  simp [source, metric_einstein hb R d hr hs, mixedStress]

end Peng.Chart

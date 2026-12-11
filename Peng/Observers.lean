import Peng.Ricci

/-! Measured energies, with the factor 8π included. The two contractions
    below use the original chart metric and the computed mixed tensor. -/
noncomputable section
namespace Peng.Chart

open Ix

abbrev Tangent := Ix → ℝ

def pair (g : Tensor) (p : Point) (X Y : Tangent) : ℝ :=
  sum4 fun i => sum4 fun j => g i j p * X i * Y j

def act (b R d : ℝ) (p : Point) (X : Tangent) : Tangent := fun i =>
  sum4 fun j => gEin (metric b R d) (inverse b R d) i j p * X j

def measured (b R d : ℝ) (p : Point) (X : Tangent) : ℝ :=
  pair (metric b R d) p X (act b R d p X)

def rest (b R d : ℝ) (p : Point) : Tangent
  | t => (Real.sqrt (Shell.A b R d p.r))⁻¹
  | _ => 0

def radialNull (b R d : ℝ) (p : Point) : Tangent
  | t => 1
  | r => Real.sqrt (Shell.A b R d p.r * F p.r)
  | _ => 0

variable {b R d : ℝ} {p : Point}

theorem pair_formula (b R d : ℝ) (p : Point) (X Y : Tangent) :
    pair (metric b R d) p X Y =
      -Shell.A b R d p.r * X t * Y t + (F p.r)⁻¹ * X r * Y r +
      p.r^2 * X th * Y th + p.r^2 * Real.sin p.th ^ 2 * X ph * Y ph := by
  simp [pair, sum4, metric, diag]

theorem act_formula (hb : 0 < b) (R d : ℝ) (hp : regular p) (X : Tangent) (i : Ix) :
    act b R d p X i = mixedStress (Shell.matter b R d p.r) i i * X i := by
  cases i <;> simp [act, sum4, metric_einstein hb R d hp.1 hp.2, mixedStress]

/-- A timelike, future, unit eigenvector and its measured density. -/
theorem comoving (hb : 0 < b) (R d : ℝ) (hp : regular p) :
    let U := rest b R d p
    0 < U t ∧ pair (metric b R d) p U U = -1 ∧
    (∀ i, act b R d p U i = -(45 / p.r^4) * U i) ∧
    measured b R d p U = 45 / p.r^4 := by
  have ha : 0 < Shell.A b R d p.r := mul_pos (F_pos hp.1) (Shell.H_pos hb R d p.r)
  have he : ∀ i, act b R d p (rest b R d p) i = -(45 / p.r^4) * rest b R d p i := by
    intro i
    rw [act_formula hb R d hp]
    cases i <;> simp [mixedStress, rest, Shell.density hb R d hp.1]
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr ha), ?_, he, ?_⟩
  · simp [pair_formula, rest]
    field_simp
    rw [Real.sq_sqrt ha.le]
  · unfold measured
    rw [pair_formula]
    simp only [he]
    simp [rest]
    field_simp
    rw [Real.sq_sqrt ha.le]

/-- Any unit timelike observer, with arbitrary angular and radial motion,
    measures strictly positive density on either plateau and its joins. -/
theorem all_observers (hb : 0 < b) (hd : 0 < d) (hp : regular p)
    (ho : p.r ≤ R ∨ R + d ≤ p.r) (X : Tangent) (hu : pair (metric b R d) p X X = -1) :
    0 < measured b R d p X := by
  have hr : 0 < p.r := by linarith [hp.1]
  let w := p.r^2 * (X th)^2 + p.r^2 * Real.sin p.th^2 * (X ph)^2
  have hw : 0 ≤ w := by unfold w; positivity
  have hf : measured b R d p X =
      45 / p.r^4 * (-pair (metric b R d) p X X + 2*w) := by
    simp [measured, pair_formula, act_formula hb R d hp, Shell.off_shell hb hd hp.1 ho,
      mixedStress, w]
    ring
  rw [hf, hu]
  exact mul_pos (by positivity) (by linarith)

/-- An explicit nonzero future null vector witnesses the failure of NEC
    at every regular chart point in the open transition. -/
theorem null_violation (hb : 0 < b) (hR : 15 < R) (hd : 0 < d) (hp : regular p)
    (hi : R < p.r ∧ p.r < R + d) :
    let K := radialNull b R d p
    0 < K t ∧ pair (metric b R d) p K K = 0 ∧ measured b R d p K < 0 := by
  have hf := F_pos hp.1
  have ha : 0 < Shell.A b R d p.r := mul_pos hf (Shell.H_pos hb R d p.r)
  have hs : (F p.r)⁻¹ * Real.sqrt (Shell.A b R d p.r * F p.r) *
      Real.sqrt (Shell.A b R d p.r * F p.r) = Shell.A b R d p.r := by
    rw [mul_assoc, ← sq, Real.sq_sqrt (mul_pos ha hf).le]
    field_simp
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simp [pair_formula, radialNull, hs]
  · have hm := mul_neg_of_pos_of_neg ha (Shell.inside_shell hb hR hd hi)
    apply lt_of_eq_of_lt _ hm
    simp [measured, pair_formula, act_formula hb R d hp, mixedStress, radialNull]
    linear_combination (Shell.matter b R d p.r).radial * hs

end Peng.Chart

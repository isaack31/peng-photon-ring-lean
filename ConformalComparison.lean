import Peng

/-!
# Conformal Schwarzschild metrics and the shell family

We compare the period divided by the local circumference at the photon ring.
The conformal formulas use the effective Einstein source, with the factor
8π included in every stress component. The shell statements retain the
coordinate certificate in `Peng.Verified.Evidence`.
-/

noncomputable section
namespace Peng.Comparison

/-! ## Modesto and Rachwał (115), also Bambi et al. (21)

The metric multiplier is `(1 + ℓ² / s²)²`. At the ring `s = 3M`, write
`z = ℓ² / (9M²)`. Only the period ratio agrees with the shell example.
-/

def ratio (z : ℝ) : ℝ := Real.sqrt 3 / (1 + z)

def density (M z : ℝ) : ℝ := 4 * z^2 / (27 * M^2 * (1 + z)^4)

def tangentialNEC (M ℓ s : ℝ) : ℝ :=
  4 * ℓ^2 * s * (s - 3*M) / (s^2 + ℓ^2)^3

theorem same_ratio (M R d : ℝ) (hM : 0 < M) (hR : 15 < R) (hd : 0 < d) :
    0 < density M 1 ∧ ratio 1 = Shell.ratio 4 R d ∧ Verified.Evidence 4 R d := by
  obtain ⟨cert, hratio, _⟩ := Verified.counterexample hR hd
  exact ⟨by unfold density; positivity, by norm_num [ratio, hratio], cert⟩

theorem conformal_small (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ 0 < density M z ∧ 0 < ratio z ∧ ratio z < ε := by
  let z := Real.sqrt 3 / ε
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z, hz, by unfold density; positivity, by unfold ratio; positivity, ?_⟩
  exact (div_lt_comm₀ (by positivity : 0 < 1 + z) hε).mpr (lt_one_add z)

/-- The derivative of the areal radius at the horizon is `1 - 9z/4`. -/
theorem increasing_radius_obstruction (z : ℝ) (hz : 0 < z)
    (hu : 0 ≤ 1 - 9*z/4) : 1 < ratio z := by
  have h : (13 : ℝ) / 9 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [ratio, lt_div_iff₀ (by positivity)]
  linarith

theorem tangential_violation (M ℓ s : ℝ) (hM : 0 < M) (hℓ : 0 < ℓ)
    (lo : 2*M < s) (hi : s < 3*M) : tangentialNEC M ℓ s < 0 := by
  have hs : 0 < s := (mul_pos (by norm_num) hM).trans lo
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
    (sub_neg.mpr hi)) (by positivity)

/-! ## Modesto and Rachwał (117) with exponent five

Here `y = (ℓ / (3M))⁵`. The energy conditions are evaluated at the ring.
-/

def ratio5 (y : ℝ) : ℝ := Real.sqrt (3 / (1 + y))

def density5 (M y : ℝ) : ℝ := 5 * y * (y - 4) / (36 * M^2 * (1 + y)^3)

def stress5 (M y : ℝ) : Stress :=
  let e := density5 M y
  ⟨e, e, -e⟩

private theorem ring_conditions {e : ℝ} (he : 0 < e) :
    (Stress.mk e e (-e)).usualConditions := by
  simp [Stress.usualConditions, abs_of_pos he, he.le, ← two_mul]

theorem exponent_five_ring (M ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∃ y : ℝ, 4 < y ∧ 0 < (stress5 M y).rho ∧ (stress5 M y).usualConditions ∧
      0 < ratio5 y ∧ ratio5 y < ε := by
  let y := 4 + 3 / ε^2
  have hy : 4 < y := lt_add_of_pos_right _ (by positivity)
  have hy₀ : 0 < y := by unfold y; positivity
  have he : 0 < density5 M y := by
    have := sub_pos.mpr hy
    unfold density5
    positivity
  refine ⟨y, hy, he, ring_conditions he, by unfold ratio5; positivity, ?_⟩
  rw [ratio5, Real.sqrt_lt' hε, div_lt_comm₀ (by positivity) (by positivity)]
  unfold y
  linarith

/-- One amplitude works for every allowed shell location and width. -/
theorem shell_localization (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ R d : ℝ, 15 < R → 0 < d →
      Verified.Evidence b R d ∧
      (0 < Shell.ratio b R d ∧ Shell.ratio b R d < ε) ∧
      ∀ r : ℝ, 9 < r →
        ((Shell.matter b R d r).usualConditions ↔ r ≤ R ∨ R + d ≤ r) := by
  obtain ⟨b, hb, h⟩ := Verified.arbitrarily_small ε hε
  refine ⟨b, hb, fun R d hR hd => ?_⟩
  obtain ⟨cert, small⟩ := h R d hR hd
  exact ⟨cert, small, cert.model.conditions⟩

/-! ## From the published factors to the ring data

Use `u = s / (3M)`, so the ring is at `u = 1`. Here `S` multiplies the
Schwarzschild metric, i.e. `S = Ω²`. The two functions below encode the
spherical reduction. The Einstein tensor calculation is external to this
module. Lean differentiates both profiles and evaluates the reduction.
-/

def ringRatio (S : ℝ → ℝ) : ℝ := Real.sqrt (3 / S 1)

def ringStress (M : ℝ) (S : ℝ → ℝ) : Stress :=
  let a := S 1
  let b := deriv S 1
  let c := deriv (deriv S) 1
  let e := (3*b^2 - 4*a*(c + 3*b)) / (108*M^2*a^3)
  let p := b*(4*a + b) / (36*M^2*a^3)
  ⟨e, p, -e⟩

def factor (z u : ℝ) : ℝ := (1 + z / u^2)^2

def factor5 (y u : ℝ) : ℝ := 1 + y / u^5

private theorem tail_deriv (n : ℕ) (z : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => z / x^(n+1)) (-(n+1 : ℝ) * z / u^(n+2)) u := by
  convert (hasDerivAt_const u z).div ((hasDerivAt_id' u).pow (n+1))
    (by change u^(n+1) ≠ 0; positivity) using 1
  simp [pow_succ]
  field_simp
  ring

private theorem factor_deriv (z : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (factor z) (2 * (1 + z / u^2) * (-2*z / u^3)) u := by
  convert ((tail_deriv 1 z hu).const_add 1).pow 2 using 1
  norm_num

theorem factor_data {M z : ℝ} (hM : 0 < M) (hz : 0 < z) :
    ringRatio (factor z) = ratio z ∧ (ringStress M (factor z)).rho = density M z := by
  have h₁ := (factor_deriv z zero_lt_one).deriv
  have h₂ : deriv (deriv (factor z)) 1 = 12*z + 20*z^2 := by
    have h := ((((tail_deriv 1 z zero_lt_one).const_add 1).const_mul 2).mul
      (tail_deriv 2 (-2*z) zero_lt_one))
    have hed : deriv (factor z) =ᶠ[nhds 1]
        fun u => 2 * (1 + z / u^2) * (-2*z / u^3) :=
      (lt_mem_nhds zero_lt_one).mono fun _ hu => (factor_deriv z hu).deriv
    rw [hed.deriv_eq]
    exact h.deriv.trans (by norm_num; ring)
  constructor
  · simp [ringRatio, factor, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (by positivity : 0 ≤ 1 + z), ratio]
  · simp only [ringStress, h₂, h₁, factor, density, one_pow, div_one]
    field_simp
    ring

theorem factor5_data {M y : ℝ} (hM : 0 < M) (hy : 0 < y) :
    ringRatio (factor5 y) = ratio5 y ∧ ringStress M (factor5 y) = stress5 M y := by
  have h₁ : ∀ u : ℝ, 0 < u → deriv (factor5 y) u = -5*y / u^6 := by
    intro u hu
    convert ((tail_deriv 4 y hu).const_add 1).deriv using 1
    norm_num
  have h₂ : deriv (deriv (factor5 y)) 1 = 30*y := by
    have hed : deriv (factor5 y) =ᶠ[nhds 1] fun u => -5*y / u^6 :=
      (lt_mem_nhds zero_lt_one).mono h₁
    rw [hed.deriv_eq, (tail_deriv 5 (-5*y) zero_lt_one).deriv]
    norm_num
    ring
  constructor
  · simp [ringRatio, factor5, ratio5]
  · simp only [ringStress, h₂, h₁ 1 zero_lt_one, factor5, stress5, density5,
      one_pow, div_one, Stress.mk.injEq, neg_inj]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The derivative of `R/(3M)` with respect to `u` equals `dR/ds`. -/
theorem horizon_derivative (z : ℝ) (hz : 0 < z) :
    HasDerivAt (fun u => u * Real.sqrt (factor z u)) (1 - 9*z/4) (2/3) := by
  have hp : 0 < factor z (2/3) := by unfold factor; positivity
  convert (hasDerivAt_id' (2/3 : ℝ)).mul
    ((factor_deriv z (by norm_num : (0 : ℝ) < 2/3)).sqrt hp.ne') using 1
  simp only [factor, Real.sqrt_sq (by positivity : 0 ≤ 1 + z / (2/3)^2)]
  field_simp
  ring

/-- Spherical reduction of 8π(ρ + p⊥) at any exterior radius. -/
def angularSum (M : ℝ) (S : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 - u) * deriv S u / (9 * M^2 * u^2 * (S u)^2)

theorem angular_sum {M ℓ s : ℝ} (hM : 0 < M) (hℓ : 0 < ℓ) (hs : 2*M < s) :
    angularSum M (factor (ℓ^2 / (9*M^2))) (s / (3*M)) = tangentialNEC M ℓ s := by
  have hs₀ : 0 < s := (mul_pos (by norm_num) hM).trans hs
  have hu : 0 < s / (3*M) := by positivity
  rw [angularSum, (factor_deriv _ hu).deriv, factor, tangentialNEC]
  field_simp
  ring

end Peng.Comparison

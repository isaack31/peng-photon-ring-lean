import Peng.Shell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Coordinate chart for the smooth shell. The time and azimuthal
    coordinates are retained even though the metric is independent of them.
    All geometric statements below are restricted to the regular chart. -/
noncomputable section
namespace Peng.Chart

open Peng.Shell

inductive Ix where
  | t | r | th | ph
  deriving DecidableEq, Repr

open Ix

structure Point where
  t : ℝ
  r : ℝ
  th : ℝ
  ph : ℝ

def coord (p : Point) : Ix → ℝ
  | t => p.t
  | r => p.r
  | th => p.th
  | ph => p.ph

def replaceCoord (p : Point) (i : Ix) (x : ℝ) : Point :=
  match i with
  | t => {p with t := x}
  | r => {p with r := x}
  | th => {p with th := x}
  | ph => {p with ph := x}

def part (i : Ix) (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun x => f (replaceCoord p i x)) (coord p i)

def sum4 (u : Ix → ℝ) : ℝ := u t + u r + u th + u ph

abbrev Tensor := Ix → Ix → Point → ℝ
abbrev Connection := Ix → Ix → Ix → Point → ℝ

def diag (b R d : ℝ) (i : Ix) (p : Point) : ℝ :=
  match i with
  | t => -Shell.A b R d p.r
  | r => (F p.r)⁻¹
  | th => p.r^2
  | ph => p.r^2 * Real.sin p.th ^ 2

def metric (b R d : ℝ) : Tensor :=
  fun i j p => if i = j then diag b R d i p else 0

def inverse (b R d : ℝ) : Tensor :=
  fun i j p => if i = j then (diag b R d i p)⁻¹ else 0

def christoffel (g gi : Tensor) : Connection :=
  fun k i j p => sum4 fun l =>
    gi k l p * (part i (g l j) p + part j (g l i) p - part l (g i j) p) / 2

/-- Sparse normal form, to be proved from the metric before differentiation. -/
def symbols (b R d : ℝ) : Connection := fun k i j p =>
  match k, i, j with
  | t, t, r | t, r, t => Shell.dA b R d p.r / (2 * Shell.A b R d p.r)
  | r, t, t => F p.r * Shell.dA b R d p.r / 2
  | r, r, r => -dF p.r / (2 * F p.r)
  | r, th, th => -p.r * F p.r
  | r, ph, ph => -p.r * F p.r * Real.sin p.th ^ 2
  | th, r, th | th, th, r | ph, r, ph | ph, ph, r => p.r⁻¹
  | th, ph, ph => -Real.sin p.th * Real.cos p.th
  | ph, th, ph | ph, ph, th => Real.cos p.th / Real.sin p.th
  | _, _, _ => 0

end Peng.Chart

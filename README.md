# A photon-ring period bound and a distant shell of anisotropic stress

Emile BUNEL HORRIERE · Research preprint · 12 December 2026

[Paper](output/pdf/photon-ring.pdf) · [Comparison with the 2016 metrics](output/pdf/comparison-en.pdf) · [Lean proofs](Peng.lean) · [Software archive 1.1.0](https://doi.org/10.5281/zenodo.25117553) · [Français](README.fr.md)

Does nonnegative energy density at a photon ring imply that its shortest orbital period measured at infinity is at least its proper circumference? [Peng's conjecture (19)](https://arxiv.org/pdf/2612.07848v1#page=4) asks this for stationary axisymmetric black holes, in units with $G=c=1$.

The example here is static and spherically symmetric. Its ADM mass, electric charge, horizon area and photon-ring circumference stay fixed. A smooth shell of anisotropic stress changes the rate of the inner clock relative to infinity. With amplitude $b>0$, the period-to-circumference ratio is

$$
\frac{T_{\min}}{L_{\mathrm{ph}}}=\sqrt{\frac{15}{4(1+b)}}.
$$

At $b=4$ the ratio is $\sqrt{3}/2$. For any $\varepsilon>0$, choosing $b=15/(4\varepsilon^2)$ makes the ratio smaller than $\varepsilon$ for every shell location $R>15$ and width $d>0$.

## Physical scope

The outer horizon is at areal radius 9 and the unique exterior photon sphere is at 15. The effective static density obeys $8\pi\rho=45/r^4$ throughout the exterior.

| Region | Energy conditions |
| --- | --- |
| From just outside the horizon through $R$, and from $R+d$ to infinity | The null, weak, dominant and strong conditions hold. The effective stress is Maxwell stress. |
| Open shell $R<r<R+d$ | The radial null sum $\rho+p_r$ is strictly negative. All four conditions fail. |

The construction addresses the literal local-density hypothesis. It leaves Peng's theorems for the one-function static metric, Kerr–Newman and Gürses–Gürsey rings intact. The residual stress has no established stable microscopic source. The local speed of light remains one.

[Modesto and Rachwał (2016)](https://arxiv.org/pdf/1605.04173v1#page=21) and [Bambi, Modesto and Rachwał (2016)](https://arxiv.org/pdf/1611.00865v1#page=5) supplied conformal metrics from which arbitrarily small ratios also follow when interpreted in general relativity. The sign of the effective density is discussed in [Lan, Miao and Zang (2022), Eq. (78)](https://link.springer.com/article/10.1140/epjc/s10052-022-10200-8#Equ78).

At fixed mass the conformal family changes the circumference at constant period. The shell family changes the period at constant circumference and keeps the entire violation region arbitrarily far from the ring. Sections 5 and 6 of the paper derive the comparison. No claim of priority is made.

## Formal results

| Claim | Lean entry point |
| --- | --- |
| Exact example and uniform small ratios for the same metric and matter model | [`Peng.Verified.counterexample` and `arbitrarily_small`](Peng.lean#L243) |
| The four conditions hold exactly outside the open shell, uniformly in its position and width | [`Peng.Comparison.shell_localization`](ConformalComparison.lean) |
| Connection, Ricci tensor and mixed Einstein tensor on the regular exterior chart | [Chart](Peng/Chart.lean), [connection](Peng/Connection.lean), [curvature](Peng/Ricci.lean#L166) |
| Static and moving observers, radial null witness | [Observers](Peng/Observers.lean) |
| Unique circular null geodesic and minimum over exterior equatorial windings of variable radius | [Orbit](Peng/Orbit.lean), [winding](Peng/Winding.lean) |
| Barrier for causal curves, escaping rays, conformal end and event horizon | [Causality](Peng/Causal.lean), [escape](Peng/Escape.lean), [completion](Peng/Completion.lean) |
| Conformal profiles, ring stress, areal-radius obstruction and angular null sum | [`Peng.Comparison`](ConformalComparison.lean) |
| A sufficient exterior condition in static spherical symmetry | [`PengReview.exterior_condition_suffices`](RelecturePeng.lean#L103) |

For the shell, Lean computes the tensor from the metric on the chart $r>9$, $\sin\theta\ne0$. The causal argument uses locally absolutely continuous curves and the specified future end at $1/r=0$ in the ingoing model. The geometric interpretation, rotation to an equatorial plane and integral estimates are analytic arguments in the paper.

For the 2016 comparison, Lean differentiates the conformal profiles and evaluates reduced stress formulas. [A four-dimensional calculation](check_geometry.py) and [a spherical reduction in proper radial distance](check_comparison.py) check the curvature formulas independently of Lean. The reduced conformal formulas are the boundary of this formalization.

## Reproduction

Use Git, [Elan](https://github.com/leanprover/elan), a POSIX shell and [uv](https://docs.astral.sh/uv/). The repository pins Lean and Mathlib 4.24.0 and SymPy 1.14.0. From the repository root, download the required Mathlib cache and run the checks.

```sh
lake exe cache get Mathlib.Analysis.BoundedVariation Mathlib.Analysis.Calculus.ContDiff.Operations Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Inv Mathlib.Analysis.Calculus.Deriv.Inverse Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.SpecialFunctions.ExpDeriv Mathlib.Analysis.SpecialFunctions.SmoothTransition Mathlib.Analysis.SpecialFunctions.Sqrt Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.MeasureTheory.Function.AbsolutelyContinuous Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.Tactic.FieldSimp Mathlib.Tactic.FunProp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.Ring Mathlib.Topology.Algebra.Order.Field
./verify.sh
```

If the local toolchain lacks the static libraries needed by `lake exe cache`, use `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get` with the same module list after fetching the dependencies. Without uv, install SymPy 1.14.0 in the active Python 3.10+ environment.

The build treats Lean warnings as errors. [Audit.lean](Audit.lean) and [RelecturePeng.lean](RelecturePeng.lean) check 81 declarations against the allow-list `propext`, `Classical.choice`, `Quot.sound`. The two principal shell theorems are also checked for dependencies on 13 declarations of the earlier rational model. The two SymPy scripts perform 40 and 47 exact checks, respectively.

With Tectonic installed, run `uv run --script paper/render.py` to rebuild the English paper and both comparison notes. The vector plots come from the analytic functions. Use `--sources DIR` to export the English LaTeX source and its figure files.

## Authorship and licensing

The author directed the investigation, reviewed the outputs and used Lean to verify the formal statements. OpenAI Codex and GPT-6.3 Astra assisted with construction, reasoning, literature searches, programming, writing and review. An earlier draft received informal human review. This preprint has not undergone journal peer review.

The [MIT license](LICENSE-CODE) covers the Lean sources and software scripts. The article, technical notes and their PDFs are separate from that software license. [All software versions](https://doi.org/10.5281/zenodo.25108626) are archived on Zenodo.

import ConformalComparison
import Lean.Util.CollectAxioms

-- Print the entry points, then enforce the same allow-list on every result.
#print axioms Peng.Verified.counterexample
#print axioms Peng.Verified.arbitrarily_small
#print axioms Peng.Comparison.shell_localization
#print axioms Peng.Comparison.factor_data
#print axioms Peng.Comparison.factor5_data

open Lean in
run_cmd do
  for name in [``Peng.counterexample, ``Peng.arbitrarily_small, ``Peng.no_exit,
      ``Peng.violation_iff, ``Peng.causal_period, ``Peng.ring_matter,
      ``Peng.exterior_regular, ``Peng.at_infinity, ``Peng.every_observer,
      ``Peng.density, ``Peng.radial_sum, ``Peng.outside_nec_fails,
      ``Peng.Shell.certificate, ``Peng.Shell.counterexample, ``Peng.Shell.arbitrarily_small,
      ``Peng.Shell.no_exit, ``Peng.Shell.flat, ``Peng.Shell.falling, ``Peng.Shell.off_shell,
      ``Peng.Shell.derivative_sign,
      ``Peng.Chart.inverse_metric, ``Peng.Chart.metric_inverse,
      ``Peng.Chart.metric_deriv, ``Peng.Chart.christoffel_eq,
      ``Peng.Chart.christoffel_deriv, ``Peng.Chart.metric_ricci,
      ``Peng.Chart.metric_einstein, ``Peng.Chart.source_eq,
      ``Peng.Chart.comoving, ``Peng.Chart.all_observers,
      ``Peng.Chart.null_violation, ``Peng.Chart.circle_unique,
      ``Peng.Chart.orbit_at_ring, ``Peng.Chart.angular_polar,
      ``Peng.Chart.metric_overlap, ``Peng.Chart.one_turn,
      ``Peng.Chart.equatorial_speed, ``Peng.Chart.winding_period,
      ``Peng.Chart.least_period, ``Peng.Shell.radial_frame,
      ``Peng.Shell.futureCausal.bounds, ``Peng.Shell.ac_nonincrease,
      ``Peng.Shell.no_exit_ac, ``Peng.Shell.no_exit_locallyLipschitz,
      ``Peng.Shell.escape, ``Peng.Shell.affine_escape,
      ``Peng.Shell.incoming_regular, ``Peng.Shell.transition_deriv,
      ``Peng.Shell.static_ingoing, ``Peng.Shell.conformal_pullback,
      ``Peng.Shell.compact_smooth, ``Peng.Shell.compact_slope,
      ``Peng.Shell.null_end, ``Peng.Shell.end_limit,
      ``Peng.Shell.radial_limit, ``Peng.Shell.past_eq,
      ``Peng.Shell.horizon_eq, ``Peng.Shell.shift_smooth,
      ``Peng.Shell.open_embedding, ``Peng.Shell.physical_image,
      ``Peng.Shell.scri_eq, ``Peng.Shell.boundary_iff,
      ``Peng.Shell.boundary_past_eq, ``Peng.Shell.event_horizon,
      ``Peng.Verified.evidence,
      ``Peng.Verified.counterexample, ``Peng.Verified.arbitrarily_small,
      ``Peng.Shell.frontier_superlevel,
      ``Peng.Comparison.same_ratio, ``Peng.Comparison.conformal_small,
      ``Peng.Comparison.increasing_radius_obstruction, ``Peng.Comparison.tangential_violation,
      ``Peng.Comparison.exponent_five_ring, ``Peng.Comparison.shell_localization,
      ``Peng.Comparison.factor_data, ``Peng.Comparison.factor5_data,
      ``Peng.Comparison.horizon_derivative, ``Peng.Comparison.angular_sum] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked {name} : {used}"

/- Check that the two shell proofs do not appeal to the rational profile.
   Follow project constants in both definitions and proof terms. -/
namespace ProfileAudit
open Lean

private partial def dependencies (env : Environment) (name : Name)
    (seen : Std.HashSet Name) : Std.HashSet Name := Id.run do
  if seen.contains name then return seen
  unless (`Peng).isPrefixOf name || name.toString.startsWith "_private.Peng" do return seen
  let some decl := env.find? name | return seen
  let mut result := seen.insert name
  for dep in decl.getUsedConstantsAsSet do
    result := dependencies env dep result
  return result

run_cmd do
  let env ← getEnv
  let legacy := [``Peng.RingCertificate, ``Peng.certificate, ``Peng.counterexample,
    ``Peng.arbitrarily_small, ``Peng.at_infinity, ``Peng.matter, ``Peng.H, ``Peng.A,
    ``Peng.V, ``Peng.dH, ``Peng.dA, ``Peng.period, ``Peng.ratio]
  for name in [``Peng.Verified.counterexample, ``Peng.Verified.arbitrarily_small] do
    let used := dependencies env name {}
    for dep in legacy do
      if used.contains dep then throwError "{name} still depends on {dep}"
    logInfo m!"{name} does not use any of the {legacy.length} legacy declarations"

end ProfileAudit

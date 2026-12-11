import Peng
import Lean.Util.CollectAxioms

#print axioms Peng.counterexample
#print axioms Peng.arbitrarily_small
#print axioms Peng.no_exit
#print axioms Peng.Shell.certificate
#print axioms Peng.Shell.counterexample
#print axioms Peng.Shell.arbitrarily_small
#print axioms Peng.Shell.no_exit

#print axioms Peng.Chart.metric_einstein
#print axioms Peng.Chart.least_period
#print axioms Peng.Shell.affine_escape
#print axioms Peng.Shell.horizon_eq
#print axioms Peng.Shell.event_horizon
#print axioms Peng.Verified.counterexample
#print axioms Peng.Verified.arbitrarily_small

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
      ``Peng.Verified.counterexample, ``Peng.Verified.arbitrarily_small] do
    let used ← collectAxioms name
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for ax in used do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {name}"
    logInfo m!"Checked {name} : {used}"

"""Add the compact-envelope implication to the existing stationary-jet extraction."""
from pathlib import Path
import stationary_density as density
p=Path(__file__).resolve().parent
work=p.parent
density.ROOTS = list(dict.fromkeys([*density.ROOTS, 'K_neg_coeff', 'amplitude_constant_of_dense_stationaryMaximum']))
density.TARGET = density.TARGET.replace('#print axioms dense_stationaryMaximum_of_midpoint_jets', """
theorem scalar_amplitude_of_midpoint_jets {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (jets : MidpointJetEquations Ω C) : ∃ a : ℝ, ∀ p ∈ Ω, amplitude (C p) = a :=
  amplitude_constant_of_dense_stationaryMaximum hΩ conn hC
    (dense_stationaryMaximum_of_midpoint_jets hΩ hC jets)
#print axioms scalar_amplitude_of_midpoint_jets""")
if __name__ == '__main__':
    density.run(p/'F7.lean',work/'abstract-trajectory-graph/source-locations.json',work/'native-graph/native-exact-reachable.jsonl.gz',work/'packaging',p/'StationaryDensity.lean')

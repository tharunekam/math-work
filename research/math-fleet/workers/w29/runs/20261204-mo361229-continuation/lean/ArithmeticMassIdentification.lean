namespace ProfiniteDomain.RealPointMass

/-- With one arithmetic base dimension, the model weight is the intrinsic
closed-point weight in the successor dimension. -/
theorem normalizedMass_succ_eq_model_mass (T : Type) [CommRing T] (d : ℕ) :
    normalizedMass T (d+1) = (fun t : ℝ =>
      (∑' m : MaximalSpectrum T, ArithmeticGlobalMass.pointWeight T d t m) / Real.log (1/t)) := by
  funext t
  simp only [normalizedMass, ArithmeticGlobalMass.pointWeight, Nat.cast_add, Nat.cast_one]

end ProfiniteDomain.RealPointMass

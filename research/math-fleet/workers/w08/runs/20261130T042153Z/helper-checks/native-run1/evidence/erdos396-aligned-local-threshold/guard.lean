namespace Research.Erdos396.AlignedLocalThreshold.Guards

theorem exact_aligned_local_counterexample :
    (2743489034562276000 : ℕ) ∣
      134331613814595916924579668740094717436029261599999 + 1 ∧
    ((134331613814595916924579668740094717436029261599999 : ℕ).descFactorial 19).factorization 23 = 19 ∧
    (134331613814595916924579668740094717436029261599999 : ℕ).centralBinom.factorization 23 = 19 ∧
    2 * (134331613814595916924579668740094717436029261599999 : ℕ) < 23 ^ 38 :=
  _root_.Research.Erdos396.AlignedLocalThreshold.exact_aligned_local_counterexample

end Research.Erdos396.AlignedLocalThreshold.Guards

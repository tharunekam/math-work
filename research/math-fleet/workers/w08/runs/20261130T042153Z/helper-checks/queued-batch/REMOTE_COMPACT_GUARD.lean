namespace Research.Erdos396.CompactCounterexample.Guards

theorem centralBinom_valuation_seventeen :
    (9541773125 : ℕ).centralBinom.factorization 17 = 0 :=
  _root_.Research.Erdos396.CompactCounterexample.centralBinom_valuation_seventeen

theorem power_four_dvd_offset :
    (17 : ℕ) ^ 4 ∣ 9541773125 - 1 :=
  _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_offset

theorem power_four_dvd_window :
    (17 : ℕ) ^ 4 ∣ (9541773125 : ℕ).descFactorial 3 :=
  _root_.Research.Erdos396.CompactCounterexample.power_four_dvd_window

theorem window_not_dvd_centralBinom :
    ¬ (9541773125 : ℕ).descFactorial 3 ∣
      (9541773125 : ℕ).centralBinom :=
  _root_.Research.Erdos396.CompactCounterexample.window_not_dvd_centralBinom

end Research.Erdos396.CompactCounterexample.Guards

example (d : ℕ) (hd : 0 < d) :
    _root_.A086811Review.normalizedCyclotomicUnit d =
      ∏ e ∈ d.divisors,
        _root_.A086811Review.oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e) :=
  _root_.A086811Review.normalizedCyclotomicUnit_eq_moebius_product d hd

example (d : ℕ) (hd : 0 < d) :
    (_root_.A086811Review.normalizedCyclotomic d : PowerSeries ℤ) =
      ∏ e ∈ d.divisors,
        (((_root_.A086811Review.oneSubPowUnit e ^ ArithmeticFunction.moebius (d / e)) :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) :=
  _root_.A086811Review.normalizedCyclotomic_series_eq_moebius_product d hd

example (d n : ℕ) (hn : 2 ≤ n) :
    PowerSeries.coeff n
        (_root_.A086811Review.normalizedCyclotomicUnit d : PowerSeries ℤ) =
      (Polynomial.cyclotomic d ℤ).coeff n :=
  _root_.A086811Review.normalizedCyclotomicUnit_coeff_eq d n hn

example (e : ℕ) (he : 0 < e) :
    (_root_.A086811Review.oneSubPowUnit e : PowerSeries ℤ) =
      1 - PowerSeries.X ^ e :=
  _root_.A086811Review.oneSubPowUnit_coe_of_pos he

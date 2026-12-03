example {ι : Type*}
    (J : _root_.Finset ι) (ν : ι → ℤ) (m : ι → ℕ) :
    _root_.OMA.Research.A086811.symmetrizedContribution J ν m =
      _root_.OMA.Research.A086811.symmetrizedContribution
        (J.filter (fun i => 0 < m i)) ν m :=
  _root_.A086811Review.symmetrizedContribution_filter_pos J ν m

example {ι : Type*}
    (M n : ℕ) (J : _root_.Finset ι) (w m : ι → ℕ)
    (hM : 0 < M)
    (hweights : ∀ i ∈ J, 0 < w i)
    (hsum : (∑ i ∈ J, w i * m i) = n)
    (hn : 5 ≤ n)
    (hprimes : ∀ p : ℕ, p.Prime → Odd p → p ≤ n → p ∣ M) :
    Even (∑ d ∈ M.divisors, ((M / d : ℕ) : ℤ) *
      _root_.OMA.Research.A086811.symmetrizedContribution J
        (fun i => if w i ∣ d then
          _root_.ArithmeticFunction.moebius (d / w i) else (0 : ℤ)) m) :=
  _root_.A086811Review.indexed_partition_contribution_weighted_sum_even
    M n J w m hM hweights hsum hn hprimes

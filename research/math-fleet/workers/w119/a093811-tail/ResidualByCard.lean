
/-! An upper bound for every cofactor omitted by the finite W244 scan. -/
namespace OMA.A093811Tail
open Finset

theorem residualByDivisorCount {n K s : ℕ} (hs : s≤K) (hn : n<10^K) :
    (∑ q∈n.divisors.filter (10^s<·), weight (n/q)) ≤
      (n.divisors.card - (n.divisors.filter (·≤10^s)).card)*9^(K-s) := by
  have powSplit : (10:ℕ)^K = 10^(K-s)*10^s := by
    rw [←Nat.pow_add,show K-s+s=K by omega]
  have point {q : ℕ} (h : 10^s<q) : weight (n/q) ≤ 9^(K-s) := by
    have hpos : 0<q := (Nat.zero_lt_succ _).trans_le h
    have bound : n/q<10^(K-s) := (Nat.div_lt_iff_lt_mul hpos).mpr
      (hn.trans_le (powSplit.le.trans (Nat.mul_le_mul_left _ h.le)))
    have step := prefix_weight (K-s) (n/q)
    simpa only [Nat.div_eq_of_lt bound, weight, Nat.digits_zero,
      List.prod_nil, Nat.mul_one] using step
  have cap : (∑ q∈n.divisors.filter (10^s<·),weight (n/q)) ≤
      (n.divisors.filter (10^s<·)).card • (9^(K-s)) :=
    by
      apply sum_le_card_nsmul
      intro q hq
      exact point (mem_filter.mp hq).2
  have cards := Finset.card_filter_add_card_filter_not (s:=n.divisors) (fun q => q≤10^s)
  simp only [Nat.not_le] at cards
  have eq : (n.divisors.filter (10^s<·)).card =
      n.divisors.card - (n.divisors.filter (·≤10^s)).card := by omega
  simpa only [nsmul_eq_mul,Nat.cast_id,eq] using cap

#print axioms residualByDivisorCount
end OMA.A093811Tail

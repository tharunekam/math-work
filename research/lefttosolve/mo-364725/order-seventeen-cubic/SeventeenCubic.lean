import Mathlib

/-! Conditional counting and finite chart lemmas for the order-seventeen cubic
label reduction. The physical incidence theorem is not formalized here. -/
namespace MO364725.Resume.SeventeenCubic

theorem surplus_one_balance (a c : ℕ) (_total : a+c+1=17)
    (_a : 8 ≤ a) (_c : 8 ≤ c) : a=8 ∧ c=8 := by omega

theorem triple_deficit (d cross : ℕ) (_slots : cross+d=12)
    (_outside : cross ≤ 10) : 2 ≤ d := by omega

theorem deficit_saturation (n0 n1 n2 n3 : ℕ)
    (_rows : n0+n1+n2+n3=8)
    (_double_inc : n1+2*n2+3*n3=6)
    (_cross_sum : 12 ≤ 2*n1+2*n2) :
    n0=2 ∧ n1=6 ∧ n2=0 ∧ n3=0 := by omega

theorem pair_class_sizes (ab ac bc : ℕ)
    (_a : ab+ac=4) (_b : ab+bc=3) (_c : ac+bc=3) :
    ab=2 ∧ ac=2 ∧ bc=1 := by omega

theorem normalized_chart :
    let rows : Finset (Finset (Fin 5)) :=
      {{1,2}, {0,2}, {0,1}, {2,3}, {2,4}, {1,3}, {1,4}, {0,3}}
    ((rows.erase {2,4}).filter (fun R => 0 < (R ∩ {2,4}).card)).card = 4 := by
  decide

theorem surplus_profile (u v : ℕ) (_total : 2*u+3*v=17) :
    (u=7 ∧ v=1) ∨ (u=4 ∧ v=3) ∨ (u=1 ∧ v=5) := by omega

end MO364725.Resume.SeventeenCubic

import Mathlib

/-! Supporting scalar implications for the coverage-ten argument.
Physical incidence and signed cancellation remain separate inputs. -/
namespace MO364725.Resume.EighteenTen

theorem high_pair_impossible (r s i u : ℕ)
    (hr : 3 ≤ r) (hs : 3 ≤ s) (hi : i ≤ 1)
    (hu : u + i = r + s) (hcap : u ≤ 4) : False := by omega

theorem no_high_profiles (l t A B e : ℕ)
    (hr : l + t = 4) (hc : A + B = 9)
    (he : 16 ≤ e) (hcap : e + 2*A ≤ 20 + 2*l)
    (hb : B ≤ 3*t) :
    2 ≤ t ∧ t ≤ 4 ∧ 3+t ≤ B ∧ B ≤ 9 := by omega

theorem single_type_four (B U S j : ℕ)
    (hb : 7 ≤ B) (hu : 3*B ≤ U+12) (hU : U ≤ 10)
    (hs : S+B=17) (hv : S ≤ 2*j) :
    B=7 ∧ 5 ≤ j := by omega

theorem mixed_type_budget (a b u i : ℕ)
    (ha : 9 ≤ a) (hb : 6 ≤ b) (hi : i ≤ 3)
    (hu : a+b ≤ u+i) (hcap : u ≤ 10) : False := by omega

theorem double_double_budget (a b u i : ℕ)
    (ha : 9 ≤ a) (hb : 9 ≤ b) (hi : i ≤ 6)
    (hu : a+b ≤ u+i) (hcap : u ≤ 10) : False := by omega

theorem high_equality (A B a b c d i : ℕ)
    (hc : A+B=8) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hd : 2 ≤ c) (he : 3 ≤ d) (hi : i ≤ 1)
    (hu : a+b+c+d ≤ B+i) :
    A=0 ∧ B=8 ∧ a=2 ∧ b=2 ∧ c=2 ∧ d=3 ∧ i=1 := by omega

theorem occupied_pair_budget (r s t : ℕ)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hcount : 5 ≤ r+s+t) :
    7 ≤ (if r=1 then 2 else 3) + (if s=1 then 2 else 3) +
      (if t=1 then 2 else 3) := by
  split <;> split <;> split <;> omega

theorem two_endpoint_degree (a b c : ℕ)
    (ha : a=0) (hb : b=0) (hc : c=2) : ¬ 3 ≤ a+b+c := by omega

end MO364725.Resume.EighteenTen

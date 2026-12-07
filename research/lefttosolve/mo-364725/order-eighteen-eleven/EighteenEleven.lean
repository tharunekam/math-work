import Mathlib

/-! Scalar and endpoint-count implications for coverage eleven.
The incidence dictionary and signed cancellation are separate mathematical inputs. -/
namespace MO364725.Resume.EighteenEleven

theorem high_pair_impossible (r s i u : ℕ)
    (hr : 3 ≤ r) (hs : 3 ≤ s) (hi : i ≤ 1)
    (hu : u + i = r + s) (hcap : u ≤ 3) : False := by omega

theorem low_profiles (l t A B e : ℕ)
    (hr : l + t = 3) (hc : A + B = 9)
    (he : 16 ≤ e) (hcap : e + 2 * A ≤ 22 + 2 * l)
    (hb : B ≤ 3 * t) :
    (t = 2 ∧ (B = 5 ∨ B = 6)) ∨ (t = 3 ∧ 6 ≤ B ∧ B ≤ 9) := by omega

theorem endpoint_budget (A B S v : ℕ)
    (hc : A + B = 9) (hs : S = 8 + A)
    (hv : S ≤ v) : 17 ≤ B + v := by omega

theorem two_family_shared_endpoint (v i : ℕ)
    (hu : v + i = 6 + 6) (hv : v = 11) : i = 1 := by omega

theorem three_distinct_type_budget (u p q r : ℕ)
    (hu : 18 ≤ u + p + q + r) (hp : p ≤ 3)
    (hq : q ≤ 1) (hr : r ≤ 1) (hcap : u ≤ 11) : False := by omega

theorem same_type_six (B a b c U : ℕ)
    (hB : 6 ≤ B) (hm : a + b + c = B)
    (hi : a + 2*b + 3*c = 9) (hu : 2*a + b ≤ U)
    (hcap : U ≤ 11) (htriple : 0 < c → b = 0) :
    B = 6 ∧ a = 3 ∧ b = 3 ∧ c = 0 := by
  by_cases h : 0 < c
  · have hb := htriple h
    omega
  · omega

end MO364725.Resume.EighteenEleven

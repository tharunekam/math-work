prelude
import RamseyDistinctEnergy
import RamseyExteriorPatterns

namespace Erdos77SharpExterior

open Erdos77TripleEnergy Erdos77DistinctEnergy Erdos77ExteriorPatterns Erdos77ExteriorTriple

theorem exterior_large_of_square {n i u v : Nat} (iN : i < n) (uN : u < n) (vN : v < n)
    (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v) (f : Nat → Int)
    (sign : ∀ x, x < n → f x = 1 ∨ f x = -1) (m q : Int)
    (sq : q < total n f * total n f) (cut : (m + 3)*(m + 3) ≤ q) :
    outside n i u v f < -m ∨ m < outside n i u v f := by
  have small (x : Nat) (hx : x < n) : -1 ≤ f x ∧ f x ≤ 1 := by
    rcases sign x hx with h | h <;> rw [h] <;> decide
  have hi := small i iN
  have hu := small u uN
  have hv := small v vN
  have sum := omit_three iN uN vN iu iv uv f
  by_cases lo : outside n i u v f < -m
  · exact Or.inl lo
  · right
    by_cases large : m < outside n i u v f
    · exact large
    · have incompatible := square_bounded (x:=total n f) (b:=m+3) (by omega) (by omega)
      omega

/-- Excluding the two self-correlations improves the admissible cell threshold
from (m+3)^2 ≤ n to (m+3)^2 ≤ n+3. In particular it crosses an integer square
at every punctured square order n = d^2−1. -/
theorem punctured_cell_sharp {n u v : Nat} (uN : u < n) (vN : v < n) (uv : u ≠ v)
    (a : Nat → Nat → Int)
    (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1)
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (hu : total n (a u) = -1) (hv : total n (a v) = -1)
    (pair : total n (fun x => a u x * a v x) = -1)
    (m : Int) (threshold : (m+3)*(m+3) ≤ (n : Int)+3) :
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ ∃ b c d : Int,
      (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
        (n : Int)-3+m < 8 * cell n k u v a b c d := by
  obtain ⟨k,hk,hku,hkv,big⟩ := punctured_distinct_squared uN vN uv a
    (fun x hx => ⟨sign u uN x hx,sign v vN x hx⟩) gram hu hv pair
  let f := fun x => a k x * (a u x * a v x)
  have signed (x : Nat) (hx : x < n) : f x = 1 ∨ f x = -1 :=
    signed_mul (sign k hk x hx) (signed_mul (sign u uN x hx) (sign v vN x hx))
  have h := exterior_large_of_square hk uN vN hku hkv uv f signed m ((n : Int)+3) big threshold
  exact ⟨k,hk,hku,hkv,imbalance_forces_cell hk uN vN hku hkv uv a sign m h⟩

end Erdos77SharpExterior

#print axioms Erdos77SharpExterior.exterior_large_of_square
#print axioms Erdos77SharpExterior.punctured_cell_sharp

prelude
import RamseyPuncturedEnergy

namespace Erdos77ExteriorTriple

open Erdos77TripleEnergy Erdos77PuncturedEnergy

def outside (n u v w : Nat) (f : Nat → Int) : Int :=
  total n (fun x => if u = x ∨ v = x ∨ w = x then 0 else f x)

private def spike (i : Nat) (c : Int) (x : Nat) : Int := if i = x then c else 0

private theorem spike_sum (n i : Nat) (hi : i < n) (c : Int) : total n (spike i c) = c := by
  change total n (fun x => if i = x then c else 0) = c
  rw [total_single, if_pos hi]

/-- Deleting three distinct positions subtracts exactly their values. -/
theorem omit_three {n u v w : Nat} (hu : u < n) (hv : v < n) (hw : w < n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (f : Nat → Int) :
    total n f = outside n u v w f + f u + f v + f w := by
  let g := fun x => if u = x ∨ v = x ∨ w = x then (0 : Int) else f x
  have at_each : total n f = total n (fun x => g x + spike u (f u) x +
      spike v (f v) x + spike w (f w) x) := by
    apply total_congr
    intro x _
    by_cases eu : u = x
    · subst x
      simp [g, spike, Ne.symm huv, Ne.symm huw]
    · by_cases ev : v = x
      · subst x
        simp [g, spike, huv, Ne.symm hvw]
      · by_cases ew : w = x
        · subst x
          simp [g, spike, huw, hvw]
        · simp [g, spike, eu, ev, ew]
  rw [total_add, total_add, total_add, spike_sum n u hu, spike_sum n v hv, spike_sum n w hw] at at_each
  exact at_each

theorem signed_mul {a b : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a*b = 1 ∨ a*b = -1 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha,hb] <;> decide

theorem square_bounded {x b : Int} (lo : -b ≤ x) (hi : x ≤ b) : x*x ≤ b*b := by
  have hn : 0 ≤ (b-x)*(b+x) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x b] at hn
  omega

/-- A common-neighborhood triple of a punctured balanced sign table has an
exterior imbalance even after all diagonal coordinates are discarded. -/
theorem punctured_exterior {n u v : Nat} (hn : 2 ≤ n) (uN : u < n) (vN : v < n) (uv : u ≠ v)
    (a : Nat → Nat → Int) (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1)
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (hu : total n (a u) = -1) (hv : total n (a v) = -1)
    (pair : total n (fun x => a u x * a v x) = -1)
    (m : Int) (threshold : (m+3)*(m+3) ≤ n) :
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧
      let E := outside n k u v (fun x => a k x * (a u x * a v x))
      E < -m ∨ m < E := by
  obtain ⟨k,hk,hku,hkv,big⟩ := punctured_distinct_third hn a u v
    (fun x hx => ⟨sign u uN x hx,sign v vN x hx⟩) gram hu hv pair
  refine ⟨k,hk,hku,hkv,?_⟩
  let f := fun x => a k x * (a u x * a v x)
  change (n : Int) < total n f * total n f at big
  change outside n k u v f < -m ∨ m < outside n k u v f
  have bounded (x : Nat) (hx : x < n) : -1 ≤ f x ∧ f x ≤ 1 := by
    have h : f x = 1 ∨ f x = -1 := signed_mul (sign k hk x hx)
      (signed_mul (sign u uN x hx) (sign v vN x hx))
    omega
  have sk := bounded k hk
  have su := bounded u uN
  have sv := bounded v vN
  have decomp := omit_three hk uN vN hku hkv uv f
  by_cases lo : outside n k u v f < -m
  · exact Or.inl lo
  · right
    by_cases hi : m < outside n k u v f
    · exact hi
    · have sq := square_bounded (x:=total n f) (b:=m+3) (by omega) (by omega)
      omega

end Erdos77ExteriorTriple

#print axioms Erdos77ExteriorTriple.omit_three
#print axioms Erdos77ExteriorTriple.square_bounded
#print axioms Erdos77ExteriorTriple.punctured_exterior

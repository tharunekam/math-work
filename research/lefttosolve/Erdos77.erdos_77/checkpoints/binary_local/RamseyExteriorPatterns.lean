prelude
import RamseyExteriorTriple

namespace Erdos77ExteriorPatterns

open Erdos77TripleEnergy Erdos77ExteriorTriple

private theorem outside_add (n u v w : Nat) (f g : Nat → Int) :
    outside n u v w (fun x => f x + g x) = outside n u v w f + outside n u v w g := by
  unfold outside
  rw [← total_add]
  apply total_congr
  intro x _
  by_cases h : u = x ∨ v = x ∨ w = x <;> simp [h]

private theorem outside_scale (n u v w : Nat) (a : Int) (f : Nat → Int) :
    outside n u v w (fun x => a * f x) = a * outside n u v w f := by
  unfold outside
  rw [← total_scale]
  apply total_congr
  intro x _
  by_cases h : u = x ∨ v = x ∨ w = x <;> simp [h]

private theorem outside_congr {n u v w : Nat} {f g : Nat → Int}
    (h : ∀ x, x < n → f x = g x) : outside n u v w f = outside n u v w g := by
  apply total_congr
  intro x hx
  rw [h x hx]

def mark (p q r a b c : Int) : Int := if p = a ∧ q = b ∧ r = c then 1 else 0

def cell (n u v w : Nat) (rows : Nat → Nat → Int) (a b c : Int) : Int :=
  outside n u v w (fun x => mark (rows u x) (rows v x) (rows w x) a b c)

/-- Four sign patterns have prescribed parity. Their pointwise total is
one half of one plus the corresponding signed triple product. -/
theorem parity_indicator (p q r s : Int) (hp : p = 1 ∨ p = -1) (hq : q = 1 ∨ q = -1)
    (hr : r = 1 ∨ r = -1) (hs : s = 1 ∨ s = -1) :
    2 * (mark p q r 1 1 s + mark p q r 1 (-1) (-s) +
      mark p q r (-1) 1 (-s) + mark p q r (-1) (-1) s) = 1+s*(p*(q*r)) := by
  rcases hp with h | h <;> subst p <;> rcases hq with h | h <;> subst q <;>
    rcases hr with h | h <;> subst r <;> rcases hs with h | h <;> subst s <;> decide

theorem four_cell_sum {n u v w : Nat} (uN : u < n) (vN : v < n) (wN : w < n)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (a : Nat → Nat → Int)
    (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1)
    (s : Int) (hs : s = 1 ∨ s = -1) :
    let c := cell n u v w a
    2 * (c 1 1 s + c 1 (-1) (-s) + c (-1) 1 (-s) + c (-1) (-1) s) =
      (n : Int) - 3 + s * outside n u v w (fun x => a u x * (a v x * a w x)) := by
  dsimp only
  let m := fun b c d x => mark (a u x) (a v x) (a w x) b c d
  let T := fun x => a u x * (a v x * a w x)
  have size := omit_three uN vN wN uv uw vw (fun _ => 1)
  rw [total_constant, Int.mul_one] at size
  have point := outside_congr (u:=u) (v:=v) (w:=w) (n:=n) (fun x hx =>
    parity_indicator (a u x) (a v x) (a w x) s (sign u uN x hx) (sign v vN x hx)
      (sign w wN x hx) hs)
  change outside n u v w (fun x => 2 * (m 1 1 s x + m 1 (-1) (-s) x +
    m (-1) 1 (-s) x + m (-1) (-1) s x)) = outside n u v w (fun x => 1 + s*T x) at point
  rw [outside_scale, outside_add, outside_add, outside_add, outside_add, outside_scale] at point
  change 2 * (outside n u v w (m 1 1 s) + outside n u v w (m 1 (-1) (-s)) +
    outside n u v w (m (-1) 1 (-s)) + outside n u v w (m (-1) (-1) s)) =
      (n : Int)-3+s*outside n u v w T
  omega

/-- If a triple has signed exterior imbalance larger than m in absolute value,
some actual three-color cell contains more than (n−3+m)/8 exterior vertices. -/
theorem imbalance_forces_cell {n u v w : Nat} (uN : u < n) (vN : v < n) (wN : w < n)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (a : Nat → Nat → Int)
    (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1) (m : Int)
    (large : let e := outside n u v w (fun x => a u x * (a v x * a w x))
             e < -m ∨ m < e) :
    ∃ b c d : Int, (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
      (n : Int)-3+m < 8 * cell n u v w a b c d := by
  let e := outside n u v w (fun x => a u x * (a v x * a w x))
  change e < -m ∨ m < e at large
  have orient : ∃ s : Int, (s = 1 ∨ s = -1) ∧ m < s*e := by
    rcases large with h | h
    · refine ⟨-1,Or.inr rfl,?_⟩
      rw [Int.neg_one_mul]; omega
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
  obtain ⟨s,hs,he⟩ := orient
  have hn : -s = 1 ∨ -s = -1 := by rcases hs with eq | eq <;> rw [eq] <;> decide
  have sum := four_cell_sum uN vN wN uv uw vw a sign s hs
  change 2 * (cell n u v w a 1 1 s + cell n u v w a 1 (-1) (-s) +
    cell n u v w a (-1) 1 (-s) + cell n u v w a (-1) (-1) s) = (n : Int)-3+s*e at sum
  by_cases h1 : (n : Int)-3+m < 8 * cell n u v w a 1 1 s
  · exact ⟨1,1,s,Or.inl rfl,Or.inl rfl,hs,h1⟩
  by_cases h2 : (n : Int)-3+m < 8 * cell n u v w a 1 (-1) (-s)
  · exact ⟨1,-1,-s,Or.inl rfl,Or.inr rfl,hn,h2⟩
  by_cases h3 : (n : Int)-3+m < 8 * cell n u v w a (-1) 1 (-s)
  · exact ⟨-1,1,-s,Or.inr rfl,Or.inl rfl,hn,h3⟩
  exact ⟨-1,-1,s,Or.inr rfl,Or.inr rfl,hs,by omega⟩

/-- In every punctured balanced sign table each distinct pair extends to a
triple with an overfull exterior sign-pattern cell at the stated threshold. -/
theorem punctured_overfull_cell {n u v : Nat} (hn : 2 ≤ n) (uN : u < n)
    (vN : v < n) (uv : u ≠ v) (a : Nat → Nat → Int)
    (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1)
    (gram : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x * a k y) =
      if x = y then (n : Int) else -1)
    (hu : total n (a u) = -1) (hv : total n (a v) = -1)
    (pair : total n (fun x => a u x * a v x) = -1)
    (m : Int) (threshold : (m+3)*(m+3) ≤ n) :
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ ∃ b c d : Int,
      (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) ∧
        (n : Int)-3+m < 8 * cell n k u v a b c d := by
  obtain ⟨k,hk,hku,hkv,h⟩ := punctured_exterior hn uN vN uv a sign gram hu hv pair m threshold
  exact ⟨k,hk,hku,hkv,imbalance_forces_cell hk uN vN hku hkv uv a sign m h⟩

end Erdos77ExteriorPatterns

#print axioms Erdos77ExteriorPatterns.parity_indicator
#print axioms Erdos77ExteriorPatterns.four_cell_sum
#print axioms Erdos77ExteriorPatterns.imbalance_forces_cell
#print axioms Erdos77ExteriorPatterns.punctured_overfull_cell

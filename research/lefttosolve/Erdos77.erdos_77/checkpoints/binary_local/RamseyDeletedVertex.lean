prelude
import RamseyFlatRows

namespace Erdos77DeletedVertex

open Erdos77TripleEnergy Erdos77ExteriorTriple Erdos77ExteriorPatterns Erdos77FlatRows

def outside4 (n i u v z : Nat) (f : Nat → Int) : Int :=
  outside n i u v (fun x => if z=x then 0 else f x)

theorem drop_vertex {n i u v z : Nat} (zN : z < n) (iz : i ≠ z) (uz : u ≠ z) (vz : v ≠ z)
    (f : Nat → Int) : outside4 n i u v z f = outside n i u v f - f z := by
  have restore : outside n i u v f = outside4 n i u v z f +
      total n (fun x => if z=x then f z else 0) := by
    unfold outside4 outside
    rw [← total_add]
    apply total_congr; intro x _
    by_cases h : z = x
    · subst x; simp [iz,uz,vz]
    · simp [h]
  rw [total_single,if_pos zN] at restore
  omega

def cell4 (n i u v z : Nat) (a : Nat → Nat → Int) (b c d : Int) : Int :=
  outside4 n i u v z (fun x => mark (a i x) (a u x) (a v x) b c d)

/-- Exact parity census with the puncture and all three pins excluded. -/
theorem parity_four {n i u v z : Nat} (iN : i < n) (uN : u < n) (vN : v < n) (zN : z < n)
    (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v) (iz : i ≠ z) (uz : u ≠ z) (vz : v ≠ z)
    (a : Nat → Nat → Int) (sign : ∀ j, j < n → ∀ x, x < n → a j x = 1 ∨ a j x = -1)
    (s : Int) (hs : s=1 ∨ s= -1) :
    let c := cell4 n i u v z a
    2*(c 1 1 s + c 1 (-1) (-s) + c (-1) 1 (-s) + c (-1) (-1) s) =
      (n : Int)-4 + s*outside4 n i u v z (fun x => a i x*(a u x*a v x)) := by
  dsimp only
  have full := four_cell_sum iN uN vN iu iv uv a sign s hs
  dsimp only [cell] at full
  have point := parity_indicator (a i z) (a u z) (a v z) s
    (sign i iN z zN) (sign u uN z zN) (sign v vN z zN) hs
  dsimp only [cell4]
  simp only [drop_vertex zN iz uz vz, Int.mul_sub]
  omega

private theorem one_of_four (c : Int → Int → Int → Int) (s L : Int) (hs : s=1 ∨ s= -1)
    (h : L < 2*(c 1 1 s+c 1 (-1) (-s)+c (-1) 1 (-s)+c (-1) (-1) s)) :
    ∃ p q r : Int, (p=1 ∨ p= -1) ∧ (q=1 ∨ q= -1) ∧ (r=1 ∨ r= -1) ∧ L < 8*c p q r := by
  have ns : -s=1 ∨ -s= -1 := by rcases hs with e | e <;> rw [e] <;> decide
  by_cases h1 : L < 8*c 1 1 s
  · exact ⟨1,1,s,Or.inl rfl,Or.inl rfl,hs,h1⟩
  by_cases h2 : L < 8*c 1 (-1) (-s)
  · exact ⟨1,-1,-s,Or.inl rfl,Or.inr rfl,ns,h2⟩
  by_cases h3 : L < 8*c (-1) 1 (-s)
  · exact ⟨-1,1,-s,Or.inr rfl,Or.inl rfl,ns,h3⟩
  exact ⟨-1,-1,s,Or.inr rfl,Or.inr rfl,hs,by omega⟩

/-- A real exterior color cell is overfull after deleting one arbitrary vertex.
The flatness conditions permit nonzero row sums. -/
theorem orthogonal_puncture_cell {n u v z : Nat} (hn : 3 < n) (uN : u < n)
    (vN : v < n) (zN : z < n) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z)
    (a : Nat → Nat → Int) (sign : ∀ i, i < n → ∀ x, x < n → a i x=1 ∨ a i x= -1)
    (orth : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x*a k y) =
      if x=y then (n : Int) else 0)
    (su : total n (a u)*total n (a u) ≤ n) (sv : total n (a v)*total n (a v) ≤ n)
    (hole : let h := correlation n a (fun x => a u x*a v x) z; h*h ≤ n)
    (m : Int) (threshold : (m+4)*(m+4) < n) :
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ k ≠ z ∧ ∃ p q r : Int,
      (p=1 ∨ p= -1) ∧ (q=1 ∨ q= -1) ∧ (r=1 ∨ r= -1) ∧
        (n : Int)-4+m < 8*cell4 n k u v z a p q r := by
  obtain ⟨k,hk,ku,kv,kz,big⟩ := distinct_from_hole hn uN vN zN a sign orth su sv hole
  let f := fun x => a k x*(a u x*a v x)
  change (n : Int) ≤ total n f * total n f at big
  have small (x : Nat) (hx : x < n) : -1 ≤ f x ∧ f x ≤ 1 := by
    have h : f x=1 ∨ f x= -1 := signed_mul (sign k hk x hx)
      (signed_mul (sign u uN x hx) (sign v vN x hx))
    omega
  have s1 := small k hk; have s2 := small u uN; have s3 := small v vN; have s4 := small z zN
  have a3 := omit_three hk uN vN ku kv uv f
  have a4 := drop_vertex zN kz uz vz f
  let e := outside4 n k u v z f
  have orient : ∃ s : Int, (s=1 ∨ s= -1) ∧ m < s*e := by
    by_cases low : e < -m
    · exact ⟨-1,Or.inr rfl,by rw [Int.neg_one_mul]; omega⟩
    · by_cases high : m < e
      · exact ⟨1,Or.inl rfl,by simpa using high⟩
      · have lower : -m ≤ e := Int.le_of_not_gt low
        have upper : e ≤ m := Int.le_of_not_gt high
        change -m ≤ outside4 n k u v z f at lower
        change outside4 n k u v z f ≤ m at upper
        have sq := square_bounded (x:=total n f) (b:=m+4) (by omega) (by omega)
        omega
  obtain ⟨s,hs,he⟩ := orient
  have counted := parity_four hk uN vN zN ku kv uv kz uz vz a sign s hs
  change 2*(cell4 n k u v z a 1 1 s + cell4 n k u v z a 1 (-1) (-s) +
    cell4 n k u v z a (-1) 1 (-s) + cell4 n k u v z a (-1) (-1) s) =
      (n : Int)-4+s*e at counted
  exact ⟨k,hk,ku,kv,kz,one_of_four (cell4 n k u v z a) s ((n : Int)-4+m) hs (by omega)⟩

end Erdos77DeletedVertex

#print axioms Erdos77DeletedVertex.drop_vertex
#print axioms Erdos77DeletedVertex.parity_four
#print axioms Erdos77DeletedVertex.orthogonal_puncture_cell

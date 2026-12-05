prelude
import RamseyExteriorPatterns

namespace Erdos77FlatRows

open Erdos77TripleEnergy Erdos77ExteriorTriple Erdos77ExteriorPatterns

private theorem sum_le_sum {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have last := h n (by omega)
    simp only [total]
    omega

private def oneAt (k i : Nat) : Int := if k=i then 1 else 0

private theorem sum_oneAt {n i : Nat} (hi : i < n) : total n (oneAt i) = 1 := by
  change total n (fun k => if i=k then (1 : Int) else 0) = 1
  rw [total_single,if_pos hi]

/-- A squared signal of total energy n² must attain n outside three prescribed
positions if each prescribed position contributes at most n. -/
theorem outside_three_large {n u v z : Nat} (hn : 3 < n) (uN : u < n) (vN : v < n) (zN : z < n)
    (t : Nat → Int) (sum : total n (fun i => t i * t i) = (n : Int)*n)
    (small : ∀ i, u=i ∨ v=i ∨ z=i → t i*t i ≤ n) :
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ k ≠ z ∧ (n : Int) ≤ t k*t k := by
  by_cases ans : ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ k ≠ z ∧ (n : Int) ≤ t k*t k
  · exact ans
  · have bound (i : Nat) (hi : i < n) : t i*t i ≤ (n : Int)-1+oneAt u i+oneAt v i+oneAt z i := by
      have pos (j : Nat) : 0 ≤ oneAt j i := by unfold oneAt; split <;> decide
      have a := pos u; have b := pos v; have c := pos z
      by_cases h : u=i ∨ v=i ∨ z=i
      · have sq := small i h
        rcases h with eq | eq | eq
        · have hit : oneAt u i=1 := if_pos eq; omega
        · have hit : oneAt v i=1 := if_pos eq; omega
        · have hit : oneAt z i=1 := if_pos eq; omega
      · have low : t i*t i < n := by
          by_cases big : (n : Int) ≤ t i*t i
          · have a' : i ≠ u := fun eq => h (Or.inl eq.symm)
            have b' : i ≠ v := fun eq => h (Or.inr (Or.inl eq.symm))
            have c' : i ≠ z := fun eq => h (Or.inr (Or.inr eq.symm))
            exact False.elim (ans ⟨i,hi,a',b',c',big⟩)
          · omega
        omega
    have h := sum_le_sum bound
    rw [sum,total_add,total_add,total_add,total_constant,sum_oneAt uN,sum_oneAt vN,sum_oneAt zN,
      Int.mul_sub,Int.mul_one] at h
    omega

/-- In an orthogonal square sign table the two forbidden self-correlations are
exactly the two ordinary row sums, so bounds on those sums suffice. The only
extra hypothesis is the triple product against the single deleted row. -/
theorem distinct_from_hole {n u v z : Nat} (hn : 3 < n) (uN : u < n) (vN : v < n) (zN : z < n)
    (a : Nat → Nat → Int)
    (sign : ∀ i, i < n → ∀ x, x < n → a i x = 1 ∨ a i x = -1)
    (orth : ∀ x, x < n → ∀ y, y < n → total n (fun k => a k x*a k y) =
      if x = y then (n : Int) else 0)
    (su : total n (a u)*total n (a u) ≤ n) (sv : total n (a v)*total n (a v) ≤ n)
    (hole : let h := correlation n a (fun x => a u x*a v x) z; h*h ≤ n) :
    let t := correlation n a (fun x => a u x*a v x)
    ∃ k, k < n ∧ k ≠ u ∧ k ≠ v ∧ k ≠ z ∧ (n : Int) ≤ t k*t k := by
  let t := correlation n a (fun x => a u x*a v x)
  have h_u : t u = total n (a v) := by
    apply total_congr; intro x hx
    rcases sign u uN x hx with eq | eq <;> simp [eq]
  have h_v : t v = total n (a u) := by
    apply total_congr; intro x hx
    rcases sign v vN x hx with eq | eq <;> simp [eq]
  have excluded (i : Nat) (h : u=i ∨ v=i ∨ z=i) : t i*t i ≤ n := by
    rcases h with eq | eq | eq
    · subst i; simpa only [h_u] using sv
    · subst i; simpa only [h_v] using su
    · subst i; exact hole
  exact outside_three_large hn uN vN zN t
    (triple_square_sum n a u v (fun x hx => ⟨sign u uN x hx,sign v vN x hx⟩) orth) excluded

end Erdos77FlatRows

#print axioms Erdos77FlatRows.outside_three_large
#print axioms Erdos77FlatRows.distinct_from_hole

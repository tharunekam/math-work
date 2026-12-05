import RedRanks
import Three62

/-! An original arithmetic progression missed by a prefix of the increasing red positions bounds the next red position. -/
namespace Green17RedRanks
open Green17Prefix204

def Covers (f : Nat → Bool) (i : Nat) (xs : List Nat) : Prop :=
  ∀ j : Nat, j<i → ∃ p∈xs, Rank f j p

theorem empty (f : Nat → Bool) : Covers f 0 [] := by intro j h; omega

theorem push {f : Nat → Bool} {i u : Nat} {xs : List Nat} (c : Covers f i xs)
    (r : Rank f i u) : Covers f (i+1) (u::xs) := by
  intro j hj
  by_cases hi : j=i
  · subst j
    exact ⟨u,List.mem_cons_self,r⟩
  · obtain ⟨v,mem,rv⟩ := c j (by omega)
    exact ⟨v,List.mem_cons_of_mem u mem,rv⟩

structure Model (n k : Nat) (rules : List (Nat × Nat)) (f : Nat → Bool) : Prop where
  free : Green17Three62.Free f n
  hit : Green17Three62.Hit f n
  total : count f 0 n=k
  window : ∀ b w : Nat, (b,w)∈rules → Density f n w b

theorem before_missing {n k i u : Nat} {rules : List (Nat × Nat)} {f : Nat → Bool} {xs : List Nat}
    (m : Model n k rules f) (cov : Covers f i xs) (r : Rank f i u)
    (s d : Nat) (step : 0<d) (fit : s+16*d<n)
    (miss : xs.all (Green17Three62.misses (s,d))=true) : u≤s+16*d := by
  apply Nat.le_of_not_gt
  intro no
  obtain ⟨t,ht,red⟩ := m.hit s d step fit
  have stride := Nat.mul_le_mul_right d (show t≤16 by omega)
  have rq : Rank f (count f 0 (s+t*d)) (s+t*d) := ⟨red,rfl⟩
  have early := rank_lt_of_pos_lt rq r (by omega)
  obtain ⟨p,hp,rp⟩ := cov _ early
  exact Green17Three62.ne_of_misses s d p t ht (List.all_eq_true.mp miss _ hp) (unique rq rp)

theorem final_missing {n k : Nat} {rules : List (Nat × Nat)} {f : Nat → Bool} {xs : List Nat}
    (m : Model n k rules f) (cov : Covers f k xs) (s d : Nat) (step : 0<d) (fit : s+16*d<n)
    (miss : xs.all (Green17Three62.misses (s,d))=true) : False := by
  obtain ⟨t,ht,red⟩ := m.hit s d step fit
  have stride := Nat.mul_le_mul_right d (show t≤16 by omega)
  have rq : Rank f (count f 0 (s+t*d)) (s+t*d) := ⟨red,rfl⟩
  have lim := monotone f (show s+t*d+1≤n by omega)
  rw [after rq,m.total] at lim
  obtain ⟨p,hp,rp⟩ := cov (count f 0 (s+t*d)) (by omega)
  exact Green17Three62.ne_of_misses s d p t ht (List.all_eq_true.mp miss _ hp) (unique rq rp)

#print axioms before_missing
#print axioms final_missing
end Green17RedRanks

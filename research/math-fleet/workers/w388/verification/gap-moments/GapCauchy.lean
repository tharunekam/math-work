prelude
import GapMoment

namespace WheelMoment

theorem two_product_le_squares (a b : Nat) : 2*(a*b) ≤ a*a + b*b := by
  have step (x d : Nat) : 2*(x*(x+d)) ≤ x*x + (x+d)*(x+d) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm d x]
    omega
  cases Nat.le_total a b with
  | inl hab =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    rw [hd]
    exact step a d
  | inr hba =>
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba
    rw [hd, Nat.mul_comm (b+d) b, Nat.add_comm ((b+d)*(b+d)) (b*b)]
    exact step b d

theorem cross_bound (a : Nat) (s : List Nat) :
    2*(a*s.sum) ≤ s.length*(a*a) + squares s := by
  induction s with
  | nil => simp [squares]
  | cons x s ih =>
    have h := two_product_le_squares a x
    simp only [List.sum_cons, List.length_cons, squares, Nat.mul_add, Nat.succ_mul]
    omega

theorem cauchy_list (s : List Nat) : s.sum*s.sum ≤ s.length*squares s := by
  induction s with
  | nil => simp [squares]
  | cons x s ih =>
    have h := cross_bound x s
    simp only [List.sum_cons, List.length_cons, squares, Nat.add_mul, Nat.mul_add,
      Nat.succ_mul, Nat.mul_comm s.sum x]
    omega

def edgesum (e : List (Nat × Nat)) := e.map fun p => p.1+p.2
def lefts (e : List (Nat × Nat)) := e.map Prod.fst
def rights (e : List (Nat × Nat)) := e.map Prod.snd
def edgemass (e : List (Nat × Nat)) := (e.map fun p => p.1*p.2).sum

theorem edge_sum (e : List (Nat × Nat)) :
    (edgesum e).sum = (lefts e).sum + (rights e).sum := by
  induction e with
  | nil => rfl
  | cons x l ih =>
    change (x.1+x.2)+(edgesum l).sum = (x.1+(lefts l).sum)+(x.2+(rights l).sum)
    omega

theorem edge_squares (e : List (Nat × Nat)) :
    squares (edgesum e) = squares (lefts e) + squares (rights e) + 2*edgemass e := by
  induction e with
  | nil => rfl
  | cons x l ih =>
    change (x.1+x.2)*(x.1+x.2)+squares (edgesum l) =
      (x.1*x.1+squares (lefts l))+(x.2*x.2+squares (rights l))+2*(x.1*x.2+edgemass l)
    simp only [Nat.add_mul, Nat.mul_add,Nat.mul_comm x.2 x.1]
    omega

theorem cyclic_cauchy (e : List (Nat × Nat)) (P S : Nat)
    (ls : (lefts e).sum = P) (rs : (rights e).sum = P)
    (lq : squares (lefts e) = S) (rq : squares (rights e) = S) :
    2*(P*P) ≤ e.length*(S+edgemass e) := by
  have h := cauchy_list (edgesum e)
  have len : (edgesum e).length = e.length := by simp [edgesum]
  rw [edge_sum,ls,rs,edge_squares,lq,rq,len] at h
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm e.length 2] at h ⊢
  omega

theorem scaled_lower (r m S C P Sp : Nat)
    (phase : (r+2)*S+2*C ≤ Sp) (cs : 2*(P*P) ≤ m*(S+C)) :
    r*(m*S)+4*(P*P) ≤ m*Sp := by
  have h := Nat.mul_le_mul_left m phase
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm m r, Nat.mul_left_comm m 2] at h cs
  omega

end WheelMoment

#print axioms WheelMoment.two_product_le_squares
#print axioms WheelMoment.cross_bound
#print axioms WheelMoment.cauchy_list
#print axioms WheelMoment.edge_sum
#print axioms WheelMoment.edge_squares
#print axioms WheelMoment.cyclic_cauchy
#print axioms WheelMoment.scaled_lower

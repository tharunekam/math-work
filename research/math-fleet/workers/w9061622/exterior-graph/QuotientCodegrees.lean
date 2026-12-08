module

public import QuotientGram
public import ExteriorClassBalance

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

private theorem pick {n : Nat} (a : Fin n) (k : Nat) :
    finiteSum (fun b => if b=a then k else 0)=k := by
  calc _ = finiteSum (fun b => k*(if b=a then 1 else 0)) := sum_congr (fun b => by split <;> simp_all)
       _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

private theorem id_left {n : Nat} (A : NatMatrix n n) : product (diagonal 1) A=A := by
  funext i j
  unfold product diagonal
  rw [sum_congr (g:=fun v => if v=i then A i j else 0) (fun v => ?_),pick]
  by_cases e : v=i <;> simp [e,Ne.symm]

private theorem id_right {n : Nat} (A : NatMatrix n n) : product A (diagonal 1)=A := by
  funext i j
  unfold product diagonal
  rw [sum_congr (g:=fun v => if v=j then A i j else 0) (fun v => ?_),pick]
  by_cases e : v=j <;> simp [e]

private theorem square_expand (F : Family p s q) (i j : Fin p) :
    product (quotientWithLoops F) (quotientWithLoops F) i j =
      (if i=j then 1 else 0)+2*quotientAdj F i j+product (quotientAdj F) (quotientAdj F) i j := by
  unfold quotientWithLoops
  rw [plus_product,id_left,product_plus,id_right]
  simp only [plus,diagonal]
  omega

private theorem quotient_walks_self (F : Family p s q) (even : q%2=0) (i : Fin p) :
    product (quotientAdj F) (quotientAdj F) i i=q := by
  apply Eq.trans _ (square_quotient_regular F even i)
  apply sum_congr
  intro j
  rw [(quotient_simple F).2.1 j i]
  rcases (quotient_simple F).2.2 i j with eq|eq <;> simp [eq]

/-- The two-walk count and actual exterior overlap for distinct components. -/
theorem quotient_pair_codegrees (F : Family p s q) (even : q%2=0) {i j : Fin p} (diff : i≠j) :
    8*quotientAdj F i j + 4*product (quotientAdj F) (quotientAdj F) i j +
      product (componentRows F (crossAdj F)) (transposed (componentRows F (crossAdj F))) i j = 16 := by
  have h := component_gram F even i j
  rw [square_expand] at h
  simp only [if_neg diff,Nat.zero_add,Nat.add_zero] at h
  omega

/-- The squared norm of each exterior multiplicity row is exactly twelve,
even though only the two exterior neighbors per individual vertex were assumed. -/
theorem exterior_row_norm (F : Family p s q) (even : q%2=0) (i : Fin p) :
    finiteSum (fun w => componentRows F (crossAdj F) i w * componentRows F (crossAdj F) i w)=12 := by
  have h := component_gram F even i i
  rw [square_expand,quotient_walks_self F even,(quotient_simple F).1] at h
  simp at h
  unfold product transposed at h
  omega

theorem exterior_row_mass (F : Family p s q) (i : Fin p) :
    finiteSum (componentRows F (crossAdj F) i)=8 := by
  unfold componentRows crossAdj
  rw [sum_swap,sum_congr (fun a => F.exteriorDegree (F.label i a)),sum_const]

/-- In the actual quotient adjacent pairs have at most two common neighbors
and arbitrary distinct pairs at most four. -/
theorem quotient_codegree_upper (F : Family p s q) (even : q%2=0) {i j : Fin p} (diff : i≠j) :
    product (quotientAdj F) (quotientAdj F) i j + 2*quotientAdj F i j≤4 := by
  have h := quotient_pair_codegrees F even diff
  omega

/-- For q at least three the principal degree estimate already yields the
needed upper bound on the size of the quotient. -/
theorem quotient_count_upper (F : Family p s q) (large : 3≤q) (hp : 0<p) :
    2*p≤q*(q+1)+2 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le large
  subst q
  let h := (3+t)*(3+t)+(3+t)+1
  let l := 4*p-h
  have positive := principal_positive F hp
  have split : h+l=4*p := by dsimp [h,l]; omega
  have cap : (3+t+1)*l≤8*p := principal_diagonal_bound F hp
  have weighted := congrArg (fun n => (3+t+1)*n) split
  change (3+t+1)*(h+l)=(3+t+1)*(4*p) at weighted
  rw [Nat.mul_add] at weighted
  have rearrange : (2*(2+t))*(2*p)+8*p=(3+t+1)*(4*p) := by grind only
  have principal : (2*(2+t))*(2*p)≤(3+t+1)*h := by omega
  have polynomial : (3+t+1)*h+(4+15*t+7*t*t+t*t*t) =
      (2*(2+t))*((3+t)*(3+t+1)+2) := by dsimp [h]; grind only
  exact Nat.le_of_mul_le_mul_left (c:=2*(2+t)) (by omega) (by omega)

#print axioms quotient_pair_codegrees
#print axioms exterior_row_norm
#print axioms quotient_count_upper

end Erdos552.ExteriorGraph

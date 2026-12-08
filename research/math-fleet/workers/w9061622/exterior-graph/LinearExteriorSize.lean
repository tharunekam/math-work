module

public import FarSignatures

@[expose] public section

namespace Erdos552.ExteriorGraph

private theorem finite_le {n : Nat} (f g : Fin n → Nat) (point : ∀ x, f x≤g x) :
    finiteSum f≤finiteSum g := by
  have aux (l : List (Fin n)) : onList f l≤onList g l := by
    induction l with
    | nil => simp [onList]
    | cons a l ih => exact Nat.add_le_add (point a) ih
  exact aux _

private theorem entry_le {n : Nat} (f : Fin n → Nat) (a : Fin n) : f a≤finiteSum f := by
  have v := finite_le (fun x => f a*(if x=a then 1 else 0)) f (fun x => by by_cases e : x=a <;> simp [e])
  rw [sum_scale,sum_delta,Nat.mul_one] at v
  exact v

/-- A nonempty regular family of entire odd leave squares with two exterior
neighbors per core vertex has at most 6q+9 exterior vertices in its host. -/
theorem exterior_size_linear {p s q : Nat} (F : Family p s q) (even : q%2=0) (hp : 0<p) :
    s≤6*q+9 := by
  classical
  let i : Fin p := ⟨0,hp⟩
  let P (j : Fin p) := Classical.choice (six_boundary_exists F j)
  let hits (j : Fin p) (w : Fin s) := finiteSum (fun b => if w=(P j).point b then 1 else 0)
  let cost (w : Fin s) := finiteSum (fun j => quotientWithLoops F i j * hits j w)
  let ticket (c : Fin 3) (w : Fin s) := if Far P i w ∧ farClass P i w=c then 1 else 0
  have nearTotal : finiteSum cost=6*(q+1) := by
    have six (j : Fin p) : finiteSum (hits j)=6 := by
      unfold hits
      rw [sum_swap,sum_congr (fun b => sum_delta ((P j).point b)),sum_const]
    have closed : finiteSum (quotientWithLoops F i)=1+q := by
      unfold quotientWithLoops plus diagonal
      rw [sum_add,sum_congr (fun k => show (if i=k then 1 else 0)=(if k=i then 1 else 0) by by_cases h : i=k <;> simp [h,Ne.symm]),
        sum_delta,square_quotient_regular F even]
    unfold cost
    rw [sum_swap]
    calc _ = finiteSum (fun j => 6*quotientWithLoops F i j) := by
               apply sum_congr
               intro j
               rw [sum_scale,six,Nat.mul_comm]
         _ = _ := by rw [sum_scale,closed,Nat.add_comm 1 q]
  have farTotal : finiteSum (fun w => finiteSum (fun c => ticket c w))≤3 := by
    rw [sum_swap]
    have single (c : Fin 3) : finiteSum (ticket c)≤1 := by
      by_cases present : ∃ w, Far P i w ∧ farClass P i w=c
      · obtain ⟨x,hx,eq⟩ := present
        have bound := finite_le (ticket c) (fun v => if v=x then 1 else 0) (by
          intro v
          unfold ticket
          split
          · rename_i yes
            have e := far_class_injective P i yes.1 hx (yes.2.trans eq.symm)
            simp [e]
          · omega)
        rw [sum_delta] at bound
        exact bound
      · have zero (v : Fin s) : ticket c v=0 := if_neg (fun h => present ⟨v,h⟩)
        rw [sum_congr zero,sum_const,Nat.mul_zero]
        omega
    have total := finite_le (fun c => finiteSum (ticket c)) (fun _ => 1) single
    rw [sum_const] at total
    exact total
  have covers (w : Fin s) : 1≤cost w+finiteSum (fun c => ticket c w) := by
    by_cases near : ∃ j, (i=j ∨ Joined F i j) ∧ ∃ b, w=(P j).point b
    · obtain ⟨j,h,b,eq⟩ := near
      have live : quotientWithLoops F i j=1 := by
        rcases h with rfl|yes
        · simp [quotientWithLoops,plus,diagonal,(quotient_simple F).1]
        · simp [quotientWithLoops,plus,diagonal,quotientAdj,yes,yes.1]
      have one := entry_le (fun b => if w=(P j).point b then 1 else 0) b
      rw [if_pos eq] at one
      change 1≤hits j w at one
      have more := entry_le (fun j => quotientWithLoops F i j*hits j w) j
      change quotientWithLoops F i j*hits j w≤cost w at more
      rw [live,Nat.one_mul] at more
      omega
    · have far : Far P i w := fun j nh b h => near ⟨j,nh,b,h⟩
      have one := entry_le (fun c => ticket c w) (farClass P i w)
      have valid : ticket (farClass P i w) w=1 := if_pos ⟨far,rfl⟩
      rw [valid] at one
      omega
  have all := finite_le (fun _ => 1) _ covers
  rw [sum_const,sum_add,nearTotal] at all
  omega

#print axioms exterior_size_linear

end Erdos552.ExteriorGraph

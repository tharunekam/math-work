import SevenDegrees
import SevenObserved

namespace E19Seven

def earlierSizes (ps : List Nat) (inc : Nat → Nat → Bool) :=
  (List.range 6).map (fun i=>ps.countP (inc i))

theorem measured_costs (core low ps : List Nat) (inc : Nat → Nat → Bool)
    (base : (baseSites core (multiplicities low)).Perm (occupiedBase ps (signature inc))) :
    spentCost core (multiplicities low)=((earlierSizes ps inc).map cost).sum := by
  have size (i : Nat) (small : i<6) :
      degreeAt core i + low.count (2^i) = ps.countP (inc i) := by
    rw [←private_degree core low i small]
    have eq : degreeAt (baseSites core (multiplicities low)) i =
        degreeAt (occupiedBase ps (signature inc)) i := base.countP_eq _
    rw [eq,observed_degree ps inc i small]
  have sizes : List.zipWith (·+·) (degrees core) (multiplicities low)=earlierSizes ps inc := by
    change [degreeAt core 0+low.count (2^0),degreeAt core 1+low.count (2^1),
      degreeAt core 2+low.count (2^2),degreeAt core 3+low.count (2^3),
      degreeAt core 4+low.count (2^4),degreeAt core 5+low.count (2^5)]=_
    rw [size 0 (by decide),size 1 (by decide),size 2 (by decide),
      size 3 (by decide),size 4 (by decide),size 5 (by decide)]
    rfl
  simp only [spentCost,sizes]

theorem measured_last_size (points : List Nat) (old : Nat → Nat) (on : Nat → Bool)
    (bound : ∀ p∈points, old p<64) :
    let s := splitColumns (points.map (addSeventh old on))
    s.marked.length+s.newPoints=points.countP on := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    have small:=bound p (by simp)
    have rest:=ih (fun x hx=>bound x (by simp [hx]))
    cases choice:on p with
    | false => simpa [addSeventh,splitColumns,choice,small,List.countP_cons] using rest
    | true =>
      by_cases zero : old p=0
      · simp [addSeventh,splitColumns,choice,zero,List.countP_cons]
        omega
      · have lower : ¬64+old p<64 := by omega
        have ne : 64+old p≠64 := by omega
        simp [addSeventh,splitColumns,choice,lower,ne,List.countP_cons]
        omega

theorem last_cost_min (n : Nat) (lo : 3≤n) (hi : n≤5) : 2≤cost n := by
  have cases : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with h|h|h <;> subst n <;> decide

end E19Seven
#print axioms E19Seven.measured_costs
#print axioms E19Seven.measured_last_size

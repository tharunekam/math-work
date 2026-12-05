import MatchingCubic
import MatchingOdd
import MatchingSixGraph
import IntegerCubic

/-! Deficiency-one nonexistence at every degree from the original finite graph. -/
namespace Ramsey552.MatchingComplete
open EdgePentagons RegularOrders HostDeletion

private theorem sums {I : Type} (t : List I) (f : I→Int) :
    PivotTrace.total t f=(t.map f).sum := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [PivotTrace.total,ih]

private theorem nat_sum (n : Nat) (g : Nat→Int) :
    CutIncidence.total n g=((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [CutIncidence.total,ih,List.range_succ,List.sum_append]

private theorem native {n : Nat} (g : Fin n→Int) :
    PivotTrace.total (List.finRange n) g=sumF g := by
  let h (i : Nat) := if hi:i<n then g ⟨i,hi⟩ else 0
  have eq : (List.finRange n).map g=(List.range n).map h := by
    apply List.ext_getElem (by simp)
    intro i hi hj;have bound:i<n := by simpa using hi
    simp [h,bound]
  rw [sums,eq,←nat_sum]
  rfl

theorem large_even {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (size : n+k=k*k+2) (even : k%2=0) (big : 7≤k) : False := by
  obtain ⟨mate,h⟩:=MatchingOrder.exists_matching G reg size
  let A:=MatchingCubic.centered G k mate
  let t:=List.finRange n
  let c : Int:=4*(n:Int)*n*((k:Int)-2)
  have nk : k≤k*k := by simpa using Nat.mul_le_mul_left k (show 1≤k by omega)
  have nn : n≠0 := by omega
  have kk : (k:Int)-2≠0 := by omega
  have cnz : c≠0 := by dsimp [c];simp [nn,kk,Int.mul_eq_zero]
  have mult (B C : LeaveMatrix.Mat n) : PivotTrace.mul t B C=LeaveMatrix.mul B C := by
    funext i j;exact native _
  have cube (i j : Fin n) : PivotTrace.mul t A (PivotTrace.mul t A A) i j=c*A i j := by
    rw [mult,mult]
    exact MatchingCubic.cubic reg h i j
  obtain ⟨z,zz⟩:=IntegerCubic.trace_square t (fun i=>List.mem_finRange i) A c cnz cube
  have tr : PivotTrace.trace t A= -2*(n:Int)*k := (native _).trans (MatchingCubic.trace reg h even)
  rw [tr] at zz
  have fi : (4*(n:Int)*n)≠0 := by simp [nn,Int.mul_eq_zero]
  have eq : (4*(n:Int)*n)*((k:Int)*k)=(4*(n:Int)*n)*(((k:Int)-2)*(z*z)) := by
    dsimp [c] at zz
    grind +ring
  have short := Int.eq_of_mul_eq_mul_left fi eq
  apply PerfectLeave.no_trace_square ((k:Int)-2) z (by omega)
  grind +ring

/-- Every simple k-regular graph on k(k-1)+2 vertices contains a quadrilateral for k≥2. -/
theorem excluded {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (size : n+k=k*k+2) (large : 1<k) : False := by
  by_cases six : k=6
  · subst k;exact MatchingSixGraph.excluded G reg size
  by_cases multiple : k%6=0
  · exact large_even G reg size (by omega) (by omega)
  · exact MatchingOdd.excluded_mod_six G reg size large multiple

#print axioms large_even
#print axioms excluded
end Ramsey552.MatchingComplete

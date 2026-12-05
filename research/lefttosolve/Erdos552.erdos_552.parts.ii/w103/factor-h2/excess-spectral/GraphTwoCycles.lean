import ChartBounds
import TwoCycles

/-! A zero-codegree leave at excess two cannot be covered by two disjoint
cycles when the original regular degree is at least six. -/
namespace Ramsey552.GraphTwoCycles
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleBlocks
open QuotientMoments CycleCharts

private theorem two (f : Fin 2→Int) : sumF f=f 0+f 1 := by
  simp [sumF,total]

private theorem cases2 (i : Fin 2) : i=0 ∨ i=1 := by
  by_cases e : i.val=0
  · exact Or.inl (Fin.ext e)
  · right;apply Fin.ext;change i.val=1;have h:=i.isLt;omega

/-- A labeling of all vertices by the two distinct leave cycles is the only
graph-structure input. Its charts give the actual cyclic ordering, period,
and neighbors, and cover the entire indicated class. -/
theorem of_shorter {n k a b : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : (n:Int)=(k:Int)*k-k+3) (shorter : a<b)
    (o : Fin n→Fin 2) (C : Chart G o 0 a) (D : Chart G o 1 b) : k=4 := by
  let B (i j : Fin 2) := if i=0 then row (inc G) o (C.cycle.vertex 0) j
    else row (inc G) o (D.cycle.vertex 0) j
  have equitable : ∀z j, row (inc G) o z j=B (o z) j := by
    intro z j
    rcases cases2 (o z) with l|l <;> rcases cases2 j with r|r <;> subst j
    · simpa [B,l] using row_constant reg C C z l
    · simpa [B,l] using row_constant reg C D z l
    · simpa [B,l] using row_constant reg D C z l
    · simpa [B,l] using row_constant reg D D z l
  have sizes := group_sum o (fun _=>1) (fun _=>1)
  simp only [Int.mul_one,Int.one_mul] at sizes
  change sumF (fun _ : Fin n=>(1:Int))=sumF (size o) at sizes
  rw [sum_one,two,class_size C,class_size D] at sizes
  have row1 := degree_row G reg o B equitable (C.cycle.vertex 0)
  have row2 := degree_row G reg o B equitable (D.cycle.vertex 0)
  rw [C.label,two] at row1
  rw [D.label,two] at row2
  have bal := balance G o B equitable 0 1
  rw [class_size C,class_size D] at bal
  have leave2 : row (entry G) o (D.cycle.vertex 0) (o (D.cycle.vertex 0))=2 :=
    leave_pair G o (D.cycle.distinct 0) ((D.label _).trans (D.label 0).symm)
      ((D.label _).trans (D.label 0).symm) (D.cycle.neighbors 0)
  have moment := diagonal G reg o B equitable (D.cycle.vertex 0) leave2
  rw [D.label,two,class_size D] at moment
  have pos := C.cycle.pos
  have nondiv : ¬(b:Int)∣(a:Int) := by
    intro dv;have bad := Int.le_of_dvd (by omega : (0:Int)<a) dv;omega
  have cross := ChartBounds.external reg D C nondiv 0
  have b10 : B 1 0=row (inc G) o (D.cycle.vertex 0) 0 := by simp [B]
  have b00 : B 0 0=row (inc G) o (C.cycle.vertex 0) 0 := by simp [B]
  have ybound : 0≤B 1 0 ∧ B 1 0≤1 := by rw [b10];omega
  have internal (odd : (a:Int)%2=1) : B 0 0=0 ∨ B 0 0=2 := by
    rw [b00];exact ChartBounds.odd_internal reg C (by omega) 0
  have no : ((k:Int)*k-k+3)%2=1 := by
    have h : (k:Int)%2=0 ∨ (k:Int)%2=1 := by omega
    rcases h with e|e <;> rw [Int.add_emod,Int.sub_emod,Int.mul_emod,e] <;> decide
  have res := TwoCycles.degree_four k a b (B 0 0) (B 1 1) (B 0 1) (B 1 0)
    (by omega) ybound (by omega) (by omega) bal row1 (by omega) (by
      rw [Int.mul_comm (B 0 1) (B 1 0)];exact moment) internal
  omega

private def flip (i : Fin 2) : Fin 2 := if i=0 then 1 else 0

private theorem flip_injective {i j : Fin 2} (e : flip i=flip j) : i=j := by
  revert e
  rcases cases2 i with rfl|rfl <;> rcases cases2 j with rfl|rfl <;> decide

private def flipped {n m : Nat} {G : Graph (Fin n)} {o : Fin n→Fin 2} {i : Fin 2}
    (C : Chart G o i m) : Chart G (fun z=>flip (o z)) (flip i) m where
  cycle := C.cycle
  faithful := C.faithful
  label x := congrArg flip (C.label x)
  covers z h := C.covers z (flip_injective h)

/-- The two cyclic charts may have arbitrary lengths and labeling order. -/
theorem degree_four {n k a b : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : (n:Int)=(k:Int)*k-k+3)
    (o : Fin n→Fin 2) (C : Chart G o 0 a) (D : Chart G o 1 b) : k=4 := by
  by_cases lo : a<b
  · exact of_shorter G reg order lo o C D
  by_cases hi : b<a
  · exact of_shorter G reg order hi (fun z=>flip (o z)) (flipped D) (flipped C)
  have sizes := group_sum o (fun _=>1) (fun _=>1)
  simp only [Int.mul_one,Int.one_mul] at sizes
  change sumF (fun _ : Fin n=>(1:Int))=sumF (size o) at sizes
  rw [sum_one,two,class_size C,class_size D] at sizes
  have parity : ((k:Int)*k-k+3)%2=1 := by
    have h : (k:Int)%2=0 ∨ (k:Int)%2=1 := by omega
    rcases h with e|e <;> rw [Int.add_emod,Int.sub_emod,Int.mul_emod,e] <;> decide
  omega

#print axioms degree_four
end Ramsey552.GraphTwoCycles

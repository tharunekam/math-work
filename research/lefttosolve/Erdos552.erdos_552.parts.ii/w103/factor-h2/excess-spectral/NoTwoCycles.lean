import UniqueEven
import GraphTwoCycles
import LeaveDegree

/-! No finite regular quadrilateral-free graph has precisely two cyclic charts
covering the zero-codegree leave. Both the order and the degree are derived. -/
namespace Ramsey552.NoTwoCycles
open EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleBlocks CycleCharts QuotientMoments

private theorem either (j : Fin 2) : j=0 ∨ j=1 := by
  by_cases z : j.val=0
  · exact Or.inl (Fin.ext z)
  · right;apply Fin.ext;change j.val=1;have :=j.isLt;omega

private theorem double (f : Fin 2→Int) : sumF f=f 0+f 1 := by
  simp [sumF,CutIncidence.total]

/-- Two disjoint faithful charts covering the leave are impossible without
any externally supplied order, evenness, degree, or quotient hypothesis. -/
theorem impossible {n k a b : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (o : Fin n→Fin 2) (C : Chart G o 0 a) (D : Chart G o 1 b) : False := by
  have leave2 := neighbor_sum C.cycle 0 (fun _=>1)
  simp only [Int.mul_one] at leave2
  change sumF (entry G (C.cycle.vertex 0))=2 at leave2
  have mass := LeaveDegree.leave_total G reg (C.cycle.vertex 0)
  have excess : (n:Int)=(k:Int)*k-k+3 := by omega
  have four := GraphTwoCycles.degree_four G reg excess o C D
  subst k
  have sizes := group_sum o (fun _=>1) (fun _=>1)
  simp only [Int.mul_one,Int.one_mul] at sizes
  change sumF (fun _ : Fin n=>(1:Int))=sumF (size o) at sizes
  rw [sum_one,double,class_size C,class_size D] at sizes
  let len (i : Fin 2) := if i=0 then a else b
  have charts (i : Fin 2) : Chart G o i (len i) := by
    by_cases zero : i=0
    · subst i;exact C
    · have one : i=1 := (either i).resolve_left zero
      subst i;exact D
  have sq : ∃l:Int,l*l=(4:Int)+1 := by
    by_cases ev:a%2=0
    · apply UniqueEven.square G reg o len charts 0 ev
      intro i ne
      rcases either i with rfl|rfl
      · contradiction
      · change b%2=1;omega
    · apply UniqueEven.square G reg o len charts 1 (by change b%2=0;omega)
      intro i ne
      rcases either i with rfl|rfl
      · change a%2=1;omega
      · contradiction
  obtain ⟨l,eq⟩ := sq
  have rem := congrArg (fun z:Int=>z%3) eq
  change (l*l)%3=2 at rem
  rw [Int.mul_emod] at rem
  have possibilities : l%3=0 ∨ l%3=1 ∨ l%3=2 := by omega
  rcases possibilities with z|z|z <;> rw [z] at rem <;> contradiction

#print axioms impossible
end Ramsey552.NoTwoCycles

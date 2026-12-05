import Antiharmonic
import CycleCharts
import LeaveAction

/-! A unique even cycle among the charted zero-codegree leave components
forces k+1 to be the square of an integer. -/
namespace Ramsey552.UniqueEven
open EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleBlocks CycleCharts LeaveAction Antiharmonic

noncomputable def vector {n h d : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {t : Fin h}
    (D : Chart G o t d) (z : Fin n) : Int :=
  if hz:o z=t then sign (Classical.choose (D.covers z hz)).val else 0

private theorem even_value {n h d : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {t : Fin h}
    (D : Chart G o t d) (even : d%2=0) (x : Int) : vector D (D.cycle.vertex x)=sign x := by
  unfold vector
  rw [dif_pos (D.label x)]
  let q := Classical.choose (D.covers (D.cycle.vertex x) (D.label x))
  have eq : D.cycle.vertex q.val=D.cycle.vertex x := Classical.choose_spec (D.covers (D.cycle.vertex x) (D.label x))
  have d2 : (2:Int)∣(d:Int) := Int.dvd_of_emod_eq_zero (by omega)
  have dv := Int.dvd_trans d2 ((D.faithful _ _).mp eq)
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dv)
  change sign q.val=sign x
  simp only [sign,same]

private theorem other_value {n h d e : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {t j : Fin h}
    (D : Chart G o t d) (C : Chart G o j e) (diff : j≠t) (x : Int) :
    vector D (C.cycle.vertex x)=0 := by simp [vector,C.label,diff]

/-- This statement applies to any finite number of odd cycles alongside
one even cycle. It derives the integral square from the actual graph. -/
theorem square {n h k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (o : Fin n→Fin h) (length : Fin h→Nat) (charts : ∀j,Chart G o j (length j)) (t : Fin h)
    (even : length t%2=0) (odd : ∀j,j≠t → length j%2=1) : ∃l:Int,l*l=(k:Int)+1 := by
  let D := charts t
  let w := vector D
  let s := act (inc G) w
  let l := s (D.cycle.vertex 0)
  have we (x : Int) : w (D.cycle.vertex x)=sign x := even_value D even x
  have wo (j : Fin h) (diff : j≠t) (x : Int) : w ((charts j).cycle.vertex x)=0 :=
    other_value D (charts j) diff x
  have eig (z : Fin n) : act (entry G) w z= -2*w z := by
    by_cases owns : o z=t
    · obtain ⟨q,eq⟩ := D.covers z owns
      rw [←eq]
      unfold act;rw [neighbor_sum D.cycle]
      simp only [we,next,prev];omega
    · obtain ⟨q,eq⟩ := (charts (o z)).covers z rfl
      have e := neighbor_sum (charts (o z)).cycle (q.val:Int) w
      simp only [wo (o z) owns] at e
      have zero := wo (o z) owns q.val
      rw [eq] at e zero
      unfold act;rw [e,zero];decide
  have seig (z : Fin n) : act (entry G) s z= -2*s z := by
    have c := commute_vector G reg w z
    rwa [funext eig,scale] at c
  have localAnti (j : Fin h) (x : Int) :
      s ((charts j).cycle.vertex (x+1))+s ((charts j).cycle.vertex (x-1))=
        -2*s ((charts j).cycle.vertex x) :=
    (neighbor_sum (charts j).cycle x s).symm.trans (seig _)
  have scalar (z : Fin n) : s z=l*w z := by
    by_cases owns : o z=t
    · obtain ⟨q,eq⟩ := D.covers z owns
      rw [←eq,we]
      have seq := alternating D.cycle.pos (fun x=>s (D.cycle.vertex x))
        (fun x=>congrArg s (D.cycle.periodic x)) (localAnti t) q.val
      exact seq.trans (Int.mul_comm _ _)
    · obtain ⟨q,eq⟩ := (charts (o z)).covers z rfl
      have nil := odd_zero (odd _ owns) (fun x=>s ((charts (o z)).cycle.vertex x))
        (fun x=>congrArg s ((charts (o z)).cycle.periodic x)) (localAnti (o z)) q.val
      have zero := wo (o z) owns q.val
      rw [eq] at nil zero
      rw [nil,zero,Int.mul_zero]
  have value (z : Fin n) : l*(l*w z)+(-2*w z)=sumF w+((k:Int)-1)*w z := by
    have id := identity_vector G reg w z
    change act (inc G) s z+act (entry G) w z=_ at id
    rw [funext scalar,scale,eig] at id
    change l*s z+ -2*w z=_ at id
    rwa [scalar z] at id
  have v0 := value (D.cycle.vertex 0)
  have v1 := value (D.cycle.vertex 1)
  rw [we,show sign 0=1 by decide] at v0
  rw [we,show sign 1= -1 by decide] at v1
  exact ⟨l,by grind⟩

#print axioms square
end Ramsey552.UniqueEven

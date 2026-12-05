import PerfectLeave
import LeaveAction
import LeaveDegree

/-! The matching at excess one follows from the given order; its two
invariant parts satisfy the exact operator-square identities. -/
namespace Ramsey552.MatchingOrder
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave LeaveAction

private theorem totalMono (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i≤g i) :
    total n f≤total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have lo := ih (fun i hi=>h i (by omega))
    have hi := h n (by omega)
    simp only [total]; omega

private theorem sumMono {n : Nat} {f g : Fin n→Int} (h : ∀i,f i≤g i) : sumF f≤sumF g := by
  apply totalMono
  intro i hi; simp only [dif_pos hi]; exact h _

private theorem zero (n : Nat) : sumF (fun _ : Fin n=>(0:Int))=0 := by
  simpa using sum_left_mul 0 (fun _ : Fin n=>(0:Int))

/-- No assumption about an existing matching or a labeling of its pairs. -/
theorem exists_matching {n k : Nat} (G : Graph (Fin n)) (reg : Degree G k)
    (order : n+k=k*k+2) : ∃ mate : Fin n→Fin n, IsMatching G mate := by
  classical
  have rel (i : Fin n) : ∃ j, ∀z, Leave G i z ↔ z=j := by
    have mass := LeaveDegree.leave_total G reg i
    have castOrder := congrArg Int.ofNat order
    change ((n+k:Nat):Int)=((k*k+2:Nat):Int) at castOrder
    simp only [Int.natCast_add,Int.natCast_mul] at castOrder
    have one : sumF (entry G i)=1 := by omega
    have witness : ∃ j,Leave G i j := by
      apply Classical.byContradiction
      intro none
      have all (j : Fin n) : entry G i j=0 := by
        have h : ¬Leave G i j := fun e=>none ⟨j,e⟩
        simp [entry,h]
      rw [congrArg sumF (funext all),zero] at one
      contradiction
    obtain ⟨j,hj⟩ := witness
    refine ⟨j,fun z=>⟨?_,fun eq=>eq ▸ hj⟩⟩
    intro hz
    apply Classical.byContradiction
    intro ne
    let mk := fun a b : Fin n=>if a=b then (1:Int) else 0
    have lo := @sumMono n (fun a=>mk a j+mk a z) (entry G i) (fun a=>by
      by_cases h:a=j
      · subst a;simp [mk,Ne.symm ne,entry,hj]
      · by_cases e:a=z
        · subst a;simp [mk,h,entry,hz]
        · simp only [mk,if_neg h,if_neg e,Int.zero_add]
          unfold entry;split <;> decide)
    change sumF (fun a=>(if a=j then 1 else 0)+(if a=z then 1 else 0))≤_ at lo
    rw [sum_add,marker,marker,one] at lo
    omega
  let mate := fun i=>(rel i).choose
  exact ⟨mate,fun i=>(rel i).choose_spec⟩

private theorem reindex {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (h : IsMatching G mate) (f : Fin n→Int) : sumF (fun i=>f (mate i))=sumF f := by
  let a := fun i j=>if j=mate i then f j else 0
  have outer (i : Fin n) : sumF (a i)=f (mate i) := by
    rw [←marker (mate i) (f (mate i))]
    apply congrArg sumF;funext j;by_cases e:j=mate i <;> simp [a,e]
  have inner (j : Fin n) : sumF (fun i=>a i j)=f j := by
    rw [←marker (mate j) (f j)]
    apply congrArg sumF;funext i
    have iff : j=mate i ↔ i=mate j := by
      constructor
      · rintro rfl; exact (involution h i).symm
      · rintro rfl; exact (involution h j).symm
    simp only [a,iff]
  exact (congrArg sumF (funext outer)).symm.trans
    ((sum_exchange a).trans (congrArg sumF (funext inner)))

theorem matching_action {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (h : IsMatching G mate) (f : Fin n→Int) (v : Fin n) : act (entry G) f v=f (mate v) := by
  unfold act
  rw [←marker (mate v) (f (mate v))]
  apply congrArg sumF;funext j
  by_cases e:j=mate v
  · subst j
    have le := (h v (mate v)).mpr rfl
    simp [entry,le]
  · have le : ¬Leave G v j := fun z=>e ((h v j).mp z)
    simp [entry,le,e]

theorem square_on_pairs {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (f : Fin n→Int) (constant : ∀v,f (mate v)=f v)
    (v : Fin n) : act (inc G) (act (inc G) f) v=sumF f+((k:Int)-2)*f v := by
  have eq := identity_vector G reg f v
  rw [matching_action h,constant] at eq
  grind +ring

theorem square_on_differences {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (f : Fin n→Int) (opposite : ∀v,f (mate v)= -f v)
    (v : Fin n) : act (inc G) (act (inc G) f) v=(k:Int)*f v := by
  have half := reindex h f
  have replacement : (fun i=>f (mate i))=(fun i=>(-1:Int)*f i) := by
    funext i;rw [opposite];simp
  rw [replacement,sum_left_mul] at half
  have mass : sumF f=0 := by omega
  have eq := identity_vector G reg f v
  rw [matching_action h,opposite,mass] at eq
  grind +ring

theorem mate_incidence {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) (v : Fin n) :
    inc G v (mate v)=((k%2:Nat):Int) := by
  obtain ⟨t,par⟩ := nontriangle_parity G reg v
  have eq : sumF (fun i=>inc G v i*entry G v i)=act (entry G) (inc G v) v := by
    unfold act
    exact congrArg sumF (funext (fun i=>Int.mul_comm _ _))
  rw [eq,matching_action h] at par
  by_cases ed : G.adj v (mate v) <;> simp [inc,ed] at par ⊢ <;> omega

#print axioms mate_incidence
#print axioms exists_matching
#print axioms square_on_pairs
#print axioms square_on_differences
end Ramsey552.MatchingOrder

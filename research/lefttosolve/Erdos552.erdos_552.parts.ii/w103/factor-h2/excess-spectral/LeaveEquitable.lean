import LeaveDegree

/-! The connected components of the zero-codegree graph form an equitable
partition of the original graph at every order of excess two. -/
namespace Ramsey552.LeaveEquitable
open EdgePentagons RegularOrders HostDeletion LeaveMatrix QuotientMoments

inductive Reach {n : Nat} (G : Graph (Fin n)) (x : Fin n) : Fin n → Prop where
  | refl : Reach G x x
  | step {y z} : Reach G x y → Leave G y z → Reach G x z

theorem trans {n} {G : Graph (Fin n)} {x y z} (a : Reach G x y) (b : Reach G y z) :
    Reach G x z := by
  induction b with
  | refl => exact a
  | step _ e ih => exact ih.step e

theorem symm {n} {G : Graph (Fin n)} {x y} (h : Reach G x y) : Reach G y x := by
  induction h with
  | refl => exact .refl
  | step _ e ih =>
    exact trans (Reach.step Reach.refl ((leave_sym G _ _).mp e)) ih

/-- Choose a maximum inside the component, with a witness even when other
components are empty or carry larger values. -/
private theorem maximum {n} (G : Graph (Fin n)) (f : Fin n→Int) (x : Fin n) :
    ∃ m, Reach G x m ∧ ∀v, Reach G x v → f v≤f m := by
  classical
  have partialMax (t : Nat) : ∃ m, Reach G x m ∧ ∀v : Fin n, v.val<t → Reach G x v → f v≤f m := by
    induction t with
    | zero => exact ⟨x,.refl,fun _ h _=>by omega⟩
    | succ t ih =>
      obtain ⟨m,hm,bound⟩ := ih
      by_cases improved : ∃v : Fin n, v.val=t ∧ Reach G x v ∧ f m<f v
      · obtain ⟨v,hv,reach,larger⟩ := improved
        refine ⟨v,reach,?_⟩
        intro w hw conn
        by_cases old : w.val<t
        · have := bound w old conn; omega
        · have e : w=v := Fin.ext (by omega)
          rw [e];exact Int.le_refl _
      · refine ⟨m,hm,?_⟩
        intro w hw conn
        by_cases old : w.val<t
        · exact bound w old conn
        · have bounded : ¬f m<f w := fun bad => improved ⟨w,by omega,conn,bad⟩
          omega
  obtain ⟨m,hm,bound⟩ := partialMax n
  exact ⟨m,hm,fun w hw=>bound w w.isLt hw⟩

private theorem accumulate {n} (G : Graph (Fin n)) {x a b : Fin n}
    (ne : a≠b) (pair : ∀z,Leave G x z ↔ z=a ∨ z=b) (f : Fin n→Int) :
    sumF (fun z=>entry G x z*f z)=f a+f b := by
  classical
  have point (z : Fin n) : entry G x z*f z =
      (if z=a then f a else 0)+(if z=b then f b else 0) := by
    unfold entry;rw [pair]
    by_cases u : z=a <;> by_cases v : z=b <;> simp_all
  rw [show (fun z=>entry G x z*f z)=_ from funext point,sum_add,marker,marker]

private theorem compose {n} (A B : Mat n) (f : Fin n→Int) (x : Fin n) :
    sumF (fun y=>A x y*sumF (fun z=>B y z*f z)) =
    sumF (fun z=>mul A B x z*f z) := by
  simp only [←sum_left_mul]
  rw [sum_exchange]
  congr 1;funext z
  rw [Int.mul_comm (mul A B x z),mul,←sum_left_mul]
  congr 1;funext y
  grind

theorem harmonic {n k h} (G : Graph (Fin n)) (reg : Degree G k) (excess : n+k=k*k+3)
    (o : Fin n→Fin h) (closed : ∀ x y,Leave G x y → o x=o y) (j : Fin h) (x : Fin n) :
    sumF (fun z=>entry G x z*row (inc G) o z j)=2*row (inc G) o x j := by
  let f (z : Fin n) := mark (o z) j
  have doubled (y : Fin n) : sumF (fun z=>entry G y z*f z)=f y+f y := by
    obtain ⟨a,b,ne,pair⟩ := LeaveDegree.exactly_two_of_excess G reg excess y
    have ha := closed y a ((pair a).mpr (Or.inl rfl))
    have hb := closed y b ((pair b).mpr (Or.inr rfl))
    rw [accumulate G ne pair]; simp only [f,←ha,←hb]
  unfold row
  change sumF (fun y=>entry G x y*sumF (fun z=>inc G y z*f z)) = 2*sumF (fun z=>inc G x z*f z)
  rw [compose]
  simp only [←commute G reg]
  rw [←compose]
  simp only [doubled,Int.mul_add,sum_add]
  omega

/-- Two vertices joined in the leave have equal adjacency counts into any
union of leave components. -/
theorem counts_eq {n k h} (G : Graph (Fin n)) (reg : Degree G k) (excess : n+k=k*k+3)
    (o : Fin n→Fin h) (closed : ∀ x y,Leave G x y → o x=o y) (j : Fin h)
    {x y : Fin n} (path : Reach G x y) : row (inc G) o x j=row (inc G) o y j := by
  let f (z : Fin n) := row (inc G) o z j
  obtain ⟨m,conn,bound⟩ := maximum G f x
  have propagate : ∀ z,Reach G m z → f z=f m := by
    intro z walk
    induction walk with
    | refl => rfl
    | @step u v prev edge ih =>
      obtain ⟨a,b,ne,pair⟩ := LeaveDegree.exactly_two_of_excess G reg excess u
      have bal := harmonic G reg excess o closed j u
      change sumF (fun z=>entry G u z*f z)=2*f u at bal
      rw [accumulate G ne pair] at bal
      have toU := trans conn prev
      have ba := bound a (toU.step ((pair a).mpr (Or.inl rfl)))
      have bb := bound b (toU.step ((pair b).mpr (Or.inr rfl)))
      rcases (pair v).mp edge with rfl|rfl <;> omega
  exact (propagate x (symm conn)).trans (propagate y (trans (symm conn) path)).symm

/-- Every faithful labeling of the connected components has a well-defined
quotient matrix. No equitability or cycle ordering is assumed. -/
theorem quotient_exists {n k h} (G : Graph (Fin n)) (reg : Degree G k) (excess : n+k=k*k+3)
    (o : Fin n→Fin h) (classes : ∀ x y,o x=o y ↔ Reach G x y) :
    ∃ b : Fin h→Fin h→Int, ∀ x j, row (inc G) o x j=b (o x) j := by
  classical
  let b (i j : Fin h) := if p : ∃ z,o z=i then row (inc G) o (Classical.choose p) j else 0
  refine ⟨b,?_⟩
  intro x j
  have existsRep : ∃z,o z=o x := ⟨x,rfl⟩
  simp only [b,dif_pos existsRep]
  exact counts_eq G reg excess o (fun u v e=>(classes u v).mpr (.step .refl e)) j
    ((classes _ _).mp (Classical.choose_spec existsRep).symm)

/-- The quotient and component labels are constructed solely from the graph. -/
theorem quotient_from_graph {n k} (G : Graph (Fin n)) (reg : Degree G k) (excess : n+k=k*k+3) :
    ∃ (o : Fin n→Fin n) (b : Fin n→Fin n→Int),
      (∀ x y,o x=o y ↔ Reach G x y) ∧ ∀ x j,row (inc G) o x j=b (o x) j := by
  classical
  let r : Setoid (Fin n) := ⟨Reach G,⟨fun _ => .refl,fun p => symm p,fun p q => trans p q⟩⟩
  have chooseVertex (q : Quotient r) : ∃ v,Quotient.mk r v=q := by
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨v,rfl⟩
  let rep (q : Quotient r) : Fin n := Classical.choose (chooseVertex q)
  have spec (q : Quotient r) : Quotient.mk r (rep q)=q := Classical.choose_spec (chooseVertex q)
  let o (x : Fin n) := rep (Quotient.mk r x)
  have classes (x y : Fin n) : o x=o y ↔ Reach G x y := by
    constructor
    · intro equal
      apply @Quotient.exact _ r x y
      exact (spec _).symm.trans ((congrArg (Quotient.mk r) equal).trans (spec _))
    · intro connected
      exact congrArg rep (@Quotient.sound _ r x y connected)
  obtain ⟨b,eq⟩ := quotient_exists G reg excess o classes
  exact ⟨o,b,classes,eq⟩

#print axioms quotient_from_graph
#print axioms harmonic
#print axioms counts_eq
#print axioms quotient_exists
end Ramsey552.LeaveEquitable

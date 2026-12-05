import ChartQuotient59
import ListQuotient59

/-! No 8-regular graph on 59 vertices with at most one common neighbor per
distinct pair admits a full finite cyclic charting of its zero-codegree leave. -/
namespace Ramsey552.Charted59
open EdgePentagons RegularOrders HostDeletion CycleCharts Rows59 ChartQuotient59 ListQuotient59

private theorem row_for {h : Nat} {G : Graph (Fin 59)} {o : Fin 59→Fin h} {len : Fin h→Nat}
    (reg : Degree G 8) (C : ∀i,Chart G o i (len i)) (i : Fin h) (xs : List (Fin h)) :
    RowChoice (len i) (xs.map (fun j=>(len j,decide (i=j))))
      ((xs.map (q C i)).sum) ((xs.map (fun j=>q C i j*q C j i)).sum) := by
  induction xs with
  | nil => exact .nil
  | cons j xs ih =>
    have choice := choice_allowed reg C i j
    have step := RowChoice.cons choice.1 ih
    rw [choice.2] at step
    exact step

/-- Every row of the actual graph yields the exact inductive mathematical
RowChoice used by the order-59 finite checker. -/
theorem all_rows {h : Nat} (G : Graph (Fin 59)) (reg : Degree G 8)
    (o : Fin 59→Fin h) (len : Fin h→Nat) (C : ∀i,Chart G o i (len i)) :
    rows ((labels len).map len)=true := by
  let ls := labels len
  apply List.all_eq_true.mpr
  rintro ⟨a,u⟩ mem
  have info := List.mem_zipIdx mem
  have ub : u<ls.length := by simpa [ls] using info.2.1
  let i := ls[u]
  have same : a=len i := by simpa [ls,i] using info.2.2
  subst a
  change row (len i) (mark (ls.map len) u) 8 (len i+5)=true
  rw [row_exact,marks len ls (nodup len) u ub]
  have deg := sorted_sum len (q C i)
  rw [degree reg C i] at deg
  have ds : (ls.map (q C i)).sum=8 := by unfold ls;omega
  have mo := sorted_sum len (fun j=>q C i j*q C j i)
  simp only [Int.natCast_mul,moment reg C i] at mo
  have ms : (ls.map (fun j=>q C i j*q C j i)).sum=len i+5 := by unfold ls;omega
  have cert := row_for reg C i ls
  rwa [ds,ms] at cert

#print axioms all_rows
end Ramsey552.Charted59

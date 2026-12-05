import ChartBounds
import Rows59

/-! The actual natural-valued cycle quotient of a hypothetical 8-regular
graph of order 59 meets the local constraints of the finite row checker. -/
namespace Ramsey552.ChartQuotient59
open CutIncidence EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleBlocks CycleCharts QuotientMoments

private theorem total_mono (n : Nat) (f g : Nat→Int) (h : ∀i<n,f i≤g i) : total n f≤total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have first:=ih (fun i hi=>h i (by omega));have last:=h n (by omega)
    simp only [total];omega

private theorem mono {n : Nat} {f g : Fin n→Int} (h : ∀z,f z≤g z) : sumF f≤sumF g := by
  apply total_mono;intro i hi;simp only [dif_pos hi];apply h

theorem at_least_three {n h m : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {j : Fin h}
    (C : Chart G o j m) : 3≤m := by
  have pos := C.cycle.pos
  by_cases e:m=1 ∨ m=2
  · have dv : (m:Int)∣(0+1)-(0-1) := by rcases e with rfl|rfl <;> decide
    exact (C.cycle.distinct 0 ((C.faithful _ _).mpr dv)).elim
  · omega

noncomputable def quotient {n h : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h}
    {len : Fin h→Nat} (C : ∀i,Chart G o i (len i)) (i j : Fin h) : Int :=
  row (inc G) o ((C i).cycle.vertex 0) j

noncomputable def q {n h : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h}
    {len : Fin h→Nat} (C : ∀i,Chart G o i (len i)) (i j : Fin h) : Nat := (quotient C i j).toNat

theorem cast_q {n h : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (C : ∀i,Chart G o i (len i)) (i j : Fin h) : (q C i j:Int)=quotient C i j := by
  unfold q;apply Int.toNat_of_nonneg
  unfold quotient row;rw [reindex (C j)]
  have nonneg (v : Fin (len j)) : (0:Int)≤inc G ((C i).cycle.vertex 0) ((C j).cycle.vertex v.val) := by
    unfold inc;split <;> decide
  have e:=mono nonneg;rw [sum_zero] at e;exact e

private theorem equitable {n h k : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (reg : Degree G k) (C : ∀i,Chart G o i (len i)) (z : Fin n) (j : Fin h) :
    row (inc G) o z j=quotient C (o z) j := row_constant reg (C (o z)) (C j) z rfl

theorem upper {n h : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (C : ∀i,Chart G o i (len i)) (i j : Fin h) :
    q C i j≤len j-(if i=j then 1 else 0) := by
  let x := (C i).cycle.vertex 0
  let f := fun v : Fin (len j)=>inc G x ((C j).cycle.vertex v.val)
  have bound (v : Fin (len j)) : f v≤1 := by unfold f inc;split <;> decide
  have qsum : (q C i j:Int)=sumF f := (cast_q C i j).trans (reindex (C j) (inc G x))
  by_cases eq : i=j
  · subst j
    let v0 : Fin (len i) := ⟨0,(C i).cycle.pos⟩
    have zero : f v0=0 := by simp [f,x,v0,inc,G.loopless]
    have improved (v : Fin (len i)) : f v+(if v=v0 then 1 else 0)≤1 := by
      by_cases e:v=v0
      · subst v;rw [zero];simp
      · simpa [e] using bound v
    have lim:=mono improved
    rw [sum_add,marker,sum_one,←qsum] at lim
    simp;omega
  · have lim:=mono bound;rw [sum_one,←qsum] at lim;simp [eq];omega

theorem relation {n h k : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (reg : Degree G k) (C : ∀i,Chart G o i (len i)) (i j : Fin h) :
    len i*q C i j=len j*q C j i := by
  have rel := balance G o (quotient C) (equitable reg C) i j
  rw [class_size (C i),class_size (C j),←cast_q,←cast_q] at rel
  exact Int.ofNat_inj.mp (by simpa using rel)

theorem choice_allowed {n h k : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (reg : Degree G k) (C : ∀i,Chart G o i (len i)) (i j : Fin h) :
    Rows59.allowed (len i) (len j) (decide (i=j)) (q C i j)=true ∧
      len i*q C i j/len j=q C j i := by
  have balance:=relation reg C i j
  have pos := (C j).cycle.pos
  have div : len i*q C i j/len j=q C j i := by rw [balance,Nat.mul_div_cancel_left _ pos]
  refine ⟨?_,div⟩
  unfold Rows59.allowed
  apply decide_eq_true
  rw [div]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using upper C i j
  · rw [balance,Nat.mul_mod_right]
  · intro big
    by_cases dv : (len i:Int)∣(len j:Int)
    · exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp dv)
    · have opts := ChartBounds.external reg (C i) (C j) dv 0
      change quotient C i j=0 ∨ quotient C i j=1 at opts
      rw [←cast_q] at opts;omega
  · intro big
    by_cases dv : (len j:Int)∣(len i:Int)
    · exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp dv)
    · have opts := ChartBounds.external reg (C j) (C i) dv 0
      change quotient C j i=0 ∨ quotient C j i=1 at opts
      rw [←cast_q] at opts;omega
  · rintro ⟨same,odd⟩
    have e := of_decide_eq_true same;subst j
    have diag:=ChartBounds.odd_internal reg (C i) odd 0
    change quotient C i i=0 ∨ quotient C i i=2 at diag
    rw [←cast_q] at diag;omega

theorem degree {h : Nat} {G : Graph (Fin 59)} {o : Fin 59→Fin h} {len : Fin h→Nat}
    (reg : Degree G 8) (C : ∀i,Chart G o i (len i)) (i : Fin h) :
    sumF (fun j=>(q C i j:Int))=8 := by
  have eq:=degree_row G reg o (quotient C) (equitable reg C) ((C i).cycle.vertex 0)
  rw [(C i).label] at eq
  simp only [cast_q];exact eq

theorem moment {h : Nat} {G : Graph (Fin 59)} {o : Fin 59→Fin h} {len : Fin h→Nat}
    (reg : Degree G 8) (C : ∀i,Chart G o i (len i)) (i : Fin h) :
    sumF (fun j=>(q C i j:Int)*q C j i)=(len i:Int)+5 := by
  let c := C i
  have leave2 := leave_pair G o (c.cycle.distinct 0) ((c.label _).trans (c.label 0).symm)
    ((c.label _).trans (c.label 0).symm) (c.cycle.neighbors 0)
  have eq:=diagonal G reg o (quotient C) (equitable reg C) (c.cycle.vertex 0) leave2
  rw [c.label,class_size c] at eq
  simp only [cast_q];omega

theorem sum_lengths {n h : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {len : Fin h→Nat}
    (C : ∀i,Chart G o i (len i)) : sumF (fun i=>(len i:Int))=n := by
  have grouped:=group_sum o (fun _=>1) (fun _=>1)
  simp only [Int.mul_one,Int.one_mul] at grouped
  change sumF (fun _:Fin n=>(1:Int))=sumF (size o) at grouped
  have ids : size o=fun i=>(len i:Int) := funext (fun i=>class_size (C i))
  rwa [sum_one,ids,eq_comm] at grouped

#print axioms choice_allowed
#print axioms moment
end Ramsey552.ChartQuotient59

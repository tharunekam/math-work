import OddBlock
import QuotientMoments

/-! A chart for one entire class of a vertex partition identifies the
class row and class size with the corresponding finite cyclic sums. -/
namespace Ramsey552.CycleCharts
open CutIncidence EdgePentagons RegularOrders PrimeFiber HostDeletion LeaveMatrix CycleBlocks QuotientMoments

structure Chart {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (j : Fin h) (m : Nat) where
  cycle : Cycle G m
  faithful : ∀i l, cycle.vertex i=cycle.vertex l ↔ (m:Int)∣i-l
  label : ∀i, o (cycle.vertex i)=j
  covers : ∀z, o z=j → ∃i:Fin m, cycle.vertex (i.val:Int)=z

private theorem total_ext (n : Nat) {f g : Nat→Int} (e : ∀i<n,f i=g i) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,total,ih (fun i hi=>e i (by omega)),e n (by omega)]

private theorem total_one (n : Nat) : total n (fun _=>1)=(n:Int) := by
  induction n with
  | zero => rfl
  | succ m ih => simp [total,ih]

theorem sum_one (n : Nat) : sumF (fun _ : Fin n=>1)=(n:Int) := by
  unfold sumF
  exact (total_ext n (g:=fun _=>1) (fun i hi=>by simp [hi])).trans (total_one n)

theorem sum_zero (n : Nat) : sumF (fun _ : Fin n=>(0:Int))=0 := by
  simpa using sum_left_mul 0 (fun _ : Fin n=>(0:Int))

private theorem injective {n h m : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {j : Fin h}
    (C : Chart G o j m) {a b : Fin m}
    (eq : C.cycle.vertex a.val=C.cycle.vertex b.val) : a=b := by
  have d := (C.faithful _ _).mp eq
  have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)
  rw [Int.emod_eq_of_lt (by omega) (by have := a.isLt;omega),
    Int.emod_eq_of_lt (by omega) (by have := b.isLt;omega)] at rem
  apply Fin.ext;omega

/-- Reindex an arbitrary sum over a partition class by its injective cyclic chart. -/
theorem reindex {n h m : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {j : Fin h}
    (C : Chart G o j m) (f : Fin n→Int) :
    sumF (fun z=>f z*mark (o z) j)=sumF (fun i : Fin m=>f (C.cycle.vertex i.val)) := by
  classical
  let v := fun i : Fin m=>C.cycle.vertex i.val
  have point (z : Fin n) : f z*mark (o z) j=sumF (fun i : Fin m=>if z=v i then f (v i) else 0) := by
    by_cases owns : o z=j
    · obtain ⟨w,ew⟩ := C.covers z owns
      have pres : v w=z := ew
      have eq : (fun i : Fin m=>if z=v i then f (v i) else 0)=
          (fun i=>if i=w then f z else 0) := by
        funext i
        by_cases e:i=w
        · subst i;simp [pres]
        · have diff : z≠v i := fun h=>e (injective C (h.symm.trans pres.symm))
          simp [diff,e]
      rw [eq,marker];simp [mark,owns]
    · have no (i : Fin m) : z≠v i := fun e=>owns (e ▸ C.label i.val)
      simp only [if_neg (no _),sum_zero]
      simp [mark,owns]
  calc
    _ = sumF (fun z=>sumF (fun i : Fin m=>if z=v i then f (v i) else 0)) :=
      congrArg sumF (funext point)
    _ = sumF (fun i : Fin m=>sumF (fun z=>if z=v i then f (v i) else 0)) := sum_exchange _
    _ = _ := congrArg sumF (funext (fun i=>marker (v i) (f (v i))))

theorem class_size {n h m : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {j : Fin h}
    (C : Chart G o j m) : size o j=(m:Int) := by
  have e := reindex C (fun _=>1)
  simp only [Int.one_mul,sum_one] at e;exact e

theorem row_as_block {n h a b : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {s t : Fin h}
    (C : Chart G o s a) (D : Chart G o t b) (x : Int) :
    row (inc G) o (C.cycle.vertex x) t=total b (fun j=>block C.cycle D.cycle x j) := by
  unfold row
  rw [reindex D]
  unfold sumF
  apply total_ext;intro i hi;simp [hi,block]

theorem row_constant {n h k a b : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {s t : Fin h}
    (reg : Degree G k) (C : Chart G o s a) (D : Chart G o t b) (z : Fin n) (owned : o z=s) :
    row (inc G) o z t=row (inc G) o (C.cycle.vertex 0) t := by
  obtain ⟨q,eq⟩ := C.covers z owned
  rw [←eq,row_as_block C D,row_as_block C D]
  have count (l : Nat) : total b (fun j=>block C.cycle D.cycle l j)=
      total b (fun j=>block C.cycle D.cycle 0 j) := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Int.natCast_succ,equitable_step reg];exact ih
  exact count q.val

#print axioms reindex
#print axioms row_constant
end Ramsey552.CycleCharts

import FieldExceptionalSpokes
import FieldExceptionalMeasured
import ReflectedGramSoundness

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables
open Erdos132.ReflectedPattern (colour)
open Signature
open Leaves

def one (n word star : Nat) : Diagram := ⟨n,word,[star],0⟩

private theorem diagram_comm (d : Diagram) (i j : Nat) : d.edge i j=d.edge j i := by
  simp only [Diagram.edge,min_comm i j,max_comm i j]

private theorem component_small (i t : Nat) : component i t<4 := by
  induction i generalizing t with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ i h => exact h (t/4)

theorem old_comm {n : Nat} (w : Nat) (i j : Fin n) : old w i j=old w j i := by
  simp only [old,min_comm i.val j.val,max_comm i.val j.val]

theorem replaced_comm {n : Nat} (w : Nat) (m : Fin n) (t : Nat) (i j : Fin n) :
    replaced w m t i j=replaced w m t j i := by
  by_cases hi : i=m <;> by_cases hj : j=m <;> simp [replaced,hi,hj,old_comm w i j]

theorem replaced_short {n : Nat} {w : Nat} (valid : ∀ i j : Fin n,i≠j → old w i j<4)
    (m : Fin n) (t : Nat) {i j : Fin n} (ne : i≠j) : replaced w m t i j<4 := by
  by_cases hi : i=m
  · subst i
    simpa [replaced,spoke,ne.symm,show j.val≠m.val from fun h => ne.symm (Fin.ext h)]
      using component_small (if j.val<m.val then j.val else j.val-1) t
  · by_cases hj : j=m
    · subst j
      simpa [replaced,spoke,hi,show i.val≠m.val from fun h => hi (Fin.ext h)]
        using component_small (if i.val<m.val then i.val else i.val-1) t
    · simpa [replaced,hi,hj] using valid i j ne

theorem old_distance {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) {w : Nat} (valid : ∀ i j : Fin n,i≠j → old w i j<4)
    (measured : ∀ i j : Fin n,i<j → sqDist (x i.val) (x j.val)=(R (colour (k:=4) w i j).val)^2)
    {i j : Fin n} (ne : i≠j) : dist (x i.val) (x j.val)=R (old w i j) := by
  have up {a b : Fin n} (ab : a<b) : dist (x a.val) (x b.val)=R (old w a b) := by
    have h := measured a b ab
    change (dist (x a.val) (x b.val))^2=(R (old w a b%4))^2 at h
    rw [Nat.mod_eq_of_lt (valid a b ab.ne)] at h
    exact (sq_eq_sq₀ dist_nonneg (c.positive _ (valid a b ab.ne)).le).mp h
  rcases lt_or_gt_of_ne ne with h|h
  · exact up h
  · rw [dist_comm,old_comm w i j]
    exact up h

/-- Index the selected root plus its exterior singleton using their actual sites. -/
theorem one_actual {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) {p : Plane} (pin : p∈A) (out : p∉physicalCore n x)
    {w st : Nat} (base : ∀ i j : Fin n,i≠j → dist (x i.val) (x j.val)=R (old w i j))
    (spokes : ∀ i : Fin n,dist p (x i.val)=R (Leaves.digit 3 st i.val)) :
    ∃ f : Fin (one n w st).size ↪ Plane,(∀ i,f i∈A) ∧ Actual (one n w st) f R := by
  classical
  let d := one n w st
  let atSite (i : Fin d.size) := if i.val<n then x i.val else p
  have lim (i : Fin d.size) : i.val≤n := by have := i.isLt; change i.val<n+1 at this; omega
  have oldIn {i : Nat} (hi : i<n) : x i∈physicalCore n x := mem_physicalCore.mpr ⟨i,hi,rfl⟩
  have inj : Function.Injective atSite := by
    intro i j eq
    by_cases hi : i.val<n <;> by_cases hj : j.val<n
    · apply Fin.ext
      by_contra ne
      exact c.distinct _ hi _ hj ne (by simpa [atSite,hi,hj] using eq)
    · have same : x i.val=p := by simpa [atSite,hi,hj] using eq
      exact (out (same ▸ oldIn hi)).elim
    · have same : p=x j.val := by simpa [atSite,hi,hj] using eq
      exact (out (same.symm ▸ oldIn hj)).elim
    · apply Fin.ext
      have := lim i
      have := lim j
      omega
  have measured {i j : Fin d.size} (lt : i<j) : dist (atSite i) (atSite j)=R (d.edge i.val j.val) := by
    have v : i.val<j.val := lt
    have hi : i.val<n := by have := lim j; omega
    by_cases hj : j.val<n
    · have eq : d.edge i.val j.val=old w (⟨i.val,hi⟩ : Fin n) ⟨j.val,hj⟩ := by
        simp only [d,one,Diagram.edge,smallEdge,Leaves.digit,slot,old,
          min_eq_left v.le,max_eq_right v.le,hj,if_true] <;> rfl
      rw [eq]
      simpa [atSite,hi,hj] using base ⟨i.val,hi⟩ ⟨j.val,hj⟩ (fun h => v.ne (congrArg Fin.val h))
    · have endj : j.val=n := by have := lim j; omega
      have eq : d.edge i.val j.val=Leaves.digit 3 st i.val := by
        simp [d,one,Diagram.edge,min_eq_left v.le,max_eq_right v.le,hj,hi,endj]
      rw [eq]
      simpa [atSite,hi,hj,dist_comm (x i.val) p] using spokes ⟨i.val,hi⟩
  refine ⟨⟨atSite,inj⟩,?_,?_⟩
  · intro i
    by_cases hi : i.val<n
    · simpa [atSite,hi] using c.inSet (oldIn hi)
    · simpa [atSite,hi] using pin
  · intro i j ne
    change (dist (atSite i) (atSite j))^2=(R (d.edge i.val j.val))^2
    apply congrArg (fun y : ℝ => y^2)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact measured lt
    · rw [dist_comm,diagram_comm d i.val j.val]
      exact measured gt

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.old_distance
#print axioms Erdos132.FieldTables.Exceptional.one_actual

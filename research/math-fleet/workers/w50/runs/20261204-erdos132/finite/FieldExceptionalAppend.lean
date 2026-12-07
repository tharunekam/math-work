import FieldExceptionalOneChart

namespace Erdos132.FieldTables.Exceptional
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Leaves Signature

/-- Indexed core followed by k exterior sites. All locations are the actual
Euclidean sites in A. The map also records which original sites each arm contains. -/
theorem append_actual {A : Finset Plane} {n k : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (c : ElevenCoreContext A n x R) (d : Diagram) (coreSize : d.n=n) (more : d.stars.length=k)
    (p : Fin k ↪ Plane) (inside : ∀ i,p i∈A) (out : ∀ i,p i∉physicalCore n x)
    (oldEdges : ∀ i j : Fin n,i<j → dist (x i.val) (x j.val)=R (d.edge i.val j.val))
    (spokes : ∀ i : Fin n,∀ j : Fin k,dist (x i.val) (p j)=R (d.edge i.val (n+j.val)))
    (links : ∀ i j : Fin k,i<j → dist (p i) (p j)=R (d.edge (n+i.val) (n+j.val))) :
    ∃ f : Fin d.size ↪ Plane,(∀ i,f i∈A) ∧ Actual d f R ∧
      ∀ i : Fin n,∃ a : Fin d.size,f a=x i.val := by
  classical
  have size : d.size=n+k := by simp [Diagram.size,coreSize,more]
  let index (i : Fin d.size) (h : ¬ i.val<n) : Fin k := ⟨i.val-n,by have := i.isLt; omega⟩
  let position (i : Fin d.size) := if h : i.val<n then x i.val else p (index i h)
  have inCore {a : Nat} (aN : a<n) : x a∈physicalCore n x := mem_physicalCore.mpr ⟨a,aN,rfl⟩
  have inj : Function.Injective position := by
    intro i j eq
    by_cases hi : i.val<n <;> by_cases hj : j.val<n
    · apply Fin.ext
      by_contra ne
      exact c.distinct _ hi _ hj ne (by simpa [position,hi,hj] using eq)
    · have same : x i.val=p (index j hj) := by simpa [position,hi,hj] using eq
      exact (out _ (same ▸ inCore hi)).elim
    · have same : p (index i hi)=x j.val := by simpa [position,hi,hj] using eq
      exact (out _ (same.symm ▸ inCore hj)).elim
    · have same : index i hi=index j hj := p.injective (by simpa [position,hi,hj] using eq)
      have e : i.val-n=j.val-n := congrArg Fin.val same
      exact Fin.ext (by omega)
  have distUp {i j : Fin d.size} (lt : i<j) : dist (position i) (position j)=R (d.edge i.val j.val) := by
    have v : i.val<j.val := lt
    by_cases hi : i.val<n
    · by_cases hj : j.val<n
      · simpa [position,hi,hj] using oldEdges ⟨i.val,hi⟩ ⟨j.val,hj⟩ lt
      · have atJ : n+(index j hj).val=j.val := by dsimp [index]; omega
        simpa only [position,dif_pos hi,dif_neg hj,atJ] using spokes ⟨i.val,hi⟩ (index j hj)
    · have hj : ¬j.val<n := by omega
      have ord : index i hi<index j hj := by change i.val-n<j.val-n; omega
      have atI : n+(index i hi).val=i.val := by dsimp [index]; omega
      have atJ : n+(index j hj).val=j.val := by dsimp [index]; omega
      simpa only [position,dif_neg hi,dif_neg hj,atI,atJ] using links (index i hi) (index j hj) ord
  refine ⟨⟨position,inj⟩,?_,?_,?_⟩
  · intro i
    by_cases hi : i.val<n
    · simpa [position,hi] using c.inSet (inCore hi)
    · simpa [position,hi] using inside (index i hi)
  · intro i j ne
    change (dist (position i) (position j))^2=(R (d.edge i.val j.val))^2
    apply congrArg (fun y : ℝ => y^2)
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact distUp lt
    · rw [dist_comm,show d.edge i.val j.val=d.edge j.val i.val by
        simp only [Diagram.edge,min_comm i.val j.val,max_comm i.val j.val]]
      exact distUp gt
  · intro i
    let a : Fin d.size := ⟨i.val,by have := i.isLt; omega⟩
    exact ⟨a,by change position a=x i.val; simp [position,a,i.isLt]⟩

/-- Geometric projection of an arbitrary extension to an indexed obstruction. -/
theorem project {d s : Diagram} {f : Fin d.size ↪ Plane} {R : Nat → ℝ}
    (actual : Actual d f R) (map : Fin s.size ↪ Fin d.size)
    (edges : ∀ i j : Fin s.size,i≠j → s.edge i.val j.val=d.edge (map i).val (map j).val) :
    Actual s (map.trans f) R := by
  intro i j ne
  change sqDist (f (map i)) (f (map j))=_
  rw [actual _ _ (map.injective.ne ne),edges i j ne]

end Erdos132.FieldTables.Exceptional
#print axioms Erdos132.FieldTables.Exceptional.append_actual
#print axioms Erdos132.FieldTables.Exceptional.project

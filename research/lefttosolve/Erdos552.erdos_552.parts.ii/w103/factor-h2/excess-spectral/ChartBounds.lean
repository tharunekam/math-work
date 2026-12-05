import CycleCharts

/-! Actual integer class-row sizes corresponding to the cycle-block
restrictions, suitable for an equitable quotient. -/
namespace Ramsey552.ChartBounds
open EdgePentagons RegularOrders HostDeletion LeaveMatrix CycleBlocks QuotientMoments CycleCharts

attribute [local instance] Classical.propDecidable

def Hit {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (x : Fin n) (t : Fin h)
    (z : Fin n) := G.adj x z ∧ o z=t

private theorem coeff {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (x : Fin n) (t : Fin h)
    (z : Fin n) : inc G x z * mark (o z) t=(if Hit G o x t z then 1 else 0) := by
  classical
  by_cases a : G.adj x z <;> by_cases b : o z=t <;> simp [inc,mark,Hit,a,b]

private theorem zero {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (x : Fin n) (t : Fin h)
    (none : ¬∃z,Hit G o x t z) : row (inc G) o x t=0 := by
  classical
  have each (z : Fin n) : ¬Hit G o x t z := fun yes=>none ⟨z,yes⟩
  unfold row;simp only [coeff,if_neg (each _),sum_zero]

private theorem one {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (x : Fin n) (t : Fin h)
    (u : Fin n) (eq : ∀z,Hit G o x t z ↔ z=u) : row (inc G) o x t=1 := by
  classical
  unfold row;simp only [coeff,eq,marker]

private theorem two {n h : Nat} (G : Graph (Fin n)) (o : Fin n→Fin h) (x : Fin n) (t : Fin h)
    (u v : Fin n) (sep : u≠v) (eq : ∀z,Hit G o x t z ↔ z=u ∨ z=v) : row (inc G) o x t=2 := by
  classical
  have pt (z : Fin n) : inc G x z * mark (o z) t=
      (if z=u then 1 else 0)+(if z=v then 1 else 0) := by
    rw [coeff,eq]
    by_cases a : z=u <;> by_cases b : z=v <;> simp_all
  unfold row;rw [show (fun z=>inc G x z*mark (o z) t)=_ from funext pt,sum_add,marker,marker]
  decide

theorem external {n h k a b : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {s t : Fin h}
    (reg : Degree G k) (C : Chart G o s a) (D : Chart G o t b) (nondiv : ¬(a:Int)∣(b:Int))
    (x : Int) : row (inc G) o (C.cycle.vertex x) t=0 ∨ row (inc G) o (C.cycle.vertex x) t=1 := by
  classical
  let u := C.cycle.vertex x
  by_cases found : ∃z,Hit G o u t z
  · obtain ⟨w,aw,lab⟩ := found
    obtain ⟨i,ei⟩ := D.covers w lab
    have ei' : G.adj u (D.cycle.vertex i.val) := by rwa [ei]
    right
    apply one G o u t w
    intro z;constructor
    · rintro ⟨az,lz⟩
      obtain ⟨j,ej⟩ := D.covers z lz
      have aj : G.adj u (D.cycle.vertex j.val) := by rwa [ej]
      exact ej.symm.trans ((nondivisor reg C.cycle D.cycle (fun p q e=>(C.faithful p q).mp e)
        nondiv x j.val i.val aj ei').trans ei)
    · rintro rfl;exact ⟨aw,lab⟩
  · exact Or.inl (zero G o u t found)

theorem odd_internal {n h k a : Nat} {G : Graph (Fin n)} {o : Fin n→Fin h} {s : Fin h}
    (reg : Degree G k) (C : Chart G o s a) (odd : a%2=1) (x : Int) :
    row (inc G) o (C.cycle.vertex x) s=0 ∨ row (inc G) o (C.cycle.vertex x) s=2 := by
  classical
  let u := C.cycle.vertex x
  by_cases found : ∃z,Hit G o u s z
  · obtain ⟨w,aw,lab⟩ := found
    obtain ⟨i,ei⟩ := C.covers w lab
    have ai : G.adj u (C.cycle.vertex i.val) := by rwa [ei]
    obtain ⟨sep,all⟩ := OddBlock.neighbors reg C.cycle odd C.faithful x i.val ai
    right
    apply two G o u s (C.cycle.vertex i.val) (C.cycle.vertex (2*x-i.val)) (Ne.symm sep)
    intro z;constructor
    · rintro ⟨az,lz⟩
      obtain ⟨j,ej⟩ := C.covers z lz
      rw [←ej]
      exact (all j.val).mp (by rwa [ej])
    · rintro (rfl|rfl)
      · exact ⟨ai,C.label _⟩
      · exact ⟨(all _).mpr (Or.inr rfl),C.label _⟩
  · exact Or.inl (zero G o u s found)

#print axioms external
#print axioms odd_internal
end Ramsey552.ChartBounds

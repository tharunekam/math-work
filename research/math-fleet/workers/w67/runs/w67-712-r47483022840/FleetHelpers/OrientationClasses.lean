import FleetHelpers.FiniteMultipartiteError
import Mathlib.Data.Quot

noncomputable section
namespace FleetHelpers.OrientationClasses
open FleetHelpers.FiniteMultipartite (Face)
variable {V : Type*}

def blank (r : V→V→Prop) (i j : V) : Prop := ¬r i j ∧ ¬r j i

def transitiveBlanks (r : V→V→Prop) : Prop := ∀ i j k,blank r i j→blank r j k→blank r i k

def noSquare (r : V→V→Prop) : Prop :=
  ∀ i j k l,blank r i k→blank r j l→r i j→r j k→r k l→r l i→False

/-- The complementary Fon-der-Flaass predicate on an arbitrary orientation
requires an incident arc at each position and excludes every outward fork. -/
def eligible (r : V→V→Prop) (i j k : V) : Prop :=
  (¬blank r i j ∨ ¬blank r i k) ∧ (¬blank r j i ∨ ¬blank r j k) ∧
  (¬blank r k i ∨ ¬blank r k j) ∧
  ¬(r i j ∧ r i k) ∧ ¬(r j k ∧ r j i) ∧ ¬(r k i ∧ r k j)

theorem recognize (r : V→V→Prop) (asym : ∀ {i j},r i j→¬r j i) :
    transitiveBlanks r ↔ ∃ c : V→V, ∀ i j,c i=c j ↔ blank r i j := by
  constructor
  · intro tr
    let S : Setoid V := ⟨blank r,
      ⟨fun i=>⟨fun h=>asym h h,fun h=>asym h h⟩,
      fun h=>⟨h.2,h.1⟩,fun h h'=>tr _ _ _ h h'⟩⟩
    let c := fun i : V=>(Quotient.mk S i).out
    refine ⟨c,fun i j=>?_⟩
    constructor
    · intro h
      have hh := congrArg (Quotient.mk S) h
      change Quotient.mk S (Quotient.mk S i).out=Quotient.mk S (Quotient.mk S j).out at hh
      rw [Quotient.out_eq,Quotient.out_eq] at hh
      exact Quotient.exact hh
    · intro h
      have hh : Quotient.mk S i=Quotient.mk S j := Quotient.sound h
      exact congrArg Quotient.out hh
  · rintro ⟨c,classes⟩ i j k ij jk
    exact (classes i k).mp (((classes i j).mpr ij).trans ((classes j k).mpr jk))

theorem face_iff (r : V→V→Prop) (c : V→V) (classes : ∀ i j,c i=c j ↔ blank r i j)
    (i j k : V) : eligible r i j k ↔ Face c r i j k := by
  unfold eligible Face
  simp only [← classes]
  grind

theorem finite [Fintype V] [DecidableEq V] (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (r : V→V→Prop) (asym : ∀ {i j},r i j→¬r j i) (cluster : transitiveBlanks r)
    (free : noSquare r) (represented : ∀ i j k,({i,j,k}:Finset V)∈H→eligible r i j k) :
    54*H.card+9*(Fintype.card V)^2≤5*(Fintype.card V)^3+27*Fintype.card V := by
  classical
  obtain ⟨c,h⟩ := (recognize r asym).mp cluster
  apply FiniteMultipartiteError.second_order H hu id c r asym (fun eq=>(h _ _).mp eq |>.1) _ _ _
  · intro i j ne
    by_cases a : r i j
    · exact Or.inl a
    · exact Or.inr (by by_contra b; exact ne ((h i j).mpr ⟨a,b⟩))
  · intro i j k l eq1 eq2
    exact free i j k l ((h _ _).mp eq1) ((h _ _).mp eq2)
  · intro i j k e
    exact (face_iff r c h i j k).mp (represented i j k e)

#print axioms recognize
#print axioms face_iff
#print axioms finite
end FleetHelpers.OrientationClasses

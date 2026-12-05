module
prelude
public import GlobalCubicValue
public import Init.Data.List.OfFn

@[expose] public section
namespace Erdos41.GlobalCubicRigidity

/-- An attained equality together with uniqueness throughout its closed
cap gives the global lower bound. This requires no strict-tree replay. -/
theorem lower_of_unique {n p q j : Nat} {row : List Nat}
    (witness : GlobalCubicCertificate.Attains row n p q j)
    (unique : ∀g : Fin n → Nat, (∀i k,i<k → g i<g k) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) →
      (∀i,q*g i≤p*(i.val+1)^3) → List.ofFn g=row)
    (f : Fin n → Nat) (strict : ∀i k,i<k → f i<f k)
    (valid : PrefixTransplant.B3 (fun a => ∃i,f i=a)) :
    ∃i,p*(i.val+1)^3≤q*f i := by
  apply Classical.byContradiction
  intro none
  have caps (i : Fin n) : q*f i≤p*(i.val+1)^3 :=
    Nat.le_of_lt (Nat.lt_of_not_ge (fun h => none ⟨i,h⟩))
  have shape := unique f strict valid caps
  obtain ⟨_,_,_,_,inside,atIndex⟩ := witness
  let i : Fin n := ⟨j,inside⟩
  have val : row[j]?.getD 0=f i := by
    rw [←shape]
    simp [i,inside]
  rw [val] at atIndex
  exact none ⟨i,Nat.le_of_eq atIndex.symm⟩

theorem exact_of_unique {n p q j : Nat} {row : List Nat} (positive : 0<q)
    (witness : GlobalCubicCertificate.Attains row n p q j)
    (unique : ∀g : Fin n → Nat, (∀i k,i<k → g i<g k) →
      PrefixTransplant.B3 (fun a => ∃i,g i=a) →
      (∀i,q*g i≤p*(i.val+1)^3) → List.ofFn g=row) :
    FrontierMinimax.numerator q n=p :=
  GlobalCubicValue.exact positive ⟨lower_of_unique witness unique,witness⟩

end Erdos41.GlobalCubicRigidity
#print axioms Erdos41.GlobalCubicRigidity.lower_of_unique
#print axioms Erdos41.GlobalCubicRigidity.exact_of_unique

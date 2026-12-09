module
prelude
public import CofactorAffine
public import Init.Omega
public import Init.ByCases
@[expose] public section
namespace UniformBinary

def position (i : Nat) : CofactorAffine.Form := ⟨0,i,1,by decide⟩
def blockForms : Nat → List CofactorAffine.Form
  | 0 => []
  | n+1 => position n :: blockForms n

theorem position_mem {i length : Nat} (hi : i<length) : position i ∈ blockForms length := by
  induction length with
  | zero => omega
  | succ n ih =>
    change position i ∈ position n :: blockForms n
    by_cases same : i=n
    · exact List.mem_cons.mpr (Or.inl (congrArg position same))
    · exact List.mem_cons.mpr (Or.inr (ih (by omega)))

theorem next_index (R C B : Nat) (positive : 0<C) :
    ∃ u : Nat, B<R+C*u ∧ R+C*u≤B+(R+C) := by
  refine ⟨B/C+1,?_⟩
  have decomp := Nat.div_add_mod B C
  have rem_lt := Nat.mod_lt B positive
  rw [Nat.mul_add,Nat.mul_one]
  omega
end UniformBinary

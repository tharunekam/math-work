import Std

/-! A concrete numerical model of the full equitable-square conditions at
order 59 that fails the genuine inter-cycle period restriction. -/
namespace Ramsey552.MomentModel59

def size (i : Fin 3) : Nat := [30,24,5][i.val]!
def b (i j : Fin 3) : Nat := [[3,4,1],[5,3,0],[6,0,2]][i.val]![j.val]!

theorem quotient_conditions :
    size 0+size 1+size 2=59 ∧ b 0 0+b 1 1+b 2 2=8 ∧
    (∀i:Fin 3,b i 0+b i 1+b i 2=8) ∧
    (∀i j:Fin 3,size i*b i j=size j*b j i) ∧
    (∀i j:Fin 3,b i 0*b 0 j+b i 1*b 1 j+b i 2*b 2 j=size j+(if i=j then 5 else 0)) ∧
    (∀i:Fin 3,size i%2=1→b i i=0 ∨ b i i=2) := by decide

theorem transport_fails : b 0 1=4 ∧ ¬size 0∣size 1 := by decide

#print axioms quotient_conditions
#print axioms transport_fails
end Ramsey552.MomentModel59

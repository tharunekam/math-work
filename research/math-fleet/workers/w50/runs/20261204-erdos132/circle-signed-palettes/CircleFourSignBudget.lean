import CircleSignedDifferences

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

theorem large_sign_class {β : Type*} (S : Finset β) (sign : β→Fin 4) :
    ∃ c : Fin 4,S.card≤4*(S.filter (fun z => sign z=c)).card := by
  classical
  by_contra! small
  have count : S.card=∑c : Fin 4,(S.filter (fun z => sign z=c)).card :=
    card_eq_sum_card_fiberwise (fun z _ => mem_univ (sign z))
  have strict := sum_lt_sum (fun c (_ : c∈(univ : Finset (Fin 4))) => (small c).le)
    ⟨(0 : Fin 4),mem_univ _,small 0⟩
  have impossible : 4*(∑c : Fin 4,(S.filter (fun z => sign z=c)).card)<4*S.card := by
    rw [mul_sum]
    simpa [Nat.mul_comm] using strict
  omega

/-- Summing four sign classes costs at most the factor four given by
the largest class. The 220 bound remains valid using only integers. -/
theorem signed_cube (I g N D : ℕ) (dp : 0<D) (core : N≤9*D^2)
    (largest : I≤4*(g+1)) (grid : g^3*N≤100*(4*D+1)^4) :
    I^3*N≤(220:ℕ)^3*D^4 := by
  by_cases many : 4≤g
  · have i5 : I≤5*g := by omega
    have width : 4*D+1≤5*D := by omega
    calc
      _≤(5*g)^3*N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left i5 3)
      _=125*(g^3*N) := by ring
      _≤125*(100*(4*D+1)^4) := Nat.mul_le_mul_left _ grid
      _≤125*(100*(5*D)^4) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width 4))
      _=7812500*D^4 := by ring
      _≤_ := Nat.mul_le_mul_right _ (by decide)
  · have i16 : I≤16 := by omega
    have d1 : 1≤D^2 := by change 0<D^2; positivity
    have lift : D^2≤D^4 := calc
      _=D^2*1 := by simp
      _≤D^2*D^2 := Nat.mul_le_mul_left _ d1
      _=_ := by ring
    calc
      _≤16^3*(9*D^2) := Nat.mul_le_mul (Nat.pow_le_pow_left i16 3) core
      _=36864*D^2 := by ring
      _≤36864*D^4 := Nat.mul_le_mul_left _ lift
      _≤_ := Nat.mul_le_mul_right _ (by decide)

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.large_sign_class
#print axioms Erdos132.CircleSignedGrid.signed_cube

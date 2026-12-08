import TrueDigitCounterexampleFreimanLaw

namespace E138Regularity.Higher
open Finset Classical
open scoped BigOperators

/-- Every physical dilation of the digit predictor has the original order-six
law, including the singular dilation by zero. -/
theorem digit_dilate_six_freiman {p N : ℕ} [Fact p.Prime] (hN : 0<N)
    (room : 36*N*N<p) (c : ZMod p) :
    IsAddFreimanHom 6 {t : ZMod p | c*t∈originalDigitSites p N} Set.univ
      (fun t => originalDigitOutput N (c*t)) := by
  let L : ZMod p →+ ZMod p := { toFun := fun t => c*t, map_zero' := mul_zero c,
    map_add' := fun a b => mul_add c a b }
  have maps : Set.MapsTo L {t : ZMod p | c*t∈originalDigitSites p N} (originalDigitSites p N) :=
    fun _ ht => ht
  exact (original_digit_output_six_freiman hN room).comp (AddHomClass.isAddFreimanHom L maps)

/-- The same genuinely nonrectangular product domain works in all coordinates.
The transverse scale is the product of the held physical coordinates. -/
theorem original_product_digit_row_law {p N : ℕ} [Fact p.Prime] (hN : 0<N)
    (room : 36*N*N<p) {I : Type*} [Fintype I] [DecidableEq I] (u : I → ZMod p) (i : I) :
    IsAddFreimanHom 6 {t : ZMod p | (∏ j, Function.update u i t j)∈originalDigitSites p N}
      Set.univ (fun t => originalDigitOutput N (∏ j, Function.update u i t j)) := by
  classical
  let J := (univ : Finset I).erase i
  let c := ∏ j∈J, u j
  have product (t : ZMod p) : (∏ j, Function.update u i t j)=c*t := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have rest : (∏ j∈J, Function.update u i t j)=c := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.mem_erase.mp hj).1 t u
    change t*(∏ j∈J, Function.update u i t j)=c*t
    rw [rest,mul_comm]
  simp only [product]
  exact digit_dilate_six_freiman hN room c

end E138Regularity.Higher

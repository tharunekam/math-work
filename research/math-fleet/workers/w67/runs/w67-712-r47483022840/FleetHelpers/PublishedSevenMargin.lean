import FleetHelpers.EmptySevenMargin

namespace FleetHelpers.PublishedSevenMargin

open Finset FleetHelpers.EmptySevenMargin FleetHelpers.RamseyReservoir

theorem released_empty_margin :
    (179920389682303200 : ℕ)+22635230844=179920412317534044 := by decide

/-- Quantitative specialization of the weighted certificate argument. The supplied
column upper bounds and stationary-majorant hypothesis belong to the external
certificate. The arithmetic only uses the three standard kernel axioms. -/
theorem quantitative {ι : Type*} [DecidableEq ι] (I : Finset ι) (w c : ι → ℝ)
    (empty : ι) (member : empty∈I) (density : ℝ) (nonnegative : ∀ i∈I,0≤w i)
    (mass : (∑ i∈I,w i)=1)
    (unavoidable : 1/((reserve 21 0).choose 7 : ℝ)≤w empty)
    (columns : ∀ i∈I,c i≤179920412317534044/322560000000000000)
    (emptyColumn : c empty=179920389682303200/322560000000000000)
    (certificate : density≤∑ i∈I,w i*c i) :
    density≤179920412317534044/322560000000000000-
      22635230844/(322560000000000000*((reserve 21 0).choose 7 : ℝ)) := by
  have bound := retained_column I w c empty member (179920412317534044/322560000000000000)
    (22635230844/322560000000000000) (1/((reserve 21 0).choose 7 : ℝ)) density
    nonnegative mass unavoidable (by norm_num) columns (by rw [emptyColumn]; norm_num) certificate
  simpa only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_assoc,mul_left_comm,mul_comm] using bound

theorem strictly_below :
    (179920412317534044:ℝ)/322560000000000000-
      22635230844/(322560000000000000*((reserve 21 0).choose 7 : ℝ)) <
      14993367693127837/26880000000000000 := by
  have seven : 7≤reserve 21 0 := by decide
  have positive : (0:ℝ)<((reserve 21 0).choose 7 : ℝ) := by exact_mod_cast Nat.choose_pos seven
  have sub : (0:ℝ)<22635230844/(322560000000000000*((reserve 21 0).choose 7 : ℝ)) := by positivity
  have same : (179920412317534044:ℝ)/322560000000000000=14993367693127837/26880000000000000 := by norm_num
  linarith only [sub,same]

end FleetHelpers.PublishedSevenMargin

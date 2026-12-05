import FirstZeroWS1
import FirstZeroWS2
import FirstZeroWS3
import FirstZeroWS4
import FirstZeroWS5
import FirstZeroWS6
import FirstZeroWS7
import FirstZeroWS8
import FirstZeroWS9
import FirstZeroWS10
import FirstZeroWS11
import FirstZeroWS12
import FirstZeroWS13
import FirstZeroWS14
import FirstZeroWS15
import FirstZeroWS16
import FirstZeroWS17
import FirstZeroOriginal
import Mathlib.Tactic

namespace Green17FirstZero

theorem all_second_cases (j : Nat) (one : 1≤j) (limit : j≤17) : (source j true).Unsat := by
  interval_cases j
  · exact FirstZeroWS1.checked
  · exact FirstZeroWS2.checked
  · exact FirstZeroWS3.checked
  · exact FirstZeroWS4.checked
  · exact FirstZeroWS5.checked
  · exact FirstZeroWS6.checked
  · exact FirstZeroWS7.checked
  · exact FirstZeroWS8.checked
  · exact FirstZeroWS9.checked
  · exact FirstZeroWS10.checked
  · exact FirstZeroWS11.checked
  · exact FirstZeroWS12.checked
  · exact FirstZeroWS13.checked
  · exact FirstZeroWS14.checked
  · exact FirstZeroWS15.checked
  · exact FirstZeroWS16.checked
  · exact FirstZeroWS17.checked

theorem exact_first_red_profile (g : Nat → Bool) (loc : Green17Embed12.Catalogue.Local g)
    (cap : population g 139≤12) (left : g 0=true) (last : g 138=false) :
    Green17Embed12.Catalogue.Identifies g pattern16 ∨ Green17Embed12.Catalogue.Identifies g pattern17 :=
  first_site_catalogue all_second_cases g loc cap left last

theorem physical_first_colors (f : Nat → Bool) (m : Green17Embed12.Coloring f)
    (lastEven : f 276=false) (lastOdd : f 277=false) :
    (f 0=true → 13≤population (Green17Embed12.Catalogue.half f 0) 139) ∧
    (f 1=true → 13≤population (Green17Embed12.Catalogue.half f 1) 139) :=
  original_first_red_parities all_second_cases f m lastEven lastOdd

#print axioms exact_first_red_profile
#print axioms physical_first_colors
end Green17FirstZero

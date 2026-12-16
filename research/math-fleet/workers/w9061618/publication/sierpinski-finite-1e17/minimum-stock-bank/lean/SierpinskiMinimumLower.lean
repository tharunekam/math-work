import SierpinskiMinimumGroup00
import SierpinskiMinimumGroup01
import SierpinskiMinimumGroup02
import SierpinskiMinimumGroup03
import SierpinskiMinimumGroup04
import SierpinskiMinimumGroup05
import SierpinskiMinimumGroup06
import SierpinskiMinimumGroup07
import SierpinskiMinimumGroup08
import SierpinskiMinimumGroup09
import SierpinskiMinimumGroup10
import SierpinskiMinimumGroup11
import SierpinskiMinimumGroup12
import SierpinskiMinimumGroup13

namespace SierpinskiMinimum

theorem all_ranges : ValidRange 0 859 :=
  (range_join (range_join (range_join checkedGroup00 (range_join checkedGroup01 checkedGroup02)) (range_join (range_join checkedGroup03 checkedGroup04) (range_join checkedGroup05 checkedGroup06))) (range_join (range_join checkedGroup07 (range_join checkedGroup08 checkedGroup09)) (range_join (range_join checkedGroup10 checkedGroup11) (range_join checkedGroup12 checkedGroup13))))

theorem stock_cover_lower (S : List Nat) (indices : ∀ i ∈ S, i<859)
    (covers : ∀ p, eligible p=true → ∃ i ∈ S, fits p (familyAt i)=true) :
    649≤S.length := lower_of_ranges all_ranges S indices covers

end SierpinskiMinimum
#print axioms SierpinskiMinimum.all_ranges
#print axioms SierpinskiMinimum.stock_cover_lower

import SierpinskiCompleteMinimumGroup00
import SierpinskiCompleteMinimumGroup01
import SierpinskiCompleteMinimumGroup02
import SierpinskiCompleteMinimumGroup03
import SierpinskiCompleteMinimumGroup04
import SierpinskiCompleteMinimumGroup05
import SierpinskiCompleteMinimumGroup06
import SierpinskiCompleteMinimumGroup07
import SierpinskiCompleteMinimumGroup08
import SierpinskiCompleteMinimumGroup09
import SierpinskiCompleteMinimumGroup10
import SierpinskiCompleteMinimumGroup11
import SierpinskiCompleteMinimumGroup12
import SierpinskiCompleteMinimumGroup13

namespace SierpinskiCompleteMinimum

theorem all_ranges : ValidRange 0 859 :=
  (range_join (range_join (range_join checkedGroup00 (range_join checkedGroup01 checkedGroup02)) (range_join (range_join checkedGroup03 checkedGroup04) (range_join checkedGroup05 checkedGroup06))) (range_join (range_join checkedGroup07 (range_join checkedGroup08 checkedGroup09)) (range_join (range_join checkedGroup10 checkedGroup11) (range_join checkedGroup12 checkedGroup13))))

theorem stock_cover_lower (S : List Nat) (indices : ∀ i ∈ S, i<859)
    (covers : ∀ p, eligible p=true → ∃ i ∈ S, fits p (familyAt i)=true) :
    653≤S.length := lower_of_ranges all_ranges S indices covers

end SierpinskiCompleteMinimum
#print axioms SierpinskiCompleteMinimum.all_ranges
#print axioms SierpinskiCompleteMinimum.stock_cover_lower

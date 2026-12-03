import ActiveGroup02
import ActiveGroup03
import ActiveGroup04
import ActiveGroup05
import ActiveGroup06
import ActiveGroup07
import ActiveGroup08
import ActiveGroup09
import ActiveGroup10
import ActiveGroup11
import ActiveGroup12
import ActiveGroup13
import ActiveGroup14
import ActiveGroup15
import ActiveGroup16
import ActiveGroup17
import ActiveGroup18
import ActiveGroup19
import ActiveGroup20
import ActiveGroup21
import ActiveGroup22
import ActiveGroup23
import ActiveGroup24
import ActiveGroup25
import ActiveGroup26
import ActiveGroup27
import ActiveGroup28
import ActiveGroup29
import ActiveGroup30
import ActiveGroup31
import ActiveGroup32
import ActiveGroup33
import ActiveGroup34
import ActiveGroup35
import ActiveGroup36
import ActiveGroup37
import ActiveGroup38
import ActiveGroup39

namespace MO121687.FiniteGrid

theorem active_coverage (g : ℕ) (hg : 2≤g) (hg' : g<40) : ∀ j<29, activeChunk g j=true := by
  interval_cases g
  · exact active_2
  · exact active_3
  · exact active_4
  · exact active_5
  · exact active_6
  · exact active_7
  · exact active_8
  · exact active_9
  · exact active_10
  · exact active_11
  · exact active_12
  · exact active_13
  · exact active_14
  · exact active_15
  · exact active_16
  · exact active_17
  · exact active_18
  · exact active_19
  · exact active_20
  · exact active_21
  · exact active_22
  · exact active_23
  · exact active_24
  · exact active_25
  · exact active_26
  · exact active_27
  · exact active_28
  · exact active_29
  · exact active_30
  · exact active_31
  · exact active_32
  · exact active_33
  · exact active_34
  · exact active_35
  · exact active_36
  · exact active_37
  · exact active_38
  · exact active_39

#print axioms active_coverage
end MO121687.FiniteGrid

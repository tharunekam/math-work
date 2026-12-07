prelude
import EndpointRow000
import EndpointRow001
import EndpointRow002
import EndpointRow003
import EndpointRow004
import EndpointRow005
import EndpointRow006
import EndpointRow007
import EndpointRow008
import EndpointRow009
import EndpointRow010
import EndpointRow011
import EndpointRow012
import EndpointRow013
import EndpointRow014
import EndpointRow015
import EndpointRow016
import EndpointRow017
import EndpointRow018
import EndpointRow019
import EndpointRow020
import EndpointRow021
import EndpointRow022
import EndpointRow023
import EndpointRow024
import EndpointRow025

namespace W388SmallEndpoint

private theorem bothEndpoints : ∀ d, 2 ≤ d → d < 105534 → (¬d ∣ anchor) ∧ ¬d ∣ (anchor + 760696) :=
  (W388EndpointSieve.join (start := 2) (mid := 53250) (finish := 105534) (W388EndpointSieve.join (start := 2) (mid := 24578) (finish := 53250) (W388EndpointSieve.join (start := 2) (mid := 12290) (finish := 24578) (W388EndpointSieve.join (start := 2) (mid := 4098) (finish := 12290) EndpointRow000.block (W388EndpointSieve.join (start := 4098) (mid := 8194) (finish := 12290) EndpointRow001.block EndpointRow002.block)) (W388EndpointSieve.join (start := 12290) (mid := 16386) (finish := 24578) EndpointRow003.block (W388EndpointSieve.join (start := 16386) (mid := 20482) (finish := 24578) EndpointRow004.block EndpointRow005.block))) (W388EndpointSieve.join (start := 24578) (mid := 36866) (finish := 53250) (W388EndpointSieve.join (start := 24578) (mid := 28674) (finish := 36866) EndpointRow006.block (W388EndpointSieve.join (start := 28674) (mid := 32770) (finish := 36866) EndpointRow007.block EndpointRow008.block)) (W388EndpointSieve.join (start := 36866) (mid := 45058) (finish := 53250) (W388EndpointSieve.join (start := 36866) (mid := 40962) (finish := 45058) EndpointRow009.block EndpointRow010.block) (W388EndpointSieve.join (start := 45058) (mid := 49154) (finish := 53250) EndpointRow011.block EndpointRow012.block)))) (W388EndpointSieve.join (start := 53250) (mid := 77826) (finish := 105534) (W388EndpointSieve.join (start := 53250) (mid := 65538) (finish := 77826) (W388EndpointSieve.join (start := 53250) (mid := 57346) (finish := 65538) EndpointRow013.block (W388EndpointSieve.join (start := 57346) (mid := 61442) (finish := 65538) EndpointRow014.block EndpointRow015.block)) (W388EndpointSieve.join (start := 65538) (mid := 69634) (finish := 77826) EndpointRow016.block (W388EndpointSieve.join (start := 69634) (mid := 73730) (finish := 77826) EndpointRow017.block EndpointRow018.block))) (W388EndpointSieve.join (start := 77826) (mid := 90114) (finish := 105534) (W388EndpointSieve.join (start := 77826) (mid := 81922) (finish := 90114) EndpointRow019.block (W388EndpointSieve.join (start := 81922) (mid := 86018) (finish := 90114) EndpointRow020.block EndpointRow021.block)) (W388EndpointSieve.join (start := 90114) (mid := 98306) (finish := 105534) (W388EndpointSieve.join (start := 90114) (mid := 94210) (finish := 98306) EndpointRow022.block EndpointRow023.block) (W388EndpointSieve.join (start := 98306) (mid := 102402) (finish := 105534) EndpointRow024.block EndpointRow025.block)))))

theorem endpointLeft : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ anchor := by
  intro d lo hi
  exact (bothEndpoints d lo (by omega)).1

theorem endpointRight : ∀ d, 2 ≤ d → d ≤ 105533 → ¬d ∣ (anchor + 760696) := by
  intro d lo hi
  exact (bothEndpoints d lo (by omega)).2

#print axioms endpointLeft
#print axioms endpointRight

end W388SmallEndpoint

prelude
import TubeWitnesses00
import TubeWitnesses01
import TubeWitnesses02
import TubeWitnesses03
import TubeWitnesses04
import TubeWitnesses05
import TubeWitnesses06
import TubeWitnesses07
import TubeWitnesses08
import TubeWitnesses09
import TubeWitnesses10

namespace VegaCycleTubes
set_option maxRecDepth 8192

def schedules : List (Prod Nat (List Span)) :=
List.cons (Prod.mk 31 spans31) (
List.cons (Prod.mk 55 spans55) (
List.cons (Prod.mk 94 spans94) (
List.cons (Prod.mk 118 spans118) (
List.cons (Prod.mk 218 spans218) (
List.cons (Prod.mk 242 spans242) (
List.cons (Prod.mk 279 spans279) (
List.cons (Prod.mk 405 spans405) (
List.cons (Prod.mk 453 spans453) (
List.cons (Prod.mk 457 spans457) (
List.cons (Prod.mk 458 spans458) (
List.cons (Prod.mk 481 spans481) (
List.cons (Prod.mk 482 spans482) (
List.cons (Prod.mk 542 spans542) (
List.cons (Prod.mk 790 spans790) (
List.cons (Prod.mk 916 spans916) (
List.cons (Prod.mk 964 spans964) (
List.cons (Prod.mk 968 spans968) (
List.cons (Prod.mk 1077 spans1077) (
List.cons (Prod.mk 1140 spans1140) (
List.cons (Prod.mk 1264 spans1264) (
List.cons (Prod.mk 1562 spans1562) (
List.cons (Prod.mk 1573 spans1573) (
List.cons (Prod.mk 1577 spans1577) (
List.cons (Prod.mk 1578 spans1578) (
List.cons (Prod.mk 1636 spans1636) (
List.cons (Prod.mk 1640 spans1640) (
List.cons (Prod.mk 1810 spans1810) (
List.cons (Prod.mk 1825 spans1825) (
List.cons (Prod.mk 1826 spans1826) (
List.cons (Prod.mk 1936 spans1936) (
List.cons (Prod.mk 2226 spans2226) (
List.cons (Prod.mk 2465 spans2465) (
List.cons (Prod.mk 2466 spans2466) (
List.cons (Prod.mk 2597 spans2597) (
List.cons (Prod.mk 2601 spans2601) (
List.cons (Prod.mk 2602 spans2602) (
List.cons (Prod.mk 2660 spans2660) (
List.cons (Prod.mk 2664 spans2664) (
List.cons (Prod.mk 2708 spans2708) (
List.cons (Prod.mk 2756 spans2756) (
List.cons (Prod.mk 2760 spans2760) (
List.cons (Prod.mk 2849 spans2849) (
List.cons (Prod.mk 2850 spans2850) (
List.cons (Prod.mk 3248 spans3248) (
List.cons (Prod.mk 3728 spans3728) (
List.cons (Prod.mk 4421 spans4421) (
List.cons (Prod.mk 4425 spans4425) (
List.cons (Prod.mk 4426 spans4426) (
List.cons (Prod.mk 4449 spans4449) (
List.cons (Prod.mk 4450 spans4450) (
List.cons (Prod.mk 4932 spans4932) (
List.cons (Prod.mk 4936 spans4936) (
List.cons (Prod.mk 5204 spans5204) (
List.cons (Prod.mk 5328 spans5328) (
List.cons (Prod.mk 5394 spans5394) (
List.cons (Prod.mk 5409 spans5409) (
List.cons (Prod.mk 5410 spans5410) (
List.cons (Prod.mk 5520 spans5520) (
List.cons (Prod.mk 5700 spans5700) (
List.cons (Prod.mk 5704 spans5704) (
List.cons (Prod.mk 6433 spans6433) (
List.cons (Prod.mk 6434 spans6434) (
List.cons (Prod.mk 6724 spans6724) (
List.cons (Prod.mk 6728 spans6728) (
List.cons (Prod.mk 7312 spans7312) (
List.nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem all_witnesses : Eq (allSchedules schedules) true :=
  both_of_true ok31 (
  both_of_true ok55 (
  both_of_true ok94 (
  both_of_true ok118 (
  both_of_true ok218 (
  both_of_true ok242 (
  both_of_true ok279 (
  both_of_true ok405 (
  both_of_true ok453 (
  both_of_true ok457 (
  both_of_true ok458 (
  both_of_true ok481 (
  both_of_true ok482 (
  both_of_true ok542 (
  both_of_true ok790 (
  both_of_true ok916 (
  both_of_true ok964 (
  both_of_true ok968 (
  both_of_true ok1077 (
  both_of_true ok1140 (
  both_of_true ok1264 (
  both_of_true ok1562 (
  both_of_true ok1573 (
  both_of_true ok1577 (
  both_of_true ok1578 (
  both_of_true ok1636 (
  both_of_true ok1640 (
  both_of_true ok1810 (
  both_of_true ok1825 (
  both_of_true ok1826 (
  both_of_true ok1936 (
  both_of_true ok2226 (
  both_of_true ok2465 (
  both_of_true ok2466 (
  both_of_true ok2597 (
  both_of_true ok2601 (
  both_of_true ok2602 (
  both_of_true ok2660 (
  both_of_true ok2664 (
  both_of_true ok2708 (
  both_of_true ok2756 (
  both_of_true ok2760 (
  both_of_true ok2849 (
  both_of_true ok2850 (
  both_of_true ok3248 (
  both_of_true ok3728 (
  both_of_true ok4421 (
  both_of_true ok4425 (
  both_of_true ok4426 (
  both_of_true ok4449 (
  both_of_true ok4450 (
  both_of_true ok4932 (
  both_of_true ok4936 (
  both_of_true ok5204 (
  both_of_true ok5328 (
  both_of_true ok5394 (
  both_of_true ok5409 (
  both_of_true ok5410 (
  both_of_true ok5520 (
  both_of_true ok5700 (
  both_of_true ok5704 (
  both_of_true ok6433 (
  both_of_true ok6434 (
  both_of_true ok6724 (
  both_of_true ok6728 (
  both_of_true ok7312 (
  Eq.refl true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem support_count : Eq schedules.length 66 := rfl
end VegaCycleTubes
#print axioms VegaCycleTubes.all_witnesses
#print axioms VegaCycleTubes.support_count

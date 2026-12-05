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

private theorem prepend_checked (m : Nat) (ss : List Span) (tail : List (Prod Nat (List Span)))
    (row : Eq (chain m 0 ss) true) (next : Eq (allSchedules tail) true) :
    Eq (allSchedules (List.cons (Prod.mk m ss) tail)) true :=
  @both_of_true (chain m 0 ss) (allSchedules tail) row next

private def tail66 : List (Prod Nat (List Span)) := List.nil
private theorem pass66 : Eq (allSchedules tail66) true := Eq.refl true
private def tail65 : List (Prod Nat (List Span)) := List.cons (Prod.mk 7312 spans7312) tail66
private theorem pass65 : Eq (allSchedules tail65) true :=
  prepend_checked 7312 spans7312 tail66 ok7312 pass66
private def tail64 : List (Prod Nat (List Span)) := List.cons (Prod.mk 6728 spans6728) tail65
private theorem pass64 : Eq (allSchedules tail64) true :=
  prepend_checked 6728 spans6728 tail65 ok6728 pass65
private def tail63 : List (Prod Nat (List Span)) := List.cons (Prod.mk 6724 spans6724) tail64
private theorem pass63 : Eq (allSchedules tail63) true :=
  prepend_checked 6724 spans6724 tail64 ok6724 pass64
private def tail62 : List (Prod Nat (List Span)) := List.cons (Prod.mk 6434 spans6434) tail63
private theorem pass62 : Eq (allSchedules tail62) true :=
  prepend_checked 6434 spans6434 tail63 ok6434 pass63
private def tail61 : List (Prod Nat (List Span)) := List.cons (Prod.mk 6433 spans6433) tail62
private theorem pass61 : Eq (allSchedules tail61) true :=
  prepend_checked 6433 spans6433 tail62 ok6433 pass62
private def tail60 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5704 spans5704) tail61
private theorem pass60 : Eq (allSchedules tail60) true :=
  prepend_checked 5704 spans5704 tail61 ok5704 pass61
private def tail59 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5700 spans5700) tail60
private theorem pass59 : Eq (allSchedules tail59) true :=
  prepend_checked 5700 spans5700 tail60 ok5700 pass60
private def tail58 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5520 spans5520) tail59
private theorem pass58 : Eq (allSchedules tail58) true :=
  prepend_checked 5520 spans5520 tail59 ok5520 pass59
private def tail57 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5410 spans5410) tail58
private theorem pass57 : Eq (allSchedules tail57) true :=
  prepend_checked 5410 spans5410 tail58 ok5410 pass58
private def tail56 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5409 spans5409) tail57
private theorem pass56 : Eq (allSchedules tail56) true :=
  prepend_checked 5409 spans5409 tail57 ok5409 pass57
private def tail55 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5394 spans5394) tail56
private theorem pass55 : Eq (allSchedules tail55) true :=
  prepend_checked 5394 spans5394 tail56 ok5394 pass56
private def tail54 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5328 spans5328) tail55
private theorem pass54 : Eq (allSchedules tail54) true :=
  prepend_checked 5328 spans5328 tail55 ok5328 pass55
private def tail53 : List (Prod Nat (List Span)) := List.cons (Prod.mk 5204 spans5204) tail54
private theorem pass53 : Eq (allSchedules tail53) true :=
  prepend_checked 5204 spans5204 tail54 ok5204 pass54
private def tail52 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4936 spans4936) tail53
private theorem pass52 : Eq (allSchedules tail52) true :=
  prepend_checked 4936 spans4936 tail53 ok4936 pass53
private def tail51 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4932 spans4932) tail52
private theorem pass51 : Eq (allSchedules tail51) true :=
  prepend_checked 4932 spans4932 tail52 ok4932 pass52
private def tail50 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4450 spans4450) tail51
private theorem pass50 : Eq (allSchedules tail50) true :=
  prepend_checked 4450 spans4450 tail51 ok4450 pass51
private def tail49 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4449 spans4449) tail50
private theorem pass49 : Eq (allSchedules tail49) true :=
  prepend_checked 4449 spans4449 tail50 ok4449 pass50
private def tail48 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4426 spans4426) tail49
private theorem pass48 : Eq (allSchedules tail48) true :=
  prepend_checked 4426 spans4426 tail49 ok4426 pass49
private def tail47 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4425 spans4425) tail48
private theorem pass47 : Eq (allSchedules tail47) true :=
  prepend_checked 4425 spans4425 tail48 ok4425 pass48
private def tail46 : List (Prod Nat (List Span)) := List.cons (Prod.mk 4421 spans4421) tail47
private theorem pass46 : Eq (allSchedules tail46) true :=
  prepend_checked 4421 spans4421 tail47 ok4421 pass47
private def tail45 : List (Prod Nat (List Span)) := List.cons (Prod.mk 3728 spans3728) tail46
private theorem pass45 : Eq (allSchedules tail45) true :=
  prepend_checked 3728 spans3728 tail46 ok3728 pass46
private def tail44 : List (Prod Nat (List Span)) := List.cons (Prod.mk 3248 spans3248) tail45
private theorem pass44 : Eq (allSchedules tail44) true :=
  prepend_checked 3248 spans3248 tail45 ok3248 pass45
private def tail43 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2850 spans2850) tail44
private theorem pass43 : Eq (allSchedules tail43) true :=
  prepend_checked 2850 spans2850 tail44 ok2850 pass44
private def tail42 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2849 spans2849) tail43
private theorem pass42 : Eq (allSchedules tail42) true :=
  prepend_checked 2849 spans2849 tail43 ok2849 pass43
private def tail41 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2760 spans2760) tail42
private theorem pass41 : Eq (allSchedules tail41) true :=
  prepend_checked 2760 spans2760 tail42 ok2760 pass42
private def tail40 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2756 spans2756) tail41
private theorem pass40 : Eq (allSchedules tail40) true :=
  prepend_checked 2756 spans2756 tail41 ok2756 pass41
private def tail39 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2708 spans2708) tail40
private theorem pass39 : Eq (allSchedules tail39) true :=
  prepend_checked 2708 spans2708 tail40 ok2708 pass40
private def tail38 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2664 spans2664) tail39
private theorem pass38 : Eq (allSchedules tail38) true :=
  prepend_checked 2664 spans2664 tail39 ok2664 pass39
private def tail37 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2660 spans2660) tail38
private theorem pass37 : Eq (allSchedules tail37) true :=
  prepend_checked 2660 spans2660 tail38 ok2660 pass38
private def tail36 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2602 spans2602) tail37
private theorem pass36 : Eq (allSchedules tail36) true :=
  prepend_checked 2602 spans2602 tail37 ok2602 pass37
private def tail35 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2601 spans2601) tail36
private theorem pass35 : Eq (allSchedules tail35) true :=
  prepend_checked 2601 spans2601 tail36 ok2601 pass36
private def tail34 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2597 spans2597) tail35
private theorem pass34 : Eq (allSchedules tail34) true :=
  prepend_checked 2597 spans2597 tail35 ok2597 pass35
private def tail33 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2466 spans2466) tail34
private theorem pass33 : Eq (allSchedules tail33) true :=
  prepend_checked 2466 spans2466 tail34 ok2466 pass34
private def tail32 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2465 spans2465) tail33
private theorem pass32 : Eq (allSchedules tail32) true :=
  prepend_checked 2465 spans2465 tail33 ok2465 pass33
private def tail31 : List (Prod Nat (List Span)) := List.cons (Prod.mk 2226 spans2226) tail32
private theorem pass31 : Eq (allSchedules tail31) true :=
  prepend_checked 2226 spans2226 tail32 ok2226 pass32
private def tail30 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1936 spans1936) tail31
private theorem pass30 : Eq (allSchedules tail30) true :=
  prepend_checked 1936 spans1936 tail31 ok1936 pass31
private def tail29 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1826 spans1826) tail30
private theorem pass29 : Eq (allSchedules tail29) true :=
  prepend_checked 1826 spans1826 tail30 ok1826 pass30
private def tail28 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1825 spans1825) tail29
private theorem pass28 : Eq (allSchedules tail28) true :=
  prepend_checked 1825 spans1825 tail29 ok1825 pass29
private def tail27 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1810 spans1810) tail28
private theorem pass27 : Eq (allSchedules tail27) true :=
  prepend_checked 1810 spans1810 tail28 ok1810 pass28
private def tail26 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1640 spans1640) tail27
private theorem pass26 : Eq (allSchedules tail26) true :=
  prepend_checked 1640 spans1640 tail27 ok1640 pass27
private def tail25 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1636 spans1636) tail26
private theorem pass25 : Eq (allSchedules tail25) true :=
  prepend_checked 1636 spans1636 tail26 ok1636 pass26
private def tail24 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1578 spans1578) tail25
private theorem pass24 : Eq (allSchedules tail24) true :=
  prepend_checked 1578 spans1578 tail25 ok1578 pass25
private def tail23 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1577 spans1577) tail24
private theorem pass23 : Eq (allSchedules tail23) true :=
  prepend_checked 1577 spans1577 tail24 ok1577 pass24
private def tail22 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1573 spans1573) tail23
private theorem pass22 : Eq (allSchedules tail22) true :=
  prepend_checked 1573 spans1573 tail23 ok1573 pass23
private def tail21 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1562 spans1562) tail22
private theorem pass21 : Eq (allSchedules tail21) true :=
  prepend_checked 1562 spans1562 tail22 ok1562 pass22
private def tail20 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1264 spans1264) tail21
private theorem pass20 : Eq (allSchedules tail20) true :=
  prepend_checked 1264 spans1264 tail21 ok1264 pass21
private def tail19 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1140 spans1140) tail20
private theorem pass19 : Eq (allSchedules tail19) true :=
  prepend_checked 1140 spans1140 tail20 ok1140 pass20
private def tail18 : List (Prod Nat (List Span)) := List.cons (Prod.mk 1077 spans1077) tail19
private theorem pass18 : Eq (allSchedules tail18) true :=
  prepend_checked 1077 spans1077 tail19 ok1077 pass19
private def tail17 : List (Prod Nat (List Span)) := List.cons (Prod.mk 968 spans968) tail18
private theorem pass17 : Eq (allSchedules tail17) true :=
  prepend_checked 968 spans968 tail18 ok968 pass18
private def tail16 : List (Prod Nat (List Span)) := List.cons (Prod.mk 964 spans964) tail17
private theorem pass16 : Eq (allSchedules tail16) true :=
  prepend_checked 964 spans964 tail17 ok964 pass17
private def tail15 : List (Prod Nat (List Span)) := List.cons (Prod.mk 916 spans916) tail16
private theorem pass15 : Eq (allSchedules tail15) true :=
  prepend_checked 916 spans916 tail16 ok916 pass16
private def tail14 : List (Prod Nat (List Span)) := List.cons (Prod.mk 790 spans790) tail15
private theorem pass14 : Eq (allSchedules tail14) true :=
  prepend_checked 790 spans790 tail15 ok790 pass15
private def tail13 : List (Prod Nat (List Span)) := List.cons (Prod.mk 542 spans542) tail14
private theorem pass13 : Eq (allSchedules tail13) true :=
  prepend_checked 542 spans542 tail14 ok542 pass14
private def tail12 : List (Prod Nat (List Span)) := List.cons (Prod.mk 482 spans482) tail13
private theorem pass12 : Eq (allSchedules tail12) true :=
  prepend_checked 482 spans482 tail13 ok482 pass13
private def tail11 : List (Prod Nat (List Span)) := List.cons (Prod.mk 481 spans481) tail12
private theorem pass11 : Eq (allSchedules tail11) true :=
  prepend_checked 481 spans481 tail12 ok481 pass12
private def tail10 : List (Prod Nat (List Span)) := List.cons (Prod.mk 458 spans458) tail11
private theorem pass10 : Eq (allSchedules tail10) true :=
  prepend_checked 458 spans458 tail11 ok458 pass11
private def tail9 : List (Prod Nat (List Span)) := List.cons (Prod.mk 457 spans457) tail10
private theorem pass9 : Eq (allSchedules tail9) true :=
  prepend_checked 457 spans457 tail10 ok457 pass10
private def tail8 : List (Prod Nat (List Span)) := List.cons (Prod.mk 453 spans453) tail9
private theorem pass8 : Eq (allSchedules tail8) true :=
  prepend_checked 453 spans453 tail9 ok453 pass9
private def tail7 : List (Prod Nat (List Span)) := List.cons (Prod.mk 405 spans405) tail8
private theorem pass7 : Eq (allSchedules tail7) true :=
  prepend_checked 405 spans405 tail8 ok405 pass8
private def tail6 : List (Prod Nat (List Span)) := List.cons (Prod.mk 279 spans279) tail7
private theorem pass6 : Eq (allSchedules tail6) true :=
  prepend_checked 279 spans279 tail7 ok279 pass7
private def tail5 : List (Prod Nat (List Span)) := List.cons (Prod.mk 242 spans242) tail6
private theorem pass5 : Eq (allSchedules tail5) true :=
  prepend_checked 242 spans242 tail6 ok242 pass6
private def tail4 : List (Prod Nat (List Span)) := List.cons (Prod.mk 218 spans218) tail5
private theorem pass4 : Eq (allSchedules tail4) true :=
  prepend_checked 218 spans218 tail5 ok218 pass5
private def tail3 : List (Prod Nat (List Span)) := List.cons (Prod.mk 118 spans118) tail4
private theorem pass3 : Eq (allSchedules tail3) true :=
  prepend_checked 118 spans118 tail4 ok118 pass4
private def tail2 : List (Prod Nat (List Span)) := List.cons (Prod.mk 94 spans94) tail3
private theorem pass2 : Eq (allSchedules tail2) true :=
  prepend_checked 94 spans94 tail3 ok94 pass3
private def tail1 : List (Prod Nat (List Span)) := List.cons (Prod.mk 55 spans55) tail2
private theorem pass1 : Eq (allSchedules tail1) true :=
  prepend_checked 55 spans55 tail2 ok55 pass2
private def tail0 : List (Prod Nat (List Span)) := List.cons (Prod.mk 31 spans31) tail1
private theorem pass0 : Eq (allSchedules tail0) true :=
  prepend_checked 31 spans31 tail1 ok31 pass1
private theorem recorded_list : Eq schedules tail0 := rfl

theorem all_witnesses : Eq (allSchedules schedules) true :=
  Eq.trans (congrArg allSchedules recorded_list) pass0

theorem support_count : Eq schedules.length 66 := rfl
end VegaCycleTubes
#print axioms VegaCycleTubes.all_witnesses
#print axioms VegaCycleTubes.support_count

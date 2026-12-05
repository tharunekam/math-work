prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans2849 : List Span :=
List.cons (Span.mk 0 2 0 3422 0) (
List.cons (Span.mk 2 3 0 3420 0) (
List.cons (Span.mk 3 4 1 3416 2) (
List.nil)))

theorem ok2849 : Eq (chain 2849 0 spans2849) true := rfl

def spans2850 : List Span :=
List.cons (Span.mk 0 2 0 3421 1) (
List.cons (Span.mk 2 3 0 3420 0) (
List.cons (Span.mk 3 4 1 3416 2) (
List.nil)))

theorem ok2850 : Eq (chain 2850 0 spans2850) true := rfl

def spans3248 : List Span :=
List.cons (Span.mk 0 2 3 3407 4) (
List.cons (Span.mk 2 3 4 3406 0) (
List.cons (Span.mk 3 4 1 3398 0) (
List.nil)))

theorem ok3248 : Eq (chain 3248 0 spans3248) true := rfl

def spans3728 : List Span :=
List.cons (Span.mk 0 2 3 3407 4) (
List.cons (Span.mk 2 3 4 3406 0) (
List.cons (Span.mk 3 4 1 3398 0) (
List.nil)))

theorem ok3728 : Eq (chain 3728 0 spans3728) true := rfl

def spans4421 : List Span :=
List.cons (Span.mk 0 2 0 3667 8) (
List.cons (Span.mk 2 3 0 3667 7) (
List.cons (Span.mk 3 4 1 3651 4) (
List.nil)))

theorem ok4421 : Eq (chain 4421 0 spans4421) true := rfl

def spans4425 : List Span :=
List.cons (Span.mk 0 3 0 3388 6) (
List.cons (Span.mk 3 4 1 3651 4) (
List.nil))

theorem ok4425 : Eq (chain 4425 0 spans4425) true := rfl

end VegaCycleTubes

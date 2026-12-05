prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans482 : List Span :=
List.cons (Span.mk 0 1 0 5775 5) (
List.cons (Span.mk 1 2 0 7815 3) (
List.cons (Span.mk 2 3 0 5767 3) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil))))

theorem ok482 : Eq (chain 482 0 spans482) true := rfl

def spans542 : List Span :=
List.cons (Span.mk 0 2 3 7596 1) (
List.cons (Span.mk 2 3 4 5548 11) (
List.cons (Span.mk 3 4 1 3468 5) (
List.nil)))

theorem ok542 : Eq (chain 542 0 spans542) true := rfl

def spans790 : List Span :=
List.cons (Span.mk 0 2 2 4803 4) (
List.cons (Span.mk 2 3 2 7310 0) (
List.cons (Span.mk 3 4 2 4803 4) (
List.nil)))

theorem ok790 : Eq (chain 790 0 spans790) true := rfl

def spans916 : List Span :=
List.cons (Span.mk 0 1 0 7342 8) (
List.cons (Span.mk 1 2 0 7342 0) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil))))

theorem ok916 : Eq (chain 916 0 spans916) true := rfl

def spans964 : List Span :=
List.cons (Span.mk 0 1 0 7342 8) (
List.cons (Span.mk 1 2 0 7342 0) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil))))

theorem ok964 : Eq (chain 964 0 spans964) true := rfl

def spans968 : List Span :=
List.cons (Span.mk 0 3 0 3388 6) (
List.cons (Span.mk 3 4 1 3372 4) (
List.nil))

theorem ok968 : Eq (chain 968 0 spans968) true := rfl

end VegaCycleTubes

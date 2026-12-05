prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans279 : List Span :=
List.cons (Span.mk 0 2 3 7875 2) (
List.cons (Span.mk 2 3 4 5827 11) (
List.cons (Span.mk 3 4 1 5763 6) (
List.nil)))

theorem ok279 : Eq (chain 279 0 spans279) true := rfl

def spans405 : List Span :=
List.cons (Span.mk 0 2 0 7342 0) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil)))

theorem ok405 : Eq (chain 405 0 spans405) true := rfl

def spans453 : List Span :=
List.cons (Span.mk 0 2 0 7342 0) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil)))

theorem ok453 : Eq (chain 453 0 spans453) true := rfl

def spans457 : List Span :=
List.cons (Span.mk 0 3 0 3388 6) (
List.cons (Span.mk 3 4 1 3651 4) (
List.nil))

theorem ok457 : Eq (chain 457 0 spans457) true := rfl

def spans458 : List Span :=
List.cons (Span.mk 0 2 0 7815 3) (
List.cons (Span.mk 2 3 0 5767 3) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil)))

theorem ok458 : Eq (chain 458 0 spans458) true := rfl

def spans481 : List Span :=
List.cons (Span.mk 0 2 0 7763 7) (
List.cons (Span.mk 2 3 0 3667 7) (
List.cons (Span.mk 3 4 1 3651 4) (
List.nil)))

theorem ok481 : Eq (chain 481 0 spans481) true := rfl

end VegaCycleTubes

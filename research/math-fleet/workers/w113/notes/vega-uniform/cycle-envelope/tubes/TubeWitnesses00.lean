prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans31 : List Span :=
List.cons (Span.mk 0 2 3 7596 1) (
List.cons (Span.mk 2 3 4 5827 11) (
List.cons (Span.mk 3 4 1 3468 5) (
List.nil)))

theorem ok31 : Eq (chain 31 0 spans31) true := rfl

def spans55 : List Span :=
List.cons (Span.mk 0 2 3 7875 2) (
List.cons (Span.mk 2 3 4 5827 11) (
List.cons (Span.mk 3 4 1 5763 6) (
List.nil)))

theorem ok55 : Eq (chain 55 0 spans55) true := rfl

def spans94 : List Span :=
List.cons (Span.mk 0 2 3 7596 1) (
List.cons (Span.mk 2 3 4 5548 11) (
List.cons (Span.mk 3 4 1 3468 5) (
List.nil)))

theorem ok94 : Eq (chain 94 0 spans94) true := rfl

def spans118 : List Span :=
List.cons (Span.mk 0 2 2 4524 4) (
List.cons (Span.mk 2 3 2 7310 0) (
List.cons (Span.mk 3 4 2 4524 4) (
List.nil)))

theorem ok118 : Eq (chain 118 0 spans118) true := rfl

def spans218 : List Span :=
List.cons (Span.mk 0 2 0 7815 3) (
List.cons (Span.mk 2 3 0 5767 3) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil)))

theorem ok218 : Eq (chain 218 0 spans218) true := rfl

def spans242 : List Span :=
List.cons (Span.mk 0 1 0 5775 5) (
List.cons (Span.mk 1 2 0 7815 3) (
List.cons (Span.mk 2 3 0 5767 3) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil))))

theorem ok242 : Eq (chain 242 0 spans242) true := rfl

end VegaCycleTubes

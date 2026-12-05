prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans2602 : List Span :=
List.cons (Span.mk 0 3 0 4540 9) (
List.cons (Span.mk 3 4 1 4524 4) (
List.nil))

theorem ok2602 : Eq (chain 2602 0 spans2602) true := rfl

def spans2660 : List Span :=
List.cons (Span.mk 0 2 0 3419 2) (
List.cons (Span.mk 2 3 0 3411 2) (
List.cons (Span.mk 3 4 1 3409 1) (
List.nil)))

theorem ok2660 : Eq (chain 2660 0 spans2660) true := rfl

def spans2664 : List Span :=
List.cons (Span.mk 0 2 0 3415 3) (
List.cons (Span.mk 2 3 0 3411 2) (
List.cons (Span.mk 3 4 1 3409 1) (
List.nil)))

theorem ok2664 : Eq (chain 2664 0 spans2664) true := rfl

def spans2708 : List Span :=
List.cons (Span.mk 0 2 0 5295 9) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil)))

theorem ok2708 : Eq (chain 2708 0 spans2708) true := rfl

def spans2756 : List Span :=
List.cons (Span.mk 0 2 0 3419 2) (
List.cons (Span.mk 2 3 0 5294 0) (
List.cons (Span.mk 3 4 1 5292 1) (
List.nil)))

theorem ok2756 : Eq (chain 2756 0 spans2756) true := rfl

def spans2760 : List Span :=
List.cons (Span.mk 0 2 0 3415 3) (
List.cons (Span.mk 2 3 0 3411 2) (
List.cons (Span.mk 3 4 1 3409 1) (
List.nil)))

theorem ok2760 : Eq (chain 2760 0 spans2760) true := rfl

end VegaCycleTubes

prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans1578 : List Span :=
List.cons (Span.mk 0 2 0 7367 3) (
List.cons (Span.mk 2 3 0 3271 3) (
List.cons (Span.mk 3 4 1 3267 2) (
List.nil)))

theorem ok1578 : Eq (chain 1578 0 spans1578) true := rfl

def spans1636 : List Span :=
List.cons (Span.mk 0 1 0 7566 5) (
List.cons (Span.mk 1 2 0 7566 0) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 3468 1) (
List.nil))))

theorem ok1636 : Eq (chain 1636 0 spans1636) true := rfl

def spans1640 : List Span :=
List.cons (Span.mk 0 3 0 4540 9) (
List.cons (Span.mk 3 4 1 4524 4) (
List.nil))

theorem ok1640 : Eq (chain 1640 0 spans1640) true := rfl

def spans1810 : List Span :=
List.cons (Span.mk 0 1 0 3279 8) (
List.cons (Span.mk 1 2 0 7367 3) (
List.cons (Span.mk 2 3 0 3271 3) (
List.cons (Span.mk 3 4 1 3267 2) (
List.nil))))

theorem ok1810 : Eq (chain 1810 0 spans1810) true := rfl

def spans1825 : List Span :=
List.cons (Span.mk 0 3 0 4819 5) (
List.cons (Span.mk 3 4 1 4803 4) (
List.nil))

theorem ok1825 : Eq (chain 1825 0 spans1825) true := rfl

def spans1826 : List Span :=
List.cons (Span.mk 0 1 0 3279 8) (
List.cons (Span.mk 1 2 0 7367 3) (
List.cons (Span.mk 2 3 0 3271 3) (
List.cons (Span.mk 3 4 1 3267 2) (
List.nil))))

theorem ok1826 : Eq (chain 1826 0 spans1826) true := rfl

end VegaCycleTubes

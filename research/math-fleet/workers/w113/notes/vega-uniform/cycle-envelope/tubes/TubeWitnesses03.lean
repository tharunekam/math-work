prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans1077 : List Span :=
List.cons (Span.mk 0 2 0 7566 0) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 3468 1) (
List.nil)))

theorem ok1077 : Eq (chain 1077 0 spans1077) true := rfl

def spans1140 : List Span :=
List.cons (Span.mk 0 1 0 7566 5) (
List.cons (Span.mk 1 2 0 7566 0) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 3468 1) (
List.nil))))

theorem ok1140 : Eq (chain 1140 0 spans1140) true := rfl

def spans1264 : List Span :=
List.cons (Span.mk 0 3 2 4780 4) (
List.cons (Span.mk 3 4 2 4792 0) (
List.nil))

theorem ok1264 : Eq (chain 1264 0 spans1264) true := rfl

def spans1562 : List Span :=
List.cons (Span.mk 0 2 0 7367 3) (
List.cons (Span.mk 2 3 0 3271 3) (
List.cons (Span.mk 3 4 1 3267 2) (
List.nil)))

theorem ok1562 : Eq (chain 1562 0 spans1562) true := rfl

def spans1573 : List Span :=
List.cons (Span.mk 0 2 0 7566 0) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 3468 1) (
List.nil)))

theorem ok1573 : Eq (chain 1573 0 spans1573) true := rfl

def spans1577 : List Span :=
List.cons (Span.mk 0 3 0 4819 5) (
List.cons (Span.mk 3 4 1 4803 4) (
List.nil))

theorem ok1577 : Eq (chain 1577 0 spans1577) true := rfl

end VegaCycleTubes

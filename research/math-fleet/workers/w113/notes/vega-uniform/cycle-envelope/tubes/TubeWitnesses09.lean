prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans5328 : List Span :=
List.cons (Span.mk 0 2 3 4783 4) (
List.cons (Span.mk 2 3 4 4782 0) (
List.cons (Span.mk 3 4 1 4774 0) (
List.nil)))

theorem ok5328 : Eq (chain 5328 0 spans5328) true := rfl

def spans5394 : List Span :=
List.cons (Span.mk 0 2 0 3279 8) (
List.cons (Span.mk 2 3 0 3271 3) (
List.cons (Span.mk 3 4 1 3267 2) (
List.nil)))

theorem ok5394 : Eq (chain 5394 0 spans5394) true := rfl

def spans5409 : List Span :=
List.cons (Span.mk 0 2 0 4798 0) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok5409 : Eq (chain 5409 0 spans5409) true := rfl

def spans5410 : List Span :=
List.cons (Span.mk 0 2 0 4797 1) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok5410 : Eq (chain 5410 0 spans5410) true := rfl

def spans5520 : List Span :=
List.cons (Span.mk 0 2 3 4783 4) (
List.cons (Span.mk 2 3 4 4782 0) (
List.cons (Span.mk 3 4 1 4774 0) (
List.nil)))

theorem ok5520 : Eq (chain 5520 0 spans5520) true := rfl

def spans5700 : List Span :=
List.cons (Span.mk 0 2 0 4795 2) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok5700 : Eq (chain 5700 0 spans5700) true := rfl

end VegaCycleTubes

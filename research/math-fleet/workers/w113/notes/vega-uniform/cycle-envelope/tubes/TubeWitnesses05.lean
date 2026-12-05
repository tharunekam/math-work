prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans1936 : List Span :=
List.cons (Span.mk 0 3 2 4771 4) (
List.cons (Span.mk 3 4 2 3416 0) (
List.nil))

theorem ok1936 : Eq (chain 1936 0 spans1936) true := rfl

def spans2226 : List Span :=
List.cons (Span.mk 0 2 0 5775 5) (
List.cons (Span.mk 2 3 0 5767 3) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil)))

theorem ok2226 : Eq (chain 2226 0 spans2226) true := rfl

def spans2465 : List Span :=
List.cons (Span.mk 0 2 0 3422 0) (
List.cons (Span.mk 2 3 0 3420 0) (
List.cons (Span.mk 3 4 1 3416 2) (
List.nil)))

theorem ok2465 : Eq (chain 2465 0 spans2465) true := rfl

def spans2466 : List Span :=
List.cons (Span.mk 0 2 0 3421 1) (
List.cons (Span.mk 2 3 0 3420 0) (
List.cons (Span.mk 3 4 1 5763 2) (
List.nil)))

theorem ok2466 : Eq (chain 2466 0 spans2466) true := rfl

def spans2597 : List Span :=
List.cons (Span.mk 0 3 0 4819 5) (
List.cons (Span.mk 3 4 1 4803 4) (
List.nil))

theorem ok2597 : Eq (chain 2597 0 spans2597) true := rfl

def spans2601 : List Span :=
List.cons (Span.mk 0 3 0 4819 5) (
List.cons (Span.mk 3 4 1 4803 4) (
List.nil))

theorem ok2601 : Eq (chain 2601 0 spans2601) true := rfl

end VegaCycleTubes

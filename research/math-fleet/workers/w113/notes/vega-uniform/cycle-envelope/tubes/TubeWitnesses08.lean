prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans4426 : List Span :=
List.cons (Span.mk 0 3 0 3388 6) (
List.cons (Span.mk 3 4 1 3372 4) (
List.nil))

theorem ok4426 : Eq (chain 4426 0 spans4426) true := rfl

def spans4449 : List Span :=
List.cons (Span.mk 0 2 0 4798 0) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok4449 : Eq (chain 4449 0 spans4449) true := rfl

def spans4450 : List Span :=
List.cons (Span.mk 0 2 0 4797 1) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok4450 : Eq (chain 4450 0 spans4450) true := rfl

def spans4932 : List Span :=
List.cons (Span.mk 0 2 0 4795 2) (
List.cons (Span.mk 2 3 0 4787 2) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok4932 : Eq (chain 4932 0 spans4932) true := rfl

def spans4936 : List Span :=
List.cons (Span.mk 0 2 0 4791 3) (
List.cons (Span.mk 2 3 0 4787 2) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok4936 : Eq (chain 4936 0 spans4936) true := rfl

def spans5204 : List Span :=
List.cons (Span.mk 0 2 0 3471 6) (
List.cons (Span.mk 2 3 0 3470 0) (
List.cons (Span.mk 3 4 1 3468 1) (
List.nil)))

theorem ok5204 : Eq (chain 5204 0 spans5204) true := rfl

end VegaCycleTubes

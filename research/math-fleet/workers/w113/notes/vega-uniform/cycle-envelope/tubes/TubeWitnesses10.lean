prelude
import TubeWitnessCore

namespace VegaCycleTubes
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def spans5704 : List Span :=
List.cons (Span.mk 0 2 0 4791 3) (
List.cons (Span.mk 2 3 0 4787 2) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok5704 : Eq (chain 5704 0 spans5704) true := rfl

def spans6433 : List Span :=
List.cons (Span.mk 0 2 0 4798 0) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok6433 : Eq (chain 6433 0 spans6433) true := rfl

def spans6434 : List Span :=
List.cons (Span.mk 0 2 0 4797 1) (
List.cons (Span.mk 2 3 0 4796 0) (
List.cons (Span.mk 3 4 1 4792 2) (
List.nil)))

theorem ok6434 : Eq (chain 6434 0 spans6434) true := rfl

def spans6724 : List Span :=
List.cons (Span.mk 0 2 0 4795 2) (
List.cons (Span.mk 2 3 0 4787 2) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok6724 : Eq (chain 6724 0 spans6724) true := rfl

def spans6728 : List Span :=
List.cons (Span.mk 0 2 0 4791 3) (
List.cons (Span.mk 2 3 0 4787 2) (
List.cons (Span.mk 3 4 1 4785 1) (
List.nil)))

theorem ok6728 : Eq (chain 6728 0 spans6728) true := rfl

def spans7312 : List Span :=
List.cons (Span.mk 0 2 3 4783 4) (
List.cons (Span.mk 2 3 4 4782 0) (
List.cons (Span.mk 3 4 1 4774 0) (
List.nil)))

theorem ok7312 : Eq (chain 7312 0 spans7312) true := rfl

end VegaCycleTubes

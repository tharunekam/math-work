import Repeated41TailRows

namespace Repeated41TailRowsSmall
open Repeated41TailRows

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 35000

def rows00 : List (Nat × List Nat) := [
  (11, [397]),
  (13, [53]),
  (17, [137]),
  (19, [229]),
  (23, [277]),
  (31, [5581]),
  (37, [149]),
  (41, [10169]),
  (43, [173]),
  (47, [3761]),
  (59, [1181]),
  (61, [733]),
  (67, [269]),
  (71, [569]),
  (73, [293]),
  (79, [317]),
  (83, [997]),
  (89, [1069]),
  (97, [389]),
  (101, [809]),
  (103, [41201, 109]),
  (107, [857]),
  (109, [5669]),
  (113, [58309, 17]),
  (127, [509])]

theorem rows00_pass : rows00.all rowB = true := by decide +kernel

def groups : List (List (Nat × List Nat)) := [rows00]

theorem certified : ∀ g ∈ groups, ∀ r ∈ g, rowB r = true := by
  intro g hg
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl
  all_goals apply List.all_eq_true.mp
  all_goals first
  | exact rows00_pass

end Repeated41TailRowsSmall

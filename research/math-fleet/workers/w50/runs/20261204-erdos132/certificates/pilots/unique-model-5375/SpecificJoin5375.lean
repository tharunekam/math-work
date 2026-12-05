module
public import TriangleOutcomes
public import ReducedExcluded
public section
namespace Erdos132.Coverage.JoinReplay.R5375
open Erdos132.Coverage Erdos132.Coverage.Catalogue
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.TriangleOutcomes
set_option maxRecDepth 16384
set_option maxHeartbeats 0
abbrev Parent := 1059194896
theorem parent_code : codes (5375 : Id) = Parent := by decide
@[expose] def profiles : List Profile := [171, 305, 1037, 1514]
@[expose] def adjacency (p : Profile) : List Edge := match p.val with
  | 171 => [⟨305, 0⟩, ⟨1037, 0⟩]
  | 305 => [⟨171, 0⟩, ⟨1037, 1⟩]
  | 1037 => [⟨171, 0⟩, ⟨305, 1⟩]
  | _ => []
@[expose] def t0 : Triple := ⟨171, 305, 1037, 0, 0, 1⟩
theorem word0 : check Parent excluded t0 636223712381638035 = true := by decide
@[expose] def t1 : Triple := ⟨171, 1037, 305, 0, 0, 1⟩
theorem word1 : check Parent excluded t1 636486564380153235 = true := by decide
@[expose] def t2 : Triple := ⟨305, 171, 1037, 0, 1, 0⟩
theorem word2 : check Parent excluded t2 636223712129979795 = true := by decide
@[expose] def t3 : Triple := ⟨305, 1037, 171, 1, 0, 0⟩
theorem word3 : check Parent excluded t3 636223707851789715 = true := by decide
@[expose] def t4 : Triple := ⟨1037, 171, 305, 0, 1, 0⟩
theorem word4 : check Parent excluded t4 636486564128494995 = true := by decide
@[expose] def t5 : Triple := ⟨1037, 305, 171, 1, 0, 0⟩
theorem word5 : check Parent excluded t5 636486559850304915 = true := by decide
@[expose] def listed : List Triple := [t0, t1, t2, t3, t4, t5]
@[expose] def words : List Nat := [636223712381638035, 636486564380153235, 636223712129979795, 636223707851789715, 636486564128494995, 636486559850304915]
theorem full_join : triangles profiles adjacency = listed := by rfl
theorem checked : verifyList (check Parent excluded) (triangles profiles adjacency) words = true := by
  rw [full_join]
  exact Bool.and_eq_true_iff.mpr ⟨word0, Bool.and_eq_true_iff.mpr ⟨word1, Bool.and_eq_true_iff.mpr ⟨word2, Bool.and_eq_true_iff.mpr ⟨word3, Bool.and_eq_true_iff.mpr ⟨word4, Bool.and_eq_true_iff.mpr ⟨word5, rfl⟩⟩⟩⟩⟩⟩
end Erdos132.Coverage.JoinReplay.R5375
#print axioms Erdos132.Coverage.JoinReplay.R5375.checked

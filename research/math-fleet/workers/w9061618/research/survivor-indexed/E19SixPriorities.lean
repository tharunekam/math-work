import E19TwoPassGreedy
import E19DirectPaletteEvidence

namespace E19SixPriorities
open E19TwoPassGreedy

/-- Supply one of the six affine orders explicitly to verify a terminal witness. -/
def wordFor (rows : List Nat) (a b : Nat) : Option Nat :=
  let full := E19Packed.keys (ordered rows)
  let ordinary := (full.take (full.length-12)).map initial
  let priority := (List.range 12).map fun c => (a*c+b)%12
  (fill priority ordinary.length ordinary).map word

def accepts (rows : List Nat) (a b : Nat) : Bool :=
  match wordFor rows a b with
  | some code => E19Packed.Fast.quick 12 (ordered rows,code)
  | none => false

theorem sound {rows : List Nat} {a b : Nat} (ok : accepts rows a b = true) :
    ∃ code, rows.Perm (ordered rows) ∧ E19Packed.good 12 (ordered rows,code) = true ∧
      E19Packed.good 13 (ordered rows,code) = true := by
  cases result : wordFor rows a b with
  | none => simp [accepts,result] at ok
  | some code =>
    have checked : E19Packed.Fast.quick 12 (ordered rows,code) = true := by
      simpa only [accepts,result] using ok
    exact ⟨code,(List.mergeSort_perm rows _).symm,
      E19Packed.Fast.quick_sound 12 _ checked,E19DirectPaletteEvidence.good_thirteen checked⟩

def lastCases : List (List Nat × Nat × Nat) := [
  ([2306,1057,577,1034,84,352,518,536,672,1216,1792],1,1),
  ([1057,2306,577,1034,84,352,518,536,672,1216,1792],1,1),
  ([2082,1048,261,522,532,200,176,296,336,608,896],1,1),
  ([3076,518,131,261,266,100,88,148,168,304,448],5,2)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem last_four : lastCases.all (fun row => accepts row.1 row.2.1 row.2.2) = true := by decide +kernel
end E19SixPriorities
#print axioms E19SixPriorities.sound
#print axioms E19SixPriorities.last_four

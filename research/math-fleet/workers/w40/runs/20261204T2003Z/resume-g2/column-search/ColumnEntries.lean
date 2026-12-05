import ReflectedColumn

namespace W40ColumnEntries
open W40Coloring W40Rules W40Atoms W40Reflection W40PairData W40FullPairs
def single (i : Nat) : Bool :=
  if i < 1899 then
    let e := record i
    let z := e>>>24
    match parse (z.log2+1) z with
    | some (p,1) =>
      let ids := W40PairFilter.select (filterWord i) (groupIds ((e>>>18)%64))
      W40ReflectedColumn.accepts (cube (left e)) (cube (right e)) ids p
    | _ => false
  else true

def block (j : Nat) : Bool := (List.range 24).all fun k => single (24*j+k)
def Passed : Prop := ∀ j : Nat, j < 80 → block j = true

theorem checked {i : Nat} (low : i < 1899) (passes : Passed) : single i = true := by
  have h := List.all_eq_true.mp (passes (i/24) (by omega)) (i%24) (List.mem_range.mpr (by omega))
  have eq : 24*(i/24)+i%24=i := by omega
  exact eq ▸ h

theorem pair_target {i : Nat} (low : i < 1899) (passes : Passed) {h : Coloring}
    (hp : Holds h (cube (left (record i)))) (hq : Holds (mirror h) (cube (right (record i)))) :
    Target h := by
  have ok := checked low passes
  unfold single at ok
  simp only [if_pos low] at ok
  cases parseEq : parse (((record i >>> 24).log2)+1) (record i>>>24) with
  | none => simp [parseEq] at ok
  | some out =>
    obtain ⟨p,r⟩ := out
    cases r with
    | zero => simp [parseEq] at ok
    | succ r =>
      cases r with
      | zero =>
        apply W40ReflectedColumn.target (t:=p) (ids:=W40PairFilter.select (filterWord i)
          (groupIds ((record i>>>18)%64))) _ hp hq
        simpa only [parseEq] using ok
      | succ r => simp [parseEq] at ok

end W40ColumnEntries

#print axioms W40ColumnEntries.pair_target

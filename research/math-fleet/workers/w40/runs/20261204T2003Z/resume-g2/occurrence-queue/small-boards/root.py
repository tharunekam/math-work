"""Combine explicit finite table of 71 fully proven branch cells with the 911 direct cells and calibrated geometric cover."""
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
def generate(ix,base,out):
    ms=[f'BoardCell{i}' for i in ix]
    s='import Root988\n'+''.join(f'import {m}\n' for m in ms)+'''
namespace W40CheapBoards
open W40Coloring W40Rules W40Reflection W40PairData W40FullPairs W40Shortcut W40FullCover
abbrev Claim (i : Nat) : Prop := ∀ {h : Coloring},
  Holds h (cube (left (record i))) → Holds (mirror h) (cube (right (record i))) → Target h
private theorem add {i : Nat} {xs : List Nat} (first : Claim i) (rest : ∀ j ∈ xs,Claim j) :
    ∀ j ∈ i::xs,Claim j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | tail
  · exact @first
  · exact @rest j tail
def selected : List Nat := ['''+','.join(map(str,ix))+''']
set_option maxRecDepth 16384 in
theorem selected_valid : ∀ j ∈ selected,Claim j :=
  '''+''.join(f'(add (@indexed{i}) ' for i in ix)+'(fun _ h => nomatch h)'+')'*len(ix)+'''
def pending (i : Nat) := if i ∈ selected then true else W40Shortcut.residual i

theorem finalPair {i : Nat} (low : i < 1899) (passes : W40Shortcut.All pending) {h : Coloring}
    (p : Holds h (cube (left (record i)))) (q : Holds (mirror h) (cube (right (record i)))) : Target h := by
  by_cases tab : i ∈ selected
  · exact selected_valid i tab p q
  · have localResult := W40Shortcut.atIndex passes low
    simp only [pending,if_neg tab] at localResult
    by_cases directBranch : W40Shortcut.index i = 0
    · apply W40Shortcut.fromSingle low _ p q
      simpa only [W40Shortcut.residual,directBranch,if_true] using localResult
    · have ok : W40PairMask.checked (cube (left (record i))) (cube (right (record i)))
          (W40Shortcut.steps (W40Shortcut.index i)) = true := by
        simpa only [W40Shortcut.direct,if_neg directBranch] using W40Shortcut.atIndex W40Shortcut.quick low
      intro pk a b c d
      exact W40PairMask.outcome ok h pk (fixedUnits_hold a b c d) p q
'''
    t=base.read_text();a=t.index('theorem matchedHard');b=t.index('end W40Shortcut',a)
    t=t[a:b].replace('theorem matchedHard','theorem matchedFinal').replace('matchedHard good hard','matchedFinal good hard').replace('theorem hardCover','theorem finalCover').replace(':= hardCover p',':= finalCover p')
    t=t.replace('All residual','W40Shortcut.All pending').replace('answer valid quick hard','finalPair valid hard')
    s+=t+'end W40CheapBoards\n#print axioms W40CheapBoards.exactTarget\n';out.write_text(s)
if __name__=='__main__':
    manifest,base,out=map(Path,sys.argv[1:]);generate([x['i'] for x in json.loads(manifest.read_bytes())],base,out)

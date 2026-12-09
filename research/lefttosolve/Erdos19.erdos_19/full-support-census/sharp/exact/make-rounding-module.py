"""Emit literal finite witnesses for all forty-three weighted-rounding cases."""
import json
from pathlib import Path
r=Path(__file__).resolve().parent
packet=json.loads((r/'degree-ten-certificates.json').read_text())
rows=[]
for key,rec in packet['excludes_ten'].items():
    ms=list(map(int,key.split(',')));es=sorted(ms+[e for i in range(13) for j in range(i)
         if all(((e:=1<<i|1<<j)&m)!=e for m in ms)])
    if rec[0]=='odd':
        d,o,t=2,rec[1],0
    else:
        A=7|25|1034|1044|2060|3073
        d,o,t=3,8191^A,A
    rows.append(f"  ⟨{d},{o},{t},[{','.join(map(str,es))}]⟩")
head="""import RoundingObstructions
import ProperMaskColoring
namespace E19Sharp
set_option maxRecDepth 100000
set_option maxHeartbeats 0
structure RoundingCase where
  divisor : Nat
  ones : Nat
  twos : Nat
  blocks : List Nat
deriving DecidableEq
def RoundingCase.pointWeight (instanceData : RoundingCase) (p : Nat) :=
  bit instanceData.ones p + 2*bit instanceData.twos p
def RoundingCase.check (a : RoundingCase) : Bool :=
  decide (a.blocks.Nodup ∧ 0<a.divisor ∧ 10*(mass (List.range 13) a.pointWeight / a.divisor) <
    mass a.blocks (fun b => load (List.range 13) a.pointWeight b / a.divisor))
def exactTenObstructions : List RoundingCase := [
"""
tail="""]
theorem all_forty_three_checked : exactTenObstructions.all RoundingCase.check = true := by decide +kernel
theorem no_ten_coloring (a : RoundingCase) (member : a∈exactTenObstructions) :
    ¬∃ c : Nat → Fin 10, ∀ p∈List.range 13,∀ col,indicator10 a.blocks c p col≤1 := by
  have ok := List.all_eq_true.mp all_forty_three_checked a member
  have bounds := of_decide_eq_true ok
  exact rounding_obstruction (List.range 13) a.blocks a.pointWeight a.divisor bounds.2.1 bounds.2.2

theorem no_proper_ten_coloring (a : RoundingCase) (member : a∈exactTenObstructions) :
    ¬∃ c : Nat → Fin 10, ProperOn (List.range 13) a.blocks c := by
  rintro ⟨c,h⟩
  have ok := List.all_eq_true.mp all_forty_three_checked a member
  have distinct := (of_decide_eq_true ok).1
  exact no_ten_coloring a member ⟨c,fun p hp col => at_most_one_per_point _ _ c distinct h p hp col⟩
end E19Sharp
#print axioms E19Sharp.no_proper_ten_coloring
"""
assert len(rows)==43
(r.parent/'FortyThreeObstructions.lean').write_text(head+',\n'.join(rows)+'\n'+tail)

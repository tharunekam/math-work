"""Generate the independently computed before-and-after red-partner mask of position 80."""
from pathlib import Path
import json,sys
from independent_pair_search import TRI,FULL,add_red,points

folder=Path(__file__).resolve().parent
src=json.load((folder/'row-pair-1146.json').open())
graph=(0,)*218
blue=0
for p,v in src['pins']:
    if v:graph=add_red(graph,p)
    else:blue |= 1<<p
a,d=src['row']
p=src['p']
allowed=FULL
for i in range(15):
    x=a+i*d
    if not ((blue | graph[p])>>x & 1):allowed &= graph[x] | TRI[p][x]
after=graph[p] | allowed
scope='Green14Packed.Sweep.RowExclusions'
code=['import PackedRowPairs','import PinGraph','import Pair1146',f'namespace {scope}.Compact1146',
      'open Green14Packed.Sweep.Iteration','set_option maxRecDepth 16000','set_option maxHeartbeats 0',
      'def base := Witness1146.pins',f'def row := List.ofFn (fun j : Fin 15 => {a}+j.val*{d})',
      'def before := graphFromPins base','def after := updateGraph (blueFromPins base) ((1 <<< 218)-1) before geometricThirds row',
      f'theorem initial : before {p} = {hex(graph[p])} := by decide +kernel',
      f'theorem advanced : after {p} = {hex(after)} := by decide +kernel',
      f'theorem partners {{c : Nat → Bool}} (nr : NoRedTriples c) (nb : NoBlueRuns c) (pinned : agrees c base)',
      f'    (q : Nat) (included : ({hex(after)} : Nat).testBit q = true) : Incompatible c {p} q := by',
      '  have valid := updateGraph_sound (blueFromPins_sound base pinned) (graphFromPins_sound nr base pinned)',
      f'      (geometricThirds_sound nr) (progression_row_red nb {a} {d} (by decide) (by decide))',
      f'      {p} q (boardMask := (1 <<< 218)-1)',
      '  apply valid','  change (after '+str(p)+').testBit q = true','  rw [advanced]','  exact included',
      '#print axioms partners',f'end {scope}.Compact1146']
out=Path(sys.argv[1]);out.write_text('\n'.join(code)+'\n')
print({'point':p,'new':list(points(after&~graph[p])),'bytes':out.stat().st_size},flush=True)

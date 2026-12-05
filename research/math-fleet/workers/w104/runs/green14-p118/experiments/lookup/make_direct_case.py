"""Bind a fast high-point solver test to the actual geometric seed."""
from pathlib import Path
import argparse,json,re

args=argparse.ArgumentParser()
args.add_argument('case',type=int)
args.add_argument('--paths',type=Path,required=True)
args.add_argument('--out',type=Path,required=True)
cfg=args.parse_args()
here=Path(__file__).resolve().parent
found=(here/'LookupFoundation.lean').read_text()
def constant(name):
    return int(re.search(r'def '+name+r' : Nat := (0x[0-9a-fA-F]+)',found)[1],16)
rails,kernel=constant('rails'),constant('kernel')
c=sum(1 << (4*p) for p in range(218));m=r=d=e=o=0
pins=[(118,True),(217,True),*((p,False) for p in range(108,118)),*json.loads(cfg.paths.read_text())[str(cfg.case)]]
for p,value in pins:
    q=1 << (4*p)
    if not value:
        c &= ~q
        continue
    avoid=(r << (8*p) >> (4*217)) | (d >> (4*p)) | ((o if p%2 else e) << (4*((p+1)//2)))
    c=(c&~avoid)|q;m|=(kernel << (4*p)) & rails;r|=1 << (4*(217-p));d|=1 << (8*p)
    if p%2: o|=1 << (4*(p//2))
    else: e|=1 << (4*(p//2))
plan=json.loads((here.parent/'chunks'/f'plan-{cfg.case}.json').read_text())
hints=','.join(str(p if p>=0 else 255) for p in plan['plan_by_split_index'])
raw=','.join(f'({p},{str(v).lower()})' for p,v in pins)
name=f'DirectCase{cfg.case}'
text=f'''import LookupPins
import DirectRow
namespace Green14Lookup.{name}
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def pins : List (Fin 218 × Bool) := [{raw}]
def explicitSeed : State := ⟨{','.join(hex(v) for v in (c,m,r,d,e,o))}⟩
def plan : Array Nat := #[{hints}]

theorem same_seed : putPins pins blank = explicitSeed := by decide +kernel
theorem test : visit (directStep plan) 65 explicitSeed 0 = true := by decide +kernel
theorem no_coloring (c : Nat → Bool) (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (fits : fitsPins c pins) : False := by
  have compatible := putPins_good nr pins blank fits (blank_good c)
  rw [same_seed] at compatible
  exact visitDirect_sound plan 65 explicitSeed 0 test c nr nb compatible
#print axioms no_coloring
end Green14Lookup.{name}
'''
(cfg.out/(name+'.lean')).write_text(text)

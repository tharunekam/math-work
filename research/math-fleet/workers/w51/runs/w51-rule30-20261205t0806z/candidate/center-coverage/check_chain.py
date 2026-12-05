"""Rebuild every closed scan checkpoint and verify the generated arithmetic pages."""
from argparse import ArgumentParser
from pathlib import Path
import json
import re

parser = ArgumentParser()
parser.add_argument("--verify", type=Path, required=True)
folder = parser.parse_args().verify
cuts = [71645, 71646, 100864, 101070, 101071]
ages = [0]
while ages[-1] < 101071:
    t = ages[-1]
    stride = 2048 if t < 24576 else 1024 if t < 65536 else 512
    ages.append(min([t+stride] + [v for v in cuts if v>t]))
assert len(ages)==126
encoded = int(re.search(r"def age \(i : Nat\) := \(0x([0-9a-f]+)",(folder/"W51CoverageChain.lean").read_text())[1],16)
assert [(encoded>>(17*i))%131072 for i in range(126)]==ages
states=[];row=1;history=seen=0;first={};idx=0
for t in range(101072):
    if idx<len(ages) and t==ages[idx]:
        states.append((row,history,seen));idx+=1
    colors=(row>>t)&3
    if t>=7:
        observation=2*history+(colors>>1)
        seen|=1<<observation
        first.setdefault(observation,t)
    history=(history>>1)+64*(colors&1)
    row=(row<<2)^((row<<1)|row)
assert len(states)==126 and len(first)==254 and first[0]==101070 and first[129]==71645
assert max(v for k,v in first.items() if k!=0)==71645
assert sorted(set(range(256))-set(first))==[12,141]
proofs=[]
for g in range(16):
    part=states[8*g:8*g+8]
    expected="import W51CoverageKernel\n\n/-! Exact singleton scan checkpoints "+str(8*g)+" through "+str(8*g+len(part)-1)+". -/\n\n"
    expected+="namespace W51.CenterCoverage.Data"+str(g)+"\nopen W51.CenterCoverage\n\ndef get : Nat → Sample\n"
    expected+="\n".join("  | "+str(i)+" => ⟨"+",".join(hex(v) for v in state)+"⟩" for i,state in enumerate(part))
    expected+="\n  | _ => initial\n\n#print axioms get\nend W51.CenterCoverage.Data"+str(g)+"\n"
    assert (folder/("W51CoverageData"+str(g)+".lean")).read_text()==expected
    proof=(folder/("W51CoverageBlock"+str(g)+".lean")).read_text()
    for h,j in re.findall(r"theorem step([0-9]+) : Good ([0-9]+) := by decide \+kernel",proof):
        assert h==j
        proofs.append(int(h))
assert sorted(proofs)==list(range(125))
first_masks=[f"{states[ages.index(t)][2]:064x}" for t in (71645,71646,101070,101071)]
print(json.dumps({'data_modules':16,'arithmetic_modules':16,'checked_boundaries':126,'disjoint_transitions':125,
    'individual_ticks':101071,'allowed_observations':len(first),'forbidden_tags':[12,141],
    'last_observation':{'tag':0,'word':0,'east':0,'age':first[0]},
    'penultimate_observation':{'tag':129,'word':64,'east':1,'age':first[129]},
    'coverage_masks_at_71645_71646_101070_101071':first_masks},sort_keys=True))

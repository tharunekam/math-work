"""Compare the original unit closure with the verified six-red clause on every exact stored guard."""
from pathlib import Path
import json,gzip
from join_ascending import State,masks
here=Path(__file__).resolve().parent;roster=json.loads((here.parent/'regional-first-four/canonical-roster.json').read_bytes());target=Path('/dev/shm/w117-f6-final-flip');reds=[215,226,240,249,262,266];cl=sum(1<<(v-1)for v in reds);full=(1<<278)-1
def close(s,extra):
 while True:
  changed=False
  if extra and not s.blue&cl:
   possible=cl&~s.red
   if not possible:return None
   if possible.bit_count()==1:s.blue|=possible;changed=True
  for m in masks:
   if m&s.red:continue
   left=m&~s.blue
   if not left:return None
   if not(left&(left-1)):s.paint(left.bit_length());changed=True
  if not changed:return s
base=[];more=[];changes={}
for i,g in enumerate(roster):
 try:s=State(g)
 except AssertionError:base.append(i);continue
 s=close(s,False)
 if s is None:base.append(i);continue
 t=close(s.clone(),True)
 if t is None:more.append(i);continue
 dif=[]
 for sign,delta in [(1,t.red&~s.red),(-1,t.blue&~s.blue)]:
  while delta:
   k=delta&-delta;dif.append(sign*k.bit_length());delta^=k
 if dif:changes[i]=dif
assert len(base)==485
receipt=dict(six_reds=reds,canonical=2191,bare_contradictions=len(base),additional_contradictions=more,additional_units=changes,whole_H4_proved=False);(target/'original-bcp-impact.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt,flush=True)

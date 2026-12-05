"""Partition the verified *shape* into bounded independent checker obligations (no unproved holes)."""
import argparse,json,hashlib,sys
from pathlib import Path
from collections import defaultdict
from array import array
B=Path(__file__).resolve().parent;W=B.parent/'w99fixed257'/'generator';sys.path.insert(0,str(W));from complete_high_trace import Trace

def main():
 a=argparse.ArgumentParser();a.add_argument('cap',type=int);a=a.parse_args();t=Trace();t.load();n=t.n;remainder=array('I',[1])*n;cuts=set()
 for i in reversed(range(n)):
  children=[];j=i+1
  for z in range(t.degree[i]):children.append(j);j+=t.count[j]
  total=1+sum(remainder[k] for k in children)
  for k in sorted(children,key=lambda j:-remainder[j]):
   if total<=a.cap:break
   total-=remainder[k];cuts.add(k)
  remainder[i]=total
 blocks=[0,*sorted(cuts)];ids={x:i for i,x in enumerate(blocks)};holes=defaultdict(list)
 for q in cuts:
  k=t.parent[q]
  while k not in ids:k=t.parent[k]
  holes[k].append(q)
 def state(i):
  path=[]
  while i:path.append(t.incoming[i]);i=t.parent[i]
  return path+[23,137,547]
 def N(i):return 3 if not i else t.incoming[i]+1
 def name(i):return 's'+str(ids[i])
 chunk=['namespace W99.HighParts','open SevenHigh', '''def Discharge (P : Finset Nat) (hs : List (List Nat × Nat)) :=
  ∀ X N, (X,N) ∈ hs → St P X [3] N → False
private theorem empty {P : Finset Nat} : Discharge P [] := by
  intro X N hm; simp at hm
private theorem cons {P : Finset Nat} {X : List Nat} {N : Nat} {hs : List (List Nat × Nat)}
    (h : St P X [3] N → False) (t : Discharge P hs) : Discharge P ((X,N)::hs) := by
  intro Y M hm st
  rcases List.mem_cons.mp hm with he | hr
  · have he' : Y = X ∧ M = N := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := he'
    exact h st
  · exact t Y M hr st'''];reports=[]
 for i in reversed(blocks):
  lab=name(i);x=state(i);nn=N(i);hh=sorted(holes[i]);lit='['+', '.join('('+str(state(j))+', '+str(N(j))+')' for j in hh)+']';f=int(t.height[i])+2
  chunk+=[f'private def {lab}H : List (List Nat × Nat) := {lit}', 'set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',f'private theorem {lab}T : SevenHighGlobal.sharpCheck {lab}H {f} {x} {nn} (SevenHigh.AutomaticCutoff.tree W99.High.correctedCut 16 {lab}H {f} {x} {nn}) = true := by decide +kernel', f'private theorem {lab}C {{P : Finset Nat}} {{m : Nat}} (C : Ctx P m) : St P {x} [3] {nn} → False := by', f'  apply SevenHighGlobal.sharpSound C {lab}H _ {f} _ _ _ {lab}T']
  if not hh:chunk.append('  exact empty')
  else:chunk.append('  exact '+'('.join('cons ('+name(h)+'C C) ' for h in hh)+'empty'+')'*(len(hh)-1))
  reports.append({'id':i,'nodes':int(remainder[i]),'holes':len(hh),'depth_bound':f})
 chunk+=['theorem initial {P : Finset Nat} {m : Nat} (C : Ctx P m) : St P [23,137,547] [3] 3 → False := s0C C','end W99.HighParts'];s='\n'.join(chunk)+'\n';stem=f'HighParts{a.cap}';(B/(stem+'.lean')).write_text(s);q=dict(cap=a.cap,blocks=len(blocks),min=min(remainder[i] for i in blocks),max=max(remainder[i] for i in blocks),total=sum(remainder[i] for i in blocks),max_holes=max(len(holes[i]) for i in blocks),bytes=len(s.encode()),sha256=hashlib.sha256(s.encode()).hexdigest(),checked=False);assert q['total']==n and q['max']<=a.cap;(B/(stem+'.json')).write_text(json.dumps({'summary':q,'blocks':reports},indent=2)+'\n');print(json.dumps(q))
if __name__=='__main__':main()

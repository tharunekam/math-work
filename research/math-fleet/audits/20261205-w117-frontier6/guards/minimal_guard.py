import collections,hashlib,itertools,json,sys,time
from pathlib import Path
R=Path(__file__).resolve().parents[1];sys.path.insert(0,str(R/'input'))
from residual_rup import read_inputs,OriginalFormula,replay
rows,_,_=read_inputs(R/'input/inputs');oracle=OriginalFormula(rows)
result=[]
for source in json.loads((R/'extraction/generalized-original-guards.json').read_bytes()):
 full=source['original'];known=source['reduced'];goal=set(full);tries=0
 def close(guard):
  global tries
  tries+=1
  c,a,_=oracle.propagate(guard,[])
  assert c is None
  return set(a)
 anchors=[v for v in full if v not in close([x for x in full if x!=v])]
 forced=close(anchors);additional=[v for v in full if v not in forced]
 print('mandatory',source['case'],len(anchors),'optional',len(additional),'upper',len(known),flush=True)
 t=time.monotonic(); levels={}
 for k in range(len(known)-len(anchors)+1):
  hits=[];count=0
  for combo in itertools.combinations(additional,k):
   count+=1
   if goal<=close(anchors+list(combo)):hits.append(list(combo))
  levels[k]=count
  if hits:
   guard=[v for v in full if v in anchors+hits[0]]
   rules={}
   for x in full:
    if x in guard:continue
    cube=guard+[-x];proof,_=oracle.proof(cube,0,1);assert proof
    replay(rows,cube,proof);rules[x]=proof[0][1]
   result.append(dict(case=source['case'],original=full,mandatory_under_unit_closure=anchors,already_forced_by_mandatory=[x for x in full if x in forced],remaining_candidates=additional,levels_exhausted=levels,minimum_cardinality=len(guard),number_of_minimum_generators=len(hits),first_reduced_guard=guard,minimum_choices_beyond_mandatory=hits,rup_implications=rules,queries=tries,seconds=round(time.monotonic()-t,5),qualification='Minimal only for regeneration of this full guard by pure unit propagation over subsets of its original signed assumptions.'))
   print('minimum',source['case'],len(guard),'count',len(hits),'queries',tries,flush=True);break
out=R/'extraction/minimal-guard-receipt.json';out.write_text(json.dumps(result,indent=2)+'\n')

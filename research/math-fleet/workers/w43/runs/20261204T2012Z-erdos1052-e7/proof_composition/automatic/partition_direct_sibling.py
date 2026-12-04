"""Generate bounded direct-traversal proofs for the real prime-19 sibling."""
from pathlib import Path
import hashlib
import json
import sys
here=Path(__file__).resolve().parent
generator=here.parents[1]/'generator'
sys.path.insert(0,str(generator))
from durable_sharp_v8_noslot import Model
from quantized_cutoff_exact import round_cutoff
model=Model('high',(generator/'SevenArith.snapshot.lean').read_text(),2**21,7,16,8,True,True,
            mersenne_odd_tail=True,reserved_none=True)
nodes=[]
def visit(X,N):
    params=model.params(X)
    S,Z,O,_=params
    known={p for p in X if p>=N}
    def candidates(a,b):
        return sorted({p for p in model.range_candidates(X,O,S,a,b) if not model.skip(p,known,S,Z)})
    low=max(5,N)
    U=low
    if not model.sharp(X,params,low,16*low):
        high=low
        while not model.rough(params,high):high*=2
        high=round_cutoff(N,high,8)
        trials=[y for p in candidates(low,high) for y in [p,p+1]]+[high]
        U=next(u for u in trials if model.sharp(X,params,u,16*u))
    assert len(nodes)<400 and len(X)<54
    i=len(nodes)
    row={'X':X,'N':N,'U':U,'kids':[]}
    nodes.append(row)
    row['kids']=[visit([p]+X,p+1) for p in candidates(N,U)]
    return i
visit([19,11,7,5,23,137,547],20)
# Split greedily in preorder, with a separate theorem for every recursive cut.
parts={}
def allocate(root):
    inside=[]
    holes=[]
    def fill(i):
        if len(inside)>=5:
            holes.append(i)
            return
        inside.append(i)
        for child in nodes[i]['kids']:fill(child)
    fill(root)
    for h in holes:allocate(h)
    parts[root]=(inside,holes)
allocate(0)
def literal(X):return '['+','.join(map(str,X))+']'
def state(i):return literal(nodes[i]['X'])+' '+str(nodes[i]['N'])
def pair(i):return '('+literal(nodes[i]['X'])+', '+str(nodes[i]['N'])+')'
out=['import DirectGraft','','set_option autoImplicit false','set_option maxRecDepth 4096',
     'set_option maxHeartbeats 3000000','','namespace SevenHigh.AutomaticCutoff.PartitionedSibling',
     'open SevenHigh.AutomaticCutoff.Direct','local abbrev selector := boundarySelector 16','']
full_fuel={}
for root,(inside,holes) in parts.items():
    relative=lambda i:len(nodes[i]['X'])-len(nodes[root]['X'])
    fuel=1+max(relative(i) for i in inside+holes)
    name='s'+str(root)
    if not holes:
        full_fuel[root]=fuel
        out+=['theorem '+name+' : check selector [] '+str(fuel)+' '+state(root)+' = true := by decide +kernel','']
        continue
    extra=max(full_fuel[h] for h in holes)
    full_fuel[root]=fuel+extra
    label='holes'+str(root)
    out+=['private def '+label+' : List (List Nat × Nat) := ['+', '.join(map(pair,holes))+']',
          'private theorem local'+str(root)+' : check selector '+label+' '+str(fuel)+' '+state(root)+' = true := by decide +kernel',
          'theorem '+name+' : check selector [] '+str(fuel+extra)+' '+state(root)+' = true := by',
          '  apply graft (extra := '+str(extra)+') (h := local'+str(root)+')','  intro h hh',
          '  simp only ['+label+', List.mem_cons, List.not_mem_nil, or_false] at hh',
          '  rcases hh with '+' | '.join('rfl' for _ in holes)]
    for h in holes:
        term='s'+str(h) if full_fuel[h]==extra else 'more_fuel '+str(extra-full_fuel[h])+' s'+str(h)
        out.append('  · exact '+term)
    out.append('')
out+=['theorem strong_checked : SevenHighStrong.sharpCheck [] '+str(full_fuel[0])+' '+state(0),
      '    (cert selector [] '+str(full_fuel[0])+' '+state(0)+') = true := checked _ _ _ _ _ s0',
      'end SevenHigh.AutomaticCutoff.PartitionedSibling','#print axioms SevenHigh.AutomaticCutoff.PartitionedSibling.s0',
      '#print axioms SevenHigh.AutomaticCutoff.PartitionedSibling.strong_checked','']
src=here/'PartitionedSibling.lean'
src.write_text('\n'.join(out))
report={'nodes':len(nodes),'chunks':len(parts),'largest':max(len(p[0]) for p in parts.values()),
        'height':max(len(n['X'])-len(nodes[0]['X'])+1 for n in nodes),'rootFuel':full_fuel[0],
        'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_bytes':src.stat().st_size}
(here/'partitioned_plan.json').write_text(json.dumps(report,indent=2)+'\n')
print(report)

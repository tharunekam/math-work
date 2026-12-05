"""Independently audit every pinned blocker, then write ordinary Lean page and aggregate theorems."""
import json,sys
from pathlib import Path
packets=json.loads(Path(sys.argv[1]).read_text())
assert len(packets)==658 and len({tuple(sorted([x,*b])) for x,b in packets})==658
edges=[{a+t*d for t in range(17)} for d in range(1,18) for a in range(278-16*d)]
assert len(edges)==2278
for x,b in packets:
    B=set(b);assert x not in B and len(B)==5 and min(B)>=0 and max(B)<278
    through=[row-{x} for row in edges if x in row]
    assert all(B&row for row in through) and all(any((B-{z}).isdisjoint(row) for row in through) for z in B)
    points=B|{x};assert not any(a!=m and 2*m-a in points for a in points for m in points)
out=['import SmallPrivateBlockers','namespace Green17Private.SmallCuts','set_option maxHeartbeats 0','set_option maxRecDepth 100000']
groups=[]
for j,i in enumerate(range(0,len(packets),32)):
    name='page'+str(j);group=packets[i:i+32]
    elements=[f'({x},[{",".join(map(str,b))}])' for x,b in group]
    out += ['def '+name+' : List (Nat × List Nat) := ['+',\n'.join(elements)+']',
      'theorem '+name+'_valid : '+name+'.all (fun c => blocksPrivate c.1 c.2)=true := by decide',
      'theorem '+name+'_length : '+name+'.length='+str(len(group))+' := by decide']
    groups.append((name,len(group)))
cnt=0
while len(groups)>1:
    nextGroups=[]
    for i in range(0,len(groups),2):
        if i+1==len(groups):nextGroups.append(groups[i]);continue
        (a,alen),(b,blen)=groups[i:i+2];name='combined'+str(cnt);cnt+=1
        out+=['def '+name+' := '+a+' ++ '+b,
            'theorem '+name+'_valid : '+name+'.all (fun c => blocksPrivate c.1 c.2)=true := by',
            '  change ('+a+' ++ '+b+').all _ = true',
            '  rw [List.all_append,'+a+'_valid,'+b+'_valid]',
            'theorem '+name+'_length : '+name+'.length='+str(alen+blen)+' := by',
            '  change ('+a+' ++ '+b+').length = _',
            '  rw [List.length_append,'+a+'_length,'+b+'_length]']
        nextGroups.append((name,alen+blen))
    groups=nextGroups
final=groups[0][0]
out+=['def smallBlockers := '+final,
      'theorem count_658 : smallBlockers.length=658 := '+final+'_length',
      'theorem all_658 : ∀ c∈smallBlockers, ∀ r : Nat → Bool, PrivateRow r c.1 → (∀ y∈c.2, r y=true) → False :=',
      '  blocks_page smallBlockers '+final+'_valid',
      '#print axioms all_658','#print axioms count_658','end Green17Private.SmallCuts']
Path(sys.argv[2]).write_text('\n'.join(out)+'\n')

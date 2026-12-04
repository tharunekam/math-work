"""Assemble the unconditional degree-20 proof with at most 64 named guards in each of four modules."""
from pathlib import Path
import re,json,sys,hashlib
import dependencies as dep,packclosed as pc
P=dep.p
def prepare(number):
    dst=dep.lp/str(number);dst.mkdir(exist_ok=True)
    dep.usual()
    dep.project([P/'TwentySubfieldReplay.lean',P/'TwentyDirectExact.lean'])
    rows=list(map(json.loads,(P/'log-annotated.jsonl').read_text().splitlines()))
    size=112; groups=[]; proof=[]
    for i,a in enumerate(range(0,len(rows),size)):
        n=f'twentyFullLogBlock{i:02d}';h=f'twenty_full_log_block_{i:02d}';groups.append(n);proof.append(h)
        data=',\n   '.join('('+str(d)+','+str(b)+',['+','.join('('+','.join(map(str,pt))+')' for pt in ps)+'])' for d,b,ps in rows[a:a+size])
        dep.library[n]=dict(body=f'def {n} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=\n  ['+data+']',scope='',path=P/'twenty-full-replay.lean')
        dep.library[h]=dict(body=f'set_option maxRecDepth 12000 in\nset_option maxHeartbeats 7000000 in\ntheorem {h} : {n}.all twentyLogRowCheck=true := by decide +kernel',scope='',path=P/'twenty-full-replay.lean')
    x=dep.library['twentyLogGroups'];x['body']=x['body'].split(':=')[0]+':=\n  ['+',\n   '.join(groups)+']'
    x=dep.library['twenty_log_group_verified'];s=x['body'];start=s.index('  rcases hg with ');s=s[:start]+'  rcases hg with '+'|'.join('rfl' for _ in groups)+'\n'+'\n'.join('  · exact '+h for h in proof);x['body']=s
    for n in ('twentyLogIndexCheck','twenty_first_1288_excluded'):
        x=dep.library[n];x['body']=x['body'].replace('i/64','i/112').replace('i%64','i%112')
    num=dep.closure(['dimension_twenty_exact_direct'])
    assert len(num)<=256
    # Interleave dependencies beneficially: numerical replay can start in the
    # second module and is distributed among the remaining compilation steps.
    def deps(goals):return dep.closure(goals)
    def add(xs):
        for n in xs:
            if n in num and n not in order:order.append(n)
    order=[]
    for k in range(4):
        add(deps(proof[k*3:k*3+3]))
        limit=min((k+1)*63,len(num))
        assert len(order)<=limit,(k,len(order),limit)
        while len(order)<limit:
            n=next(n for n in num if n not in order and n not in proof and n not in groups
                   and all(j in order for j in deps([n]) if j!=n))
            order.append(n)
    assert len(order)==len(set(order))==len(num)
    for k,n in enumerate(order):
        for x in deps([n]):
            assert x in order[:k+1],(n,x)
    groupsizes=[63,63,63,len(order)-189] if len(order)>189 else [len(order)//4]*3+[len(order)-3*(len(order)//4)]
    assert max(groupsizes)<=64
    mnames=['TwentyCensusField','TwentyCensusProjection','TwentyCensusFamilies','TwentyCensusExact'];mat=[]
    pos=0
    for i,k in enumerate(groupsizes):
        nums=order[pos:pos+k];mat.append(pc.descriptor(mnames[i],nums,mnames[:i],dst));pos+=k
        print(mnames[i],'verified-row groups',[n for n in nums if n.startswith('twenty_full_log_block')])
    pc.pin(mat,dst,number)
    (dst/'dependency-graph.json').write_text(json.dumps({k:dict(source=str(dep.library[k]['path']),scope=dep.library[k]['scope']) for k in order},ensure_ascii=False,indent=2)+'\n')
if __name__=='__main__':prepare(sys.argv[1] if len(sys.argv)>1 else '123')

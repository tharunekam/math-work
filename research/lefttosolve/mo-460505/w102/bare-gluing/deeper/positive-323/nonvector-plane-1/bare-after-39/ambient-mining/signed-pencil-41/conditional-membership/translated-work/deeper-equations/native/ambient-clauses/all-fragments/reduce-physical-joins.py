"""Extract an inclusion-minimal signed-clause witness from a physical trace."""
from array import array
from collections import defaultdict,deque
from hashlib import sha256
from pathlib import Path
import argparse,itertools,json,sys
N=2187
def add(a,b):
    return sum(((a//3**i+b//3**i)%3)*3**i for i in range(7))
def ax(x,y):
    d=add(x,add(y,y))
    return min(d,add(d,d))
def family(d,t):
    return min(d,ax(0,add(d,t)),ax(d,t)),t
def main():
    ap=argparse.ArgumentParser();ap.add_argument('work',type=Path);ap.add_argument('source',type=Path);ap.add_argument('out',type=Path);a=ap.parse_args()
    source=json.loads(a.source.read_text());rows=source['steps']
    raw=(a.work/'export.groups').read_bytes();flags=(a.work/'physical-6118.bin').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    keys=array('I');keys.frombytes(raw)
    if sys.byteorder!='little':keys.byteswap()
    graph=defaultdict(list);classes=set()
    for j,(f,x,y,z,d,t) in enumerate(rows):
        assert len({x,y,z})==3 and flags[f*N+x]==1 and ax(x,y)==d and add(x,add(y,z))==t
        assert {family(k,t) for k in [ax(x,y),ax(y,z),ax(x,z)]}=={family(d,t)}
        u,v=keys[f*N+y],keys[f*N+z];classes.update([u,v]);graph[u].append((v,j));graph[v].append((u,j))
    marks={}
    for idx,(c,v) in enumerate(zip(keys,flags)):
        if c in classes and v:
            if c in marks:assert marks[c][0]==v
            else:marks[c]=(v,idx//N,idx%N)
    starts=sorted(c for c in marks if marks[c][0]==1);seen={q:None for q in starts};todo=deque(starts);target=None
    while todo:
        cur=todo.popleft()
        if cur in marks and marks[cur][0]==2:
            target=cur;break
        for z,k in graph[cur]:
            if z not in seen:
                seen[z]=(cur,k);todo.append(z)
    if target is None:raise ValueError('no marked contradiction')
    reverse=[target];joins=[]
    while seen[reverse[-1]] is not None:
        prev,j=seen[reverse[-1]];joins.append(j);reverse.append(prev)
    path=reverse[::-1];steps=[rows[j] for j in joins[::-1]]
    assert len(set(path))==len(path)
    for j,cl in enumerate(path):
        assert (cl not in marks if 0<j<len(path)-1 else marks[cl][0]==(1 if j==0 else 2))
    families=sorted(set(family(*r[-2:]) for r in steps))
    used=sum(([d*N+t] for d,t in families),[])
    output={'specimen':323,'status':'forbidden-conjunction-of-signed-families','source_classes_sha256':sha256(raw).hexdigest(),'source_flags_sha256':sha256(flags).hexdigest(),'canonical_families':families,'canonical_family_ids':used,'steps':steps,'class_path':path,'inside_witness':marks[path[0]][1:],'outside_witness':marks[path[-1]][1:],'deletion_test':'the complete simple path is the only edge subset linking a positive class to an exterior class'}
    if 'native_rows' in source:output['native_rows']=source['native_rows']
    a.out.write_text(json.dumps(output,separators=(',',':'))+'\n')
    print('verified original-endpoint path',len(steps),families,path)
if __name__=='__main__':main()

"""Fix one row and two columns of a semi-magic cube square, complete both remaining entries exactly."""
import argparse,json,sys,hashlib
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations,product
from pathlib import Path
from sympy.external.gmpy import iroot
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_cube_witness import verify
def cube_root(n):
    if n<=0:return None
    a,ok=iroot(n.numerator,3)
    if not ok:return None
    b,ok=iroot(n.denominator,3)
    return F(int(a),int(b)) if ok else None
def solve(D,lines):
    index={};values=[];cubes=[];edges=[];adj=[]
    def intern(v):
        if v not in index:
            index[v]=len(values);values.append(v);cubes.append(v**3);adj.append([])
        return index[v]
    for row in lines:
        ids=tuple(intern(v) for v in row)
        assert len(set(ids))==3 and sum(cubes[i] for i in ids)==D
        edges.append(ids)
    assert len(set(tuple(sorted(x)) for x in edges))==len(edges)
    for a,b,c in edges:
        for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:adj[i].append((j,k))
    cores=viable=side=0;full=[];examples=[]
    cache={}
    def root(x):
        if x not in cache:cache[x]=cube_root(x)
        return cache[x]
    for row in edges:
        for i,j in combinations(range(3),2):
            a,b=row[i],row[j];c=row[3-i-j]
            for (u,v),(w,z) in product(adj[a],adj[b]):
                if len({a,b,c,u,v,w,z})!=7:continue
                cores+=1
                for e,h in ((w,z),(z,w)):
                    f3=D-cubes[u]-cubes[e];k3=D-cubes[v]-cubes[h]
                    if min(f3,k3)<=0:continue
                    known={cubes[x] for x in (a,b,c,u,v,e,h)}
                    if f3 in known or k3 in known or f3==k3:continue
                    viable+=1; f=root(f3);k=root(k3)
                    if f is not None or k is not None:
                        side+=1
                        if len(examples)<3:examples.append({'seven':[str(values[x]) for x in (a,b,c,u,v,e,h)],'two_radicands':[str(f3),str(k3)],'two_roots':[str(f) if f else None,str(k) if k else None]})
                    if f is not None and k is not None:
                        ar=[[values[a],values[b],values[c]],[values[u],values[e],f],[values[v],values[h],k]]
                        inp={'kind':'semimagic_roots','roots':[[str(n) for n in l] for l in ar]}
                        result=verify(inp);full.append({'input':inp,'checked':result})
    return {'line_total':D,'distinct_sorted_triples':len(edges),'root_vertices':len(values),'vertices_on_multiple_lines':sum(len(l)>=2 for l in adj),'max_vertex_degree':max(map(len,adj),default=0),'seven_distinct_cores':cores,'positive_distinct_orientations':viable,'eight_entry_orientations':side,'eight_entry_examples':examples,'complete_witnesses':full}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('catalog',type=Path);ap.add_argument('out',type=Path);args=ap.parse_args()
    rows=defaultdict(list)
    for line in args.catalog.open():
        d,a,b,c,q=map(int,line.split());rows[d].append(tuple(F(v,q) for v in (a,b,c)))
    out={str(d):solve(d,ls) for d,ls in sorted(rows.items())}
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:(v['distinct_sorted_triples'],v['seven_distinct_cores'],v['eight_entry_orientations'],len(v['complete_witnesses'])) for k,v in out.items()}))

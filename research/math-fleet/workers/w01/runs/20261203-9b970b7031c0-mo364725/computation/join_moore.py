"""Exact signed dual-graph search for cone extensions of the join RP2 * M(Z/3,1).

Projected boundary coordinates indexed by (d-1)-faces avoiding vertex v form
an integral basis in the full d-cycle boundary lattice (the cone with apex v
has the standard unit-vector boundaries). A unit minor for existing facets in
these coordinates gives a spanning completion by the remaining cone facets.
"""
from collections import defaultdict,deque
from itertools import combinations
from pathlib import Path
import hashlib,json,random


def rp2():
    return [tuple(map(int, x)) for x in '012 013 024 035 045 125 134 145 234 235'.split()]


def moore(p,offset=0):
    triangles=[]
    for i in range(3*p):
        j=(i+1)%(3*p); b=offset+i%3; c=offset+j%3
        u=offset+3+i; w=offset+3+j; v=offset+3+3*p
        triangles.extend([tuple(sorted(s)) for s in [(u,w,c),(u,b,c),(v,u,w)]])
    return triangles


def signed_rows(facets):
    rows=defaultdict(list)
    for i,t in enumerate(facets):
        for k in range(len(t)):
            rows[t[:k]+t[k+1:]].append((i,(-1)**k))
    return rows


def candidate(facets,apex,rng):
    rows=signed_rows(facets);fixed=[(t[:t.index(apex)]+t[t.index(apex)+1:],i) for i,t in enumerate(facets) if apex in t]
    fixed_facets={i for _,i in fixed};fixed_rows={s for s,_ in fixed}
    active=[i for i in range(len(facets)) if i not in fixed_facets];edges=[];others=[]
    for s,row in rows.items():
        if apex in s or s in fixed_rows:continue
        assert all(i not in fixed_facets for i,_ in row)
        if len(row)==2: edges.append((s,row))
        else:others.append((s,row))
    rng.shuffle(edges);u={i:i for i in active};adj=defaultdict(list);chosen=[]
    def find(i):
        while i!=u[i]:
            u[i]=u[u[i]];i=u[i]
        return i
    for s,((i,a),(j,b)) in edges:
        fi,fj=find(i),find(j)
        if fi!=fj:
            u[fi]=fj;adj[i].append((j,-a*b));adj[j].append((i,-a*b));chosen.append(s)
    if len(chosen)!=len(active)-1:return None
    signs={active[0]:1};q=deque([active[0]])
    while q:
        i=q.popleft()
        for j,sg in adj[i]:
            if j not in signs:signs[j]=sg*signs[i];q.append(j)
    for s,row in others:
        val=sum(signs[i]*a for i,a in row)
        if abs(val)==1:return {'apex':apex,'fixed':[list(t) for t,_ in fixed],'signed_tree_rows':[list(t) for t in chosen],'last_row':list(s),'last_row_value':val,'active_facets':len(active),'eligible_branch_rows':len(others),'method':'every signed tree incidence maximal cofactor is ±1; the final row pairs to ±1 with its primitive sign vector'}
    return None


def verify(facets,c):
    apex=c['apex'];rr=signed_rows(facets);fixed=[tuple(x) for x in c['fixed']];tree=[tuple(x) for x in c['signed_tree_rows']];last=tuple(c['last_row']);allrows=fixed+tree+[last];assert len(allrows)==len(set(allrows))==len(facets);assert all(apex not in x for x in allrows)
    # Full integer Gaussian determinant via the exhibited leaf pivots would be
    # equivalent. Check connected signed tree and the final signed scalar.
    topfixed=[i for i,s in enumerate(facets) if apex in s];assert {tuple(x for x in facets[i] if x!=apex) for i in topfixed}==set(fixed)
    active=set(range(len(facets)))-set(topfixed);adj=defaultdict(list)
    for s in tree:
        (i,a),(j,b)=rr[s];assert i in active and j in active;adj[i].append((j,-a*b));adj[j].append((i,-a*b))
    signs={min(active):1};q=deque(signs)
    while q:
        i=q.popleft()
        for j,a in adj[i]:
            if j not in signs:signs[j]=a*signs[i];q.append(j)
    assert set(signs)==active and len(tree)==len(active)-1
    assert abs(sum(signs[i]*a for i,a in rr[last]))==1

if __name__=='__main__':
    A=rp2();B=moore(3,6);T=sorted(x+y for x in A for y in B);rng=random.Random(364725);out=Path(__file__).parent/'join-extension-certificate.json'
    for k in range(25):
        for apex in range(19):
            c=candidate(T,apex,rng)
            if c:
                verify(T,c);c.update({'join_facets':len(T),'vertices':19,'trial':k,'rp2':A,'moore3':B});out.write_text(json.dumps(c,indent=2)+'\n');print('UNIT MINOR',len(T),'apex',apex,'fixed',len(c['fixed']),'tree edges',len(c['signed_tree_rows']),'final',c['last_row_value'],'trial',k,'sha256',hashlib.sha256(out.read_bytes()).hexdigest());quit()
    print('No certificate found in 25 signed-tree rounds. No negative inference.')

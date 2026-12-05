from tetrahedra import find, pack, certificate
from itertools import combinations
from pathlib import Path
from collections import defaultdict, Counter
import random,sys,json

def make_gadgets(ws):
 adj=defaultdict(set)
 for b in ws:
    for j in (1,2,3):
        p=(b[0],b[j]);q=tuple(x for x in b if x not in p)
        adj[p].add(q);adj[q].add(p)
 gadgets=[]
 for p,v in adj.items():
    for q in v:
        if p>=q:continue
        for t in v&adj[q]:
            if q>=t:continue
            nodes=(p,q,t);gadgets.append(nodes)
            for u in v&adj[q]&adj[t]:
                if t>=u:continue
                gad=nodes+(u,);gadgets.append(gad)
                for w in v&adj[q]&adj[t]&adj[u]:
                    if u<w:gadgets.append(gad+(w,))
 return gadgets

def choose(g,n):
 r=random.Random(247);mask=[sum(1<<v for p in e for v in p) for e in g];full=(1<<n)-1;best=[];score=-1
 for t in range(4000):
    b=best.copy()
    if t%13 and b:
        b=r.sample(b,r.randrange(0,len(b)))
    else:b=[]
    board=full
    for i in b:board^=mask[i]
    order=list(range(len(g)));r.shuffle(order)
    order.sort(key=lambda i:-(len(g[i])+r.random()*1.7))
    for i in order:
        if board&mask[i]==mask[i]:board^=mask[i];b.append(i)
    # Marginal lower bound over plain disjoint edges, in units of quarters.
    sc=sum(2*len(g[i])-4 for i in b)
    if sc>score:best=b.copy();score=sc
 return [g[i] for i in best]

def run(n):
 root=Path('../model'+n+'/model');blocks,_,third,block,ws,total=find(root)
 gs=make_gadgets(ws);print(n,'clique_counts',dict(Counter(map(len,gs))),flush=True)
 chosen=choose(gs,len(blocks));used=set(x for g in chosen for p in g for x in p)
 avail=sorted(set(range(len(blocks)))-used);rev={x:i for i,x in enumerate(avail)}
 left=[tuple(rev[x] for x in e) for e in ws if not(set(e)&used)]
 matches=pack(left,len(avail),450,1817) if len(avail)>=4 and left else []
 singles=[tuple(avail[x] for x in m) for m in matches]
 proofs=[]
 for g in chosen:
    edges=[tuple(sorted(p+q)) for p,q in combinations(g,2)]
    proofs.append({'pairs':g,'lower_bound':len(g)-1,'witnesses':[certificate(ws[e],blocks,third,block) for e in edges]})
 proofs.extend({'pairs':[e[:2],e[2:]],'lower_bound':1,'witnesses':[certificate(ws[e],blocks,third,block)]} for e in singles)
 out={'model':n,'clique_counts':dict(Counter(map(len,gs))),'rooted_planes':len(blocks),'required_changed_root_planes':sum(p['lower_bound'] for p in proofs),'packages':proofs}
 print(n,out['required_changed_root_planes'],len(chosen),len(matches),flush=True)
 Path(n+'-packages.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':
 for n in sys.argv[1:]:run(n)

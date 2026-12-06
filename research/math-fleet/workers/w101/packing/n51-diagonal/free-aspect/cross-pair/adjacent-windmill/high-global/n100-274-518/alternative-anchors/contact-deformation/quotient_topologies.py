"""Quotient physical source boards by certified isomorphism of four named contacts per tile."""
from collections import Counter
import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent
def read(p): return json.loads((root/p).read_bytes())
def sides(p,s,transpose=False):
    lines={}
    for j,(_,x,y,w,h) in enumerate(p):
        if transpose: x,y,w,h=y,x,h,w
        lines.setdefault(y,[]).append((x,-(x+w),j,0))
        lines.setdefault(y+h,[]).append((x,-(x+w),j,1))
    ends=[[-1,-1] for _ in p]
    nodes=[]
    for y,intervals in sorted(lines.items()):
        hi=-1
        for x,neg,j,t in sorted(intervals):
            u=-neg
            if x>hi:
                no=len(nodes);hi=u;nodes.append([y,x,u])
            else:
                hi=max(hi,u);nodes[no][2]=hi
            ends[j][t]=no
    lo=nodes.index([0,0,s]);hi=nodes.index([s,0,s])
    return ends,len(nodes),lo,hi

def signature(p,s):
    he,nh,hb,ht=sides(p,s)
    ve,nv,vl,vr=sides(p,s,True)
    n=len(p);v0=n+nh
    # Every edge has a named role. Finite refinement only chooses a reproducible
    # numbering. We compare full endpoint lists after refinement, so even equal
    # colors of different diagrams never assert an isomorphism by themselves.
    edges=[[] for _ in range(n+nh+nv)]
    colors=[0]*n+[1]*nh+[2]*nv
    for pos,col in [(n+hb,3),(n+ht,4),(v0+vl,5),(v0+vr,6)]:colors[pos]=col
    for i in range(n):
        for tag,j in enumerate([n+he[i][0],n+he[i][1],v0+ve[i][0],v0+ve[i][1]]):
            edges[i].append((tag,j));edges[j].append((4+tag,i))
    total=len(set(colors))
    while True:
        data=[(co,tuple(sorted((tag,colors[j]) for tag,j in arc))) for co,arc in zip(colors,edges)]
        new={v:i for i,v in enumerate(sorted(set(data)))}
        colors=[new[v] for v in data]
        if len(new)==total:break
        total=len(new)
    # Ties use the source indices. They may miss identifications, but identical
    # numbered endpoint lists always supply an explicit graph isomorphism.
    tile=sorted(range(n),key=lambda i:(colors[i],i))
    horder=sorted(range(nh),key=lambda i:(colors[n+i],i))
    vorder=sorted(range(nv),key=lambda i:(colors[v0+i],i))
    hr={v:i for i,v in enumerate(horder)}
    vrank={v:i for i,v in enumerate(vorder)}
    endpoint=[(hr[he[i][0]],hr[he[i][1]],vrank[ve[i][0]],vrank[ve[i][1]]) for i in tile]
    return (n,hr[hb],hr[ht],vrank[vl],vrank[vr],tuple(endpoint))

def inputs():
    for path,blob,loc,s,p in read('high-square-physical.json'):yield [path,blob,loc,s,p]
    for fn in ['sources.json','siss-sources.json']:
        for path,blob in read(fn):
            data=read(blob+'.json')
            for i,b in enumerate(data if isinstance(data,list) else data['boards']):
                if isinstance(b,list):s,p=b[1],b[2]
                else:s,p=b['side'],b['tiles']
                yield [path,blob,i,s,p]

seen={};records=[];references=[];counts=Counter();individual=0
for path,blob,loc,s,p in inputs():
    key=signature(p,s);j=seen.get(key)
    if j is None:
        j=len(records);seen[key]=j
        records.append([path,blob,loc,s,p]);counts[len(p)]+=1
    references.append([blob,loc,j]);individual+=1
for f,d in [('topology-representatives.json',records),('topology-references.json',references)]:
    target=root/f
    target.write_text(json.dumps(d,separators=(',',':'))+'\n')
    print(f,target.stat().st_size,hashlib.sha256(target.read_bytes()).hexdigest(),flush=True)
print('total',individual,'distinct',len(seen),'orders',dict(sorted(counts.items())),flush=True)

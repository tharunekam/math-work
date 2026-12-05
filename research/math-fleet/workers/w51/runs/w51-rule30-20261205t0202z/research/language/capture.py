"""Find a closed word that carries every possible initial strip into its safe component."""

from collections import deque
from search_graph import graph, mask, tables, accessible, components, shortest


def bounded(edges, cap0, cap1):
    return {(x,c,r):{b:(y,b,r+1 if c==b else 1) for b,y in val.items()
                        if b!=c or r<(cap0,cap1)[b]}
            for x,val in edges.items() for c in (0,1) for r in range(1,(cap0,cap1)[c]+1)}


def capture(anchor, component, img, full, limit=100000):
    start = anchor, full
    parent = {start: None}
    queue = deque([start])
    while queue and len(parent)<limit:
        k=queue.popleft()
        v,s=k
        if v==anchor and not s & ~v[0]:
            word=''
            while parent[k] is not None:
                k,b=parent[k]
                word=str(b)+word
            return word,len(parent)
        for bit,y in component[v].items():
            nxt=y,img(s,bit)
            if nxt not in parent:
                queue.append(nxt)
                parent[nxt]=k,bit
    return None,len(parent)


if __name__=='__main__':
    img,full,odd=graph(6)
    base=mask(tables()[-1][0][0])
    edges=accessible(base,img,odd)
    for caps in [(6,2),(6,6),(7,2),(7,3),(3,7),(2,7),(7,7),(5,8)]:
        ed=bounded(edges,*caps)
        for c in sorted(components(ed),key=len,reverse=True):
            if len(c)<2:break
            inside={x:{b:y for b,y in ed[x].items() if y in c} for x in c}
            choices=[x for x,ch in inside.items() if len(ch)==2]
            if not choices:continue
            for x in sorted(choices)[:1]:
                w,n=capture(x,inside,img,full)
                loops=[str(b)+shortest(inside,[y],x) for b,y in inside[x].items()]
                print(caps,len(c),x,w,n,loops,flush=True)

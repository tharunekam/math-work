"""Find equally long safe return words that each capture the full six-cell strip."""

from collections import defaultdict
from capture import bounded
from search_graph import graph, mask, tables, accessible, components


def earliest_pairs(caps,limit=75):
    img,full,odd=graph(6)
    base=mask(tables()[-1][0][0])
    ed=bounded(accessible(base,img,odd),*caps)
    candidates=[]
    for comp in components(ed):
        if len(comp)<2:continue
        local={x:{b:y for b,y in ed[x].items() if y in comp} for x in comp}
        if all(len(ch)<2 for ch in local.values()):continue
        for anchor in sorted(comp):
            now={(anchor,full):['']}
            for length in range(1,limit+1):
                nxt=defaultdict(list)
                for (x,s),prefixes in now.items():
                    for bit,y in local[x].items():
                        val=nxt[(y,img(s,bit))]
                        val.extend(w+str(bit) for w in prefixes[:2-len(val)])
                good=[p for ((y,s),paths) in nxt.items() if y==anchor and not s & ~anchor[0] for p in paths]
                if len(good)>=2:
                    candidates.append((length,tuple(sorted(good)[:2]),anchor));break
                now=nxt
    return sorted(candidates)


if __name__=='__main__':
    for bounds in ((6,3),(6,4),(6,5),(6,6),(7,2),(2,7)):
        print(bounds,earliest_pairs(bounds)[:1],flush=True)

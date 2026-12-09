from odd_relations import relations
from collections import Counter
import sys
Q=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
M=[(-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16)]
# Cut the double role of low 4; its output is an entry and its input is an exit.
def fixed(s):
    return [(a+s if a>=0 else ('s',-a),b+s if b>=0 else ('e',-b)) for a,b in M]
def fronts(C):
    slots=[{u for e in Q for u in range(C-e[k]-8,-1,-8)} for k in [0,1]]
    nxt={C+8*j-a:C+8*j-b for j in range(80) for a,b in Q}
    up=[C+192,C+184,C+190,C+182];down=[C+191,C+183,C+175]
    stop=set(down)|slots[0];front={}
    for x in [*slots[1],*up]:
        y=x
        while y not in stop:y=nxt[y]
        st=('s',up.index(x)+10) if x in up else x
        en=('e',down.index(y)+10) if y in down else y
        if st!=en:front[st]=en
    return slots,front
def valid(graph,desired):
    for a in graph:
        p=a;vis=set()
        while p in graph:
            if p in vis:return False
            vis.add(p);p=graph[p]
        if isinstance(a,tuple) and isinstance(p,tuple) and p!=desired[a]:return False
    return True
def run(lim):
    ds=[(f,R,max(map(abs,R))) for f,R in relations(lim+9)]
    print('max_C',lim,'positive_relations',len(ds),flush=True)
    # s2 is the low2 entry; t0 is the sink, here represented by a free high outslot.
    desired={('s',2):None,('s',4):('e',1),('s',10):('e',10),('s',11):('e',11),('s',12):('e',4),('s',13):('e',12)}
    total=Counter()
    for C in range(26,lim+1):
        stats=Counter();slots,front=fronts(C);roof=max(set.union(*slots));groups=[]
        for S in range(1,2*roof,2):
            for flux,rel,maxd in ds:
                if maxd>min(S,2*roof-S):continue
                # Positive F requires orientation chosen using parity at this midpoint.
                orient=1 if (S-1)//2%2==C%2 else -1
                es=[((S-orient*d)//2,(S+orient*d)//2) for d in rel]
                if all(a in slots[0] and b in slots[1] for a,b in es):groups.append((S,es))
        survived=[]
        for s in range(roof-20+1):
            motif=fixed(s)
            if not all((not isinstance(a,int) or a in slots[0]) and (not isinstance(b,int) or b in slots[1]) for a,b in motif):continue
            stats['slot']+=1
            if s%2!=C%2:continue
            stats['parity']+=1
            graph=front|dict(motif)
            if not valid(graph,desired):continue
            stats['wirable']+=1
            inc={b for a,b in motif}
            for S,es in groups:
                if not any(a in graph or b in inc for a,b in es) and valid(graph|dict(es),desired):
                    survived.append(s);break
        stats['survived']=len(survived)
        print(C,dict(stats),survived,flush=True)
        total.update(stats)
    print('total',dict(total),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))

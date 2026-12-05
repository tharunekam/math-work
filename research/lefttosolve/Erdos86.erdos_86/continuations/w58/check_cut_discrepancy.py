from itertools import combinations

def verify(n):
    verts = tuple(range(1 << n))
    edges = [(x, x ^ (1 << i), i) for x in verts for i in range(n) if x & (1 << i) == 0]
    E = len(edges)
    edge_id = { (min(x,y),max(x,y)): k for k,(x,y,i) in enumerate(edges) }
    def eid(x,y):
        return edge_id[min(x,y),max(x,y)]
    faces = []
    for x in verts:
        for i,j in combinations(range(n),2):
            if x & ((1<<i)|(1<<j)):
                continue
            a,b,c = x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)
            faces.append((eid(x,a),eid(b,c),eid(x,b),eid(a,c)))
    F=len(faces)
    M=(n-1)*2**(n-2)
    U_masks=[sum(1<<k for k,(x,y,i) in enumerate(edges) if U>>x&U>>y&1) for U in range(1<<len(verts))]
    totals=dict(graphs=0,dense=0,squarefree=0,violations=0)
    for h in range(1<<E):
        e=h.bit_count()
        orders=[tuple((h>>k)&1 for k in f) for f in faces]
        C=sum(all(o) for o in orders)
        B=sum(o in [(1,1,0,0),(0,0,1,1)] for o in orders)
        K=sum((1-a)*(1-b)+(1-c)*(1-d) for a,b,c,d in orders)
        summed_def=0
        for i in range(n):
            sites=0
            for k,(x,y,j) in enumerate(edges):
                if j==i and h>>k&1:
                    sites|=(1<<x)|(1<<y)
            mask=U_masks[sites]
            summed_def+=e*mask.bit_count()-E*(h&mask).bit_count()
        b=2*e-E
        assert 2*C*E**2+E*summed_def==n*M*b*b-(E-e)*e*E+b*E*K+B*E**2
        totals['graphs']+=1
        totals['squarefree']+=C==0
        if b<0:continue
        totals['dense']+=1
        d=max(e*q.bit_count()-E*(h&q).bit_count() for q in U_masks)
        assert (n-1)*C*E**2>= (n-1)*F*b*b-2*n*F*d-2*F*e*(E-e)
        assert (n-1)*C*E**2>= (n-1)*F*b*b-4*n*F*d
    return totals
for n in (2,3):print(n,verify(n))

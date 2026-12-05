"""All physical first-horizontal edges of the original marking from integral trace divisors."""
from functools import lru_cache
from principal_odd_returns import minimum_hyperbolic_endpoints
from principal_trace_spectrum import first_odd
from weighted_integral_distance import chart,weighted_distance

I=(1,0,0,1)
S=(0,-1,1,0)
T=(1,1,0,1)
Ti=(1,-1,0,1)
P=(1,0,1,1)


def mul(m,n):
    a,b,c,d=m
    x,y,z,w=n
    return a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w


def inv(m):
    a,b,c,d=m
    return d,-b,-c,a


def neg(m):
    return tuple(-v for v in m)


def project(m):
    return m if next(c for c in m if c)>0 else neg(m)


@lru_cache(maxsize=100000)
def length(m):
    return weighted_distance(project(m),())[0]


def signed_length(m):
    a,b,c,d=m
    if c==0 and a==d and abs(a)==1:
        return abs(b)+(2 if a<0 else 0)
    return length(m)


def corridor(M):
    left,runs,_=chart(M)
    g=S if left else I
    out={project(g),project(mul(g,S))}
    for plus,k in runs:
        for _ in range(k):
            old_s=mul(g,S)
            l,p=mul(g,T),mul(g,P)
            out.update(project(m) for m in (g,old_s,l,mul(l,S),p,mul(old_s,Ti)))
            g=l if plus else p
    return out


def physical_edges(n, include_edges=False):
    rs=first_odd(n)
    if rs is None:
        return None
    h=(rs['odd_girth']-1)//2
    edge_sets=[set(),set()]
    def add(i,m,v):
        a,b=tuple(x%n for x in m),tuple(x%n for x in v)
        if i==0:
            a=min(a,tuple((-x)%n for x in a))
            b=min(b,tuple((-x)%n for x in b))
        assert a!=b
        edge_sets[i].add(tuple(sorted((a,b))))
    if rs['parabolic_tie']:
        for i in range(2):
            add(i,(1,h,0,1),(1,h+1,0,1))
    for m,e,_,_ in minimum_hyperbolic_endpoints(n,rs['odd_girth']):
        target=m if e==1 else neg(m)
        for u in corridor(m):
            if length(u)!=h:
                continue
            for g in (S,T,Ti):
                v=mul(u,g)
                if length(mul(inv(v),m))==h:
                    add(0,u,v)
            for a in (u,neg(u)):
                if signed_length(a)!=h:
                    continue
                for g in (S,neg(S),T,Ti):
                    v=mul(a,g)
                    if signed_length(mul(inv(v),target))==h:
                        add(1,a,v)
    def summary(edges):
        ends={a for edge in edges for a in edge}
        deg={a:0 for a in ends}
        for a,b in edges:
            deg[a]+=1
            deg[b]+=1
        degrees={}
        for k in deg.values():
            degrees[k]=degrees.get(k,0)+1
        return {'edges':len(edges),'incident_vertices':len(ends),'degree_counts':degrees}
    result={'n':n,'radius':h,'projective':summary(edge_sets[0]),'signed':summary(edge_sets[1])}
    if include_edges:
        result['physical_projective']=sorted(edge_sets[0])
        result['physical_signed']=sorted(edge_sets[1])
    return result


if __name__=='__main__':
    import argparse,json
    ap=argparse.ArgumentParser()
    ap.add_argument('levels',nargs='+',type=int)
    ap.add_argument('--edges',action='store_true')
    args=ap.parse_args()
    for n in args.levels:
        print(json.dumps(physical_edges(n,args.edges),separators=(',',':')),flush=True)

import itertools
import json
import math

# Independent exhaustive graph test; arbitrary 3x3 bipartite graph, including isolates.
p=3
count=0
feasible={1:0,2:0}
for bits in range(1<<(p*p)):
    edges=[(i,j) for i in range(p) for j in range(p) if bits & (1<<(p*i+j))]
    adj=[set() for _ in range(2*p)]
    for i,j in edges:
        adj[i].add(p+j); adj[p+j].add(i)
    unseen=set(range(2*p)); comps=[]
    while unseen:
        component={min(unseen)}; frontier=set(component)
        while frontier:
            nxt=set().union(*(adj[i] for i in frontier))-component
            component |= nxt; frontier=nxt
        unseen -= component
        a=sum(v<p for v in component); comps.append((a,len(component)-a))
    for q in (1,2):
        direct=any(all((i in S) != (j in T) for i,j in edges)
                   for S in itertools.combinations(range(p),q)
                   for T in itertools.combinations(range(p),q))
        subset=any(sum(a for a,b in C)==q and sum(b for a,b in C)==p-q
                   for k in range(len(comps)+1) for C in itertools.combinations(comps,k))
        assert direct == subset
        feasible[q]+=direct; count+=1

# Independent integer-coordinate replay of the tight-radius witness.
ps=(7,13,19,31,37)
roots={p:tuple(r for r in range(p) if (r*r+r+1)%p==0) for p in ps}
A=((-24,-30),(0,0),(1,0)); B=((-1,-1),(0,1),(39,27))
def norm(x,y):
    return ((2*x-y)**2+3*y*y)//4
def eligible(x,y):
    return all(((x+r*y)%p in (r,0)) != ((x+s*y)%p in (r,1)) for p,(r,s) in roots.items())
radius=max(norm(*z) for z in A+B)
points={(x,y) for x in range(-40,41) for y in range(-40,41) if norm(x,y)<=radius and eligible(x,y)}
assert points==set(A+B)
labels=sorted({norm(x-u,y-v) for x,y in A for u,v in B})
assert labels==[1,3,703,793,1147,1197,3627]
assert all(any(l%p==0 for l in labels) for p in ps)
D=math.isqrt(4*radius)
crt=min(math.ceil((D+1)/math.prod(J))*(2**len(J)) for k in range(6) for J in itertools.combinations(ps,k))
upper=D*(D//2)*(D-D//2)
lower=math.prod(ps)
assert crt==4 and lower>upper and D==69
print(json.dumps({'graph_cases':count,'feasible':feasible,'witness_radius_squared':radius,'all_points':sorted(points),'palette':labels,'crt_capacity':crt,'crt_color_capped':min(crt,len(A)),'vandermonde_capacity':2,'lower':lower,'upper':upper},sort_keys=True))

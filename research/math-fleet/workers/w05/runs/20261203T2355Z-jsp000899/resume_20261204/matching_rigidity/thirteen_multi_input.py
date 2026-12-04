"""Serialize the local angular rank models for a specified component partition."""
import sys
from thirteen_multi_geometry import graph
from thirteen_forest_shapes import forest_shapes
def code(t):return 6*t[0]+t[1]-1
def run():
 wanted=tuple(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 else None
 for J,K in forest_shapes():
    if len(K)<2:continue
    mask=sum(1<<k for k in K);edges,ns,good,A,F,G,ranks=graph(J,K)
    if wanted:
        visited=set();sizes=[]
        for i in range(13):
            if i in visited:continue
            component=[i];visited.add(i)
            for u in component:
                for v in ns[u]:
                    if v not in visited:visited.add(v);component.append(v)
            sizes.append(len(component))
        if tuple(sorted(sizes))!=wanted:continue
    print(len(J),*J,mask)
    print(*(x for t in sorted(ranks) for x in ranks[t]))
    print(*(ranks[i,1][1] if i in good else 0 for i in range(13)))
    print(len(A))
    for t,U in A:print(code(t),len(U),*U)
    print(len(F))
    for t,a,b,M in F:print(code(t),a,b,len(M),*M)
    print(len(G))
    for t,S,T in G:print(code(t),len(S),*S,len(T),*T)
if __name__=='__main__':run()

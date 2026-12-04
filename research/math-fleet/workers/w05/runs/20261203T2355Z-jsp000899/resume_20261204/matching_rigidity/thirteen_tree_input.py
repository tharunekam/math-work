"""Serialize the 76 independent connected-tree rank models."""
from thirteen_tree_geometry import graph
from thirteen_forest_shapes import forest_shapes
def code(t):return 6*t[0]+t[1]-1
def run():
 for J,K in forest_shapes():
    if len(K)!=1:continue
    k=K[0];edges,ns,good,A,F,G,ranks=graph(J,k)
    print(len(J),*J,k)
    print(*(x for t in sorted(ranks) for x in ranks[t]))
    print(*(ranks[i,1][1] if i in good else 0 for i in range(13)))
    print(len(A))
    for t,U in A:print(code(t),len(U),*U)
    print(len(F))
    for t,a,b,M in F:print(code(t),a,b,len(M),*M)
    print(len(G))
    for t,S,T in G:print(code(t),len(S),*S,len(T),*T)
if __name__=='__main__':run()

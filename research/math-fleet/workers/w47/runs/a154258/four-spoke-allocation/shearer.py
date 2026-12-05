from incidence import *

def certificate(qs,s,t):
    weights={S:sum((a[0] for a in costs(S,s,t)),Q(0)) for S in subsets(qs) if S}
    P={():Q(1)}
    for V in subsets(qs):
        if not V:continue
        P[V]=P[V[1:]]-sum((weights[S]*P[tuple(q for q in V if q not in S)] for S in subsets(V) if S and V[0] in S),Q(0))
    print(qs,(s,t),'P',P[qs],float(P[qs]),'all_positive',all(x>0 for x in P.values()),flush=True)
    return P
if __name__=='__main__':
    for qs in [(7,11,13,17),(11,13,17,19),(19,23,29,31),(7,23,29,31)]:
        for s,t in [(2,0),(4,0),(2,2),(4,2)]:certificate(qs,s,t)

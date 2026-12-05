"""Exhaustively check face slack, clipped wedge charges and unate-row identities on Q3."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json

N = 3
EDGES = [(x, x | 1 << i) for i in range(N) for x in range(1 << N) if not x & (1 << i)]
ID = {pair: k for k, pair in enumerate(EDGES)}


def rate(graph, x, i):
    y = x ^ (1 << i)
    return (graph >> ID[tuple(sorted((x,y)))] ) & 1


def check():
    totals = Counter()
    for graph in range(1 << len(EDGES)):
        occupied = [[rate(graph,x,i) for i in range(N)] for x in range(1 << N)]
        faces=[]
        for i,j in combinations(range(N),2):
            for x in range(1 << N):
                if x & ((1<<i)|(1<<j)):
                    continue
                sides = [occupied[x][i],occupied[x^(1<<j)][i],occupied[x][j],occupied[x^(1<<i)][j]]
                faces.append((i,j,sum(sides),sides[0]!=sides[1] and sides[2]!=sides[3]))
        if any(n==4 for _,_,n,_ in faces):
            continue
        totals['square_free_graphs']+=1
        for subset in range(1,1<<N):
            dirs=[i for i in range(N) if subset>>i&1]
            actual_slack=0
            for x in range(1<<N):
                active=[i for i in dirs if occupied[x][i]]
                degree=len(active)
                local={i:sum(occupied[x][i]!=occupied[x^(1<<j)][i] for j in dirs if i!=j) for i in dirs}
                if comb(degree,2)>sum(min(local[i],degree-1) for i in active):
                    raise ValueError('clipped wedge inequality failed')
                actual_slack+=sum(local.values())-degree*(degree-1)
                totals['pointwise_checks']+=1
            expected_slack=sum(4*(n==1)+6*(n==2 and adj) for i,j,n,adj in faces if i in dirs and j in dirs)
            if actual_slack!=expected_slack:
                raise ValueError('face slack identity failed')
            totals['face_slack_equalities']+=1
            # Choose signs independently within each fixed outside coordinate fiber.
            for i in dirs:
                for base in range(1<<N):
                    if base & subset:continue
                    fiber=[x for x in range(1<<N) if (x & ~subset)==base]
                    sigmas={}
                    for j in dirs:
                        if j==i:continue
                        signs={occupied[x^(1<<j)][i]-occupied[x][i] for x in fiber if not x>>j&1}-{0}
                        if len(signs)>1:break
                        sigmas[j]=next(iter(signs),1)
                    else:
                        sensitivity=sum(occupied[x][i]!=occupied[x^(1<<j)][i] for x in fiber for j in sigmas)
                        signed_sum=sum(2*occupied[x][i]*sum(sign*(2*((x>>j)&1)-1) for j,sign in sigmas.items()) for x in fiber)
                        if sensitivity!=signed_sum:
                            raise ValueError('density-weighted unate identity failed')
                        totals['unate_row_fiber_checks']+=1
    # Freeze all non-top coefficients into the bias. Signs can be reoriented.
    for k in range(1, 7):
        for coefficients in combinations_with_replacement(range(1, 5), k):
            signs = list(product((-1, 1), repeat=k))
            levels = [sum(a*b for a,b in zip(coefficients, vertex)) for vertex in signs]
            tail = sum(4*vertex.count(-1) < k for vertex in signs)
            for bias in range(-sum(coefficients)-1, sum(coefficients)+2):
                active = sum(level+bias >= 0 for level in levels)
                near = sum(0 <= level+bias < 2*coefficients[0] for level in levels)
                if 5*near > 4*active+tail:
                    raise ValueError('weighted top-sign edge count failed')
                totals['halfspace_top_sign_checks'] += 1
    return dict(sorted(totals.items()))


if __name__=='__main__':
    print(json.dumps(check(),sort_keys=True))

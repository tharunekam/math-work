"""Independent complete search of the unique five-transversal quotient."""
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import json
import numpy as np
from linear5 import F,d,sub,shift

N=11;ALL=(1<<11)-1
cycle=(0,3,4,1,2,5)
def mask(seq):return sum(1<<int(x) for x in set(seq))
def numbers(bits):return {i for i in range(11) if (bits>>i)&1}
def complete(cols,goals,atoms):
    six=[None]*6
    for i,k in enumerate(cycle):
        six[k]=atoms[int(goals[cols[i],cols[(i+1)%6]])]
    perm={k:cols[i] for i,k in enumerate(cycle)}
    edge=(3,2,5,4,1,0)
    final=[]
    for i in range(6):
        X,_,_=six[i];Y=six[edge.index(i)][1]
        final.append(next(iter(set(range(1,6))-{d(i,j) for i,j in combinations(X,2)}-{d(*Y)})))
    pairs=[]
    for i in [0,2,4]:
        G=numbers(goals[perm[i],perm[i+1]])
        pairs.append([(u,v) for u in F for v in F if sub((u,),six[i][0])|sub(six[i+1][0],(v,))==G])
    total=0
    for combo in product(*pairs):
        z=sum(combo,()); allowed={}
        for i in range(6):
            a=i^1;b=edge[i];partial=sub(six[i][1],(z[i],));G=numbers(goals[perm[a],perm[b]])
            if not partial<=G:break
            allowed[a,b]=G-partial
            allowed[b,a]={-x%11 for x in allowed[a,b]}
        if len(allowed)!=12:continue
        ways=[]
        for tri in [(0,2,4),(1,3,5)]:
            count=0
            for beta,gamma in product(range(11),repeat=2):
                vals=[shift((0,final[k]),u) for k,u in zip(tri,(0,beta,gamma))]
                if all(sub(vals[b],vals[a])==allowed[tri[a],tri[b]] for a,b in combinations(range(3),2)):count+=1
            ways.append(count)
        total+=ways[0]*ways[1]
    return total

def main():
    atoms={};inside=np.zeros(2048,dtype=np.int16);spacing=np.zeros(2048,dtype=np.int16)
    tri_id=np.zeros(2048,dtype=np.int16);triples=[]
    for tri in combinations(range(11),3):
        used=mask(d(a,b) for a,b in combinations(tri,2))
        if used.bit_count()!=3:continue
        triples.append(tri)
        for gap in range(1,6):
            cov=mask(sub((0,gap),tri))
            if cov.bit_count()!=6:continue
            assert cov not in atoms
            atoms[cov]=(tri,(0,gap),used);inside[cov]=used;spacing[cov]=gap;tri_id[cov]=len(triples)-1
    assert len(atoms)==220
    # Enumerate physical shifts of opposite sparse triples once, with no
    # assumption on the column relation or factor decomposition elsewhere.
    compatible=np.zeros((2048,len(triples),len(triples)),dtype=bool)
    for a,A in enumerate(triples):
        neg={-x%11 for x in A}
        for b,B in enumerate(triples):
            for t in range(11):
                union=neg|set(shift(B,t))
                if len(union)!=6:continue
                for u in range(11):compatible[mask(shift(union,u)),a,b]=True
    cols=np.array([(0,0,0,0,0)]+[(0,)+p for p in permutations(range(1,11),4)],dtype=np.int16)
    n=len(cols);indices={tuple(map(int,col)):k for k,col in enumerate(cols)}
    goals=np.empty((n,n),dtype=np.int16);valid=np.array([x.bit_count()==5 for x in range(2048)])
    for lo in range(0,n,64):
        diff=(cols[None,:,:]-cols[lo:lo+64,None,:])%11
        observed=np.bitwise_or.reduce(np.left_shift(1,diff),axis=2)
        goals[lo:lo+64]=np.where(valid[observed],2047^observed,0)
    moves={}
    for x in range(n):
        ok=inside[goals[x]]!=0;near=np.flatnonzero(ok)
        for k in range(1,6):moves[x,k]=near[(inside[goals[x,near]]&(1<<k))==0]
    for last in [5,6]:
        first=int(indices[0,1,2,3,last]);reached=Counter();closed=0;answers=0
        def visit(path,goods):
            nonlocal closed,answers
            depth=len(path);reached[depth]+=1
            if depth==6:
                end=int(goals[path[-1],0])
                if end not in atoms:return
                if inside[end]&(1<<int(spacing[goods[-1]])) or inside[goods[0]]&(1<<int(spacing[end])):return
                if not compatible[goals[path[2],path[5]],tri_id[goods[2]],tri_id[end]]:return
                closed+=1;answers+=complete(path,goals,atoms);return
            tail=path[-1];test=moves[tail,int(spacing[goods[-1]])]
            for v in path[:-1]:test=test[goals[v,test]!=0]
            if depth>=4:
                other=depth-4;present=depth-1
                test=test[compatible[goals[path[other],path[present]],tri_id[goods[other]],tri_id[goals[tail,test]]]]
            for y in test:visit(path+(int(y),),goods+(int(goals[tail,y]),))
        visit((0,first),(int(goals[0,first]),))
        print(json.dumps(dict(first_column=cols[first].tolist(),reached=reached,closed=closed,solutions=answers)),flush=True)
if __name__=='__main__':main()

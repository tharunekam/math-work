"""Independent array-based compatibility check for the normalized C11:C5 action."""
from collections import Counter
from itertools import combinations, islice
import json
import numpy as np

def image(x, add, shift):
    fibre, label = divmod(x,11)
    target = 1 + (fibre - 1 + shift)%5 if fibre else 0
    return 11*target + (pow(3,shift,11)*label + add)%11

def main():
    pairs=list(combinations(range(66),2))
    permutations=[[image(x,add,shift) for x in range(66)] for add in range(11) for shift in range(5)]
    representatives={pair:min(tuple(sorted((g[pair[0]],g[pair[1]]))) for g in permutations) for pair in pairs}
    classes={value:i for i,value in enumerate(sorted(set(representatives.values())))}
    assert len(classes)==39 and set(Counter(representatives.values()).values())=={55}
    indexing=np.zeros((66,66),dtype=np.uint64)
    for pair,representative in representatives.items():
        a,b=pair;indexing[a,b]=indexing[b,a]=np.uint64(1<<classes[representative])
    index_pairs=list(combinations(range(6),2))
    l,r=np.transpose(index_pairs)
    def masks(fixed, choices, choose):
        distribution=Counter();total=0
        candidates=combinations(choices,choose)
        while rows:=list(islice(candidates,20000)):
            raw=np.asarray([fixed+row for row in rows],dtype=np.uint8);total+=len(raw)
            features=indexing[raw[:,l],raw[:,r]]
            # Masks are powers of two. Equality of the bitwise OR and the
            # ordinary sum holds exactly when all features are distinct.
            valid=np.bitwise_or.reduce(features,axis=1)==features.sum(axis=1)
            distribution.update(map(int,features[valid].sum(axis=1)))
        return distribution,total
    A,na=masks((0,1),range(11,66),4)
    B,nb=masks((11,),range(12,66),5)
    small=[]
    for z in range(11):
        row=[0]+[11*(j+1)+(3**j*z)%11 for j in range(5)]
        small.append(int(np.bitwise_or.reduce([indexing[row[x],row[y]] for x,y in index_pairs])))
    complements=0
    for u,v,w in combinations(small,3):
        triple=u|v|w
        if triple.bit_count()!=9:continue
        for m in A:
            if not (m & triple) and (2**39-1)^(m|triple) in B:complements+=1
    print(json.dumps(dict(type_a_seeds=na,type_b_seeds=nb,packing_a_orbits=A.total(),
                          packing_b_orbits=B.total()//6,packing_a_masks=len(A),
                          packing_b_masks=len(B),complementary_mask_matches=complements)))
if __name__=='__main__':main()

from math import prod
import json
from itertools import combinations

def moment(d,es):
    w=[1]
    for e in es:
        w.append(0)
        for j in range(len(w)-1,0,-1):
            w[j]+=w[j-1]<<e
    rf=1
    total=1
    for i,s in enumerate(w[1:]):
        rf*=d+i
        total+=rf*s
    return total

def verify():
    checks=0
    masks=[s for i in range(6) for s in combinations(range(1,8),i)]
    for A in range(4,12):
        K=1<<A
        for S in masks:
            U=sum(1<<e for e in S)
            M=moment(1,S)
            assert (moment(K,S)-M)%(K-1)==0
            assert (moment(K+2,S)-moment(3,S))%(K-1)==0
            assert (moment(K,S)-(1-U))%(K+1)==0
            assert (M-1-U-U*U+len(S))%3==0 and moment(3,S)%3==1
            if not A%2:
                assert (moment(K,S)-M)%3==0 and moment(K+2,S)%3==1
            checks+=1
    pairs=[]
    tested=0
    capped=[]
    for c in range(2,1024,2):
        if prod(range(c+30,c+34))>=1<<36:break
        capped.append(c)
        den=prod(range(c+1,c+34))
        for b in range(c+4,2*c,2):
            num=64*prod(range(b+3,b+32))
            tested+=1
            if 8*c*num >= (8*c-1)*den and (8*(b+2)-1)*num <= 8*(b+2)*den:
                pairs.append([c,b])
    assert pairs==[[328,652]] and all(c%3==1 for c,b in pairs)
    return dict(checkedMasksPerOrder=len(masks),ordersTested=8,modularMaskChecks=checks,
                order32EvenOrdinaryStationaryCap=max(capped),order32CountPairs=tested,
                intervalSurvivors=pairs,modThreeSurvivors=0)
if __name__=='__main__':
    print(json.dumps(verify(),indent=2))

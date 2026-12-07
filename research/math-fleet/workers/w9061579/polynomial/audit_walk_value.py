"""Compute the period-zero interior test for all primitive walks of lengths 4,6."""
from fractions import Fraction as F
from collections import Counter
import json
from audit_block_value import transform_value, square


def walks(b, length):
    def extend(word):
        if len(word)==length:
            if word[-1]!=b: return
            digits=''.join(map(str,word))
            if any(length%a==0 and digits[:a]*(length//a)==digits for a in range(1,length)):
                return
            yield digits
        else:
            d=word[-1] if word else b
            for nxt in (d-2,d+2):
                if 0<=nxt<=9: yield from extend(word+[nxt])
    yield from extend([])


if __name__=='__main__':
    records={}
    for w in (4,6):
        counts=Counter(); examples=[]
        for b,alpha in [(8,F(4,3)),(5,F(10,3)),(2,F(20,3))]:
            for word in walks(b,w):
                beta=(F(int(word),10**w-1)-F(b,9))/alpha
                for gn in [0,-1,-2,3,6,9,-3,-6,-9,-12]:
                    g=F(gn,3)
                    for d,j,l in ((4,2,1),(5,3,1),(5,3,2)):
                        for r in range(-8,9):
                            p=[F(0)]*(d+1)
                            p[d],p[j],p[l],p[0]=alpha,beta,r-alpha-beta-g,g
                            v=transform_value(p)
                            counts['tried']+=1
                            counts['integral']+=int(v.denominator==1)
                            if square(8*v+1):
                                counts['square']+=1
                                if len(examples)<25 and v>0: examples.append([b,word,str(beta),str(g),d,j,l,r,str(v)])
        records[w]={'counts':dict(counts),'examples':examples}
        print(w,dict(counts),flush=True)
    with open('audit_walk_value.json','w') as f: json.dump(records,f,indent=2)

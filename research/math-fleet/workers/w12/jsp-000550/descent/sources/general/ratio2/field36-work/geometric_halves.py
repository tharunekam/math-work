"""Pullback of all fifteen elliptic two-torsion groups on the diagonal genus-17 cover."""
from itertools import combinations,permutations
from functools import reduce
from operator import xor
import json
from pathlib import Path

def parity(n):return n.bit_count()%2
def rank(vs):
    piv={}
    for v in vs:
        while v and (p:=v.bit_length()-1) in piv:v^=piv[p]
        if v:piv[v.bit_length()-1]=v
    return len(piv)
def canon(s):return [i for i in range(5) if s>>i&1]
gens=[1,2,4,8,16,31]
words=[canon(s)+[k]+canon(s^g)[::-1] for s in range(32) for k,g in enumerate(gens)]
pairs=list(combinations(range(6),2))
marks=[];chi=[]
for I in pairs:
    remain=list(sorted(set(range(6)).difference(I)))
    shifts={v:c for v,c in zip(remain,((0,0),(1,0),(1,1),(0,1)))}
    for j in range(1,4):
        B=(remain[0],remain[j]); C=tuple(sorted(set(remain).difference(B)))
        m=I,tuple(sorted((B,C)));marks.append(m)
        u,v=map(xor,shifts[B[0]],shifts[B[1]])
        bits=[]
        for w in words:
            sg=1;a=b=0
            for k in w:
                if k in shifts:
                    x,y=shifts[k];a+=sg*x;b+=sg*y;sg=-sg
            assert sg==1 and a%2==0 and b%2==0
            bits.append((u*(b//2)-v*(a//2))%2)
        chi.append(sum(z<<h for h,z in enumerate(bits)))
def isfive(p):
    s=next((i for i in range(6) if p[i]!=i),None)
    if s is None:return False
    k=p[s];l=1
    while k!=s:k=p[k];l+=1
    return l==5
def mi(p,m):
    im=lambda q:tuple(sorted(p[i] for i in q))
    return im(m[0]),tuple(sorted(im(q) for q in m[1]))
five=[perm for perm in permutations(range(6)) if isfive(perm)]
ep=[reduce(xor,(chi[marks.index(mi(p,m))] for p in five),0) for m in marks]
assert all(chi[3*i]^chi[3*i+1]^chi[3*i+2]==0 for i in range(15))
print('pullback rank',rank(chi),'Steinberg pullback rank',rank(ep),'nonzero e45 columns',sum(z!=0 for z in ep))
f=Path(__file__).with_suffix('.json')
f.write_text(json.dumps(dict(full_rank=rank(chi),e_rank=rank(ep),e_columns=ep,columns=chi,schreier_words=words),indent=2)+'\n')

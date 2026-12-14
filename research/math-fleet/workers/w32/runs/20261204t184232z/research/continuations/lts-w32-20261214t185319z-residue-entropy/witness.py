from collections import Counter
from math import gcd,isqrt,lcm
from functools import reduce
P=(13,19,31,127,1009)
ROOT=(9,7,25,19,374)
A=[(7,-24,-97),(11,17,-168),(11,-168,-185),(14,273,-1),(13,-201,44),(14,-274,-273),(14,-1,-274),(21,427,-306),(19,-101,-542),(26,1503,1612),(21,-306,-733),(21,-733,-427),(22,-231,-860),(22,-860,-629),(25,-1205,157),(19,-542,-441),(26,-109,1503),(26,-1612,-109),(28,-1737,439),(22,629,-231)]
B=[(7,-73,24),(7,24,97),(11,-17,168),(11,168,185),(14,274,273),(13,201,-44),(14,-273,1),(14,1,274),(22,860,629),(19,101,542),(21,-427,306),(21,306,733),(21,733,427),(22,231,860),(26,1612,109),(25,1205,-157),(26,-1503,-1612),(26,109,-1503),(7,97,73),(28,1737,-439)]
J=[(7,7),(7,14),(7,21),(7,26),(11,7),(11,14),(14,25),(14,28),(21,22),(19,7),(26,28),(22,7),(11,19),(21,19),(7,13),(7,25),(7,28),(14,13),(13,13),(13,19),(13,25),(13,28),(22,19),(25,19),(28,22),(28,19),(28,28)]
def n(a,b):
    x,y=a[1]-b[1],a[2]-b[2]
    return x*x+y*y-x*y

def prod(t):
    return reduce(lambda z,p:z*p,(p for i,p in enumerate(P) if t>>i&1),1)

def cap(C,D):
    step=prod(C[0][0])*prod(C[0][0]&~D[0][0])
    dia=max(n(a,b) for a in C for b in C)
    return 1 if dia<step else min(len(C),isqrt(16*dia//step))
assert len({(x,y) for _,x,y in A+B})==40
for t,x,y in A+B:
    assert t.bit_count()==3
    assert t==sum(1<<i for i,(p,r) in enumerate(zip(P,ROOT)) if (x+r*y)%p==0)
L=[n(a,b) for a in A for b in B]
assert all(n(a,b)%prod(a[0]&b[0])==0 for a in A for b in B)
assert min(L)>0
E=[]
for t,s in J:
    C=[a for a in A if a[0]==t];D=[b for b in B if b[0]==s]
    L1=[n(a,b) for a in C for b in D]
    b=max((len(C)+cap(C,D)-1)//cap(C,D),(len(D)+cap(D,C)-1)//cap(D,C))
    assert len(set(L1))>=b
    E.append((prod(t&s),min(L1),max(L1),b))
inter=0
for i,(d,l,u,b) in enumerate(E):
    for e,m,v,c in E[:i]:
        z=lcm(d,e);lo=max(l,m);hi=min(u,v)
        inter+=max(0,hi//z-(lo-1)//z)
bound=sum(b for d,l,u,b in E)-inter
assert len(set(L))==167 and bound==51 and reduce(gcd,L)==1
print({'points_per_color':20,'mixed_edges':len(L),'actual_palette':len(set(L)),'radius2':max(n(a,(0,0,0)) for a in A+B),'gcd':reduce(gcd,L),'prime_coverage':dict(sorted(Counter(sum(l%p==0 for p in P) for l in L).items())),'selected_constraints':len(E),'sum_lower_bounds':sum(b for d,l,u,b in E),'overlap_upper_sum':inter,'palette_lower_bound':bound})

"""Lift exact suffix constraints on a chosen odd centered index line."""
import json,sys
from fractions import Fraction
from collections import Counter


def indices(t,u,v):
    return v*t+(v-1)//2,u*t+(u-1)//2


def T(n):
    return n*(n+1)//2


def D(m):
    w=list(map(int,str(m)))
    return int('0'+''.join(str(abs(a-b)) for a,b in zip(w,w[1:])))


def lift(u,v,depth):
    power=1
    modulus=20
    residues=list(range(modulus))
    found=[];counts=[]
    for k in range(depth+1):
        counts.append(len(residues))
        if not residues:break
        # A nonnegative t with input of exactly k+1 digits is smaller than
        # modulus; larger representatives of its class cannot have that length.
        for t in residues:
            n,j=indices(t,u,v);m=T(n)
            if power<=m<10*power and D(m)==T(j):
                found.append((n,j,m))
        new=[]
        for t0 in residues:
            for t in range(t0,10*modulus,modulus):
                n,j=indices(t,u,v);m=T(n)
                a=(m//power)%100
                if abs(a//10-a%10)==(T(j)//power)%10:new.append(t)
        power*=10;modulus*=10;residues=new
    return {'extinct':not residues,'counts':counts,'solutions':found,'next_survivors':len(residues)}


if __name__=='__main__':
    old=json.load(open(sys.argv[1]))
    depth=int(sys.argv[2]);results={}
    for x,row in old.items():
        if row['status']!='cyclic':continue
        r=Fraction(x);result=lift(r.numerator,r.denominator,depth)
        results[x]=result
    print('finite by independent suffix extinction:',sum(z['extinct'] for z in results.values()))
    print('non-extinct:',[(x,z['next_survivors']) for x,z in results.items() if not z['extinct']])
    print('complete pairs:',[(x,*p) for x,z in results.items() if z['extinct'] for p in z['solutions']])
    print('largest depth among extinct:',max((len(z['counts'])-1 for z in results.values() if z['extinct']),default=0))
    with open(sys.argv[3],'w') as f:json.dump(results,f,indent=2);f.write('\n')

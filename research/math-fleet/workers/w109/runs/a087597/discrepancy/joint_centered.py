"""Intersect leading-digit reachability with exact trailing triangular congruences."""
import json,sys
from fractions import Fraction
from centered_lines import graph
from centered_lift import indices,T,D


def joint(u,v,depth):
    p,q=u*u,v*v;K=(p-q)//8;starts,edges,final=graph(u,v)
    power=1;modulus=20
    residues=[(t,K) for t in range(modulus) if (T(indices(t,u,v)[0])%10,K) in final]
    found=[];counts=[]
    for k in range(depth+1):
        counts.append(len(residues))
        if not residues:break
        for t,stateK in residues:
            n,j=indices(t,u,v);m=T(n)
            if power<=m<10*power and D(m)==T(j):
                found.append((n,j,m))
        new=[]
        for t0,stateK in residues:
            for t in range(t0,10*modulus,modulus):
                n,j=indices(t,u,v);m=T(n)
                two=(m//power)%100;b,a=divmod(two,10)
                diff=abs(b-a)
                if (T(j)//power)%10!=diff:continue
                priorK=stateK-q*diff+p*a
                if priorK%10==0 and (b,priorK//10) in edges:
                    assert (a,stateK) in edges[b,priorK//10]
                    new.append((t,priorK//10))
        power*=10;modulus*=10;residues=new
    return {'extinct':not residues,'counts':counts,'solutions':found,'next_survivors':len(residues)}


if __name__=='__main__':
    old=json.load(open(sys.argv[1]));depth=int(sys.argv[2]);results={}
    for x,row in old.items():
        if row['status']!='cyclic':continue
        r=Fraction(x);results[x]=joint(r.numerator,r.denominator,depth)
    print('finite by joint extinction:',sum(z['extinct'] for z in results.values()))
    print('non-extinct:',[(x,z['next_survivors']) for x,z in results.items() if not z['extinct']])
    print('complete pairs:',[(x,*p) for x,z in results.items() if z['extinct'] for p in z['solutions']])
    print('maximum recorded extinct depth:',max((len(z['counts'])-1 for z in results.values() if z['extinct']),default=0))
    with open(sys.argv[3],'w') as f:json.dump(results,f,indent=2);f.write('\n')

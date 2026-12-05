"""Construct six distinct inputs, and verify every full power with a second multiplication routine."""
from array import array
from math import gcd
import json


class Field:
    def __init__(self,n):
        self.n=n
        self.q=1<<n
        self.N=self.q-1
        # The repeated doubling test certifies both irreducibility and primitivity.
        for low in range(3,6000,2):
            z=1
            for i in range(self.N):
                z <<= 1
                if z & self.q:
                    z ^= self.q | low
                if z==1:
                    break
            if z==1 and i+1==self.N:
                self.modulus=self.q | low
                break
        else:
            raise ValueError("primitive modulus missing")
        self.logs=array('i',[-1])*self.q
        self.powers=array('I',[0])*self.N
        z=1
        for j in range(self.N):
            assert self.logs[z] == -1
            self.logs[z]=j
            self.powers[j]=z
            z <<= 1
            if z & self.q:
                z ^= self.modulus
        assert z==1

    def power(self,x,e):
        return self.powers[self.logs[x]*e % self.N] if x else 0

    def mul(self,a,b):
        return self.powers[(self.logs[a]+self.logs[b])%self.N] if a and b else 0

    def plain(self,x,e):
        def multiply(a,b):
            v=0
            while b:
                if b&1:
                    v ^= a
                b >>= 1
                a <<= 1
                if a & self.q:
                    a ^= self.modulus
            return v
        v=1
        while e:
            if e&1:
                v=multiply(v,x)
            x=multiply(x,x)
            e >>= 1
        return v


def search(F,s,k,t,eta_power=1):
    N=F.N
    exponent=N//k*t
    D=1<<s
    d=(D+1+exponent)%N
    if gcd(d,N)>1:
        return None
    omega=F.powers[N//3]
    eta=F.powers[N//k*eta_power]
    chi=lambda v: F.power(v,exponent)
    if k!=3:
        a=F.power(eta,1<<(F.n-s))
        if a==eta:
            return None
        inverse=F.power(a^eta,-1)
    else:
        assert gcd(D+1,N)==1
        invgold=pow(D+1,-1,N)
    count=0
    first=None
    outputs=set()
    for u in range(F.q):
        if k==3:
            x=u
            z=F.power(F.power(x,D)^x,invgold)
            y=z^omega^1
        else:
            y=F.mul(F.power(u,D)^u^1^eta,inverse)
            x=u^F.mul(a,y)
        six=[x,x^1,x^omega,x^omega^1,y,y^1]
        if 0 in six or len(set(six))!=6:
            continue
        lam=chi(x)
        if any(chi(v)!=lam for v in six[1:4]):
            continue
        left=F.mul(lam,omega if k==3 else eta)
        right=F.mul(lam,(omega^1) if k==3 else eta)
        if chi(y)!=left or chi(y^1)!=right:
            continue
        b=F.power(x,d)^F.power(x^1,d)
        assert all(F.power(v,d)^F.power(v^1,d)==b for v in six)
        count+=1
        outputs.add(b)
        if first is None:
            assert all(F.plain(v,d)^F.plain(v^1,d)==b for v in six)
            first={"inputs":six,"output":b}
    return {"field_degree":F.n,"modulus":F.modulus,"gold_index":s,"order":k,
            "character_numerator":t,"eta_power":eta_power,"exponent":d,"matching_parameters":count,
            "distinct_outputs":len(outputs),"first":first}


if __name__=="__main__":
    results=[]
    for n, cases in [(10,[(2,3,1),(2,3,2)]),(14,[(2,3,1),(4,3,2)]),
                     (16,[(2,5,1),(2,5,2),(2,5,3)]),
                     (18,[(2,3,1),(4,3,2),(2,7,1),(2,7,2),(4,7,1)])]:
        F=Field(n)
        for s,k,t in cases:
            result=search(F,s,k,t)
            if result is not None:
                results.append(result)
                print(json.dumps(result),flush=True)
    assert any(r["order"]==3 and r["first"] for r in results)
    assert any(r["order"]>3 and r["first"] for r in results)

"""Reconstruct all six inputs in one quadratic extension and replay the original derivatives."""
import gzip,json,runpy,sys
from collections import Counter
from functools import cache
from math import gcd
from pathlib import Path
HERE=Path(__file__).resolve().parent
V=runpy.run_path(str(HERE.parent/'fixed-cores-finite/verify.py'))
def inverse(x,p):
    a,b=x,p;u,v=1,0
    while a!=1:
        assert a
        s=a.bit_length()-b.bit_length()
        if s<0:a,b=b,a;u,v=v,u;s=-s
        a^=b<<s;u^=v<<s
    return V['poly_rem'](u,p)

class Tower:
    def __init__(self,m,low):
        self.m=m;self.p=V['check_mod'](m,low);self.mask=(1<<m)-1
        self.basis={}
        for i in range(1,m):
            x=1<<i;v=self.sm(x,x)^x;t=x
            while v:
                j=v.bit_length()-1
                if j not in self.basis:self.basis[j]=(v,t);break
                v^=self.basis[j][0];t^=self.basis[j][1]
            assert v
        self.k=next(1<<i for i in range(m) if self.linsolve(1<<i) is None)
    def sm(self,a,b):
        return V['mul'](a,b,self.p)
    def linsolve(self,value):
        out=0
        while value:
            j=value.bit_length()-1
            if j not in self.basis:return None
            v,t=self.basis[j];value^=v;out^=t
        return out
    def mul(self,x,y):
        v,w=x&self.mask,x>>self.m
        r,s=y&self.mask,y>>self.m
        vr=self.sm(v,r);ws=self.sm(w,s)
        return (vr^self.sm(ws,self.k))|((self.sm(v^w,r^s)^vr)<<self.m)
    def inv(self,x):
        a,b=x&self.mask,x>>self.m
        norm=self.sm(a,a^b)^self.sm(self.k,self.sm(b,b))
        c=inverse(norm,self.p)
        return self.sm(a^b,c)|(self.sm(b,c)<<self.m)
    def pw(self,x,e):
        out=1
        for j in bin(e)[2:]:
            out=self.mul(out,out)
            if j=='1':out=self.mul(out,x)
        return out
    def input(self,t,b):
        rhs=inverse(self.sm(t,t),self.p)
        y=self.linsolve(rhs);hi=0
        if y is None:y=self.linsolve(rhs^self.k);hi=t
        assert y is not None
        w=self.sm(t,y)|(hi<<self.m)
        assert self.mul(w,w)^self.mul(t,w)^1==0
        return self.inv(1^self.pw(w,b))

def replay(rows,ambient,path):
    seen=set();center=Counter();classical=[]
    @cache
    def field(m,low):return Tower(m,low)
    @cache
    def exponent(m,a,b):return a*pow(b,-1,2**(2*m)-1)%(2**(2*m)-1)
    lines=gzip.decompress(path.read_bytes()).decode().splitlines() if path.suffix=='.gz' else path.read_text().splitlines()
    for line in lines:
        m,a,b,low,beta,t1,t2,t3,_=line.split()
        m,a,b,low=map(int,(m,a,b,low));beta,t1,t2,t3=[int(x,16) for x in (beta,t1,t2,t3)]
        key=m,a,b
        assert key not in seen and gcd(a*b,2**(2*m)-1)==1
        F=field(m,low)
        assert len({t1,t2,t3})==3 and all(0<t<2**m for t in (t1,t2,t3))
        d=exponent(m,a,b);w=[]
        for t in (t1,t2,t3):
            x=F.input(t,b);w.extend((x,x^1))
        assert len(set(w))==6
        # Frobenius-independent direct powers in the same field model.
        y=F.pw(w[0],d)^F.pw(w[1],d)
        assert all(F.pw(w[i],d)^F.pw(w[i+1],d)==y for i in (2,4))
        assert F.pw(y,b)==beta
        seen.add(key);center['quadratic_triples']+=1
    for r in ambient:
        m,a,b=r['m'],r['a'],r['b'];key=m,a,b
        assert key not in seen and gcd(a*b,2**(2*m)-1)==1
        p=V['check_mod'](2*m,r['low']);d=exponent(m,a,b);v=r['inputs']
        assert len(set(v))==len(v)==6 and all(0<=x<2**(2*m) for x in v)
        assert all(V['power'](x,d,p)^V['power'](x^1,d,p)==r['output'] for x in v)
        seen.add(key);center['ambient_fibres']+=1
    expected=set()
    for r in rows:
        a,b=r['a'],r['b'];L=r['degree']-1
        threshold=44*((-a)*b)**3 if a<0 else (2*(1+L*L*(2*L-3))+12)**2
        for m in range(6,threshold.bit_length()):
            if 2**m>=threshold:continue
            n=2*m;M=2**n-1
            if gcd(a*b,M)!=1:center['nonunit']+=1;continue
            d=exponent(m,a,b);label=V['named'](n,d)
            if label:
                center['standard']+=1;classical.append([n,a,b,d,label])
            else:expected.add((m,a,b))
    assert seen==expected,sorted(seen^expected)[:12]
    return {'ratios':len(rows),'cases':dict(center),'named':classical,'checked':True}
if __name__=='__main__':
    rows=json.loads(Path(sys.argv[1]).read_text())
    ambient=[json.loads(x) for x in Path(sys.argv[2]).read_text().splitlines()]
    print(json.dumps(replay(rows,ambient,Path(sys.argv[3])),indent=2))

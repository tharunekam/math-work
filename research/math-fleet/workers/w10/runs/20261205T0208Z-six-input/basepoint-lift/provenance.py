"""Source integrity, model/denominator verification, and exact controls."""
from search import *
from re import match
from sympy import primerange
V='97034f286c52b8e64f82bf00816a561aa01e26cd'
B='https://raw.githubusercontent.com/bmatschke/solving-classical-diophantine-equations/'+V+'/s-integral-points-on-elliptic-curves-of-bounded-conductor/'
C='6fedd3ab463a70e52061ebc0b04832ad19fd2e01'
def source(path,n,rank_s):
    path=Path(path);ps=list(primerange(2,104730))[:rank_s];labels=[];den=set();curves=0;Spts=0
    for label,a,ts,ct in blocks(path):
        assert 0<int(match(r'\d+',label).group())<=n
        labels.append(label);curves+=1;Spts+=ct
        den.update(x.denominator for x in ts)
        den.update(v.denominator for v in ts.values())
    for d in den:
        e=d
        for p in ps:
            while e%p==0:e//=p
            if e==1:break
        assert e==1
    assert len(set(labels))==len(labels) and len(ps)==rank_s
    assert (n,rank_s,curves,Spts) in [(100,10000,306,1724),(1000,20,5113,45456)]
    return dict(url=B+f'sIntegralPoints__maxN{n}_n{rank_s}.txt',sha256=sha256(path.read_bytes()).hexdigest(),bytes=path.stat().st_size,conductorBound=n,firstPrimes=rank_s,lastPrime=ps[-1],QisomorphismClassRows=curves,signedRows=Spts,uniqueLabels=len(set(labels)))
def test():
    c=28440881;A=[1,8,c];r=[Q(-x*y) for x,y in combinations(A,2)];m=[1,666,609960,3555109,20720703];K=prod(A);newA,xx=fiber(sorted(r),Q(0),[Q(K*x) for x in m]);assert list(newA)==A and xx==m
    p=73;u=p*p;a,b,c=1,1+u,1+2*u;d=[Q(e*f-1,u) for e,f in combinations((a,b,c),2)]
    assert all(v.denominator==1 for v in d) and len({int(v)%p for v in d})==3
    O=Q(1,u);K=prod([a,b,c]);assert prod(O+e for e in d)==Q(K,p**3)**2 and list(fiber([-v for v in d],O,[])[0])==[a,b,c]
    F=Path('intpts490.tmp')
    return dict(sources=[source('bounded100.tmp',100,10000),source('bounded-input.tmp',1000,20),dict(url='https://raw.githubusercontent.com/JohnCremona/ecdata/'+C+'/intpts/intpts.490000-499999',sha256=sha256(F.read_bytes()).hexdigest(),bytes=F.stat().st_size)],knownFive=dict(A=newA,X=xx),outsidePrimeControl=dict(p=p,A=[a,b,c],minimalAtP=True,base=str(O),rootOffsets=list(map(str,d))))
if __name__=='__main__':print(json.dumps(test(),separators=(',',':')))

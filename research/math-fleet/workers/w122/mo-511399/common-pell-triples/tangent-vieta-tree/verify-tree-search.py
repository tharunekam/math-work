from collections import Counter
from math import isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

def is_mark(a,b,c,x):
    value=(1+a*x)*(1+b*x)*(1+c*x)
    return isqrt(value)**2==value

def nonconsecutive():
    for t in range(1,251):
        b=[1,4*(t+1)]
        for _ in range(8):
            b.append((4*t+2)*b[-1]+2-b[-2])
        for i in range(1,len(b)):
            for j in range(i+1,len(b)):
                if (i+j)%2 or isqrt(t+1)**2==t+1:
                    assert is_mark(1,b[i],b[j],t)
                    yield 1,b[i],b[j],t

def strict_tree():
    for t in range(1,121):
        seed=(1,1,4*(t+1))
        pending=[seed]
        seen={seed}
        while pending:
            a,b,c=pending.pop()
            if a>1:
                assert 4*a*b*c*t==(a+b+c)**2-4*(a*b+a*c+b*c)
                yield a,b,c,t
            for v,w,u in [(b,c,a),(a,c,b)]:
                nxt=4*t*v*w+2*(v+w)-u
                child=(v,w,nxt)
                if c<nxt<=10**45 and child not in seen:
                    seen.add(child)
                    pending.append(child)

def scan(exe,rows,limit,expected,include_regular):
    data=''.join(' '.join(map(str,row))+'\n' for row in rows)
    raw=run([exe,str(limit)],input=data,capture_output=True,text=True,check=True).stdout
    hist=Counter()
    high=[]
    for line in raw.splitlines():
        a,b,c,*candidates=map(int,line.split())
        if include_regular and (c-a-b)%(a*b)==0:
            candidates.append((c-a-b)//(a*b))
        marks=sorted({x for x in candidates if x>0 and is_mark(a,b,c,x)})
        hist[len(marks)]+=1
        if len(marks)>=3:
            high.append(((a,b,c),marks))
    assert hist==expected,hist
    print('Verified',sum(hist.values()),'triples and histogram',dict(sorted(hist.items())))
    return high

if __name__=='__main__':
    with TemporaryDirectory() as folder:
        exe=Path(folder)/'scan'
        run(['g++','-O3','-std=c++17',Path(__file__).with_name('scan-inputs.cpp'),'-o',exe],check=True)
        assert scan(exe,nonconsecutive(),500000,{1:4224,2:998,3:2},True)==[
            ((1,36,1225),[4,8,33]),((1,148,21609),[13,36,145])]
        assert scan(exe,strict_tree(),175000,{1:6837},False)==[]

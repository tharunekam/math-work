"""Compare the regular-case pruning against unmodified search plus an independent filter."""
import itertools
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent

def degrees(word, n):
    d = [0]*n
    c = [[0]*n for _ in range(n)]
    for flag, triple in zip(word, itertools.combinations(range(n),3), strict=True):
        if flag != '1':
            continue
        for i in triple:
            d[i] += 1
        for i,j in itertools.combinations(triple,2):
            c[i][j] += 1
            c[j][i] += 1
    return d,c

def admissible(word,n,already_present):
    d,c = degrees(word,n)
    if min(d)<63-9*(16-n) or max(max(row) for row in c)>9:
        return False
    if not already_present:
        return True
    return all(sum(max(0,9-c[i][j]-(16-n)) for j in range(n) if i!=j)<=9 for i in range(n))

def compare(n,target,parents):
    with tempfile.TemporaryDirectory() as temporary:
        folder=Path(temporary)
        src,plain,pruned=[folder/(t+'.txt') for t in ('parents','plain','pruned')]
        admitted=[x for x in parents if admissible(x,n,True)]
        src.write_text(''.join(x+'\n' for x in admitted))
        for exe,out in [('enumerate',plain),('cap9',pruned)]:
            subprocess.run([str(ROOT/exe),str(n),str(target),str(2**64-1),str(src),'-',str(out)],check=True,capture_output=True,text=True)
        expected=[word for word in plain.read_text().splitlines() if admissible(word,n+1,False)]
        actual=pruned.read_text().splitlines()
        assert sorted(expected)==sorted(actual)
        return actual,{'order':n,'target':target,'parents':len(admitted),'unrestricted_extensions':len(plain.read_text().splitlines()),'cap_filtered_extensions':len(actual)}

if __name__=='__main__':
    from chain219 import inputs
    seeds=inputs()
    test=[seeds[x] for x in [0,1,15,93,218,382,711,905,1697,2298,3477,4238,5501,6020,7631,9784,12343,13576,13577,13713]]
    a,first=compare(13,219,test)
    # Include a productive fourteen-vertex fixture and a fifteen-vertex
    # fixture that actually reaches the cap-nine search at the final layer.
    with tempfile.TemporaryDirectory() as temporary:
        d=Path(temporary)
        old,middle,last=[d/(name+'.txt') for name in ('old','middle','last')]
        old.write_text(''.join(word+'\n' for word in seeds[80:120]))
        subprocess.run([str(ROOT/'cap9'),'13','219',str(2**64-1),str(old),'-',str(middle)],check=True,capture_output=True)
        subprocess.run([str(ROOT/'cap9'),'14','273',str(2**64-1),str(middle),'-',str(last)],check=True,capture_output=True)
        terminal=next(word for word in last.read_text().splitlines() if admissible(word,15,True))
    previous=''.join(bit for bit,e in zip(terminal,itertools.combinations(range(15),3),strict=True) if 14 not in e)
    b,second=compare(14,273,[previous]+a[::max(1,len(a)//16)])
    _,third=compare(15,336,[terminal]+b[::max(1,len(b)//12)])
    print(json.dumps([first,second,third],indent=2))

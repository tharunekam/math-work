"""Usage: python3 audit_archived_even.py ARCHIVE.csv COMPILED_SCANNER MAX_WIDTH"""

import csv
import json
import math
import subprocess
import sys


def triangle(i):
    return i * (i + 1) // 2


def ceil_index(x):
    i = (math.isqrt(8*x + 1) - 1) // 2
    return i + (triangle(i) < x)


def differences(x):
    s = str(x)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])) or '0')


def admissible(x):
    discr = 8*differences(x) + 1
    return math.isqrt(discr)**2 == discr


def check(indices,scanner,h):
    scale=10**h
    q=10**(h//2)
    members={triangle(i) for i in indices}
    old=sorted((child//scale,child) for child in members if child//scale in members)
    intervals=[]
    oversized=[]
    parents=trials=0
    for n in indices:
        if 4*n+2>=7*q:
            break
        parents+=1
        a=triangle(n)
        stop=(a+1)*scale
        if stop<=10**23:
            continue
        first=ceil_index(max(a*scale,10**23))
        last=ceil_index(stop)
        trials+=last-first
        if last>1<<62:
            for m in range(first,last):
                if admissible(triangle(m)):
                    oversized.append(m)
        else:
            intervals.append((first,last))
    data=''.join(f'{lo} {hi}\n' for lo,hi in intervals)
    run=subprocess.run([scanner],input=data,text=True,stdout=subprocess.PIPE,check=True)
    new_indices=[int(v) for v in run.stdout.split()]+oversized
    fresh=sorted((triangle(m)//scale,triangle(m)) for m in new_indices)
    for a,z in old+fresh:
        assert z//scale==a and admissible(a) and admissible(z)
    return dict(width=h,parents=parents,trials=trials,archived=old,new=fresh)


if __name__=='__main__':
    with open(sys.argv[1]) as source:
        indices=[int(r['input_index']) for r in csv.DictReader(source)]
    assert indices[0]==0 and len(indices)==147 and indices==sorted(set(indices))
    for h in range(14,int(sys.argv[3])+1,2):
        print(json.dumps(check(indices[1:],sys.argv[2],h)),flush=True)

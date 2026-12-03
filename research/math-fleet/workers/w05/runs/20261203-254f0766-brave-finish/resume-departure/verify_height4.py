"""Independent arithmetic replay for stage tables, using capped-binary normal forms."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
TAU={7:483,8:342,9:252,10:200,11:166,12:149,13:141,14:129,15:122,16:119,17:117}
SEARCH={7:(32,40),8:(32,24),9:(32,41),10:(32,82),11:(32,144),12:(32,258),13:(32,444),14:(32,817),15:(32,2113),16:(32,7073),17:(64,17834),18:(64,58759),19:(64,204740)}
SURVIVORS=[1189,1317,1321,1355,1357,1363,1365,1429,1451,1619,1621,1685,1707,1709]

@cache
def small(s,w):
    return [sum(1<<j for j in idx) for idx in combinations(range(s),w)]

@cache
def change(s,h):
    B=1<<s
    result={b*B+n for b in range(h+1) for w in range(h-b+1) for n in small(s,w)}
    return sorted(result)

def forbidden(s,cap):
    B=1<<s
    out=set()
    for w in (1,2,3):
        options=change(s,w)
        for n in small(s,w):
            v=(n&-n).bit_length()-1
            j=s-v
            if w==3 and (j<7 or 1000*n+TAU.get(j,116)*B>=700*B):
                continue
            l=bisect_right(options,n-cap)
            r=bisect_left(options,n+cap)
            out.update(abs(z-n) for z in options[l:r])
    out.discard(0)
    return sorted(out)

def replay_positions(exe,s,W,expected):
    e=change(s,3)
    d=forbidden(s,3*(1<<s)+W+1)
    data=' '.join(map(str,(len(e),*e,len(d),*d)))
    log=subprocess.run([exe,str(s),str(W),'3',str(expected)],input=data,text=True,capture_output=True,check=True).stdout
    match=re.fullmatch(r's=(\d+) W=(\d+) feasible=0 nodes=(\d+) ms=\d+\n',log)
    assert match and tuple(map(int,match.groups()))==(s,W,expected),log

def block_weights(E,W,d,shift):
    touched=set()
    maximum={}
    def count(c):
        return bisect_right(E,W-1-c)-bisect_left(E,-c)
    # Within each block the coverage maximum occurs either at the boundary or
    # at a left endpoint -e of at least one center-availability interval.
    last=-10**50
    for e in reversed(E):
        x,y=shift-e,shift+W-1-e
        lo,hi=x//d,y//d
        if hi>last:
            touched.update(range(max(last+1,lo),hi+1))
            last=hi
        maximum[lo]=max(maximum.get(lo,0),count(-e))
    return Counter(max(maximum.get(i,0),count(i*d-shift)) for i in touched)

def replay_duals():
    rows=json.loads((HERE/'height4_dual_rows.json').read_text())
    for s,W,d,shift,p,m,wanted in rows:
        K=2*(d-1-len(forbidden(s,d)))
        numer=p*K
        for weight,nb in block_weights(change(s,3),W,d,shift).items():
            k=(m*weight+p-1)//p
            numer+=(m*weight*k-p*k*(k-1)//2)*nb
        assert numer//m==wanted<W,(s,numer//m,wanted,W)
    return rows

def main():
    if __debug__ is False:
        raise ValueError('leave assertions enabled')
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'positions'
        subprocess.run(['c++','-std=c++20','-O3','-march=native',str(HERE/'h4_positions.cpp'),'-o',exe],check=True)
        for s,(W,n) in SEARCH.items():
            replay_positions(exe,s,W,n)
    rows=replay_duals()
    from28=Fraction(481660943,17179869184)
    charges={s:Fraction(W+6,1<<s) for s,(W,_) in SEARCH.items()}
    charges.update((s,Fraction(W+6,1<<s)) for s,W,*_ in rows)
    tail={j:sum(cost for s,cost in charges.items() if s>=j)+from28 for j in range(7,28)}
    starts=[]
    for r in SURVIVORS:
        t=next(i for i in range(1,r+1) if i.bit_count()==(r+i).bit_count())
        q=t&-t
        j=11-(q.bit_length()-1)
        assert t.bit_count()==4 and j>=10
        rest=t-q
        minrest=rest&-rest
        j3=11-(minrest.bit_length()-1)
        assert j3>=7
        room=1+Fraction(r-t,2048)
        assert room>Fraction(7,10)+tail[j]
        assert room>Fraction(TAU.get(j3,116),1000)
        starts.append([r,t,j,str(room)])
    print(json.dumps({'positions':len(SEARCH),'nodes':sum(n for w,n in SEARCH.values()),'duals':len(rows),'tail10':str(tail[10]),'initialFamilies':starts,'solverSHA256':hashlib.sha256((HERE/'h4_positions.cpp').read_bytes()).hexdigest()},indent=2))
if __name__=='__main__':main()

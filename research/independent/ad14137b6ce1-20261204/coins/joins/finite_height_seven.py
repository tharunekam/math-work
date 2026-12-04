"""Exact independent h=7 tail with smaller-height mask and fractional reserves."""
from fractions import Fraction as F
from pathlib import Path
from functools import cache
from math import comb, isqrt
import json

from finite_bins import dual_bound, histogram
from screen_finite_gates import read_bad
from wide_bin_moments import moments


BASE = Path(__file__).resolve().parent.parent


def rooms():
    def get(path):
        o=json.loads((BASE/path).read_bytes())['room']
        return {int(k):F(v) for k,v in o.items()}
    r3={k:F(x,1000) for k,x in enumerate([483,342,252,200,166,149,141,129,122,119,117,116],7)}
    r4=get('archive/audit/height4-tight-room.json')
    r5=get('archive/resume-departure/height5_corridor.json')
    r5.update(get('height5-improvement/height5-improvement-receipt.json'))
    r6=get('height6/height6-corridor-receipt.json')
    r6.update(get('height6-lower/lower-corridor-receipt.json'))
    return {3:r3, 4:r4, 5:r5, 6:r6}


def main():
    rs = rooms()
    def lower(q, j):
        r=rs[q]
        room=r[min(j,max(r))]
        return min(room,F(3,64)) if 64*q<=7*j else room
    future=F(3,64) # s>=64 at h=7 falls in the archived sparse cone.
    collected=[]
    for s in range(63,21,-1):
        m=6
        after_drop=max(lower(q, s-7+q+1) for q in range(3,7))
        M=sum((m-i+1)*comb(s,i) for i in range(m+1))
        D=(4**(2*m+1)-1)//3
        fingerprint=D+2*M*M+1
        first=F(fingerprint+(1 << 7),1 << s)+max(future,after_drop)
        best=(first,(s,0,0,0,fingerprint))
        for l,bad in read_bad(7).items():
            if not 1 <= l < s: continue
            if any(s-l+q-1 < min(rs[q]) for q in range(3,7)): continue
            after_mask = max(lower(q, s-l+q-1) for q in range(3,7)) + F(1 << (l+1), 1 << s)
            after_drop = max(lower(q, s-7+q+1) for q in range(3,7))
            for w in range(1,s):
                value=F((1 << w) + (1 << 7), 1 << s) + max(future,after_mask,after_drop)
                if best and value >= best[0]: break
                cs=histogram(s,6,l,w)
                M1,M2=moments(s,6,l,w)
                if M1 >= 1 << w: continue
                bound = M1+isqrt(4*bad*M2)
                if bound >= 1 << w and sum(k*v for k,v in cs.items()) < 1 << w:
                    bound=min(bound,dual_bound(cs,bad))
                if bound >= 1 << w: continue
                best=(value, (s,l,w,bad,bound));break
        if best[0]>2: break
        future,row=best
        print(s,'room',float(future),'l,w',row[1:3],flush=True)
        collected.append({'s':s,'l':row[1],'w':row[2],'bad':row[3],'bound':str(row[4]),'room':str(future)})
    dest=Path(__file__).with_name('finite-height-seven.json')
    dest.write_text(json.dumps({'scope':'height seven conditional on inherited corridor lemmas and prior finite receipts','rows':collected},indent=2)+'\n')


if __name__=='__main__':main()

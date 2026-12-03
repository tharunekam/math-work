"""Choose congruence classes minimizing small-prime survivors among odd Fibonacci shifts."""
import argparse
import json
import math
from pathlib import Path
import numpy as np
from scipy.fft import fft, ifft

def fib_shifts(limit):
    fibs = [0, 1, 1]
    while fibs[-1] <= limit:
        fibs.append(fibs[-1] + fibs[-2])
    odd_fibs = [x for x in fibs[2:] if x % 2]
    return sorted({x+y*y for x in odd_fibs for y in odd_fibs if x+y*y <= limit-3})

def initial_classes(shifts, width):
    modulus = 3*5*7*11*13*17
    h = np.bincount(np.asarray(shifts)%modulus, minlength=modulus)
    units = np.gcd(np.arange(modulus,dtype=np.int64),modulus)==1
    scores = np.rint(ifft(fft(h)*fft(units)).real).astype(int)
    ranked = np.lexsort((np.arange(modulus),scores))
    keep=ranked[:width]
    shifts=np.asarray(shifts,dtype=np.int64)
    slots=[(int(r),shifts[np.gcd(r-shifts,modulus)==1]) for r in keep]
    assert all(len(s)==scores[r] for r,s in slots)
    return modulus,slots,(int(scores.min()),int(scores.max()),int(np.count_nonzero(scores==scores.min())))

def extend(modulus, slots, p, width):
    picks = []
    for i,(r, shifts) in enumerate(slots):
        mult = np.bincount(shifts % p, minlength=p)
        for q in range(p):
            picks.append((len(shifts)-int(mult[q]), int(r+modulus*(((q-r)*pow(modulus,-1,p))%p)),i,q))
    picks.sort()
    return modulus*p,[(r, slots[i][1][slots[i][1]%p!=q]) for _,r,i,q in picks[:width]]

def main():
    a=argparse.ArgumentParser()
    a.add_argument('base',type=int);a.add_argument('name');a.add_argument('extensions',nargs='*',type=int)
    a.add_argument('--width',type=int,default=1536)
    args=a.parse_args()
    shifts=fib_shifts(args.base)
    m,slots,bounds=initial_classes(shifts,args.width)
    stages=[{'modulus':m,'all_initial_minmax_countmin':bounds,'width':len(slots)}]
    for p in args.extensions:
        m,slots=extend(m,slots,p,args.width)
        stages.append({'modulus':m,'best':len(slots[0][1]),'worst_kept':len(slots[-1][1]),'width':len(slots)})
    # For odd n coprime to 2, r if odd and r+m otherwise is the unique odd lift mod 2m.
    out=Path(args.name+'.txt')
    with out.open('w') as f:
        print(2*m,len(slots),file=f)
        for r, xs in slots:
            print(r if r%2 else r+m,len(xs),*xs,file=f)
    print(json.dumps({'base':args.base,'shifts':len(shifts),'stages':stages,'file':str(out)}))
if __name__=='__main__': main()

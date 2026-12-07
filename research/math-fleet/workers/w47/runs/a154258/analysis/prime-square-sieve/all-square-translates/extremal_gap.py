"""Find the strongest mandatory retreat of the prime below an exceptional square in the saved range."""
import argparse
import bisect
import json
import math
from pathlib import Path
import sympy

def main():
    command=argparse.ArgumentParser()
    command.add_argument('witnesses',type=Path)
    command.add_argument('output',type=Path)
    args=command.parse_args()
    low,high=1732051,2000000
    f=[0,1]
    while f[-1]<high**2: f.append(sum(f[-2:]))
    shifts=sorted({x+y*y for x in f[2:] if x<2*high for y in f[2:] if y*y<2*high and (x%2 or y%2) and x+y*y<=2*high})
    choices=[shifts[0:0],shifts[0:0]]
    for h in shifts:choices[h%2].append(h)
    table=args.witnesses.read_bytes();start=0;negative=[];total=0
    for m in map(int,sympy.primerange(low,high+1)):
        count=bisect.bisect_right(shifts,2*m)
        rootdata=table[start:start+2*count];start+=2*count
        square=m*m
        for h,i,j in zip(shifts,rootdata[::2],rootdata[1::2]):
            d=f[i]+f[j]**2-h
            if d>=2*m-1:
                p=square-d
                gap=m-math.isqrt(p)-1
                negative.append((d,m,h,i,j,gap))
        total+=count
    assert start==len(table) and len(negative)==270428 and total==8007072
    representations={}
    for i in range(2,len(f)):
        for j in range(2,len(f)):
            a=f[i]+f[j]**2
            if a<=2*high and (f[i]%2 or f[j]%2):
                representations.setdefault(a,(i,j))
    # The supplement is in root/offset order, just like the base witness table.
    supplement=bytearray()
    forced=[]
    escaped=0
    for d,m,h,i,j,gap in negative:
        skipped=m*m
        shift=next((a for a in choices[h%2] if a<h and sympy.isprime(skipped+h-a)),None)
        if shift is not None:
            supplement.extend(representations[shift]); escaped+=1;continue
        supplement.extend((0,0))
        t=m*m+h;p=m*m-d
        numerator={x+y*y for x in f[2:] if x<h+d for y in f[2:]
                   if y*y<h+d and x+y*y<h+d and (x%2 or y%2)}
        candidates=sorted({t-a for a in numerator if (t-a)%2})
        factors=[]
        for cand in candidates:
            fac=min(sympy.factorint(cand))
            assert 1<fac<cand and cand%fac==0
            factors.append([cand,int(fac)])
        assert sympy.isprime(p)
        forced.append(dict(m=m,h=h,n=t,original_indices=representations[h],i=i,j=j,prime=p,
           retreat=d,whole_square_intervals=gap,factored_larger_odd_residuals=factors))
    args.output.with_suffix('.bin').write_bytes(supplement)
    assert forced
    import fractions
    max_abs=max(forced,key=lambda x:x['retreat'])
    max_relative=max(forced,key=lambda x:fractions.Fraction(x['retreat'],2*x['m']-1))
    result={'points':total,'preceding_interval_negative':len(negative),'above_center_escape':escaped,
            'neither_neighboring_interval':len(forced),'forced_examples':forced,
            'largest_retreat':(max_abs['retreat'],max_abs['m'],max_abs['h']),
            'largest_ratio_to_preceding_width':(max_relative['retreat'],2*max_relative['m']-1,max_relative['m'],max_relative['h'])}
    args.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('points',total,'previous interval negative',len(negative),'above center',escaped,
         'both intervals negative',len(forced),'largest absolute',result['largest_retreat'],
         'largest ratio',result['largest_ratio_to_preceding_width'],flush=True)
if __name__=='__main__':main()

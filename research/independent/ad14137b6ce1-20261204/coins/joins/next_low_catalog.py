"""Exact finite low-dimension local gate with compact integer event sorting."""
import argparse
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json,numpy as np
from finite_bins import dual_bound
from h7_low_catalog import to_bitmap
from search_next_height import lower_tables


def catalog(h,s,bits,reserve,tables=None):
    m=h-1;R=lower_tables(h) if tables is None else tables;B=1<<s;L=1<<bits;cp=(1<<L)-1
    def room(q,j):
        if q<=2:return F(0)
        tab=R[q]
        if j<min(tab):return F(9)
        a=tab[min(j,max(tab))]
        return min(a,F(3,64)) if 64*q<=7*j else a
    limits=[[int(B*(reserve-room(q,s-e))) for e in range(bits)] for q in range(h)]
    ban=0;allv=[0];protected=[]
    for k in range(1,h):
        layer=[sum(1<<e for e in ds) for ds in combinations(range(bits),k)]
        allv+=layer
        pos=to_bitmap(allv,L);neg=to_bitmap((L-v for v in allv),L)
        count=0
        for v in layer:
            prefix=0;t=v
            for q in range(1,k+1):
                e=t.bit_length()-1;p=1<<e;prefix+=p;t-=p
                if (1<<q)*p>B or q>2 and prefix>=limits[q][e]:break
            else:
                count+=1;ban|=(pos>>v)|(neg>>(L-v))
        protected.append(count)
        print('layer',k,count,flush=True)
    return ban&cp,protected


@cache
def residuals(s,m):
    vals=[]
    for j in range(m+1):
        small=np.fromiter((sum(1<<e for e in ds) for ds in combinations(range(s),j)),dtype=np.int64)
        for b in range(m-j+1):vals.append(small+(b<<s))
    return np.sort(np.concatenate(vals))


def weights(s,m,W,d,shift):
    # x=-center, E masks. Entry events x=e-W+1 produce possible interior maxima.
    vals=residuals(s,m); ent=vals+1-W
    low=(ent+shift)//d;lo=int(low.min());hi=int((vals[-1]+shift)//d)
    starts=np.arange(lo,hi+1,dtype=np.int64)*d-shift
    bins=np.searchsorted(vals,starts+W)-np.searchsorted(vals,starts)
    cnt=np.arange(1,len(vals)+1,dtype=np.int64)-np.searchsorted(vals,ent)
    np.maximum.at(bins,low-lo,cnt)
    return Counter(map(int,bins[bins>0]))


def main():
    p=argparse.ArgumentParser()
    for key in ['h','s','bits','milli']:p.add_argument(key,type=int)
    args=p.parse_args();h,s,bits,k=args.h,args.s,args.bits,args.milli
    R=F(k,1000);ban,protected=catalog(h,s,bits,R);limit=1<<bits
    missing=(~ban)&((1<<limit)-1)&~1
    first=(missing&-missing).bit_length()-1 if missing else limit
    print('first',first,flush=True);rows=[]
    for e in [8,7,6,5,4]:
        W=1<<(s-e)
        for d in {first,max(1,first*3//4),max(1,first//2),1<<(first.bit_length()-1)}:
            bad=(missing&((1<<d)-1)).bit_count()
            best=min((dual_bound(weights(s,h-1,W,d,j*d//8),bad),j*d//8) for j in range(8))
            if best[0]<W:
                print('PASS',W,d,bad,best,flush=True)
                rows.append(dict(W=W,d=d,bad=bad,bound=best[0],shift=best[1]))
        if rows:break
    f=Path(__file__).with_name(f'catalog-h{h}-s{s}-b{bits}-r{k}.json')
    f.write_text(json.dumps(dict(s=s,h=h,bits=bits,reserve=str(R),protected=protected,first=first,rows=rows),indent=2)+'\n')


if __name__=='__main__':main()

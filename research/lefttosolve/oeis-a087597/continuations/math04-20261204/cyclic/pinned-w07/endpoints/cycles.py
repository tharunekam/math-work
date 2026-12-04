"""Inspect complete cyclic digit words for each square residue, independent of decimal prefixes."""
import argparse
import hashlib
import json
from math import gcd,isqrt
from pathlib import Path
import sys
import time

sys.set_int_max_str_digits(0)


def minimal_period(word):
    j=(word+word).find(word,1)
    return word[:j]


def inspect(c):
    q=c*c
    todo={5*a*a%q for a in range(q) if gcd(a,c)==1}
    cycles=0
    surviving=[]
    maxperiod=0
    while todo:
        r=next(iter(todo))
        a=r
        word=[]
        while True:
            todo.discard(r)
            digit,r=divmod(10*r,q)
            word.append(digit)
            if r==a:break
        cycles+=1
        cyclic=''.join(str(abs(x-y)) for x,y in zip(word,word[1:]+word[:1]))
        shortest=minimal_period(cyclic)
        maxperiod=max(maxperiod,len(shortest))
        n=int(shortest)
        m=10**len(shortest)-1
        den=m//gcd(n,m)
        if isqrt(den)**2==den:
            surviving.append({'residue':a,'word_period':len(word),'diff_period':len(shortest),
                              'diff_cycle':shortest[:50],'denominator_digits':len(str(den))})
    return dict(c=c,cycles=cycles,surviving=surviving,max_diff_period=maxperiod)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--cmin',type=int,default=3)
    p.add_argument('--cmax',type=int,default=100)
    p.add_argument('--out',required=True)
    args=p.parse_args()
    with open(args.out,'w') as f:
        for c in range(args.cmin,args.cmax+1):
            if gcd(c,10)!=1:continue
            row=inspect(c)
            print(json.dumps(row),file=f,flush=True)
            if row['surviving'] or c%20==1:
                print(c,row['cycles'],row['surviving'][:6],flush=True)

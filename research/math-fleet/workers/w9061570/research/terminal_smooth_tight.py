"""All multiplicities at one prescribed largest prime by a units-constrained residue join."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
from math import prod
import json
from meet_factors import PRIMES, search
from smooth_frontier import exponent_bounds

def configurations(block, other, required, bounds, q, e, leading=False, head_gain=None):
    arrays=[]
    for p in block:
        rows=[] if p in required else [(1,0,0)]
        for a in range(1,bounds[p]+1):
            digits=str(p)+str(a); rows.append((p**a,int(digits),len(digits)))
        arrays.append(rows)
    terminal=str(q)+str(e)
    qpower=q**e
    remain=[]
    for j in range(len(block)+1):
        free=block[j:]+other
        remain.append((qpower*prod(free),10**(len(terminal)+sum(len(str(p))+1 for p in free))))
    out=[]
    def visit(i,n,c,width,t):
        a,b=remain[i]
        gn,gd=head_gain if head_gain else (1,1)
        bound_width=c+1 if leading else t
        if n*a*gd>=bound_width*b*gn:return
        if i==len(block):
            out.append((n,c,width));return
        for power,code,k in arrays[i]:
            w=10**k
            visit(i+1,n*power,c*w+code,width+k,t*w)
    visit(0,1,0,0,1)
    return out

def run(q):
    lower=[p for p in PRIMES if p<q]; assert q in PRIMES
    max_e=exponent_bounds(lower+[q])[-1]
    rows=[];allhits=[]
    for e in range(1,max_e+1):
        required={p for p in (2,5)if e%p==0}
        primes=[p for p in lower if p not in (2,5) or p in required]
        bounds=dict(zip(primes+[q],exponent_bounds(primes+[q])))
        if e>bounds[q]:continue
        split=max(3,min(5,(len(primes)-1)//2))
        left,right=primes[:split],primes[split:]
        assert all(p>5 for p in right)
        prefix=configurations(left,right,required,bounds,q,e,leading=True)
        top=(0,1)
        for n,c,w in prefix:
            if (c+1)*top[1]>top[0]*n:top=(c+1,n)
        suffix=configurations(right,[],required,bounds,q,e,head_gain=top)
        digits=str(q)+str(e);w=10**len(digits);a=q**e
        tails=[(n*a,c*w+int(digits),k+len(digits))for n,c,k in suffix]
        del suffix
        hits,count=search(prefix,tails)
        rows.append(dict(e=e,forced_prefix_primes=sorted(required),optional_support=primes,prefixes=len(prefix),suffixes=len(tails),whole_residues=count,hits=hits))
        print(q,e,len(prefix),len(tails),count,len(hits),flush=True)
        allhits.extend(hits)
    return dict(largest_prime=q,unconditional_exponent_cap=max_e,rows=rows,fixed_points=allhits)

if __name__=='__main__':
    parser=ArgumentParser();parser.add_argument('prime',type=int);parser.add_argument('output');args=parser.parse_args()
    Path(args.output).write_text(json.dumps(run(args.prime),indent=2)+'\n')

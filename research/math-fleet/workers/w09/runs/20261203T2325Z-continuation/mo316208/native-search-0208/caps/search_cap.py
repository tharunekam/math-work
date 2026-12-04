"""Exact-cover search for a finite symbolic high cap of the specified period-eight bulk."""
import argparse
import collections
import fractions
import json
import pathlib
import random
import subprocess
import sys
import time

HERE=pathlib.Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'template'))
from tiles import tile_library
from tail_masks import mask_before,normalized,reflected_packet

def goal(C,sink=0):
    cut=C-23
    mask=mask_before(cut,C%8)
    slots={(q,k)for q in range(cut)for k in [0,1]}
    slots.discard((sink,0)) if sink is not None else None
    for bit in range(mask.bit_length()):
        if mask&(1<<bit):slots.add((cut+bit//2,bit%2))
    if sink is not None:slots.discard((sink,0))
    return sorted(slots)

def candidates(C,even,odd,flux,need):
    slots=set(need);n=max(q for q,k in slots)
    found=[]
    for denom,lib in [(1,even),(2,odd)]:
        for signs in lib:
            R=abs(signs[-1]);width=(2*R)//denom
            for orientation in [-1,1]:
                base=[((R+orientation*d)//denom,(R-orientation*d)//denom) for d in signs]
                for start in range(n-width+1):
                    es=[(a+start,b+start)for a,b in base]
                    if any((a,0)not in slots or(b,1)not in slots for a,b in es):continue
                    f=sum((a%2==0)-(b%2==0) for a,b in es)
                    if flux and f not in [-4,0]:continue
                    found.append((es,f))
    return found

def verify(C,edges,sink=0):
    target=goal(C,sink);ls=[(a,0)for a,b in edges]+[(b,1)for a,b in edges]
    assert sorted(ls)==target
    groups=collections.defaultdict(fractions.Fraction)
    for a,b in edges:groups[a+b]+=fractions.Fraction(1,a-b)
    assert not any(groups.values())
    return True

def main():
    p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--r',type=int,default=30);p.add_argument('--k',type=int,default=5);p.add_argument('--all-flux',action='store_true');p.add_argument('--full-even');p.add_argument('--full-odd');p.add_argument('--seconds',type=int,default=8);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',required=True);args=p.parse_args()
    even=json.load(open(args.full_even)) if args.full_even else tile_library(args.r,args.k)
    odd=json.load(open(args.full_odd)) if args.full_odd else tile_library(2*args.r+1,args.k,True)
    for C in args.Cs:
        begin=time.monotonic();req=goal(C);nd={s:i+1 for i,s in enumerate(req)}
        exactflux=not args.all_flux
        assert sum((a%2==0)*(1 if k==0 else -1)for a,k in req)==-4
        rows=candidates(C,even,odd,exactflux,req);rs=[]; fluxrows=0
        for es,f in rows:
            cs=[nd[x]for a,b in es for x in [(a,0),(b,1)]]
            if exactflux and f:cs.append(len(req)+1);fluxrows+=1
            rs.append([len(cs),len(es),*cs,*(q for e in es for q in e)])
        random.Random(args.seed).shuffle(rs)
        head=[max(a for a,k in req)+1,len(req)+int(exactflux),args.seconds,len(rs)]
        msg='\n'.join(' '.join(map(str,x)) for x in [head,*rs])+'\n'
        z=subprocess.run([str(HERE/'cap-dlx')],input=msg,text=True,capture_output=True,check=True).stdout.splitlines()
        status,nodes=z[0].split();r=dict(C=C,required=len(req),rows=len(rs),one_negative_flux=exactflux,fluxrows=fluxrows,k=args.k,r=args.r,full_even=args.full_even,full_odd=args.full_odd,status=status,nodes=int(nodes),seconds=round(time.monotonic()-begin,3))
        if status=='SAT':
            edges=[list(map(int,l.split())) for l in z[1:]];verify(C,edges);r['edges']=edges
            (HERE/('candidate-'+str(C)+'.json')).write_text(json.dumps(r,indent=2)+'\n')
        line=json.dumps({k:v for k,v in r.items()if k!='edges'});print(line,flush=True)
        with open(args.log,'a')as out:print(line,file=out)
if __name__=='__main__':main()

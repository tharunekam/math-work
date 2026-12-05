"""Find a small periodic row mask with a valid unit-propagation proof per clause.

The mask only guides search. Lean replays the selected unit clauses with its
certified RUP checker. Every candidate mask is checked before being retained.
"""
import argparse
from collections import Counter
import json
import multiprocessing as mp
from pathlib import Path
import sys
from time import monotonic
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'lean'))
from assemble import read_certificate
from propagation import prepare

def propagate(j, allowed, policy=0):
    live = ((1 << j)-1) & allowed
    planes=counts.copy()
    falsified=0
    def assign(lit):
        nonlocal live, falsified
        if falsified >> lit & 1: return
        falsified |= 1 << lit
        live &= ~occ[lit^1]
        b = occ[lit]&live
        for k,word in enumerate(planes):
            planes[k]=word^b
            b &= ~word
    for l in rows[j]:assign(l)
    for step in range(len(occ)+1):
        cand=live
        for x in planes[1:]:cand &= ~x
        conflicts=cand & ~planes[0]
        if conflicts:return step + 1
        if not cand:return None
        preferred=cand & priorities[policy] if policy else 0
        i=(preferred or cand).bit_length()-1
        for lit in rows[i]:
            if not (falsified>>lit & 1):
                assign(lit^1);break
        else:raise ValueError('invalid unit index')
    raise ValueError('exhausted propagation')

def pattern(mask):return mask*repeat

def optimize(j):
    hist=Counter(h%width for h in refs[j-n])
    mask=sum(1<<x for x in hist)
    best=propagate(j,pattern(mask))
    if best is None:raise ValueError(('initial proof missing',j))
    # Try removing infrequent buckets first. Failure keeps the earlier witness.
    # If two successful masks have the same length, prefer the sparser mask.
    for b,_ in sorted(hist.items(),key=lambda kv:(kv[1],kv[0]))[:drop_attempts]:
        trial=mask ^ (1<<b)
        length=propagate(j,pattern(trial))
        if length is not None and length <= best:
            mask,best=trial,length
    choice=0
    for policy in range(1,4):
        length=propagate(j,pattern(mask),policy)
        if length is None:raise ValueError(('policy lost conflict',j))
        if length<best:best,choice=length,policy
    return j,mask,choice,best

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--width',type=int,default=32);p.add_argument('--stride',type=int,default=1)
    p.add_argument('--drop-attempts',type=int,default=32);p.add_argument('--jobs',type=int,default=4);p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int)
    args=p.parse_args()
    atoms,rows,refs=read_certificate(args.certificate);n=len(rows)-len(refs)
    occ,counts=prepare(rows,2*len(atoms));width=args.width;drop_attempts=args.drop_attempts
    repeat=((1<<((len(rows)+width-1)//width*width))-1)//((1<<width)-1)
    priorities=[0]+[sum(1<<j for j in range(len(rows)) if j%4==v) for v in [0,1,2]]
    jobs=range(n+args.start,min(len(rows),n+args.stop) if args.stop else len(rows),args.stride)
    t=monotonic();total=0
    with mp.get_context('fork').Pool(args.jobs) as pool, args.out.open('w') as f:
        for z,record in enumerate(pool.imap(optimize,jobs,chunksize=4),1):
            f.write(json.dumps(record)+'\n'); total+=record[-1]
            if z%100==0:f.flush()
    print('rows',len(jobs),'steps',total,'seconds',monotonic()-t)

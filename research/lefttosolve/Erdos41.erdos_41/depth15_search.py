"""Resume exhaustive, strict depth-15 optimization over deterministic five-term shards."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import subprocess

FIRST_ROW = [0,1,8,31,48,134,169,258,446,660,671,1130,1448,1865,2254]
INITIAL = Fraction(1865,2744)


def b3(row):
    sums = list(map(sum, combinations_with_replacement(row, 3)))
    return len(set(sums)) == len(sums)


def cost(row):
    return max(Fraction(x,i**3) for i,x in enumerate(row,1))


def shards():
    rows = [(0,)]
    for i in range(2,6):
        cap = (INITIAL.numerator*i**3-1)//INITIAL.denominator
        rows = [r+(x,) for r in rows for x in range(r[-1]+1,cap+1) if b3(r+(x,))]
    # The digest makes execution order independent of standard-library PRNG versions.
    return sorted(rows,key=lambda r:sha256(bytes(r)).digest())


def verify_row(row):
    assert len(row)==15 and row[0]==0 and row==sorted(set(row)) and b3(row)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--executable',default='./depth15_seed')
    parser.add_argument('--state',type=Path,default=Path('depth15-run.json'))
    parser.add_argument('--count',type=int,default=None)
    args=parser.parse_args()
    verify_row(FIRST_ROW)
    assert cost(FIRST_ROW)==INITIAL
    seeds=shards()
    pool_digest=sha256(b''.join(bytes(s) for s in seeds)).hexdigest()
    if args.state.exists():
        state=json.loads(args.state.read_text())
        assert state['seed_pool_sha256']==pool_digest and state['seed_total']==len(seeds)
    else:
        state={'seed_pool_sha256':pool_digest,'seed_total':len(seeds),'next_seed':0,
               'best':str(INITIAL),'row':FIRST_ROW,'visited':0,'complete':False}
    verify_row(state['row'])
    bound=cost(state['row'])
    assert bound==Fraction(state['best']) and 0<=state['next_seed']<=len(seeds)
    start=state['next_seed']
    stop=len(seeds) if args.count is None else min(len(seeds),start+args.count)
    if args.count is not None and args.count<0: raise ValueError('count must be nonnegative')
    for index in range(start,stop):
        seed=seeds[index]
        result=subprocess.run([args.executable,str(bound.numerator),str(bound.denominator),
                               *map(str,seed)],check=True,text=True,capture_output=True)
        lines=result.stdout.strip().splitlines()
        assert len(lines) in (1,2)
        state['visited']+=int(lines[0])
        if len(lines)==2:
            row=list(map(int,lines[1].split()))
            verify_row(row)
            assert tuple(row[:5])==seed and cost(row)<bound
            bound=cost(row)
            state.update(best=str(bound),row=row)
            print('improved',index+1,bound,row,flush=True)
        state.update(next_seed=index+1,complete=(index+1==len(seeds)))
        temp=args.state.with_suffix('.tmp')
        temp.write_text(json.dumps(state,indent=2)+'\n')
        temp.replace(args.state)
        if (index+1)%100==0: print('completed',index+1,'of',len(seeds),'best',bound,flush=True)


if __name__=='__main__':
    main()

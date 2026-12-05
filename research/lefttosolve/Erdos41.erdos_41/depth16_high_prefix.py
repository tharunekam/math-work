"""Search disjoint five-prefixes outside the 13/20 exhaustive decision for better 16-point rows."""
import argparse
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import time
from depth15_search import b3, cost
from depth16_strict import BASE, PROBLEM, FLAGS

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stage', type=Path)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--count', type=int, default=96)
    parser.add_argument('--incumbent-file',type=Path,help='verified upper-witness receipt containing a row')
    args=parser.parse_args()
    args.stage.mkdir(parents=True,exist_ok=True)
    threshold=Fraction(7,10)
    pool=[(0,)]
    for i in range(2,6):
        cap=(threshold.numerator*i**3-1)//threshold.denominator
        pool=[r+(x,) for r in pool for x in range(r[-1]+1,cap+1) if b3(r+(x,))]
    pool=sorted((r for r in pool if cost(r)>=BASE),
                key=lambda r:sha256(b'w48-rank16-expanded-prefix-v1'+bytes(r)).digest())
    source=(PROBLEM/'depth15_seed.cpp').read_text()
    source=source.replace('constexpr int length = 15;', 'constexpr int length = 16;')
    source=source.replace('constexpr int maximum_value = 2800;', 'constexpr int maximum_value = 3000;')
    cpp=args.stage/'depth16-local.cpp'
    cpp.write_text(source)
    exe=args.stage/'depth16-local'
    subprocess.run(['c++', *FLAGS,str(cpp),'-o',str(exe)],check=True)
    best=threshold
    total=0
    records=[]
    witness=None
    if args.incumbent_file is not None:
        witness=json.loads(args.incumbent_file.read_text())['row']
        assert len(witness)==16 and witness==sorted(set(witness)) and witness[0]==0 and b3(witness)
        best=cost(witness)
        assert best<threshold
    initial_witness=witness
    started=time.monotonic()
    for i in range(args.start,min(args.start+args.count,len(pool))):
        root=pool[i]
        v=subprocess.run([str(exe),str(best.numerator),str(best.denominator),*map(str,root)],
                         check=True,capture_output=True,text=True).stdout.splitlines()
        n=int(v[0])
        total+=n
        if len(v)==2:
            s=list(map(int,v[1].split()))
            assert len(s)==16 and tuple(s[:5])==root and s==sorted(set(s)) and b3(s) and cost(s)<best
            best=cost(s)
            witness=s
            print('WITNESS',i,best,s,flush=True)
        records.append({'index':i,'seed':root,'visited':n})
        receipt={'scope':'selected five-prefix subtrees outside the strict 13/20 pool',
                 'seed_pool_strict_bound':str(threshold),'initial_witness':initial_witness,
                 'strict_initial_bound':str(cost(initial_witness) if initial_witness else threshold),'pool_size':len(pool),
                 'pool_sha256':sha256(b''.join(map(bytes,pool))).hexdigest(),
                 'search_source_sha256':sha256(source.encode()).hexdigest(),
                 'range':[args.start,i+1],'nodes':total,'bound':str(best),'row':witness,
                 'active_seconds':round(time.monotonic()-started,3),'seeds':records}
        (args.stage/'progress.json').write_text(json.dumps(receipt,indent=2)+'\n')
        if (i+1-args.start)%16==0:
            print(f'through {i+1} nodes={total} incumbent={best}',flush=True)

if __name__=='__main__':
    main()

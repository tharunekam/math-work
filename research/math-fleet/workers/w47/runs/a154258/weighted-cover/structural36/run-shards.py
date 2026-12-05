"""Replay one independent slice of the 384 fixed small-prime residue choices."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import subprocess

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('binary',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--shard',type=int,required=True)
    ap.add_argument('--total',type=int,required=True)
    args=ap.parse_args()
    assert 0<=args.shard<args.total
    binary=args.binary.resolve()
    root=Path(__file__).resolve().parent
    matrix=[(root/'data'/f'ninewide-{s}.txt').read_bytes() for s in range(2)]
    hashes=[sha256(m).hexdigest() for m in matrix]
    assert hashes==['9cfd1bf8fbe58bac8d0b73e94dfea77049519cbc7f13ce0fe06a32e16d620c6c','765eef34c7735e672f52e9cedfb3a54b8d04ac086b103cdbe3542fcb26ec9cfa']
    profile=root/'data/period-profiles.txt'
    profile_hash=sha256(profile.read_bytes()).hexdigest()
    source_hash=sha256((root/'structural-count.cpp').read_bytes()).hexdigest()
    args.output.mkdir(parents=True,exist_ok=True)
    cases=list(product(range(2),range(-1,3),range(-1,5),range(-1,7)))
    cases.sort(key=lambda c:(sum(x<0 for x in c[1:]),sum(c[1:]),c))
    def check(c):
        side,three,five,seven=c
        r=subprocess.run([str(binary),'36',str(three),str(five),str(profile),str(seven)],input=matrix[side],capture_output=True,check=True)
        budget,v3,v5,ok,nodes,cuts=map(int,r.stdout.split())
        assert (budget,v3,v5)==(36,three,five) and not r.stderr and ok in (0,1)
        row=dict(parity=side,three=three,five=five,seven=seven,budget=36,feasible=bool(ok),nodes=nodes,cuts=cuts,matrix_sha256=hashes[side],profile_sha256=profile_hash,solver_sha256=source_hash)
        (args.output/('_'.join(map(str,c))+'.json')).write_text(json.dumps(row)+'\n')
        return row
    with ThreadPoolExecutor(2) as pool:
        for r in pool.map(check,cases[args.shard::args.total]):
            print(json.dumps(r),flush=True)

if __name__=='__main__':
    main()

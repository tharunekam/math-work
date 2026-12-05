"""Profile the historical Global upper bound with and without its last Fermat screen."""
import argparse
import gzip
import json
import hashlib
from pathlib import Path
import sys
from bisect import bisect_left

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('root', type=int, choices=[38393,590550])
parser.add_argument('--limit', type=int)
parser.add_argument('--evidence', type=Path, default=base,
                    help='Extracted audit directory containing read_next11_slice.py and region-cache')
parser.add_argument('--w43', type=Path, default=base.parent/'work43',
                    help='W43 run directory containing generator and search_acceleration')
parser.add_argument('--masks', type=Path, default=base/'zero-strong-results',
                    help='Strong coverage directory containing the all-ROOT.tsv or .tsv.gz files')
parser.add_argument('--output', type=Path, default=base/'global-zero-results')
args = parser.parse_args()
search = args.w43.resolve()
sys.path[:0] = [str(args.evidence.resolve()), str(search/'generator'), str(search/'search_acceleration')]
from candidate_window_v9 import WindowModel
from read_next11_slice import load

arith = (search/'generator/SevenArith.snapshot.lean').read_text()
models = [WindowModel('high', arith, 2**21, 7,16,8,True,True, mersenne_odd_tail=True,
                      mersenne_window=True, reserved_none=True,residue_modulus=1155) for _ in range(2)]
models[0].fermat = False
mask_file = args.masks / f'all-{args.root}.tsv'
mask_text = mask_file.read_text() if mask_file.exists() else gzip.decompress(
    mask_file.with_suffix('.tsv.gz').read_bytes()).decode('ascii')
flags = {int(key):int(value) for key,value in (line.split() for line in mask_text.splitlines())}
count = 0
histogram = [[0]*16, [0]*16]
rows = []
for node, support, frontier, lower, upper, labels, children in load(args.root):
    if node not in flags:
        continue
    params = models[0].params(support)
    successors, product, anchors, capacity = params
    candidates = models[0].range_candidates(support, anchors, successors, frontier, upper)
    known = set(support)
    covered = []
    good = []
    for model in models:
        model.window_X = support
        model.window_bounds = (frontier, upper)
        model.primes = [p for p in candidates if not model.skip(p, known, successors, product)]
        model.entries = [(p,tuple(j for j,anchor in enumerate(anchors) if (p+1)%anchor==0),model.cached_weight(p)) for p in model.primes]
        model.three_capacity = max(0,capacity-int(not any(model.seed(p) for p in support)))
        model.lhs = (2**256+1)*2188*successors
        model.rhs = 2*2**256*2187*product
        good.append(model.sharp(support,params,lower,upper))
        covered.append(set(model.primes[:bisect_left(model.primes,lower)]) <= set(labels))
    assert good[1] and covered[1], (node,good,covered)
    mask = int(good[0])+2*int(good[1])+4*int(covered[0])+8*int(covered[1])
    histogram[int(not bool(children))][mask]+=1
    rows.append(f'{node} {mask}\n')
    count+=1
    if args.limit is not None and count>=args.limit:break
result=''.join(rows).encode('ascii')
summary={'root':args.root,'states':count,'histogram_internal_and_leaves':histogram,'rows_sha256':hashlib.sha256(result).hexdigest()}
if args.limit is None:
    assert count==len(flags)
    dest=args.output;dest.mkdir(parents=True,exist_ok=True)
    (dest/f'{args.root}.tsv').write_bytes(result)
    (dest/f'{args.root}.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary),flush=True)

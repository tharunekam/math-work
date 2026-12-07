"""Replay the spacing proofs, optionally reproducing the 407,526,539-state prefix census."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from rank_rows import branch_data, spacing, initial_tags

HERE = Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--replay', action='store_true')
args=parser.parse_args()
if args.replay:
    src=HERE/'cap-prefix-branches.cpp'
    assert sha256(src.read_bytes()).hexdigest()=='abc0b126d21afeed1dd1eb509a393c1136414e3666643b8134e2e28dd3a421a9'
    with TemporaryDirectory() as where:
        binary=Path(where)/'census'
        subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(binary)],check=True)
        replay=subprocess.check_output([str(binary),'16'])
        assert replay==(HERE/'cap-prefix-branches16.tsv').read_bytes()
valid=spacing();data=branch_data();numbers=[r for r in (HERE/'cap-prefix-branches16.tsv').read_text().splitlines() if not r.startswith('#')]
counts=[sum(int(x.split(';')[-1].split()[i]) for x in numbers) for i in range(12)]
print(json.dumps({'classes':len(data),'bounds_by_rank':list(map(max,zip(*(u for _,u in data)))),
   'initial_inequalities':sum(1 for _ in initial_tags()),'verified_diameters':len(valid),
   'admissible_counts_sizes_5_to_16':counts,'recomputed_census':args.replay},sort_keys=True))

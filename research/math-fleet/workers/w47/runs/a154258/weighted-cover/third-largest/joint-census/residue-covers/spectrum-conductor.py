"""Check every maximal conductor of weighted rank at most six in both parities."""
from argparse import ArgumentParser
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json

here = Path(__file__).resolve().parent
parser = ArgumentParser(description=__doc__)
parser.add_argument('--source-root', type=Path, default=here / '../../../..')
args = parser.parse_args()
root = args.source_root.resolve()
period_source = root / 'period-upper'
spec = spec_from_file_location('verify_core', period_source / 'verify-core.py')
verify = module_from_spec(spec)
spec.loader.exec_module(verify)

def normalized_spectrum(k):
    possible = set()
    odd_primes = [p for p in range(3,2*k+2,2) if all(p%d for d in range(2,p))]
    def collect(value, budget, index):
        if index == len(odd_primes):
            possible.add(value)
            return
        p = odd_primes[index]
        while budget >= 0:
            collect(value, budget, index+1)
            value *= p
            budget -= (p-1)//2
    collect(1, k-1, 0)
    for power in range(1,k+1):
        collect(2**power, k-power, 0)
    return possible

all_m = normalized_spectrum(6)
maximal = sorted(m for m in all_m if not any(t>m and t%m==0 for t in all_m))
small = json.loads((period_source / 'period-table-480.json').read_text())
large = json.loads((here / 'pisano-spectrum-six.json').read_text())
large_periods = {row['T'] for row in large['periods']}
possible_large = {t for m in maximal for t in range(481,6*m+1) if 6*m%t==0}
assert possible_large == large_periods and small['limit']==480
all_primes = dict((int(p),t) for p,t in small['periods'])
for row in large['periods']:
    for p in row['primes']:
        assert int(p) not in all_primes
        all_primes[int(p)] = row['T']

n, seed = 8192, 35117
results = []
for parity in [0,1]:
    s,t = verify.pair_sample(n,parity,seed)
    union = {p for p,period in all_primes.items() if any(6*m%period==0 for m in maximal)}
    columns = {p:verify.residue_labels(p,all_primes[p],s,t) for p in sorted(union)}
    for m in maximal:
        pool = [p for p in sorted(union) if 6*m%all_primes[p]==0]
        proof = verify.exclude([columns[p] for p in pool],n,20000)
        results.append({'M':m,'parity':parity,'prime_count':len(pool),'feasible':False,**proof})
result = {'normalized_periods':len(all_m),'maximal_conductors':maximal,'union_prime_count':len(union),
          'total_catalogue':len(all_primes),'samples':n,'seed':seed,'results':results}
print(json.dumps(result,indent=2))

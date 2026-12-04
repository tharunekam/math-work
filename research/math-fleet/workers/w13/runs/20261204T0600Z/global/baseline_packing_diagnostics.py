#!/usr/bin/env python3
"""Verify strengthened residue packs including every actual small divisor."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

from divisor_packing_diagnostics import divisors


def main():
    directory=Path(__file__).parent
    main_source=directory/'mass_diagnostics.json'
    smooth_source=directory/'smooth_mass_endpoint_rows.json'
    endpoints=json.loads(main_source.read_text())['results']
    endpoints.append(json.loads(smooth_source.read_text()))
    results=[]
    for endpoint in endpoints:
        n=endpoint['n']
        divisor_rows=[divisors(row['factorization']) for row in endpoint['rows']]
        certificates=[]
        pair_only_windows=[]
        for K in range(1,129):
            D=sorted({d for row in divisor_rows[:K] for d in row if K<d and d*d<n-K})
            B=max([K,*D])
            if B*B>=n-K:continue
            assert all(K<d<=B and 0<n%d<=K for d in D)
            small_counts=[sum((n-k)%d==0 for d in range(1,K+1)) for k in range(1,K+1)]
            A=sum(small_counts)
            floor_count=sum((n-1)//d-(n-K-1)//d for d in range(1,K+1))
            assert A==floor_count
            universal=sum(K//d for d in range(1,K+1))
            assert universal<=A
            pair_margin=4*(len(D)+K)-K*(K+5)
            if pair_margin>0:pair_only_windows.append(K)
            margin=4*(len(D)+A)-K*(K+5)
            floor_margin=4*(len(D)+universal)-K*(K+5)
            if margin<=0:continue
            mass=endpoint['rows'][K-1]['mass']
            assert 2*(len(D)+A)<=mass
            certificates.append({'K':K,'B':B,'D_count':len(D),'D':D,
                                 'small_divisor_count_by_shift':small_counts,
                                 'small_divisor_count_total':A,
                                 'universal_floor_baseline':universal,
                                 'strengthened_margin':margin,'universal_floor_margin':floor_margin,
                                 'actual_mass':mass})
        first=certificates[0] if certificates else None
        first_floor=next((c for c in certificates if c['universal_floor_margin']>0),None)
        result={'n':n,'first_pair_only_K':pair_only_windows[0] if pair_only_windows else None,
                'first_small_baseline_certificate':first,
                'first_universal_floor_certificate':first_floor,
                'searched_window_lengths':[1,128]}
        results.append(result)
        print(json.dumps({'n':n,'first_pair_only_K':result['first_pair_only_K'],
                          'first_small_baseline_K':first and first['K'],
                          'first_floor_baseline_K':first_floor and first_floor['K'],
                          'D_count':first and first['D_count'],
                          'small_count':first and first['small_divisor_count_total']}),flush=True)
    record={'created_at':datetime.now(timezone.utc).isoformat(),
            'scope':'Sparse integer-verified strengthened packing certificates, not uniform estimates or a root proof.',
            'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
            'input_sha256':{p.name:sha256(p.read_bytes()).hexdigest() for p in (main_source,smooth_source)},
            'results':results}
    target=directory/'baseline_packing_diagnostics.json'
    target.write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({'saved':str(target),'certified_count':sum(r['first_small_baseline_certificate'] is not None for r in results)}))


if __name__=='__main__':main()

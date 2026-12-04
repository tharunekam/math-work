"""Replay the unrestricted finite MO316208 prefix independently in integer arithmetic."""

import hashlib
import json
from math import lcm
from pathlib import Path


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def check_path(n, path):
    if not isinstance(path,list) or len(path)!=n:
        raise ValueError(f'n={n}: wrong path length')
    seen=0
    for x in path:
        if type(x) is not int or not 1<=x<=n or seen & (1<<x):
            raise ValueError(f'n={n}: range or uniqueness failure for {x!r}')
        seen |= 1<<x
    if seen != (1<<(n+1))-2:
        raise ValueError(f'n={n}: incomplete permutation')
    differences=[(path[i]-path[i+1])*(path[i]+path[i+1]) for i in range(n-1)]
    denominator=lcm(*map(abs,differences))
    numerator=sum(denominator//delta for delta in differences)
    if numerator:
        raise ValueError(f'n={n}: rational sum has numerator {numerator} over {denominator}')
    return denominator


def main():
    folder=Path(__file__).resolve().parents[1]/'prefix'
    author_raw=(folder/'finite129-257-receipt.json').read_bytes()
    author=json.loads(author_raw)
    target=(folder/'input/registered-statement.lean').read_bytes()
    interval=range(129,258)
    files=folder/'witnesses129-257'
    expected={f'n{n}.json' for n in interval}
    assert {p.name for p in files.glob('*.json')} == expected
    records=[]
    for n in interval:
        filename=f'n{n}.json'
        raw=(files/filename).read_bytes()
        witness=json.loads(raw)
        assert type(witness['n']) is int and witness['n']==n
        denominator=check_path(n,witness['path'])
        records.append({'n':n,'path':'witnesses129-257/'+filename,'sha256':digest(raw),
                        'terms':n-1,'positive_lcm':denominator,'scaled_numerator':0})
    # Author metadata is checked only after replay. The independent checks use
    # none of the claimed weights, stored replay booleans or generator logic.
    assert [(r['n'],r['path'],r['sha256']) for r in records] == [
        (r['n'],r['path'],r['sha256']) for r in author['results']]
    print(json.dumps({'reviewer_sha256':digest(Path(__file__).read_bytes()),
                      'registered_statement_sha256':digest(target),'author_manifest_sha256':digest(author_raw),
                      'scope':'Unrestricted endpoints, finite interval n=129 through 257 inclusive.',
                      'count':len(records),'edge_terms':sum(r['terms'] for r in records),
                      'permutation_test':'Strict integer range, duplicate bitmask and bitwise equality with 1..n.',
                      'sum_test':'D=lcm of actual absolute adjacent square differences, exact integer sum of D/delta.',
                      'all_scaled_numerators_zero':True,'lean_check':False,'all_n_theorem':False,
                      'results':records},indent=2))


if __name__=='__main__':main()

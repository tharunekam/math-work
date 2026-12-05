"""Reconstruct every learned clause and its local RUP check from unordered parents."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
from time import monotonic

def masks(row):
    p=n=0
    for lit in row:
        if lit%2:p |= 1 << (lit//2)
        else:n |= 1 << (lit//2)
    return p,n

def verify(data):
    start=monotonic()
    with gzip.open(data,'rt') as f:q=json.load(f)
    rows=[masks(c) for c in q['inputs']]
    stats=Counter(); maxpasses=0
    digest=hashlib.sha256()
    for idx, chain in enumerate(q['chains'],len(rows)):
        pool=[rows[v] for v in sorted(set(chain))]
        up=un=0
        for p,n in pool:up|=p;un|=n
        # The pure-literal candidate is untrusted. RUP below decides its validity.
        p,n=up&~un,un&~up
        left,right=rows[chain[0]]
        for j in chain[1:]:
            rp,rn=rows[j]
            opp=(rp&right)|(rn&left)
            assert opp.bit_count()==1
            left,right=(left|rp)&~opp,(right|rn)&~opp
        assert (p,n)==(left,right),('pure union mismatch',idx)
        rows.append((p,n))
        # Starting from the negated candidate, find fresh units using only this pool.
        false,true=p,n
        iterations=0
        while True:
            freshp=freshn=0
            iterations+=1
            for ps,ns in pool:
                if (ps&true)|(ns&false):continue
                pp=ps&~false;nn=ns&~true
                if pp|nn==0:
                    break
                if (pp|nn).bit_count()==1:
                    freshp|=pp
                    freshn|=nn
            else:
                if freshp & freshn:
                    break
                assert freshp|freshn,('stuck',idx)
                true|=freshp
                false|=freshn
                continue
            break
        maxpasses=max(iterations,maxpasses)
        stats['parallel_unit_rounds']+=iterations
        stats['row_scans_upper_bound']+=iterations*len(pool)
        stats['unordered_refs']+=len(pool)
        digest.update(f'{p:x} {n:x}\n'.encode())
    assert rows[-1]==(0,0)
    return {'input_file_sha256':hashlib.sha256(data.read_bytes()).hexdigest(),
            'used_inputs':len(q['inputs']),'learned':len(q['chains']),
            'reconstructed_clause_table_sha256':digest.hexdigest(),
            'max_unit_rounds':maxpasses,**stats,'seconds':round(monotonic()-start,2)}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('data',type=Path);p.add_argument('receipt',type=Path)
    a=p.parse_args();r=verify(a.data)
    a.receipt.write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))

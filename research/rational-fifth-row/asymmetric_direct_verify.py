"""Independently reconstruct every returned rational extension and test all 25 cells."""
import argparse
import hashlib
import json
import math
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

from asymmetric_report import certificate
from transpose_search import rational_square


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(charts,raw,lo,hi):
    records=json.loads(charts.read_bytes())
    checks=Counter()
    all_results=defaultdict(set)
    witnesses=[]
    done_ids=set()
    for line in raw.read_text().splitlines():
        kind,*fields=line.split()
        if kind=='group':
            gap,first,n,ncan,nposs,nhit=map(int,fields)
            ordered=[j for j,rec in enumerate(records) if rec[0]==gap]
            place=ordered.index(first); ids=ordered[place:place+n]
            assert len(ids)==n
            assert all(i not in done_ids and records[i][0]==gap for i in ids)
            assert sum(len(all_results[i]) for i in ids)==nhit
            done_ids.update(ids)
            checks.update(groups=1,charts=n,anchor_square_candidates=ncan,
                          chart_candidate_pairs=n*ncan,residue_survivors=nposs,exact_hits=nhit)
            continue
        assert kind=='hit'
        i,n,q=map(int,fields)
        gap,ss,known=records[i]
        known=set(map(F,known)); rows=[F(0),F(gap),*map(F,ss)]
        assert i not in done_ids and lo<=q<=hi and n>=0 and math.gcd(n,q)==1
        z=F(n*n,q*q)
        assert z not in all_results[i] and len(set(rows))==5
        assert all(rational_square(r+z) for r in rows)
        assert len(known)==4 and all(rational_square(r+c) for r in rows for c in known)
        all_results[i].add(z)
        if z not in known:
            witness=certificate(rows,known|{z})
            witnesses.append(dict(chart=i,fifth=str(z),certificate=witness))
            print('FIVE',json.dumps(witness),flush=True)
    assert done_ids==set(range(len(records)))
    for i,(_,_,ks) in enumerate(records):
        known=set(map(F,ks))
        required={z for z in known if lo<=math.isqrt(z.denominator)<=hi}
        assert all_results[i]&known==required
    return dict(q_min=lo,q_max=hi,charts_sha256=digest(charts),raw_sha256=digest(raw),
                totals=dict(checks),verified_known_recoveries=sum(len(v) for v in all_results.values())-len(witnesses),
                witnesses=witnesses)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for opt in ['charts','raw','receipt','time']:
        cli.add_argument('--'+opt,type=Path,required=True)
    cli.add_argument('--lo',type=int,required=True)
    cli.add_argument('--hi',type=int,required=True)
    opts=cli.parse_args()
    out=verify(opts.charts,opts.raw,opts.lo,opts.hi)
    out['seconds']=float(opts.time.read_text().strip())
    opts.receipt.write_text(json.dumps(out,indent=2)+'\n')
    print(out)


if __name__=='__main__':
    main()

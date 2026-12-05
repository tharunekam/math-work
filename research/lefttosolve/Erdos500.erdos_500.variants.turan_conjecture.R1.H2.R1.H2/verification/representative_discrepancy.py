"""Exact finite tests of three-coordinate marginals and weighted absolute discrepancy."""
import hashlib
import itertools
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path
from representative_census import partitions


def test(blocks):
    samples=list(itertools.product(*blocks))
    total=len(samples)
    cells=list(itertools.permutations(range(len(blocks)),3))
    costs=[[0 for _ in samples] for _ in range(2)]
    target=[Fraction(0),Fraction(0)]
    point_count=0
    for i,j,k in cells:
        triples=list(itertools.product(blocks[i],blocks[j],blocks[k]))
        volume=len(triples)
        times=Counter((r[i],r[j],r[k]) for r in samples)
        assert len(times)==volume
        for p in triples:
            assert times[p]*volume==total
            point_count+=1
        table=(13*i-7*j+6*k+3*i*k)%17-8
        weights=[volume,(3*i-5*j+7*k)%11-5]
        def discrepancy(x,y,z):
            return abs((2*x+3*y+5*z+x*y+4*y*z+2*x*z)%19-9-table)
        actual=sum(discrepancy(*p) for p in triples)
        for h,w in enumerate(weights):
            target[h]+=Fraction(w*actual,volume)
        for t,r in enumerate(samples):
            delta=discrepancy(r[i],r[j],r[k])
            for h,w in enumerate(weights):
                costs[h][t]+=w*delta
    for h in range(2):
        assert Fraction(sum(costs[h]),total)==target[h]
    return len(samples),len(cells),point_count


def main():
    rows=[]
    for n in range(8):
        stats=[0,0,0];count=0
        for blocks in partitions(n):
            count+=1
            stats=[a+b for a,b in zip(stats,test(blocks))]
        rows.append({'vertices':n,'partitions':count,'representatives':stats[0],
            'ordered_distinct_label_triples':stats[1],'point_mass_equations':stats[2]})
    extra=[]
    for sizes in [(2,2,2),(2,3,4),(3,3,3,3),(2,3,1,4,2),(3,4,3,4,3)]:
        blocks=[];start=0
        for size in sizes:
            blocks.append(tuple(range(start,start+size)))
            start+=size
        reps,cells,points=test(blocks)
        extra.append({'sizes':sizes,'representatives':reps,'ordered_cells':cells,'point_mass_equations':points})
    report={'partitions_through_seven':rows,'larger_cases':extra,
        'weights':['cell population','signed nonconstant ordered-cell weights'],
        'arithmetic':'exact Python Fraction','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'partition_enumerator_sha256':hashlib.sha256(Path(__file__).with_name('representative_census.py').read_bytes()).hexdigest()}
    raw=(json.dumps(report,indent=2,sort_keys=True)+'\n').encode()
    dest=Path(__file__).with_suffix('.json');dest.write_bytes(raw)
    print(dest,hashlib.sha256(raw).hexdigest(),len(raw))
    print({k:sum(r[k] for r in rows) for k in rows[0] if k!='vertices'})

if __name__=='__main__':main()

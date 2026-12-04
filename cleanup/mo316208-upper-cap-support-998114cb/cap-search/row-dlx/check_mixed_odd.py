"""Verify mixed odd catalogues from raw spans and run two tiny multiple-quartet covers."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import mixed_odd as m

HERE=Path(__file__).resolve().parent


def identities(bound):
    # Normalize the sign of the smallest absolute term and recover the fourth
    # reciprocal uniquely from the three smallest signed terms.
    den=range(1,bound+1,2)
    rows=set()
    for a,b,c in combinations(den,3):
        for x,y in product((1,-1),repeat=2):
            vals=(a,x*b,y*c)
            need=-sum(Fraction(1,j) for j in vals)
            if abs(need.numerator)==1 and c<need.denominator<=bound and need.denominator%2:
                row=vals+(need.denominator*need.numerator,)
                assert sum(Fraction(1,j) for j in row)==0
                rows.add(row)
    return sorted(rows)


def check_model(C):
    meta=json.loads((HERE/f'controls/mixed-C{C}.model.json').read_bytes())
    raw=(HERE/f'controls/mixed-C{C}.dlx').read_bytes()
    assert sha256(raw).hexdigest()==meta['problem_sha256']
    comp,nc,_,_,O,I=m.phys.free_chains(C,0,10,None)
    roof=max(O|I)
    possible=identities(roof)
    odd=set()
    for pattern in possible:
        for sign in (1,-1):
            for S in range(1,2*roof,2):
                row=tuple(sorted(((S-sign*d)//2,(S+sign*d)//2) for d in pattern))
                if not all(a in O and b in I and comp[a]!=comp[b] for a,b in row):
                    continue
                graph={comp[a]:comp[b] for a,b in row}
                assert len(graph)==len(set(graph.values()))==len(row)
                cyclic=False
                for x in graph:
                    visited=set()
                    while x in graph:
                        if x in visited:
                            cyclic=True;break
                        visited.add(x);x=graph[x]
                if not cyclic:
                    odd.add((S,row))
    lines=raw.splitlines()
    n=len(O)
    ncols,ncomp,nrows=map(int,lines[0].split())
    assert ncols==2*n and ncomp==nc and len(lines)==nrows+1
    actual=set();rows=[]
    for line in lines[1:]:
        cc,k,*rest=map(int,line.split())
        assert cc==2*k and len(rest)==4*k
        row=tuple((meta['tail_labels'][r],meta['head_labels'][s-n]) for r,s in zip(rest[:k],rest[k:cc]))
        assert rest[cc:]==[v for a,b in row for v in (comp[a],comp[b])]
        S=sum(row[0])
        rows.append((S,row))
        if S%2:
            actual.add((S,tuple(sorted(row))))
    assert len({tuple(sorted(row)) for _,row in rows})==nrows
    assert actual==odd
    assert sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==meta['row_catalog_sha256']
    former=rows[:meta['one_quartet_rows']]
    assert sha256(json.dumps(former,separators=(',',':')).encode()).hexdigest()==meta['one_quartet_catalog_sha256']
    return dict(C=C,columns=ncols,rows=nrows,odd_quartets=len(odd),catalog_sha256=meta['row_catalog_sha256'],
                native_problem_sha256=meta['problem_sha256'],raw_span_identities=len(possible),
                max_full_span_checked=roof,odd_by_flux=dict(sorted(Counter(m.flux(C,row) for _,row in odd).items())),
                raw_domain_identity_generator_agrees=True)


def tiny(case):
    q4=(3,-5,-9,-45);q0=(7,-15,-21,-35)
    patterns=(q4,q0) if case=='balanced' else (q4,q4,tuple(-j for j in q4))
    rows=[]
    for k,pattern in enumerate(patterns):
        S=103+200*k
        es=[((S-d)//2,(S+d)//2) for d in pattern]
        assert sum(Fraction(1,b-a) for a,b in es)==0
        rows.append((S,es))
    edges=[e for _,r in rows for e in r]
    n=len(edges)
    meta=dict(C=90,tail_labels=[a for a,b in edges],head_labels=[b for a,b in edges])
    assert len({u for edge in edges for u in edge})==2*n
    component_edges=[]
    start=0
    for h in range(5):
        length=n//5+int(h<n%5)
        component_edges.extend((v,v+1) for v in range(start,start+length))
        start+=length+1
    assert start==n+5
    with TemporaryDirectory(dir=HERE) as d:
        path=Path(d)/'tiny.dlx'
        with path.open('w') as f:
            print(2*n,n+5,len(rows),file=f)
            index=0
            for _,row in rows:
                ids=list(range(index,index+len(row)));index+=len(row)
                cols=ids+[n+j for j in ids]
                print(len(cols),len(row),*cols,*(v for j in ids for v in component_edges[j]),file=f)
        proc=subprocess.run([str(m.prev.native.DEFAULT_BINARY),str(path),'2','0','0'],text=True,capture_output=True,check=True)
        r=json.loads(proc.stdout)
        assert r['status']=='FOUND'
        selected,counts=m.check_solution(meta,rows,r['row_ids'])
        assert set(selected)==set(edges) and sum(k*v for k,v in counts.items())==4
    return dict(crossings=n,flux_counts=counts,total_flux=4,status='FOUND',
                synthetic_physical_paths=5,shared_quartet_column=False)


if __name__=='__main__':
    smallest=identities(35)
    assert smallest==[(7,-15,-21,-35)]
    print(json.dumps(dict(minimal_signed_odd_quartet_by_maximum_span=smallest,models=[check_model(c) for c in (90,110)],
                          native_controls=[tiny('balanced'),tiny('reverse')],
                          physical_cap_search_performed=False),indent=2,sort_keys=True))

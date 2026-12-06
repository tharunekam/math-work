"""Verify strictness in original light C09 and C13 and reconstruct all original quadratic margins."""
from base64 import b64decode
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import importlib.util
import json
import lzma

HERE=Path(__file__).resolve().parent
WORKER=HERE.parents[1]
CELLS=WORKER/'cells'
FIVE=WORKER/'notes/vega-uniform/cycle-envelope/five-cycle-homomorphisms'

def module(path):
    spec=importlib.util.spec_from_file_location(path.stem,path)
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def c09(cores):
    data=lzma.decompress(b64decode((CELLS/'endpoints-cell09.json.xz.b64').read_bytes()))
    assert sha256(data).hexdigest()=='eb57e82cab6404e53313ed75f3f22ad027471d32fef2591ea4f1675ae4ccf78f'
    exact=module(FIVE/'verify_strict_regional_products.py')
    with TemporaryDirectory() as loc:
        path=Path(loc)/'endpoints-cell09.json'
        path.write_bytes(data)
        weak=module(CELLS/'verify_endpoints.py').check(path)
        assert weak['whole_cell'] and weak['closed_leaves']==69 and weak['exact_endpoint_policies']==947
    tests=0
    for _,rows,terms in exact.leaves(json.loads(data)):
        for core in cores:
            assert exact.exclude_equality(rows,terms,8191,core)
            tests+=1
    assert tests==1311
    return tests

def c13():
    path=CELLS/'cell-13.json'
    data=path.read_bytes()
    assert sha256(data).hexdigest()=='e677ea7acbb61ca6df1b732cfb7ce309fcbdd1baaa0d53b3b304d3e20cbff341'
    original=module(CELLS/'verify_affine.py')
    assert len(original.check(path)['leaves'])==4
    packet=json.loads(data)
    bins=original.base()
    assert len(bins)==38 and packet['rows']==original.cellforms(13)
    nodes={n['id']:n for n in packet['nodes']}
    saved=json.loads((HERE/'strict-light-completion.json').read_bytes())['C13']
    expected={v['id']:Fraction(int(v['least_numerator']),int(v['scale'])) for v in saved['leaf_coefficients']}
    result={}
    def walk(index,rows):
        n=nodes[index]
        if n['kind']=='split':
            for side,sign in [('nonnegative',1),('negative',-1)]:
                row=[sign*x for x in n['coefficients']]
                walk(n[side],rows if row in rows[len(bins):] else rows+[row])
            return
        assert n['kind']=='affine'
        cert=n['certificate']
        residual=[]
        for i,j in combinations_with_replacement(range(13),2):
            def prod(a,b):
                return Fraction(a[i])*Fraction(b[j])+(Fraction(a[j])*Fraction(b[i]) if i!=j else 0)
            one=1 if i==j else 2
            value=0
            for p in cert['policies']:
                A=p['coefficients']
                edge=sum(prod(A[u],A[v]) for u,v in original.E)
                value+=p['numerator']*(one-Fraction(50*edge,p['denominator']**2))
            for t in cert['nonnegative_terms']:
                k=t['kind']
                if k=='square':
                    a=t['linear_coefficients']
                    coefficient=prod(a,a)
                elif k=='linear_product':
                    a,b=t['indices']
                    coefficient=prod(rows[a],rows[b])
                else:
                    assert k=='density'
                    coefficient=50*int((i,j) in original.E)-4*one
                value-=t['numerator']*coefficient
            assert value>0
            residual.append(value)
        assert len(residual)==91 and min(residual)==expected[index]
        result[index]=len(cert['policies'])
    walk(packet['root'],bins+packet['rows'])
    assert len(result)==4 and sum(result.values())==30
    return result

if __name__=='__main__':
    supports=[x['support'] for x in json.loads((FIVE/'six-positive-templates.json').read_bytes())['maps']]
    cores=[m for m in supports if m.bit_count()==9]
    assert len(cores)==19
    print(json.dumps({'C09_tests':c09(cores),'C13_positive_leaves':c13()},sort_keys=True))

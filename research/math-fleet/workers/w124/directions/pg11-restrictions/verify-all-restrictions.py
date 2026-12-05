"""Check all 478 coordinate certificates and independently decide the 94 remaining ten-subsets."""
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
from pathlib import Path
import json,re,sys

spec=spec_from_file_location('determinants',Path(__file__).parent/'restriction-independent.py')
checker=module_from_spec(spec);spec.loader.exec_module(checker)

def run(source_path,census_path):
    source=source_path.read_text()
    segments=source.split('blocks :=')
    assert len(segments)==3
    reports=[]
    for index,rec in enumerate(json.loads(census_path.read_text())):
        catalog={tuple(sorted(int(i)-1 for i in m)) for m in re.findall(r'\[\s*(\d+),\s*(\d+),\s*(\d+)\s*\]',segments[index+1].split('isBinary')[0])}
        assert len(catalog)==26 and rec['design']==index
        proofs={tuple(d):{int(i):tuple(p) for i,p in c.items()} for d,c in rec['all_maximal_witnesses']}
        assert len(proofs)==len(rec['all_maximal_witnesses'])
        negative=nodes=checked=0
        for missed in combinations(range(13),3):
            points=tuple(k for k in range(13) if k not in missed)
            if missed not in proofs:
                r=checker.test(catalog,11,points,limit=1)
                assert r['representations']==0
                nodes+=r['nodes'];negative+=1
                continue
            coords=proofs[missed]
            assert set(coords)==set(points) and len(set(coords.values()))==10
            for v in coords.values():
                assert len(v)==3 and all(0<=k<11 for k in v) and next(k for k in v if k)==1
            for triple in combinations(points,3):
                (a,b,c),(p,q,r),(x,y,z)=[coords[t] for t in triple]
                det=a*(q*z-y*r)-b*(p*z-x*r)+c*(p*y-q*x)
                assert (det%11==0)==(triple in catalog)
                checked+=1
        reports.append(dict(catalog_design=index,ten_subsets_checked=len(proofs)+negative,
                            coordinate_witnesses_verified=len(proofs),determinants_checked=checked,
                            nonrepresentable_subsets_independently_proved=negative,independent_negative_search_nodes=nodes))
    return {'field':11,'census_sha256':sha256(census_path.read_bytes()).hexdigest(),'results':reports}
if __name__=='__main__':print(json.dumps(run(Path(sys.argv[1]),Path(sys.argv[2])),indent=2))

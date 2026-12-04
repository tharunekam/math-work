"""Control the expanded palette and all geometry using an independent cyclotomic basis."""
from itertools import combinations
import argparse,json,subprocess
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
from geometry import K,SITES

# This separate frozen module computes modulo 1+z+...+z^4, independently of
# the two-level real-quadratic / complex algebra used for generating strata.
path=Path(__file__).resolve().parents[1]/'minkowski_pentagons'/'controls.py'
spec=spec_from_file_location('frozen_pentagon_coordinate_control',path);C=module_from_spec(spec);spec.loader.exec_module(C)

def geometry():
    digit=C.powers+[C.zero]
    for d,x,y in [(1,(0,0),(0,0)),(1,(1,0),(0,0)),(3,(1,2),(0,-1)),(7,(-2,1),(4,3))]:
        t=C.plus(C.lift(x),C.times(C.z,C.lift(y)))
        points={p:C.plus(C.scaled(d,digit[p[0]]),C.times(t,digit[p[1]])) for p in SITES}
        W=(C.scaled(d*d,C.one),C.scaled(d,C.lift(x)),C.scaled(d,C.lift(y)),C.times(t,C.bar(t)))
        for p,q in combinations(SITES,2):
            v=C.minus(points[p],points[q]);assert C.times(v,C.bar(v))==C.value(K.squared(p,q),W)
        for p,q,r in combinations(SITES,3):
            a=C.minus(points[p],points[r]);b=C.minus(points[q],points[r]);
            assert C.minus(C.times(C.bar(a),b),C.times(a,C.bar(b)))==C.times(C.minus(C.z,C.bar(C.z)),C.value(K.area(p,q,r),W))
        print(json.dumps({'physical_sites':len(set(points.values())),'parameter':[d,x,y],
            'distance_profiles_verified':630,'signed_area_profiles_verified':7140}))

def graph(binary,mapping,forbid,expect):
    # Form zero handles duplicates; nonzero form j has bit number j-1.
    labels=[*range(16),*([0]*20)]
    def col(i,j):
        d=(labels[i]-labels[j])%16
        return mapping[min(d,16-d)]
    rows=['96 1',*(f'{i} 0 0 0 0 0 0 0' for i in range(96)),f'{int(not forbid)} 0 0 0 0 0 0 0',
          ' '.join(str(col(i,j)) for i,j in combinations(range(36),2)),
          ' '.join('0' for _ in combinations(range(36),3)),'1 1 0 0 0 0 0 0 0']
    proc=subprocess.run([binary],input='\n'.join(rows)+'\n',text=True,capture_output=True,check=True)
    assert ('CANDIDATE' in proc.stdout)==expect
    print(json.dumps({'color_forms':mapping,'used_bits':sorted({v-1 for v in mapping if v}),
        'all_triples_forbidden':forbid,'found':('CANDIDATE' in proc.stdout)}))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('binary');a=p.parse_args();geometry()
    high=[0,65,65,66,67,68,69,70,71];mixed=[0,1,1,65,2,66,3,67,95]
    graph(a.binary,high,False,True);graph(a.binary,mixed,False,True);graph(a.binary,high,True,False)
    graph(a.binary,[0,1,65,2,66,3,67,4,68],False,False)

"""Independently rebuild signed host tables from the two signed long-line orbits."""
import argparse
from collections import Counter
import ctypes
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import runpy
import sys
import tempfile

sys.dont_write_bytecode=True


def require(x,message):
    if not x:raise ValueError(message)


def add(x,y):
    return tuple((v+w)%3 for v,w in zip(x,y))


def sub(x,y):
    return tuple((v-w)%3 for v,w in zip(x,y))


ZERO=(0,)*7


def neg(x):
    return sub(ZERO,x)


def label(x):
    return sum(n*3**i for i,n in enumerate(reversed(x)))


def scale(c,x):
    return ZERO if c==0 else x if c==1 else neg(x)


def forced_triangle(shorttable, library, integer, physical):
    vector=shorttable(*(integer.get(i,-1) for i in range(2187)))
    w=(ctypes.c_int*7)()
    status=library.check_partial(vector,w)
    if not status:return {'status':0}
    require(status in (1,2),'Unknown direct geometry result')
    def decode(n):return tuple((n//(3**i))%3 for i in range(6,-1,-1))
    pts=[ZERO,decode(w[0]),decode(w[1])]
    seed_sum=add(pts[0],add(pts[1],pts[2]))
    require(any(sub(x,y) in physical and physical[sub(x,y)]!=seed_sum for x,y in combinations(pts,2)),
            'The violating triangle is not certified noncollinear')
    known=set(pts)
    required=[]
    for i,x in enumerate(pts):
        if len(pts)>=28:break
        for y in pts[:i]:
            delta=sub(x,y)
            if delta not in physical:continue
            z=sub(physical[delta],add(x,y))
            if z in known:continue
            known.add(z);pts.append(z)
            required.append([label(x),label(y),label(z)])
            if len(pts)>=28:break
    require(len(pts)==w[2],'Explicit physical forced closure cardinality differs')
    if status==2:
        require(3<len(pts)<27 and all(sub(x,y) in physical and sub(physical[sub(x,y)],add(x,y))in known
                    for x,y in combinations(pts,2)), 'Small terminal hull is not actually closed')
    else:require(len(pts)==28,'Oversized seed does not yield 28 actual points')
    return {'status':status,'seed':[0,w[0],w[1]],'independent_forced_joins':required,'hull_size':len(pts)}


def main():
    ps=argparse.ArgumentParser(description=__doc__)
    for x in ('canonical','geometry','checker','arrow-receipt','output'):
        ps.add_argument('--'+x,type=Path,required=True)
    a=ps.parse_args()
    sys.path.insert(0,str(a.geometry.resolve()))
    from verify_wide import source_table
    from advance import direct_table
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))
    model=driver['make_base'](323)
    original=source_table(a.canonical,323)
    archive=json.loads(a.arrow_receipt.read_bytes())
    require(archive['sample']==323 and sha256(a.checker.read_bytes()).hexdigest()==archive['compiled_checker_sha256'],'Wrong immutable sources')
    library=ctypes.CDLL(str(a.checker.resolve()))
    shorttable=ctypes.c_short*2187
    base={(0,0,0,0,0,0,1):ZERO,(0,0,0,0,0,0,2):ZERO}

    def assign(D,points,expected):
        # Any translate has the same coordinate sum since 3=0. Its three
        # edge differences must therefore all receive that signed sum.
        require(len(set(points))==3 and add(points[0],add(points[1],points[2]))==expected,'Invalid physical line')
        for x,y in combinations(points,2):
            for difference in (sub(x,y),sub(y,x)):
                require(D.setdefault(difference,expected)==expected,'Incompatible reconstructed line')

    for pts in model['long_orbit_seeds']:
        pts=[tuple(x) for x in pts]
        assign(base,pts,add(pts[0],add(pts[1],pts[2])))
    require({label(d):label(t) for d,t in base.items()}==original,'Bare tuple and integer tables differ')
    checked=[]
    per_arrow={}
    representatives=[]
    with tempfile.TemporaryDirectory() as tmp:
        path=Path(tmp)/'model.json';path.write_text(json.dumps(model))
        pg,choices=driver['options_after'](path,[])
        for orb in archive['orbits']:
            o=orb['orbit']
            rows=sorted(choices[o],key=lambda r:(r[3],r[4]))
            seed=[tuple(x) for x in model['long_orbit_seeds'][o]]
            t=add(seed[0],add(seed[1],seed[2]));hole=min(t,neg(t))
            for w in orb['physical_witnesses']:
                index=w['unsigned_index']
                chain=w['short_implication_chain']
                v,a0=rows[index][3:]
                require([v,a0]==w['pg_vertices'],'Wrong native placement')
                v,a0=pg['PG'][v],pg['PG'][a0]
                space={add(scale(c,hole),add(scale(i,v),scale(j,a0)))
                       for c,i,j in product(range(3),repeat=3)}
                require(len(space)==27,'Degenerate 27-point support')
                edge=tuple(chain)
                first=edge not in per_arrow
                per_arrow.setdefault(edge,0)
                for sa,sv in product(range(2),repeat=2):
                    sign=2*sa+sv
                    dmap=dict(base)
                    # The first long orbit contains the edge (0,hole). The
                    # second has edge (0,a). A prescribed sum fixes the third
                    # point of each line and all signed pair differences.
                    sum_a=neg(a0) if sa else a0
                    sum_v=neg(v) if sv else v
                    A=(ZERO,hole,sub(sum_a,hole));V=(ZERO,a0,sub(sum_v,a0))
                    assign(dmap,A,sum_a);assign(dmap,V,sum_v)
                    native={x for x in space if x!=ZERO and x not in dmap}
                    require(len(native)==8 and native=={neg(x)for x in native},'Missing four projective shorts')
                    for d in native:
                        assign(dmap,(ZERO,d,neg(d)),ZERO)
                    integer={label(d):label(z)for d,z in dmap.items()}
                    h={'orbit':o,'signs':[sa,sv],'vertex_v':v,'vertex_a':a0}
                    expected=direct_table(original,model['long_orbit_seeds'][o],h)
                    require(integer==expected and integer[chain[0]]==0 and integer[chain[-1]]==w['actual_nonzero_sum_for_each_sign'][sign]>0,
                            'Signed physical map or claimed collision differs')
                    require(len(integer)==238,'Unexpected physical signed table size')
                    case=4*index+sign+1;require(case==w['signed_ids_one_based'][sign],'Wrong signed position')
                    record={'orbit':o,'signed_case':case,'chain':chain,'physical_nonzero_sum':integer[chain[-1]],
                            'physical_signed_table_sha256':sha256(json.dumps(sorted(integer.items()),separators=(',',':')).encode()).hexdigest()}
                    record['actual_direct_triangle']=forced_triangle(shorttable,library,integer,dmap)
                    checked.append(record)
                    if first:
                        stage,code,detail=driver['check'](library,shorttable(*(integer.get(i,-1) for i in range(2187))))
                        representatives.append({**record,'long_orbit_seed_triples_ternary_labels':[[label(x)for x in A],[label(x)for x in V]],
                                'four_projective_shorts':sorted(label(d)for d in native if d<neg(d)),
                                'standard_full_host_screen_stage':stage,'standard_status':code,'standard_witness_or_counts':detail})
                    per_arrow[edge]+=1
    require(len(checked)==archive['new_signed_rejections_from_nonzero_endpoints'] and len(set((r['orbit'],r['signed_case'])for r in checked))==len(checked),
            'Missed or duplicate signed native witness')
    doc={'sample':323,'arrow_receipt_sha256':sha256(a.arrow_receipt.read_bytes()).hexdigest(),'canonical_source_commit':archive['canonical_source_commit'],
         'checker_sha256':archive['compiled_checker_sha256'],'independent_full_signed_tables':len(checked),
         'physical_reconstructions':checked,'actual_direct_triangle_statuses':dict(Counter(r['actual_direct_triangle']['status'] for r in checked)),
         'representative_canonical_full_host_checks':representatives,
         'representatives_by_standard_result':dict(Counter(r['standard_full_host_screen_stage']+':'+str(r['standard_status'])for r in representatives)),
         'ambient_completion_proved':False}
    a.output.write_text(json.dumps(doc,sort_keys=True,separators=(',',':'))+'\n')
    print('Rebuilt all',len(checked),'physical host tables from explicit line triples; tested',len(representatives),'full-host representatives',doc['representatives_by_standard_result'])


if __name__=='__main__':main()

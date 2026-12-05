"""Rebuild every line in a multi-host packing and check its cap and local plane claims."""
import argparse
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import runpy
import tempfile
from zlib import decompress


def packed(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def read(p):return json.loads(p.read_bytes())


def verify(a):
    g=runpy.run_path(str(a.algebra));assign=g['assign'];neg=g['NEG'];pg=g['pg'];add=g['add'];sub=g['sub'];need=g['require']
    table,orbit=g['bare'](a.canonical);original=dict(table)
    driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=driver['make_base'](323)
    with tempfile.TemporaryDirectory()as td:
        path=Path(td)/'base.json';path.write_bytes(packed(model));tools,options=driver['options_after'](path,[])
    all_pg=[sum(v*3**k for k,v in enumerate(reversed(vec))) for vec in tools['PG']]
    crosswalk=read(a.crosswalk)
    masks=[decompress(b64decode(read(a.shortdomain/(n+'-forbidden-sums.json'))['bitmask_zlib_base64'])) for n in
           ('nonvector','bose','pencil','symmetric')]
    combined=bytes(x|y|z|w for x,y,z,w in zip(*masks))
    need(sum(b.bit_count()for b in combined)==328197,'Wrong combined negative cell count')
    rules=[]
    for path,key in ((a.clauses/'forbidden-conjunctions.json','clauses'),(a.clauses/'minimized-deeper-bank.json','forbidden_conjunctions'),(a.expanded,'forbidden_conjunctions')):
        rules.extend(set(tuple(v) for v in c['required_extra_projective_defects']) for c in read(path)[key])
    need(len(rules)==56,'Wrong sparse bank')
    selection=read(a.input)
    source=selection.get('best',selection.get('verified',{}));rows=source['selected']
    Hs=[];degrees=Counter();shorts={1};local_sizes=[];shares=Counter()
    for r in rows:
        i=r['orbit'];sid=r['signed_id']
        root=sorted(options[i],key=lambda row:row[3:])[(sid-1)//4]
        vi,ai=root[3:];v,a0=all_pg[vi],all_pg[ai];sa,sv=divmod((sid-1)%4,2)
        need((v,a0,sa,sv)==(r['v'],r['a'],r['sign_a'],r['sign_v']),'Physical tuple has wrong canonical ID')
        bits=int.from_bytes(decompress(b64decode(crosswalk['per_orbit'][i]['signed_masks']['survives_all_three'])),'little')
        need(bits>>(sid-1)&1,'Previously forbidden native placement')
        arms,t=orbit[i];h=pg(t);W=g['span'](h,v,a0);H=g['directions'](W)
        N=set(arms);M={}
        for d,s in ((h,neg[a0] if sa else a0),(a0,neg[v] if sv else v)):
            tri=(0,d,sub(s,d));block,_=assign(M,tri);N.update(block)
        ordinary=H-N
        need(len(W)==27 and len(N)==9 and len(ordinary)==4,'Invalid native partition')
        for u in ordinary:assign(M,(0,u,neg[u]))
        for u,s in M.items():
            need(table.setdefault(u,s)==s,'Two line triples prescribe different third points')
            cell=pg(u)*2187+s
            need(not((combined[cell//8]>>(cell%8))&1),'Chosen signed geometry violates a proved signed defect exclusion')
        for K,Kshort in Hs:
            meet=H&K;need(len(meet)<=1 and meet<=ordinary&Kshort,'Vector planes share a nonshort direction or a vector line')
            shares[len(meet)]+=1
        hist=g['triangle_sizes'](table,W)
        need(hist=={27:312},'Intrinsic noncollinear triangle failed')
        local_sizes.append(hist);Hs.append((H,ordinary));shorts.update(ordinary);degrees.update(ordinary)
    need(len({r['orbit'] for r in rows})==len(rows),'Duplicate support')
    facts={(pg(d),s)for d,s in table.items()}
    need(all(not clause<=facts for clause in rules),'Full signed table instantiates a forbidden conjunction')
    collinear={tuple(sorted((x,y,z))) for x,y in combinations(shorts,2) for z in (pg(add(x,y)),pg(sub(x,y))) if z in shorts}
    if 'all_collinear_short_triples' in source:
        need(sorted(collinear)==[tuple(z) for z in source['all_collinear_short_triples']],'Global cap census differs')
    # Independent order-27 check on all triples in the nonvector Bose plane.
    points=[sum(v*3**k for k,v in enumerate(reversed(row)))*3+z for row in model['sidon_rows']for z in range(3)]
    joins={(x,y):g['third'](table,x,y)for x in points for y in points if x!=y}
    need(set(joins.values())<=set(points),'The Bose plane is not closed')
    tally=Counter()
    for x,y,z in combinations(points,3):
        if joins[x,y]==z:tally[3]+=1;continue
        pts=[x,y,z];known=set(pts)
        for j,v in enumerate(pts):
            for u in pts[:j]:
                joined=joins[u,v]
                if joined not in known:known.add(joined);pts.append(joined)
            if len(known)==27:break
        tally[len(known)]+=1
    need(tally=={3:117,27:2808},'A Bose triple has the wrong generated hull')
    receipt={'sample':323,'source_sha256':sha256(a.input.read_bytes()).hexdigest(),'signed_supports':len(rows),
             'all_selected_one_based_signed_ids':[[r['orbit'],r['signed_id']]for r in rows],
             'disjoint_vector_plane_pairs':shares[0],'pairs_meeting_at_a_short_direction':shares[1],
             'physical_signed_defect_table_sha256':sha256(packed(sorted(table.items()))).hexdigest(),
             'known_signed_defect_entries':len(table),'known_projective_directions':len(table)//2,'distinct_short_directions':len(shorts),
             'incidence_degree_lower_bound_counts':dict(Counter(degrees.get(s,0)for s in shorts)),
             'minimum_sum_of_short_weights':sum((degrees.get(s,0)+1)//3 for s in shorts),
             'all_local_normalized_noncollinear_triples_verified':312*len(rows),'all_bose_noncollinear_triples_verified':tally[27],
             'one_bose_plane_with_729_translates':True,'verified_vector_plane_cosets':len(rows)*81,
             'four_signed_exclusion_masks_checked':328197,'portable_conjunctions_checked':len(rules),
             'collinear_short_triples':sorted(collinear),'is_cap':not collinear,'ambient_completion_proved':False}
    if a.wide_input:a.wide_input.write_bytes(packed({'sample':323,'defects':sorted(table.items())})+b'\n')
    a.output.write_bytes(packed(receipt)+b'\n')
    print('Hosts',len(rows),'local normalized triangles',312*len(rows),'global collinear short triples',len(collinear),'known entries',len(table))
    return receipt


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('canonical','algebra','crosswalk','shortdomain','clauses','expanded','input','output'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--wide-input',type=Path)
    verify(p.parse_args())

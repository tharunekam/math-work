"""Derive excluded line defects from physically verified nonvector plane fragments of specimen 323."""
import argparse
from base64 import b64encode
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
import sys
from zlib import compress

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('fragments',HERE/'verify-nonvector-fragments.py')
geom=module_from_spec(spec);spec.loader.exec_module(geom)
add,sub,neg,check=geom.add,geom.sub,geom.neg,geom.check
V=2187
representative=[min(d,neg[d]) for d in range(V)]


def forbidden_points(F,table,nonshort):
    # In the geometry plane Q containing F, each recorded endpoint h is impossible.
    outside={}
    for a,b in combinations(F,2):
        d=sub(a,b);u=representative[d]
        if u in nonshort:
            h=neg[add(a,b)]
            outside.setdefault(h,('nonshort_midpoint',a,b))
        t=table.get(d)
        if not t:continue
        # A geometry vector-plane includes G=span(d,t). Distinct Q and its appropriate
        # coset share exactly the three points of the known long geometry line ab.
        c=sub(t,add(a,b))
        check(c in F,'known joining point absent from source')
        line={a,b,c}
        for i in (0,d,neg[d]):
            for j in (0,t,neg[t]):
                h=add(a,add(i,j))
                if h not in line:
                    outside.setdefault(h,('native_coset',a,b))
    check(set(F).isdisjoint(outside),'One fragment contradicts the bare problem')
    return outside


def forbidden_sums(rows,table,nonshort,prior_line,queries=()):
    mask=bytearray((V*V+7)//8); rules={}; bases=Counter();reserved={}
    pi=representative
    def admissible(arms,total):
        return all((arm not in table or table[arm]==total) and (total or arm not in nonshort)
                   and (arm,total) not in prior_line for arm in arms)
    for f,(_,F,_) in enumerate(rows):
        points=forbidden_points(F,table,nonshort)
        for a,b in combinations(F,2):
            d=pi[sub(a,b)]
            if d in table:continue
            mid=add(a,b)
            for h,reason in points.items():
                total=add(mid,h)
                # Foreclosing D(+-d)=total excludes precisely the entire translated orbit
                # of this long line, including the two arms with representatives |t+-d|.
                if total in (d,neg[d]):continue
                arms=tuple(sorted(set((d,pi[add(d,total)],pi[sub(d,total)]))))
                orbit=(arms[0],total)
                if orbit in rules:continue
                if not admissible(arms,total):continue
                check(len(arms)==(3 if total else 1),'degenerate affine line')
                rules[orbit]=(f,a,b,h,*reason)
                bases[reason[0]]+=1
                for r in arms:
                    pos=r*V+total;mask[pos//8]|=1<<(pos%8)
                    if r in queries:
                        reserved.setdefault(r,[]).append([total,f,a,b,h,*reason])
    return mask,rules,bases,reserved


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--queries',type=int,nargs='*',default=[])
    p.add_argument('--query-proof',type=Path)
    p.add_argument('--proofs',type=Path,help='Emit one compressed physical witness per forbidden orbit')
    a=p.parse_args();corpus=geom.load(HERE/'direct-census.json');facts=geom.load(HERE/'bare-unconditional-merged-planes.json')
    archive=geom.load(HERE/'nonvector-fragments.json')
    rows=geom.checked_rows(corpus,facts,archive)
    table=geom.relations.geometry(corpus['sample_record'])
    extra=geom.load(HERE/'physical-translated.json')
    nonshort=(set(corpus['excluded_short_directions'])|{1446,320,123,409,1123}|
              {r['assumed_short'] for r in extra['independent_verified_exclusions']}|
              {representative[u] for u,t in table.items() if t})
    prior={(representative[u],f['possible_line_sum']) for f in facts['facts'] for u in f['required_signed_differences']}
    mask,orbits,hist,queried=forbidden_sums(rows,table,nonshort,prior,set(a.queries))
    new_shorts=sorted(d for d,t in orbits if t==0)
    count=sum(x.bit_count() for x in mask)
    result={'sample':323,'classical_assumptions':{'translation_group':'F3^7','line_size':3,'every_steiner_plane_size':27},
            'physical_fragment_archive_commit':'27d71686a8c7c40ce77423c6799938c838ef7419','fragment_archive_sha256':archive['decoded_sha256'],
            'mask_dimensions':[V,V],'mask_index':'least-significant bit first, position 2187*r+t, with r=min(d,-d); one bit excludes D(r)=t',
            'nonshort_inputs_including_native_arms':sorted(nonshort),
            'excludes_only_previously_compatible_orbits':True,'complete_global_space_status':'unresolved',
            'newly_excluded_short_directions':new_shorts,'forbidden_signed_sums_by_projective_arm':count,
            'forbidden_line_orbits':len(orbits),'first_witness_rule_counts':dict(hist),
            'bitmask_sha256':sha256(mask).hexdigest(),'bitmask_zlib_base64':b64encode(compress(mask,9)).decode('ascii')}
    a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    if a.proofs:
        packed=bytearray()
        def pair_id(points,x,y):
            i,j=sorted((points.index(x),points.index(y)))
            index=j*(j-1)//2+i
            check(index<512,'Too many pairs')
            return index
        for f,x,y,h,reason,l,r in orbits.values():
            F=rows[f][1]
            row=f
            row=row*512+pair_id(F,x,y)
            row=row*512+pair_id(F,l,r)
            row=row*8192+h+(V if reason=='native_coset' else 0)
            packed.extend(row.to_bytes(6,'little'))
        proof={'sample':323,'single_defect_cells':count,'orbit_count':len(orbits),'format':'uint48 LE; low 13 bits: h or 2187+h for native coset; next 9 bits: witness pair, then 9 bits: target pair, remainder: fragment index. Pair (i<j) has index j*(j-1)/2+i into sorted fragment points.','uncompressed_sha256':sha256(packed).hexdigest(),'proof_bytes_zlib_base64':b64encode(compress(packed,9)).decode('ascii')}
        a.proofs.write_text(json.dumps(proof,separators=(',',':'))+'\n')
    if a.query_proof:a.query_proof.write_text(json.dumps(queried,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if k in ('newly_excluded_short_directions','forbidden_signed_sums_by_projective_arm','forbidden_line_orbits','first_witness_rule_counts','bitmask_sha256')}))
    print('query totals', {r:len(queried.get(r,[])) for r in a.queries})

if __name__=='__main__':main()

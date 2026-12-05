"""Replay each actual point obstruction for the 40,125 ruled-out long-line orbits of bare specimen 323."""
import argparse
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
import sys
from zlib import decompress

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('fragments',HERE/'verify-nonvector-fragments.py')
geometry=module_from_spec(spec);spec.loader.exec_module(geometry)
add,minus,check=geometry.add,geometry.sub,geometry.check
N=2187

def rep(d):
    return min(d,geometry.neg[d])


def replay(corpus, facts, fragments, physical, mask, proofs):
    rows=geometry.checked_rows(corpus,facts,fragments)
    prescribed=geometry.relations.geometry(corpus['sample_record'])
    nonshort=set(corpus['excluded_short_directions'])|{1446,320,123,409,1123}
    nonshort.update(r['assumed_short'] for r in physical['independent_verified_exclusions'])
    nonshort.update(rep(d) for d,t in prescribed.items() if t!=0)
    check(sorted(nonshort)==mask['nonshort_inputs_including_native_arms'],'Premise list differs')
    encoded=decompress(b64decode(proofs['proof_bytes_zlib_base64'],validate=True))
    check(len(encoded)==6*proofs['orbit_count'] and sha256(encoded).hexdigest()==proofs['uncompressed_sha256'],'Damaged witness archive')
    bitmask=bytearray((N*N+7)//8);orbits=set();counts=Counter();directions=Counter()
    pair_order=[(i,j) for j in range(27) for i in range(j)]
    previous={(rep(d),f['possible_line_sum']) for f in facts['facts'] for d in f['required_signed_differences']}
    for offset in range(0,len(encoded),6):
        number=int.from_bytes(encoded[offset:offset+6],'little')
        number,endpoint=divmod(number,8192);number,ab=divmod(number,512)
        f,xy=divmod(number,512)
        F=rows[f][1];kind,h=divmod(endpoint,N)
        x,y=(F[i] for i in pair_order[xy]);a,b=(F[i] for i in pair_order[ab])
        check(h not in F,'Excluded point inside its nonvector plane fragment')
        if kind==0:
            # Nonshort affine triple in Q would be the generator of a vector-plane coset.
            check(rep(minus(a,b)) in nonshort and add(a,add(b,h))==0,'Invalid nonshort midpoint')
            counts['nonshort_midpoint']+=1
        elif kind==1:
            # The vector plane of the line through a,b contains all nine translates
            # of the two independent arm vectors of the actual known Steiner line.
            total=prescribed[minus(a,b)];c=minus(total,add(a,b))
            check(total!=0 and c in F and h not in {a,b,c},'Invalid incidence with a long line')
            u=minus(b,a);v=minus(c,a)
            coset={add(a,add(i,j)) for i in (0,u,geometry.neg[u]) for j in (0,v,geometry.neg[v])}
            check(len(coset)==9 and h in coset,'Point is outside the certified vector subplane coset')
            counts['native_coset']+=1
        else:raise ValueError('Unknown geometric witness')
        total=add(x,add(y,h));tri=[x,y,h];directions_in_line=tuple(sorted({rep(minus(i,j)) for i,j in combinations(tri,2)}))
        check(len(directions_in_line)==3 and total!=0,'Expected nonaffine line')
        key=(total,directions_in_line)
        check(key not in orbits,'Duplicated obstruction');orbits.add(key)
        for d in directions_in_line:
            check((d not in prescribed or prescribed[d]==total) and (d,total) not in previous,
                  'Already incompatible with the two earlier families or the bare assignments')
            bit=d*N+total;bitmask[bit//8]|=1<<(bit%8);directions[d]+=1
    archived=decompress(b64decode(mask['bitmask_zlib_base64'],validate=True))
    check(bytes(bitmask)==archived and sha256(archived).hexdigest()==mask['bitmask_sha256'],'Proofs do not reproduce binary mask')
    check(dict(counts)==mask['first_witness_rule_counts'] and len(orbits)==mask['forbidden_line_orbits']==40125,
          'Unexpected counts')
    cells=sum(n.bit_count() for n in bitmask)
    check(cells==mask['forbidden_signed_sums_by_projective_arm']==proofs['single_defect_cells']==120375,'Missing cells')
    return {'verified_orbits':len(orbits),'verified_cells':cells,'r1446_distinct_sums':directions[1446],
            'geometric_evidence':dict(counts),'bitmask_sha256':sha256(archived).hexdigest()}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=HERE);d=p.parse_args().directory
    names=['direct-census','bare-unconditional-merged-planes','nonvector-fragments','physical-translated','nonvector-forbidden-sums','nonvector-line-witnesses']
    print(json.dumps(replay(*(geometry.load(d/(n+'.json')) for n in names)),sort_keys=True))

if __name__=='__main__':main()

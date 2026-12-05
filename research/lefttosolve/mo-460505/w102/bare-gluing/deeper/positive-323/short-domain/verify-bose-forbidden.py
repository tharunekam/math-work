"""Check each new nonincidence witness and rebuild its forbidden line-sum mask."""
import argparse
from base64 import b64decode
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
spec=spec_from_file_location('fragments',HERE/'verify-nonvector-fragments.py')
g=module_from_spec(spec);spec.loader.exec_module(g)
N=2187
def decode(value):return zlib.decompress(b64decode(value,validate=True))


def verify(work):
    corpus=g.load(HERE/'direct-census.json');facts=g.load(HERE/'bare-unconditional-merged-planes.json')
    Fr=g.checked_rows(corpus,facts,g.load(HERE/'nonvector-fragments.json'))
    D=g.relations.geometry(corpus['sample_record']);m=g.load(work/'bose-forbidden-sums.json')
    index=g.load(work/'bose-witness-index.json');old=g.load(HERE/'nonvector-forbidden-sums.json')
    earlier=decode(old['bitmask_zlib_base64']);mask=bytearray(len(earlier))
    root=m['full_plane_seed'];g.relations.noncollinear(root,D);P=sorted(g.direct(root,D))
    g.check(P==m['full_plane_points'] and len(P)==27,'invalid full 27-point Bose plane')
    for x,y in combinations(P,2):
        c=g.sub(D[g.sub(x,y)],g.add(x,y))
        g.check(c in P,'prescribed completion absent')
    ordered=[(i,j) for j in range(27) for i in range(j)];planes={};memo={}
    orbits=0;hashes=sha256();seen_shorts=set();sum1446=0
    for file,count,digest in index['chunk_files']:
        record=g.load(work/file);data=decode(record['bytes_zlib_base64']);hashes.update(data)
        g.check(len(data)==5*count and sha256(data).hexdigest()==digest and record['first_record']==orbits,'damaged/incomplete proof chunk')
        for offset in range(0,len(data),5):
            n=int.from_bytes(data[offset:offset+5],'little')
            n,j=divmod(n,32);n,shift=divmod(n,4096);f,xy=divmod(n,512)
            F=Fr[f][1];x,y=(F[i] for i in ordered[xy]);point=g.add(P[j],shift)
            if shift not in planes:planes[shift]={g.add(p,shift) for p in P}
            if (f,shift) not in memo:
                Q=planes[shift];U=set(F);common=sorted(U&Q)
                g.check(bool(U-Q) and len(common)==3,'Distinct planes do not share exactly one line')
                a,b,c=common;g.check(D[g.sub(a,b)]==g.add(a,g.add(b,c)),'intersection is not the known actual line')
                memo[f,shift]=set(common)
            g.check(point not in memo[f,shift],'Point is on the common line')
            t=g.add(x,g.add(y,point));tri=(x,y,point)
            ds={min(g.sub(a,b),g.sub(b,a)) for a,b in combinations(tri,2)}
            g.check(len(ds)==(3 if t else 1),'wrong signed line class')
            for d in ds:
                s=d*N+t;biti=1<<(s%8)
                g.check(not ((mask[s//8]|earlier[s//8])&biti),'repeated line orbit')
                mask[s//8]|=biti
                if d==1446:sum1446+=1
            if not t:seen_shorts.update(ds)
            orbits+=1
    g.check(hashes.hexdigest()==index['bytes_sha256'] and orbits==index['orbit_count']==m['forbidden_line_orbits'],'wrong set of witnesses')
    g.check(mask==decode(m['bitmask_zlib_base64']) and sha256(mask).hexdigest()==m['bitmask_sha256'],'distinct physical witnesses disagree with archived mask')
    g.check(sorted(seen_shorts)==m['newly_excluded_short_directions'],'wrong short labels')
    cells=sum(x.bit_count() for x in mask)
    g.check(cells==m['forbidden_defect_cells'],'wrong cell count')
    return {'independently_replayed_orbits':orbits,'cells':cells,'shorts':sorted(seen_shorts),'sums_at_1446':sum1446,'mask_sha256':sha256(mask).hexdigest()}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work',type=Path,default=HERE);work=parser.parse_args().work
    print(json.dumps(verify(work),sort_keys=True))

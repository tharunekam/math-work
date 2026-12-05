"""Use all translates of the certified full Bose plane in bare specimen 323 to exclude line sums."""
import argparse
from base64 import b64encode,b64decode
from collections import defaultdict
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sp=spec_from_file_location('geom',HERE/'verify-nonvector-fragments.py');g=module_from_spec(sp);sp.loader.exec_module(g)
N=2187;add,minus,neg,check=g.add,g.sub,g.neg,g.check
rep=[min(d,neg[d]) for d in range(N)]

def in_mask(mask,d,t):
    idx=d*N+t
    return bool(mask[idx//8]&(1<<(idx%8)))

def read_mask(filename):
    return zlib.decompress(b64decode(g.load(filename)['bitmask_zlib_base64'],validate=True))

def roots():
    corpus=g.load(HERE/'direct-census.json');facts=g.load(HERE/'bare-unconditional-merged-planes.json')
    rows=g.checked_rows(corpus,facts,g.load(HERE/'nonvector-fragments.json'))
    table=g.relations.geometry(corpus['sample_record'])
    seed=[0,1,3];g.relations.noncollinear(seed,table)
    full=sorted(g.direct(seed,table))
    check(len(full)==27 and all(minus(x,y) in table for x,y in combinations(full,2)),
          'full Bose plane is not completely pinned')
    nonshort=set(g.load(HERE/'nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])
    prior={(rep[d],r['possible_line_sum']) for r in facts['facts'] for d in r['required_signed_differences']}
    return rows,table,full,nonshort,prior

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path,required=True);args=p.parse_args();work=args.work.resolve();work.mkdir(exist_ok=True,parents=True)
    rows,table,full,nonshort,prior=roots()
    old=read_mask(HERE/'nonvector-forbidden-sums.json')
    new=bytearray(len(old));translates={};classes=set();points=defaultdict(list)
    for shift in range(N):
        P=tuple(add(x,shift) for x in full);signature=tuple(sorted(P))
        if signature in classes:continue
        translates[shift]=P;classes.add(signature)
        for x in P:points[x].append(shift)
    orbits=0;shorts=[];geometric_intersections=0;packed=bytearray()
    for f,(_,F,_) in enumerate(rows):
        common=defaultdict(list);outside={}
        for x in F:
            for s in points[x]:common[s].append(x)
        for s,Y in common.items():
            if len(Y)<2 or len(Y)==len(F):continue
            check(len(Y)==3 and table[minus(Y[0],Y[1])]==add(Y[0],add(Y[1],Y[2])),
                  'Distinct whole plane intersects certified nonvector fragment in more than a line, or pair incompletely recorded')
            geometric_intersections+=1
            for j,h in enumerate(translates[s]):
                if h not in Y:outside.setdefault(h,(s,j))
        check(set(F).isdisjoint(outside),'Point already forced outside own plane')
        for j,y in enumerate(F):
            for i in range(j):
                x=F[i];d=rep[minus(x,y)]
                if d in table:continue
                xy=j*(j-1)//2+i;positive=add(x,y)
                for h,(s,k) in outside.items():
                    t=add(positive,h)
                    if t==d or t==neg[d] or in_mask(old,d,t) or in_mask(new,d,t):continue
                    arms={d,rep[add(t,d)],rep[minus(t,d)]}
                    if any((a in table and table[a]!=t) or (a,t) in prior or (t==0 and a in nonshort) for a in arms):continue
                    check(len(arms)==(1 if not t else 3),'unexpected arm')
                    if not t:shorts.append(d)
                    for a in arms:
                        u=a*N+t;new[u//8]|=1<<(u%8)
                    n=(((f<<9)|xy)<<12|s)<<5|k
                    packed.extend(n.to_bytes(5,'little'));orbits+=1
    mask_sha=sha256(new).hexdigest()
    report={'sample':323,'full_plane_seed':[0,1,3],'full_plane_points':full,'distinct_full_plane_translates':len(translates),
            'distinct_fragment_full_translate_intersections':geometric_intersections,'verified_fragment_orbits':len(rows),
            'previous_mask_sha256':sha256(old).hexdigest(),'previous_mask_commit':'eceb15dce9cc80145c037da38620eb12993b413f',
            'forbidden_line_orbits':orbits,'newly_excluded_short_directions':sorted(shorts),'forbidden_defect_cells':sum(x.bit_count() for x in new),
            'bitmask_sha256':mask_sha,'bitmask_index':'2187*min(d,-d)+t, LSB first within each byte','bitmask_zlib_base64':b64encode(zlib.compress(new,9)).decode('ascii')}
    (work/'bose-forbidden-sums.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    # Chunks are small enough for stable GitHub contents-file transfer.
    files=[]
    for i,offset in enumerate(range(0,len(packed),125000)):
        data=packed[offset:offset+125000];name='bose-line-witnesses-%02d.json'%i
        r={'format':'40 bit unsigned LE; low 5 bits index a point in the translated sorted full plane; next 12 bits shift; next 9 bits target pair j*(j-1)/2+i into sorted fragment; remainder fragment id.',
           'first_record':offset//5,'records':len(data)//5,'sha256':sha256(data).hexdigest(),'bytes_zlib_base64':b64encode(zlib.compress(data,9)).decode('ascii')}
        (work/name).write_text(json.dumps(r,separators=(',',':'))+'\n');files.append([name,r['records'],r['sha256']])
    receipt={'orbit_count':orbits,'bytes_sha256':sha256(packed).hexdigest(),'chunk_files':files,'mask_sha256':mask_sha}
    (work/'bose-witness-index.json').write_text(json.dumps(receipt,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='bitmask_zlib_base64'}))
    print('proof chunks',len(files),'query 1446',sum(in_mask(new,1446,i) for i in range(N)))

if __name__=='__main__':main()

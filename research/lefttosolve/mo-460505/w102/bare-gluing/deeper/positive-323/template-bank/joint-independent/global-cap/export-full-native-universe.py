"""Emit all signed native vector hosts in a frozen unconditioned catalogue."""
import base64
import hashlib
import json
from pathlib import Path
import runpy
import sys

def export(spec_path,manifest_path,geometry_path,out):
    g=runpy.run_path(str(geometry_path))
    spec=json.loads(Path(spec_path).read_bytes());m=json.loads(Path(manifest_path).read_bytes())
    occupied,native=g['initial'](spec['coordinate_catalogue'])
    baseline={(v['i'],v['id']) for v in spec['exclusions_from_cap']}
    baseline.update(map(tuple,spec['additional_three_plane_rows']))
    mask=bytearray((2187**2+7)//8);counts=[]
    with Path(out).open('w') as stream:
        for s,line in enumerate(native):
            optional=base64.b64decode(spec['previous_rows_by_support'][s]['survivor_bitmap'])
            deleted=set(m['removed'].get(str(s),[]));total=0
            for i,(short,cells) in enumerate(g['placements'](*line,occupied),1):
                index=i-1
                if not optional[index//8]&(1<<(index%8)) or (s,i) in baseline or i in deleted:continue
                ordered=sorted(cells)
                assert len(ordered)==13 and len(short)==4
                total+=1
                for d,t in ordered:
                    k=d*2187+t;mask[k//8]|=1<<(k%8)
                print(s,i,*[v for arm in ordered for v in arm],file=stream)
            counts.append(total)
    digest=hashlib.sha256(mask).hexdigest()
    if sum(counts)!=m['remaining_native_rows'] or digest!=m['native_possible_sha256']:
        raise ValueError('Independent native OR signature or signed cardinality disagrees')
    print(json.dumps({'rows':sum(counts),'counts':counts,'native_possible_sha256':digest,
                     'file_sha256':hashlib.sha256(Path(out).read_bytes()).hexdigest()}))
if __name__=='__main__':export(*sys.argv[1:])

"""Archive the 22 exact graphs of compatible possible additional positive points."""
import base64,hashlib,json,zlib
from pathlib import Path
cores=json.loads(Path('complete-double-hosts.json').read_bytes())
orbits=json.loads(Path('physical-core-orbits.json').read_bytes())
graphs=json.loads(Path('heavy-extension-graphs.json').read_bytes())
rows=[]
for group in orbits:
 j=group[0];s=cores[j];g=graphs[j];n=len(g['domain']);width=(n+7)//8
 masks=[int(v,16)for v in g['adjacency']]
 assert g['required']==17 and n==len(set(g['domain']))==len(masks)
 assert all(not (masks[i]>>i)&1 for i in range(n))
 assert all(((masks[a]>>b)^(masks[b]>>a))&1==0 for a in range(n) for b in range(a))
 raw=b''.join(y.to_bytes(width,'little')for y in masks);enc=zlib.compress(raw,9)
 rows.append(dict(representative=j,equivalent_core_ids=group,required_additional_marks=17,complete_double_blocks=s['blocks'],known_signed=s['marks'],candidate_rays=g['domain'],row_bytes=width,
                  adjacency_sha256=hashlib.sha256(raw).hexdigest(),zlib_base64=base64.b64encode(enc).decode()))
out=dict(schema='w102-five-max-eight-lights-extra-rays-v1',basis='least significant base-three digit is coordinate zero; choose the smaller of a vector and its negative',encoding='Concatenate the little-endian neighbour masks of candidate rays, one fixed-width row per ray. A compatible completion needs a 17-clique; further cap and incidence conditions apply.',cores=rows)
Path('additional-ray-frontier.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
print(len(rows),sum(len(row['candidate_rays']) for row in rows),Path('additional-ray-frontier.json').stat().st_size)

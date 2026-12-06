from pathlib import Path
import collections, datetime, gzip, json, os, re, sys
import census_core as c
root=Path(__file__).resolve().parent; os.chdir(root)
target="Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
family="Erdos687.erdos_687.parts.iii"
ancestors={family,family+".R3.H1",target}
pattern=re.compile(r"Erdos687\.erdos_687(?:\.(?:parts|variants)\.[A-Za-z_][A-Za-z_0-9]*)?(?:\.(?:R|H)\d+)*")
def interesting(x): return x in ancestors or x.startswith(target+'.')
source=json.loads(gzip.decompress((root/'result/workers.json.gz').read_bytes()))
first=source['heads']; end=source['ending_refs'];repo=root/'fleet.git'
changed={r:h for r,h in end.items() if first.get(r)!=h}; removed=set(first)-set(end)
c.fetch(repo,changed.values(),filter_spec='blob:none',commits=True)
paths=collections.defaultdict(lambda:collections.defaultdict(set))
matches={}
for ref,h in changed.items():
 for entry in c.git(repo,'ls-tree','-r','-z',h).split(b'\0'):
  if not entry:continue
  meta,p=entry.split(b'\t',1); p=p.decode(); ty,oid=meta.split()[1:3]
  if ty==b'blob' and c.manifest(p): paths[oid.decode()][p].add(ref)
c.fetch(repo,paths)
raw_bytes=0
for oid,b in c.objects(repo,paths):
 raw_bytes+=len(b)
 ids=sorted({x for x in pattern.findall(b.decode(errors='replace')) if interesting(x)}) if b'Erdos687' in b else []
 if ids:matches[oid]={'ids':ids,'files':{p:sorted(refs) for p,refs in paths[oid].items()}}
effective={}
for oid,row in source['matching_manifests'].items():
 keep={p:sorted(set(refs)-set(changed)-removed) for p,refs in row['files'].items()}
 effective[oid]={'ids':row['ids'],'files':{p:rs for p,rs in keep.items() if rs}}
for oid,row in matches.items():
 old=effective.setdefault(oid,{'ids':row['ids'],'files':{}})
 assert old['ids']==row['ids']
 for p,rs in row['files'].items():old['files'][p]=sorted(set(old['files'].get(p,[]))|set(rs))
effective={oid:row for oid,row in effective.items() if row['files']}
allrefs=set().union(*(set(rs) for row in effective.values() for rs in row['files'].values()))
assert allrefs <= set(end)
result={'original_head_count':len(first),'original_unique_manifest_blobs':source['unique_manifest_blobs'],'original_bytes_checked':source['manifest_bytes_read'],'frozen_head_count':len(end),'heads':end,'changed':changed,'removed':sorted(removed),'delta_unique_manifest_blobs':len(paths),'delta_bytes_checked':raw_bytes,'matching_manifests':effective,'finished':datetime.datetime.now(datetime.timezone.utc).isoformat(),'scope':'All matching claim and status documents under the exact frozen ending refs of the complete native branch census.'}
c.dump(root/'result/frozen-workers.json.gz',result)
print('FROZEN',len(first),len(end),len(changed),len(paths),raw_bytes,len(effective),flush=True)

import datetime,gzip,hashlib,importlib.util,json,sys
from pathlib import Path
d=Path(__file__).resolve().parent;p=d.parents[1]/'root-live';c=p/'landing-52021/checker'
sp=importlib.util.spec_from_file_location('pub',c/'tools/oma_publish.py');pub=importlib.util.module_from_spec(sp);sp.loader.exec_module(pub)
def js(f):return json.loads(f.read_bytes())
canonical={}
for directory in ['proofs','reductions','statements']:
    data=(d/(directory+'-2235.z')).read_bytes()
    assert data.endswith(b'\0')
    for line in data[:-1].split(b'\0'):
        meta,name=line.split(b'\t',1);canonical[directory+'/'+name.decode()]=meta.split()[2].decode()
for path,blob,status in js(d/'canonical-delta.json'):
    if status=='removed':canonical.pop(path,None)
    else:canonical[path]=blob
legacy=js(d/'live-legacy.json')
prs=js(p/'official26-physical.json')['pulls']
covered=set(js(d/'holds.json'))|{f['path'] for pr in prs for f in pr['files']}
signed={};public={};reads=js(d/'fresh-priority.json')
if (d/'legacy-priority/fresh-priority.json').is_file():reads+=js(d/'legacy-priority/fresh-priority.json')
for row in reads:
    assert row['status']==200
    (signed if '/queue?' in row['url'] else public).update(row['response']['earliest'])
rows=list(pub.archived_ready(p/'landing-52021/stock.git','8ee64baf13b9e1a2ecafb29421b0ad7617b98a90'))
print('verified archive',len(rows),flush=True)
print('legacy',[ (k,k in covered,signed.get(k),public.get(k),canonical.get(k)) for k in legacy['opt']],flush=True)
existing={r['path']:r for r in rows}
legacy_hashes={r[0]:r for r in js(d/'legacy-canonical.json')}
assert len(legacy_hashes)==6 and sum(r[1]==r[3] for r in legacy_hashes.values())==5
legacy_rows=[]
for name in legacy['opt']:
    r=legacy_hashes[name]
    assert canonical[name]==r[2]
    if r[1]==r[3]:continue
    raw=(d/'legacy-candidate.lean').read_bytes()
    assert pub.sha256(raw)==r[1]
    legacy_rows.append({'path':name,'source':raw,'prerequisite_path':'reductions/oeis-a187142.R1.lean'})
assert len(legacy_rows)==1

# Compare all 6 matching legacy handoffs to the exact existing official main blob, or to live signed/public holds.
req=[];out=[];seen=set()
for row in legacy_rows+rows:
    path=row['path']
    if path in seen:continue
    seen.add(path)
    raw=row.get('source')
    blob=hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest() if raw else None
    reason='signed' if path in signed else 'public' if path in public else 'filing hold' if path in covered else 'reserved' if Path(path).stem in legacy['reserved'] else 'canonical identical' if canonical.get(path) and blob==canonical.get(path) else 'canonical reduction' if canonical.get(path) and not path.startswith('proofs/') else 'inspect legacy incumbent' if raw is None else ''
    out.append({'path':path,'blob':blob,'canonical':canonical.get(path),'reason':reason,'prerequisite':row.get('prerequisite_path'),'parent_blob':canonical.get(row.get('prerequisite_path'))})
    if not reason:req.append(row)
staged={r['path'] for r in req}
eligible=[r for r in req if not pub.waiting_for_prerequisite(r,canonical,staged)]
getpaths=lambda it:[r['path'] for r in it]
cold=getpaths(pub.check_inputs(eligible,canonical))
eligible=[r for r in eligible if r['path']!=legacy_rows[0]['path']]
selected=getpaths(pub.check_inputs(eligible,canonical));full=getpaths(pub.check_inputs(eligible,canonical,limit=len(eligible)))
print('SELECTED',selected,flush=True);print('ALL',full,flush=True)
state={'scope':'public-state deterministic replay with the actual production archived_ready and check_inputs, excluding unavailable private machine journal/cooldowns','canonical':'7a38ee928219b6761c04a6775c6bc1aa269bb959','registry':'8ee64baf13b9e1a2ecafb29421b0ad7617b98a90','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'probes':len(reads),'signed_count':len(signed),'public_count':len(public),'cold_selected_six':cold,'rows':out,'eligible_including_later_prerequisites':full,'selected_six':selected}
(d/'selector.json').write_text(json.dumps(state,indent=2)+'\n')

"""Archive the checked arithmetic for reading local subtree addresses and a large concrete replay."""
import datetime,gzip,hashlib,io,json,tarfile
from pathlib import Path
D=Path(__file__).resolve().parent;W=D.parent;out=W/'balanced-repaired';mods=['IndexedWindow','IndexedWindow24','P80IndexedProbe','P80Thousand'];members={};proven={}
for m in mods:
 for n in (m+'.lean','kernel-receipts/'+m+'.json'):members[n]=D/n
 src=D/(m+'.lean');obj=D/(m+'.olean');r=json.loads((D/'kernel-receipts'/(m+'.json')).read_bytes());assert r['status']==0 and not r['stderr'] and 'warning:' not in r['stdout'] and 'sorryAx' not in r['stdout'] and r['source_sha256']==hashlib.sha256(src.read_bytes()).hexdigest() and r['olean_sha256']==hashlib.sha256(obj.read_bytes()).hexdigest();proven[m]=r['source_sha256']
for n in ['P80Thousand.json','sample_indexed.py','render_windows.py','hybrid_window.py','P80FastW.json.hybrid.json','replay_windows.py','solve_profiles.py','ordinary/h2-array-validation.json','ordinary/seed12-pilot.json','pilot_branch.py','ordinary/seed12-pure-branch.tree']:
 members[n]=D/n
for p in sorted((D/'ordinary/profiles').glob('profile*.json')):members['ordinary/profiles/'+p.name]=p
v=io.BytesIO()
with tarfile.open(fileobj=v,mode='w',format=tarfile.USTAR_FORMAT)as tar:
 for n,p in sorted(members.items()):
  b=p.read_bytes();e=tarfile.TarInfo(n);e.size=len(b);e.mtime=0;e.mode=0o644;tar.addfile(e,io.BytesIO(b))
target=out/'indexed-window-994-node-kernel.tar.gz';target.write_bytes(gzip.compress(v.getvalue(),compresslevel=9,mtime=0))
with tarfile.open(target) as t:
 assert sorted(t.getnames())==sorted(members)
 for n,p in members.items():assert t.extractfile(n).read()==p.read_bytes()
profiles=[json.loads(p.read_bytes())for p in sorted((D/'ordinary/profiles').glob('profile*.json'))];info=json.load(open(D/'P80Thousand.json')); t=datetime.datetime.now(datetime.timezone.utc).isoformat();rec={'utc':t,'pin':r['lean_version'],'git_checked_sources':proven,'first_red_80_subtree':info,'complete_independent_positive_window_profiles':len(profiles),'positive_window_nodes':sum(z['nodes']for z in profiles),'complete_registered_child':json.load(open(out/'independent-child4.json')),'archive_sha256':hashlib.sha256(target.read_bytes()).hexdigest(),'members':len(members),'note':'994 confirmed positions belong to a subtree of first red 80. The child-4 completion is by an independent geometric search, with each of the four exact colors checked against Lean mask declarations.'};(out/'indexed-window-994-receipt.json').write_text(json.dumps(rec,indent=2)+'\n');s=json.loads((out/'STATE-profile14-rup.json').read_bytes());s['native_kernel']['indexed_replay']=rec;s['updated_at']=t;s['step']='index_addressed_kernel_checker_verified_on_994_position_subtree';(out/'STATE-indexed-994.json').write_text(json.dumps(s,indent=2,sort_keys=True)+'\n');print(len(profiles),rec['positive_window_nodes'],info['nodes'],target.stat().st_size,rec['archive_sha256'])

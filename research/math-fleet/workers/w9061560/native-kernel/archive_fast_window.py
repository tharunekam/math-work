"""Archive a fully checked Green subcase and the optimized checker for the remaining cases."""
from datetime import datetime, timezone
from pathlib import Path
import base64, gzip, hashlib, io, json, re, tarfile
D = Path(__file__).resolve().parent
out = D.parent / 'balanced-repaired'
modules = ['FastWindowGeometry', 'FastWindowBoard', 'FastWindowWalk', 'FastWindowProof']
modules += json.loads((D/'H2HitW.json').read_bytes())['modules']
manifest = json.loads((D/'P80FastW.json').read_bytes()); first=[]
for module in manifest['modules']:
    p=D/'kernel-receipts'/f'{module}.json'
    if not p.exists() or json.loads(p.read_bytes())['status']!=0: break
    first.append(module)
modules += first
members = {name: D/name for name in ('run_probes.py','resume_windows.py','render_windows.py','replay_windows.py','solve_profiles.py','H2HitW.json','P80FastW.json','ordinary/H2.windows','ordinary/H2.windows.json','ordinary/units.txt')}
for name in modules:
    src=D/f'{name}.lean'; obj=D/f'{name}.olean'; rec=D/'kernel-receipts'/f'{name}.json'; r=json.loads(rec.read_bytes())
    assert r['source_sha256']==hashlib.sha256(src.read_bytes()).hexdigest() and r['olean_sha256']==hashlib.sha256(obj.read_bytes()).hexdigest()
    assert r['status']==0 and not r['stderr'] and not re.search(r'sorryAx|warning:|error:',r['stdout'])
    for line in r['stdout'].splitlines(): assert re.fullmatch(r"'.*' depends on axioms: \[propext, Classical.choice, Quot.sound\]", line)
    members[src.name]=src;members['kernel-receipts/'+rec.name]=rec
summary={'verified_utc':datetime.now(timezone.utc).isoformat(),'modules':modules,'complete_H2_geometric_subcase':{'declaration':'OMA.W315FirstRed.Window.H2Hit.closed','windows':1323,'manifest':json.loads((D/'H2HitW.json').read_bytes())},'first_red_80_unconditional_kernel_progress':{'required_modules':len(manifest['modules']),'verified_complete_prefix':len(first),'positions':manifest['positions'],'scope':'Individual branch results. The full profile remains open until its final theorem passes.'},'standalone_lean_version':r['lean_version'],'residual_ledger':'The optimized geometric checker and a second complete H2 contradiction passed. H2 is one residual of a registered child. These receipts do not replace original stock checks.'}
assert len(members)==len(set(members))
archive=io.BytesIO()
with tarfile.open(fileobj=archive,mode='w',format=tarfile.USTAR_FORMAT)as t:
    for name,p in sorted(members.items()):
        v=p.read_bytes();ent=tarfile.TarInfo(name);ent.size=len(v);ent.mtime=0;ent.mode=0o644;t.addfile(ent,io.BytesIO(v))
payload=gzip.compress(archive.getvalue(),compresslevel=9,mtime=0);encoded=base64.encodebytes(payload)
target=out/'H2-geometric-and-fast-window-kernel.tar.gz.b64';target.write_bytes(encoded)
with tarfile.open(fileobj=io.BytesIO(base64.b64decode(target.read_bytes())),mode='r:gz')as t:
    assert sorted(t.getnames())==sorted(members)
    for n,p in members.items(): assert t.extractfile(n).read()==p.read_bytes()
summary.update(archive_sha256=hashlib.sha256(payload).hexdigest(),members=len(members),compressed_bytes=len(payload))
(out/'fast-window-kernel-receipt.json').write_text(json.dumps(summary,indent=2)+'\n')
state=json.loads((out/'STATE-positive-window.json').read_bytes());state['updated_at']=summary['verified_utc'];state['native_kernel']['fast_window']=summary
state['native_kernel']['first_red_80_correction']='The initial 140337-position local P80W0000 process stopped with signal 9. An 80-position-per-subtree LCF replay on the independently verified 56964-position certificate is running, with the verified module prefix recorded separately.'
state['step']='optimized_kernel_checker_and_second_complete_H2_geometry_proof_passed'
(out/'STATE-fast-window.json').write_text(json.dumps(state,indent=2,sort_keys=True)+'\n');print(summary['archive_sha256'],len(members),len(encoded),len(first))

"""Make the verified all-case reproduction packet from exact original source and individual receipts."""
from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import gzip,io,json,subprocess,tarfile
D=Path(__file__).resolve().parent; W=D.parent; R=W/'balanced-repaired'; P=D/'ordinary/profiles'
m=json.loads((R/'all-four-window-obstructions.json').read_bytes())
assert m['profiles']==15 and set(m['source_files'])=={'H1','H2','H3','H4'}
files={'all-four-window-obstructions.json':R/'all-four-window-obstructions.json','positive_window.cpp':W/'solver/positive_window.cpp',
       'verify_profile.cpp':D/'verify_profile.cpp','reproduce_windows.py':D/'reproduce_windows.py','python_replay.py':D/'replay_windows.py','bind_to_original_roles.py':D/'all_window_witnesses.py',
       'original-traversal.log':D/'all-four-window-obstructions.log','kernel/SparseWindow.lean':D/'SparseWindow.lean','kernel/SparseP80Thousand.lean':D/'SparseP80Thousand.lean'}
for v in m['source_files'].values():
    for r in v['cases']:
        k=r['profile'];u=P/f'profile{k}.units'
        assert sha256(u.read_bytes()).hexdigest()==r['unit_sha256']
        files['units/'+u.name]=u
        p=P/f'profile{k}.json'
        if p.exists():
            x=json.loads(p.read_bytes())
            assert (x['nodes'],x['trace_sha256'])==(r['nodes'],r['trace_sha256'])
            files['python/'+p.name]=p
for name in ['SparseWindow','SparseP80Thousand','P80Thousand']:
    p=D/'kernel-receipts'/(name+'.json');v=json.loads(p.read_bytes())
    assert v['status']==0 and not v['stderr'] and 'sorryAx'not in v['stdout'] and 'warning:'not in v['stdout']
    assert v['source_sha256']==sha256((D/(name+'.lean')).read_bytes()).hexdigest() and v['olean_sha256']==sha256((D/(name+'.olean')).read_bytes()).hexdigest()
    files['kernel/'+p.name]=p
b=io.BytesIO()
with tarfile.open(fileobj=b,mode='w',format=tarfile.USTAR_FORMAT)as t:
    for name,p in sorted(files.items()):
        raw=p.read_bytes();info=tarfile.TarInfo(name);info.mode=0o644;info.size=len(raw);info.mtime=0;t.addfile(info,io.BytesIO(raw))
out=R/'all-positive-window-witnesses.tar.gz';out.write_bytes(gzip.compress(b.getvalue(),mtime=0,compresslevel=9))
with tarfile.open(out)as t:
    assert set(files)==set(t.getnames())
    for n,p in files.items():assert t.extractfile(n).read()==p.read_bytes()
state=json.loads((R/'STATE-indexed-994.json').read_bytes())
state['step']='independent_exhaustive_geometric_proof_complete_for_all_four_registered_children'
state['updated_at']=datetime.now(timezone.utc).isoformat()
state['native_kernel']['all_four_geometric_certificates']={'roles':4,'profiles':15,'positions':m['nodes'],'terminal_progressions':m['terminal_progressions'],'python_complete':sum(n.startswith('python/')for n in files),'replay_archive_sha256':sha256(out.read_bytes()).hexdigest(),'source_bound_negative_controls':3}
state['native_kernel']['sparse_window_replay']={'profile':12,'subtree_positions':994,'root':34893,'scope':'Pinned Lean kernel, clean, standard axioms','checker_source_sha256':sha256((D/'SparseWindow.lean').read_bytes()).hexdigest()}
profile0=W.parent/'green14-leaf/p110/rup/Profile0';a=profile0/'profile0-replay.tar.gz'
assert sha256(a.read_bytes()).hexdigest()=='d91f8988c14a5b1398d1e6db08938a5cbcf30b86adbfd33925ad0e71a5890c8f'
raw=json.loads((profile0/'receipt.json').read_bytes());assert raw['solver_exit']==20 and raw['checker_exit']==0 and 'c VERIFIED' in raw['c_checker']
state['native_kernel']['independent_profile0_positive_rup']={k:raw[k]for k in ['raw_bytes','raw_sha256','cnf_sha256','solver_exit','checker_exit','complete_compressed']}
(R/'STATE-all-windows.json').write_text(json.dumps(state,sort_keys=True,indent=2)+'\n')
print('self contained replay source',out.stat().st_size,sha256(out.read_bytes()).hexdigest(),len(files),flush=True)

"""Compile the general sieve and import every public conclusion in a fresh kernel."""
from pathlib import Path
from hashlib import sha256
import sys,json,os,subprocess
root=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
names=['ExponentLifts.lean','ImportExponentLifts.lean']
for f in names:
    assert not any(t in (root/f).read_bytes() for t in (b'sorry',b'admit',b'axiom '))
env=dict(os.environ,LEAN_PATH=str(root));runs=[]
for args in (['-j1','-o','ExponentLifts.olean',names[0]],['-j1',names[1]]):
    p=subprocess.run([str(lean),*args],cwd=root,capture_output=True,text=True,env=env)
    raw=p.stdout+p.stderr
    assert p.returncode==0 and all(w not in raw for w in ('error:','warning:','sorryAx')),raw
    assert all(n in raw for n in ('all_lifts_sound','bounded_singleton','periodic_remainder','second_source_residues')) and raw.count('[propext, Quot.sound]')==3 and raw.count('[propext]')==1
    assert (root/'ExponentLifts.olean').stat().st_size>15000
    runs.append(dict(command=args,exit=p.returncode,output=raw))
out=dict(lean=subprocess.check_output([str(lean),'--version'],text=True).strip(),sources={n:sha256((root/n).read_bytes()).hexdigest() for n in names},runs=runs)
(root/'exponent-lean-receipt.json').write_text(json.dumps(out,indent=2)+'\n')
print('KERNEL',out['sources'],flush=True)

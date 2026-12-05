"""Typecheck the standalone proof and import the independently built module proof."""
from pathlib import Path
import hashlib,json,subprocess,sys,os
root=Path(__file__).resolve().parent
lean=Path(sys.argv[1]).resolve()
env=os.environ.copy();env['LEAN_PATH']=str(root)
def checked(args,requires_axioms=False):
    cmd=[str(lean),'-j1',*args]
    result=subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True)
    output=result.stdout+result.stderr
    assert result.returncode==0 and 'error:' not in output and 'sorryAx' not in output,output
    if requires_axioms:assert '[propext, Classical.choice, Quot.sound]' in output
    return dict(arguments=args,exit=result.returncode,output=output)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
sources=['Trace.lean','Gaps.lean','Eleven.lean','NegativePellEleven.lean','Import.lean']
for name in sources:
    raw=(root/name).read_bytes()
    assert all(t not in raw for t in (b'sorry',b'admit',b'axiom '))
runs=[]
for name in sources[:3]:
    runs.append(checked(['-o',name[:-5]+'.olean',name],name=='Eleven.lean'))
    assert (root/(name[:-5]+'.olean')).stat().st_size>45000
runs.append(checked(['Import.lean'],True))
runs.append(checked(['NegativePellEleven.lean'],True))
receipt=dict(lean=subprocess.check_output([str(lean),'--version'],text=True).strip(),source_sha256={n:sha(root/n) for n in sources},runs=runs)
(root/'kernel-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('Verified exact source, standalone proof and fresh import',receipt['source_sha256']['NegativePellEleven.lean'],flush=True)

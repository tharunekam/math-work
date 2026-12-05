"""Check H1's finite countermodel connection against the actual lexical and geometric bases."""
from pathlib import Path
import sys,json,subprocess,os,hashlib
Q=Path(__file__).resolve().parent;O=Q/'whole';D=O/'H1-f16-ground';N=Q.parent/'native';G=Q.parent/'opt-upstream';H=N/'H3-c48-ground';ROOT=Q.parents[2]
proj='H1-f16';lean=ROOT/'checker-runtime/lean/bin/lean'
args=[str(lean),'-j1','-M','1100']
env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[D,N,G/('lex-'+proj),G/'lex-geometry',G]))}
basis=(H/'Basis.lean').read_text().replace('5576','5816').replace('5594','5850').replace('i < 18','i < 34')
connect=(H/'Connect.lean').read_text().replace('5594','5850').replace('ChildCounterexample true','ChildCounterexample false').replace('g 2 3 4 = true ∧ g 11 12 13 = true','g 2 3 4 = false ∧ g 11 12 13 = false')
receipt={}
for name,src in [('Basis',basis),('Connect',connect),('ConnectAudit','import Connect\n#print axioms W386Basis.countermodel\n#print axioms W386Basis.finiteOutcome\n')]:
    f=D/(name+'.lean');f.write_text(src)
    res=subprocess.run([*args,'-o',name+'.olean',f.name],cwd=D,env=env,capture_output=True,text=True);print(name,res.returncode,res.stdout[-400:],res.stderr[-300:],flush=True);res.check_returncode()
    receipt[name]=dict(source_sha256=hashlib.sha256(src.encode()).hexdigest(),log=res.stdout,exit=res.returncode)
assert 'sorryAx' not in str(receipt)
(Q/'connected-H1.json').write_text(json.dumps(receipt,indent=2)+'\n')

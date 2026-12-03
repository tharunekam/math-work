"""Build every group through the same private exclusive lock and save receipts."""
import hashlib,json,subprocess,sys,time
from pathlib import Path
own=Path(__file__).resolve().parent.parent
def done(name):
 p=own/(name+'.check.json')
 if not p.exists():return False
 j=json.loads(p.read_text());return j['exit_code']==0 and (own/(name+'.olean')).exists() and j['source_sha256']==hashlib.sha256((own/(name+'.lean')).read_bytes()).hexdigest()
def check(name):
 if done(name):return
 print('checking',name,flush=True)
 proc=subprocess.run([sys.executable,str(own/'check.py'),name+'.lean','--dev'])
 if proc.returncode:raise SystemExit(proc.returncode)
if __name__=='__main__':
 order=[17,39,38,37,36,35,34,2,3,14,*range(4,14),15,16,*range(18,34)]
 for g in order:check('ActiveGroup%02d'%g)
 for s in ['ActiveCoverage','FiniteNumeric']:check(s)

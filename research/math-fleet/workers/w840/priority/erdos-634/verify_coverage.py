"""Audit the physical proof and reduction closure for the canonical prime-triangle target."""
import hashlib,json,re,subprocess,sys
from pathlib import Path
from datetime import datetime,timezone
p=Path(sys.argv[1]) if len(sys.argv)>1 else Path('next-survey/triangle-current');j=json.loads((p/'canonical-geometry-closure.json').read_text())
c=j['closure'];files=j['physical_files'];witness=[]
def expand(k):
 q=c[k]
 if q['status']=='proof':
  path=q['path'];witness.append((k,path,files[path],[]));return
 assert q['status']=='reduction' and q['completed_by'],k
 r=q['completed_by'][0];path='reductions/'+r+'.lean';ch=q['branches'][r];witness.append((k,path,files[path],ch))
 for child in ch:expand(child)
expand('erdos-634')
db='/dev/shm/w634-canonical-reductions.git';url='https://github.com/lefttosolve2/open-math-agents.git'
def git(*a):return subprocess.check_output(['git','--git-dir='+db,*a],stderr=subprocess.PIPE,timeout=240)
subprocess.run(['git','init','-q','--bare',db],check=True)
oids=sorted({h for _,_,h,_ in witness})
for start in range(0,len(oids),20):
 git('fetch','--quiet','--no-tags','--no-write-fetch-head','--depth=1','--no-auto-maintenance','--filter=tree:0',url,*oids[start:start+20])
report=[]
for k,path,h,ch in witness:
 b=git('cat-file','blob',h);assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h
 s=b.decode();entry={'target':k,'file':path,'blob':h,'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
 if ch:
  sig=re.search(r'(?m)^theorem\s+main\s*:\s*((?:H[1-9]\d*\s*(?:→|->)\s*)+)',s);assert sig,(k,'reducer signature')
  ns=[int(z) for z in re.findall(r'H([1-9]\d*)',sig[1])];assert [int(z.rsplit('H',1)[1]) for z in ch]==ns,(k,ns,ch);entry['children']=ch;entry['reducer_hypotheses']=ns
 else:
  decl=re.search(r'(?m)^\s*(?:theorem|lemma)\s+(?:_root_\.)?OMA\.solution\s*:\s*([^:=\n]+)',s)
  assert decl,(k,'solution theorem');entry['solution_declaration']=decl[0].strip()
 report.append(entry)
out={'status':'already covered on canonical main by prior contributions','base':j['base'],'target':'erdos-634','method':'Parsed declared hypotheses from the exact canonical reduction each time and matched direct solution declarations to physically present Git blobs. This is a dependency/coverage audit; this script does not rerun the Lean kernel.','as_of':datetime.now(timezone.utc).isoformat(),'reducers':sum('children' in z for z in report),'proofs':sum('children' not in z for z in report),'witness':report}
(p/'audited-prime-triangle-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
print('matched physical reducer and proof declarations',out['reducers'],out['proofs'],j['base'])

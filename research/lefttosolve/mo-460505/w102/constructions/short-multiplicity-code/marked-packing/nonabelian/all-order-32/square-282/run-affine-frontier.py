"""Resume affine matching on one writer per observed canonical H section."""
import argparse,fcntl,hashlib,json,os,runpy,subprocess,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def digest(b):return hashlib.sha256(b).hexdigest()
def atomic(p,b):
 tmp=p.with_suffix(p.suffix+'.tmp');tmp.write_bytes(b);os.replace(tmp,p)
def run():
 p=argparse.ArgumentParser();p.add_argument('sections',type=Path);p.add_argument('state',type=Path);args=p.parse_args()
 sections=args.sections.resolve();state=args.state.resolve();state.mkdir(parents=True,exist_ok=True);os.chdir(ROOT)
 prep=runpy.run_path('first-exterior-input.py')['prep'];assemble=runpy.run_path('pattern-input.py')['assemble']
 sources=['affine-roots.cpp','pattern-input.py','first-exterior-input.py','inside-pivot-axes.py','four-max-orbits.json','fifteen-arrays.json','quotient-sections.py']
 versions={n:digest(Path(n).read_bytes())for n in sources};q=runpy.run_path('quotient-sections.py');sym=q['actions']()
 with tempfile.TemporaryDirectory()as td:
  cmd=Path(td)/'examine';subprocess.run(['c++','-O3','-std=c++17','affine-roots.cpp','-o',str(cmd)],check=True)
  for row in sections.read_text().splitlines():
   key=json.dumps(q['normalize'](row,sym),separators=(',',':')).encode();d=state/digest(key);d.mkdir(exist_ok=True)
   with (d/'lock').open('a')as lock:
    try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    except BlockingIOError:continue
    if not (d/'input.tsv').exists():atomic(d/'input.tsv',(row+'\n').encode())
    row=(d/'input.tsv').read_text().strip();assert key==json.dumps(q['normalize'](row,sym),separators=(',',':')).encode()
    md=dict(sources=versions,input_sha256=digest((d/'input.tsv').read_bytes()),canonical_sha256=d.name)
    if (d/'manifest.json').exists():assert json.loads((d/'manifest.json').read_text())==md
    else:atomic(d/'manifest.json',(json.dumps(md,indent=2)+'\n').encode())
    if (d/'complete.json').exists():continue
    pat=d/'omissions.json'
    if not pat.exists():atomic(pat,(json.dumps(prep(row),separators=(',',':'))+'\n').encode())
    def save(out):atomic(d/'complete.json',(json.dumps(out,separators=(',',':'))+'\n').encode());print(d.name,out,flush=True)
    if not json.loads(pat.read_text())['patterns']:save(dict(status='NO_OMISSIONS'));continue
    data=(' '.join(map(str,assemble(pat,set())))+'\n').encode()
    roots=d/'roots.tsv';results=[];found=False
    if roots.exists():
     for line in roots.read_bytes().splitlines(keepends=True):
      if not line.endswith(b'\n'):break
      v=list(map(int,line.split()));assert len(v)==6 and v[0]==len(results) and v[-1]==0;results.append(line)
     atomic(roots,b''.join(results))
    first=len(results);proc=subprocess.Popen([str(cmd),str(first),'1000000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    proc.stdin.write(data);proc.stdin.close();header=proc.stdout.readline().split()
    assert header[0]==b'start' and len(header)==6;domain=int(header[-1]);root=first
    with roots.open('ab',buffering=0)as journal:
     for line in proc.stdout:
      v=line.split()
      assert v[0]==b'root' and int(v[1])==root and len(v)==7
      if int(v[-1]):
       witness=proc.stdout.read();assert witness.startswith(b'witness ') and b'plane 'in witness
       atomic(d/'witness.txt',line+witness);found=True;break
      journal.write(b' '.join(v[1:])+b'\n');root+=1
    assert proc.wait()==0
    if found:save(dict(status='NECESSARY_AFFINE_CONFIGURATION',root=root))
    else:
     assert root==domain
     save(dict(status='EXCLUDED',roots=domain,root_sha256=digest(roots.read_bytes())))
if __name__=='__main__':run()

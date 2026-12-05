"""Explore the next 278-cell density obstruction after the 138-cell lower theorem."""
from pathlib import Path
import itertools,json,subprocess,time,hashlib
D=Path(__file__).resolve().parent
N=278
rows=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,139) for a in range(N-2*d)]
rows += [[a+d*t+1 for t in range(17)] for d in range(1,18) for a in range(N-16*d)]
n=N
def add(*xs):
 v=[]
 for x in xs:
  if x is True:return
  if x is False:continue
  if -x in v:return
  if x not in v:v.append(x)
 rows.append(v)
def neg(x):
 return not x if type(x)==bool else -x
def count_grid(grid,cap):
 global n
 L=len(grid);M=[[True]+[False]*(cap+1)]
 for bit in grid:
  curr=[True]+list(range(n+1,n+cap+2));n+=cap+1
  prev=M[-1]
  for t in range(1,cap+2):
   # c(t) iff prev(t) or (bit and prev(t-1))
   add(neg(prev[t]),curr[t]);add(-bit,neg(prev[t-1]),curr[t])
   add(neg(curr[t]),prev[t],bit);add(neg(curr[t]),prev[t],prev[t-1])
  M.append(curr)
 add(neg(M[L][cap+1]),)
 for w,b in windows:
  for s in range(L-w+1):
   for v in range(cap+1):
    add(neg(M[s][v]),M[s+w][v+b] if v+b<=cap+1 else False)
 return M

import sys,os,shutil,lzma,mmap
outdir=Path(sys.argv[1]).resolve();outdir.mkdir(parents=True,exist_ok=True)
mode=sys.argv[2];assert mode in ('registered','parity69','experimental')
windows=[(17,1),(34,2),(51,3),(62,4),(73,5),(85,6),(102,8)]
if mode=='parity69':windows.append((69,5))
if mode=='experimental':windows.extend([(69,5),(83,6),(93,7),(115,9),(124,10),(133,11)])
for pos in (1,2):
   table=count_grid(list(range(pos,279,2)),12)
   add(table[139][12])
# Zero-based 276 and 277 are both blue. A red occurs in the registered 261..275 range.
add(-277);add(-278);add(*range(262,277))
# Negation of the exact H4 endpoint witness. Every valid distance d is included once.
for distance in range(1,140):
   add(-(279-2*distance),-(279-distance))
stem=outdir/('counter-24-'+mode)
f=stem.with_suffix('.cnf');f.write_text(f'p cnf {n} {len(rows)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in rows))
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as inp:
  while chunk:=inp.read(4*1024*1024):h.update(chunk)
 return h.hexdigest()
actual=[shutil.which('cadical'),'-c',sys.argv[3],'--lrat','--no-binary',str(f),str(stem.with_suffix('.lrat'))]
start=time.monotonic()
with stem.with_suffix('.log').open('w') as log:
 q=subprocess.run(actual,stdout=log,stderr=subprocess.STDOUT)
record={'windows':windows,'native_derivation_only':True,'variables':n,'base_clauses':len(rows),'cnf_sha256':sha(f),'command':actual,'solver_result':q.returncode,'elapsed_seconds':round(time.monotonic()-start,3),'case':'exactly 12 red in each parity; both registered blue endpoints and red tail; no red pair with endpoint 278'}
print(record,flush=True);assert q.returncode in (0,10,20)
if q.returncode==10:
 vals=[int(x) for ln in stem.with_suffix('.log').read_text().splitlines() if ln.startswith('v ') for x in ln.split()[1:]]
 assignment={abs(x):x>0 for x in vals if x}
 assert all(any(assignment[abs(x)]==(x>0) for x in row) for row in rows)
 reds={i-1 for i in range(1,279) if assignment[i]};assert sum(i%2==0 for i in reds)==12 and len(reds)==24 and {276,277}.isdisjoint(reds)
 assert any(k in reds for k in range(261,276))
 assert not any((278-d) in reds and (278-2*d) in reds for d in range(1,140))
 assert all(not(a in reds and a+d in reds and a+2*d in reds) for d in range(1,139) for a in range(278-2*d))
 assert all(any(a+j*d in reds for j in range(17)) for d in range(1,18) for a in range(278-16*d))
 record['checked_countermodel_reds']=sorted(reds)
elif q.returncode==20:
 raw=stem.with_suffix('.lrat');trim=stem.with_suffix('.trim.lrat');needed=set();spans=[];empty=None
 with raw.open('rb') as fraw,mmap.mmap(fraw.fileno(),0,access=mmap.ACCESS_READ) as proof:
  end=len(proof)
  while end:
   start=proof.rfind(b'\n',0,end-1)+1;row=proof[start:end].split();last=end;end=start
   if not row or row[1]==b'd':continue
   idx=int(row[0])
   if empty is None:assert row[1]==b'0';needed.add(idx);empty=idx
   if idx not in needed:continue
   needed.remove(idx);cut=row.index(b'0',1);assert row[-1]==b'0'
   for entry in row[cut+1:-1]:
    h=int(entry);assert 0<h<idx
    if h>len(rows):needed.add(h)
   spans.append((start,last))
  assert empty is not None and not needed
  with trim.open('wb') as dst:
   for i,j in reversed(spans):dst.write(proof[i:j])
 checked=json.loads(subprocess.check_output([os.environ['W117_REPLAY'],str(f),str(trim)]))
 assert checked['empty']==empty and checked['retained_steps']==len(spans)
 compressed=stem.with_suffix('.trim.lrat.xz')
 with trim.open('rb') as inp,lzma.open(compressed,'wb',preset=3) as dst:shutil.copyfileobj(inp,dst)
 record.update(strict_positive_rup=checked,trimmed_sha256=sha(trim),compressed_sha256=sha(compressed),compressed_bytes=compressed.stat().st_size)
 trim.unlink()
stem.with_suffix('.lrat').unlink(missing_ok=True)
stem.with_suffix('.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record),flush=True)

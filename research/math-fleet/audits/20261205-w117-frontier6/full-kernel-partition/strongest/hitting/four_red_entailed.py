"""Check the five potentially useful six-red consequences using W02's hitting search on the unchanged original CNF."""
from pathlib import Path
import gzip,json,subprocess,tempfile,struct,hashlib,resource,time
D=Path(__file__).resolve().parent;R=D.parents[2];data=(R/'input/inputs/formula.cnf').read_bytes();sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(data)=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
rows=[tuple(map(int,l.split()[:-1])) for l in data.decode().splitlines()[1:]]
edges=[tuple(v-1 for v in r) for r in rows if all(l>0 for l in r)];assert len(edges)==2279
forb=[tuple(-v-1 for v in r) for r in rows if all(l<0 for l in r)]
unit=0;pair=[0]*278;tri=[[0]*278 for _ in range(278)]
for a in forb:
 if len(a)==1:unit|=1<<a[0]
 elif len(a)==2:pair[a[0]]|=1<<a[1];pair[a[1]]|=1<<a[0]
 else:
  assert len(a)==3
  for i in range(3):
   for j in range(3):
    if i!=j:tri[a[i]][a[j]]|=1<<a[3-i-j]
masks=[sum(1<<v for v in e) for e in edges]
def replay(raw,guard):
 w=memoryview(raw).cast('H');cur=forced=branch=leaves=0
 def put(rs,bs,x):
  assert not (bs>>x&1);bs|=pair[x]
  for y in rs:bs|=tri[x][y]
  return (x,)+rs,bs
 def walk(rs,rm,bs):
  nonlocal cur,forced,branch,leaves
  i=w[cur]-1;cur+=1;assert 0<=i<len(edges) and masks[i]&rm==0;n=0
  for x in edges[i]:
   if bs>>x&1:continue
   new,b=put(rs,bs,x);walk(new,rm|(1<<x),b);bs|=1<<x;n+=1
  if n==0:leaves+=1
  elif n==1:forced+=1
  else:branch+=1
 rs=();bs=unit
 for v in guard:
  if v<0:bs|=1<<(-v-1)
 for v in guard:
  if v>0:rs,bs=put(rs,bs,v-1)
 walk(rs,sum(1<<v for v in rs),bs);assert cur==len(w)
 return dict(nodes=cur,true_conflicts=leaves,multiway_resolutions=branch,single_red_inferences=forced)
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
with tempfile.TemporaryDirectory() as td:
 t=Path(td);(t/'hitting.cpp').write_bytes((D/'hitting.cpp').read_bytes());subprocess.run(['python',str(D/'make_tree.py')],cwd=t,check=True);c=t/'hitting_tree.cpp';s=c.read_text().replace('proof_words>250000','proof_words>35000000').replace('if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");','if(edge<0)return;');c.write_text(s)
 exe=t/'hit';import shutil
 matches=[q for q in Path('/dev/shm/w117-f6-recovered-native').glob('tmp*/hitting_tree.cpp') if q!=c and q.read_bytes()==c.read_bytes() and (q.parent/'hit').is_file()]
 if matches:shutil.copy(matches[0].parent/'hit',exe)
 else:subprocess.run(['g++','-std=c++20','-O3',str(c),'-o',str(exe)],check=True)
 (t/'formula').write_bytes(data)
 red=[202,219,238,245]
 supports=[]
 for v,path in [(196,D/'deep-original/five-core-983.json'),(187,D/'implied-blue-projection/core913-with-entailed-blues.json'),(225,D/'deep-original/five-core-975.json')]:
  if not path.is_file() and v==225:continue
  proof=json.loads(path.read_bytes())
  if v==225 and proof.get('exit')!=20:continue
  assert proof['exit']==20 and sorted(proof.get('positive_guard',proof['guard']))==sorted(red+[v]) and proof['formula_sha256']==sha(data)
  supports.append(dict(blue=v,path=str(path.relative_to(D)),raw_sha256=proof['raw_sha256'],steps=proof['independent']['nodes']))
 assert set(a['blue'] for a in supports)>={187,196}
 cases=[('four-weighted-trie',red+[-x['blue'] for x in supports])]
 for i,q in cases:
  (t/'guard').write_text(' '.join(map(str,q))+'\n');output=D/'four-red-projection';output.mkdir(exist_ok=True)
  if (output/(i+'.json')).is_file():continue
  start=time.monotonic();p=subprocess.run([str(exe),'formula','1350','cube','guard'],cwd=t,text=True,capture_output=True,preexec_fn=no_core);r=dict(guard=q,formula_sha256=sha(data),source_sha256=sha(s.encode()),entailed_blues=supports,positive_guard=red,exit=p.returncode,stdout=p.stdout[-900:],stderr=p.stderr[-650:],seconds=round(time.monotonic()-start,3))
  if p.returncode==20:
   raw=(t/'hitting-certificate.bin').read_bytes();r['independent']=replay(raw,q);gz=gzip.compress(raw,6,mtime=0);(output/(str(i)+'.u16.gz')).write_bytes(gz);r.update(raw_sha256=sha(raw),compressed_sha256=sha(gz),bytes=len(gz))
  if p.returncode==10:
   line=next(l for l in p.stdout.splitlines() if l.startswith('model red'));red=set(map(int,line.split()[2:]));assert all((abs(x) in red)==(x>0) for x in q) and all(any((abs(l) in red)==(l>0) for l in row) for row in rows);r['satisfying_model']=sorted(red)
  (output/(str(i)+'.json')).write_text(json.dumps(r,indent=2)+'\n');print(i,q,p.returncode,r.get('independent'),flush=True)

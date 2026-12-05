"""Rebuild the complete 2,862-parent min-codegree frontier without any old local files."""
import gzip,hashlib,itertools,json,lzma,os,subprocess,sys,tarfile
from pathlib import Path
def run(*a,**kw):return subprocess.run(a,check=True,**kw)
pins={'mincode/source.c':'ea4e42f7af191d58e2481fe2ca3707461694bedc','mincode/classify.c':'c5d59ed45ccfaa3b336bee5e7dde1e9dcd550b1b','mincode/canon.cpp':'29e86fa070ecb7f6b8550f919d3847d85954cb66','parents.gz':'a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4','patch.py':'818a6fd7611af54a826de5c0f24d1235dcf003c0','mincode/run.py':'d31205b9d3fc7c6f317e35e3ffa1d23020e499c6'}
Path('mincode').mkdir(exist_ok=True);run('git','init','-q','--bare','objects.git');run('git','-C','objects.git','fetch','-q','--no-tags','--depth=1','https://github.com/tharunekam/math-work.git',*pins.values())
for name,oid in pins.items():Path(name).write_bytes(subprocess.check_output(['git','-C','objects.git','cat-file','blob',oid]))
run(sys.executable,'patch.py');root=Path.cwd();d=(root/'mincode');run('cc','-O3','-std=c11','search.c','-o','search',cwd=d);run('cc','-O2','-std=c11','-c','classify.c','-o','classify.o',cwd=d);run('c++','-O3','-std=c++17','classify.o','canon.cpp','-o','classify',cwd=d)
sys.path.insert(0,str(d));os.chdir(d);import run as census
original=json.loads(gzip.decompress((root/'parents.gz').read_bytes()));T=list(itertools.combinations(range(12),3));P=list(itertools.combinations(range(12),2));coverage=[];result={};all172=set()
for e in (172,173,174):
 result[e]={}
 for p in (134,135,136):
  raw=original[f's12e{p}'];keep=[];labels=[]
  for i,z in enumerate(raw):
   E={t for t,b in zip(T,z) if b=='1'};assert len(z)==220 and len(E)==p
   degrees={ab:0 for ab in P}
   for v in E:
    for ab in itertools.combinations(v,2):degrees[ab]+=1
   if min(degrees.values())>=4:keep.append(int(z[::-1],2).to_bytes(28,'little'));labels.append(i)
  (d/f'parent-index-{p}.json').write_text(json.dumps(labels)+'\n');seen=set();node_count=0
  for first in range(0,len(keep),350):
   tag=f'check-12-{p}-{e}-{first}';seen.update(census.one(12,p,e,keep[first:first+350],tag));node_count+=json.loads((d/tag/'receipt.json').read_bytes())['nodes']
  if e==172:all172.update(seen)
  else:assert not seen
  result[e][p]={'source_rows':len(raw),'qualified':len(keep),'nodes':node_count,'canonical':len(seen)}
  print(e,p,result[e][p],flush=True)
assert len(all172)==24 and not census.inherited(13,sorted(all172))
(d/'known172-all.bin').write_bytes(b''.join(sorted(all172)))
r={'schema':'w67-s13-known-order12-frontier-v1','input_pins':pins,'counts':result,'maximal_12_deletion_sizes':[134,135,136],'order13_min_codegree':5,'surviving_old172_refined_geometry':0,'old172_mask_sha256':hashlib.sha256((d/'known172-all.bin').read_bytes()).hexdigest(),'other_12_deletion_sizes':'The 133-edge size172 frontier requires a separate census.'}
(d/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
with tarfile.open(root/'known-codegree-frontier.tar.xz','w:xz',preset=2) as a:
 for p in sorted(d.glob('check-12-*')):
  for name in ['receipt.json','rows.xz','labels.xz','out.classes.xz','out.origins.xz','out.maps.xz','input.bin.xz']:a.add(p/name,arcname=p.name+'/'+name)
 for p in list(d.glob('parent-index-*.json'))+[d/'receipt.json',d/'known172-all.bin',d/'search.c']:a.add(p,arcname=p.name)

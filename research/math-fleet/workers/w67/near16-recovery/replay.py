"""Restore the 80 complete durable near-16 shards; recompute only the remaining 30."""
import argparse,gzip,hashlib,io,json,lzma,os,subprocess,sys,tarfile
from pathlib import Path
pins={'scan.py':'4194171c4d714466775a724c38d0e8f4120788f8','aggregate.py':'557f65c7d201e8e35f39921b61d9412ecda9d4a9','near/symmetric.c':'ea4e42f7af191d58e2481fe2ca3707461694bedc','r335-0/check.c':'c5d59ed45ccfaa3b336bee5e7dde1e9dcd550b1b','r335-0/canon.cpp':'29e86fa070ecb7f6b8550f919d3847d85954cb66','catalogues.tar.gz':'858912d123c4101f865aab11a398cad185dce1b7','existing.json':'66fe4d497a4dbe989cdad3759ca6b55002fef03b'}
def run(*a,**kw):return subprocess.run(a,check=True,**kw)
def materialize(items,repo):
 missing=[oid for oid in items.values() if subprocess.run(['git','-C',str(repo),'cat-file','-e',oid],stderr=subprocess.DEVNULL).returncode]
 if missing:run('git','-C',str(repo),'fetch','-q','--no-tags','--depth=1','https://github.com/tharunekam/math-work.git',*sorted(set(missing)))
 for name,oid in items.items():
  p=Path(name);p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(subprocess.check_output(['git','-C',str(repo),'cat-file','blob',oid]))
def inventory():
 return [f'near/sym-{p}-{t}-{a}-{min(a+s,n)}.tar' for t in (334,333) for p,n,s in ((275,8,1),(274,280,6)) for a in range(0,n,s)]
def main():
 q=argparse.ArgumentParser();q.add_argument('--shard',type=int);q.add_argument('--combine',action='store_true');q.add_argument('--parts',type=Path);a=q.parse_args()
 repo=Path('object-cache.git').resolve();run('git','init','-q','--bare',str(repo));materialize(pins,repo);prior=json.loads(Path('existing.json').read_bytes());rows=inventory();assert len(prior)==80 and len(rows)==110 and set(prior)<=set(rows);missing=[k for k in rows if k not in prior];assert len(missing)==30
 if a.combine:
  materialize({name:item['oid'] for name,item in prior.items()},repo)
  for n,m in prior.items():assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==m['sha256']
  for n in missing:
   h=list(a.parts.rglob(Path(n).name));assert len(h)==1,(n,h);Path(n).write_bytes(h[0].read_bytes())
  for t in (334,333):run(sys.executable,'aggregate.py',str(t))
  return
 assert a.shard is not None and 0<=a.shard<10
 with tarfile.open('catalogues.tar.gz','r:gz') as arc:
  for path in ('historical15.gz','two220out274/roster.gz'):
   p=Path('near')/path;p.parent.mkdir(exist_ok=True,parents=True);p.write_bytes(arc.extractfile(path).read())
 run('cc','-O3','-std=c11','near/symmetric.c','-o','near/symmetric');run('cc','-O2','-std=c11','-c','r335-0/check.c','-o','r335-0/check.o');run('c++','-O3','-std=c++17','r335-0/canon.cpp','r335-0/check.o','-o','r335-0/classify')
 for n in missing[a.shard::10]:
  pat=Path(n).stem.split('-');_,p,t,lo,hi=pat;run(sys.executable,'scan.py',p,t,lo,hi)
  work=Path(n).with_suffix('');receipt=json.loads((work/'receipt.json').read_bytes());assert not receipt['unresolved']
  with tarfile.open(n,'w') as out:
   for f in ('receipt.json','rows.xz','label.xz','out.classes.xz','out.maps.xz','out.origins.xz','out.saturated.xz','out.extendible.xz'):out.add(work/f,arcname=f)
if __name__=='__main__':main()

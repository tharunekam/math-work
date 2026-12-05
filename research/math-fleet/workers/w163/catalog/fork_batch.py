from pathlib import Path
import collections,hashlib,json,subprocess
base=Path('w99pivot')
dest=Path('w163/catalog')
heads=collections.defaultdict(list)
for line in (base/'fork-heads.tsv').read_text().splitlines():
 sha,ref=line.split();heads[sha].append(ref)
p=subprocess.Popen(['git','--git-dir','/tmp/w99-submitfork-verify.git','--no-lazy-fetch','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def obj(sha):
 p.stdin.write(sha.encode()+b'\n');p.stdin.flush()
 h=p.stdout.readline().split()
 assert len(h)==3,(sha,h)
 ty=h[1].decode();n=int(h[2]);data=p.stdout.read(n);assert p.stdout.read(1)==b'\n'
 assert hashlib.sha1(ty.encode()+b' '+str(n).encode()+b'\0'+data).hexdigest()==sha
 return data
def tree(sha):
 d=obj(sha);i=0
 while i<len(d):
  j=d.index(b' ',i);k=d.index(b'\0',j+1)
  yield d[j+1:k],d[k+1:k+21].hex()
  i=k+21
roots={s: obj(s).split(b'\n',1)[0].decode().split()[1] for s in heads}
subs={s:{name.decode():v for name,v in tree(s) if name in (b'proofs',b'reductions')} for s in set(roots.values())}
match={s:[k.decode() for k,v in tree(s) if k.startswith(b'Erdos161.erdos_161.parts.i.')] for s in {v for rec in subs.values() for v in rec.values()}}
out={'scoped_repository':'https://github.com/tharunekam/open-math-agents','prefix':'Erdos161.erdos_161.parts.i.','heads':heads,'roots':roots,'path_trees':subs,'tree_matches':match}
path=dest/'fork-prefix-batch.json';path.write_text(json.dumps(out,indent=1)+'\n')
print('heads, commits, distinct roots, relevant trees, actual matches:',sum(map(len,heads.values())),len(heads),len(subs),len(match),{i:x for i,x in match.items() if x},'sha256',hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
p.stdin.close();p.wait()

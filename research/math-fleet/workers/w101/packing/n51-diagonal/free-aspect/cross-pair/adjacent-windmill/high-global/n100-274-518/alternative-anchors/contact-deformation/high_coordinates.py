"""Index explicit oblong square coordinate arrays already present in the local W101 Git objects."""
from pathlib import Path
import collections, hashlib, json, os, subprocess, sys
root=Path(sys.argv[1]).resolve()
env={**os.environ,'GIT_NO_LAZY_FETCH':'1'}
git=['git','--git-dir='+str(root)]
ref='48913eeb04293653e5069a652e881486c1b2dcb2'
scope='research/math-fleet/workers/w101/packing/'
tree=subprocess.check_output(git+['ls-tree','-r','-l',ref,'--',scope],env=env,text=True).splitlines()
files=[]
for row in tree:
 meta,path=row.split('\t',1);bits=meta.split()
 if len(bits)!=4 or not path.endswith('.json') or int(bits[3])>8000000:continue
 files.append((path,bits[2],int(bits[3])))
proc=subprocess.Popen(git+['cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,env=env)
seen=set();rows=[];traffic=0;missing=0;processed=0
def visit(a,loc,out):
 if isinstance(a,dict):
  for k,v in a.items():
   if isinstance(v,(list,dict)):visit(v,loc+[k],out)
  return
 if not isinstance(a,list) or not a:return
 row=a[0]
 if isinstance(row,list) and len(row)==5 and all(type(x)==int for x in row) and len(a)>=4:
  if not all(isinstance(z,list) and len(z)==5 and all(type(x)==int for x in z) and z[0]>=1 and min(z[3:])==z[0] and max(z[3:])==z[0]+1 and min(z[1:3])>=0 for z in a):return
  if len({z[0] for z in a})!=len(a):return
  w=max(z[1]+z[3] for z in a);h=max(z[2]+z[4] for z in a)
  if w!=h or w<270 or sum(z[3]*z[4] for z in a)!=w*w:return
  canon=tuple(sorted(tuple(z) for z in a))
  if canon in seen:return
  seen.add(canon)
  out.append([path,sha,loc,w,a])
  return
 for k,v in enumerate(a):
  if isinstance(v,(list,dict)):visit(v,loc+[k],out)
for path,sha,sz in files:
 proc.stdin.write((sha+'\n').encode());proc.stdin.flush()
 summary=proc.stdout.readline().decode().split()
 if len(summary)!=3:missing+=1;continue
 size=int(summary[2]);data=proc.stdout.read(size);assert proc.stdout.read(1)==b'\n'
 traffic+=size;processed+=1
 try:o=json.loads(data)
 except (ValueError,UnicodeError):continue
 visit(o,[],rows)
 if len(rows) and processed%1000==0:print('processed',processed,'high square witnesses',len(rows),flush=True)
proc.stdin.close();proc.wait()
Path('high-coordinate-records.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
stats=dict(sourceCommit=ref,files=len(files),checked=processed,missing=missing,bytes=traffic,distinctHighCoordinates=len(rows),sides=dict(sorted(collections.Counter(r[3] for r in rows).items())))
Path('high-coordinate-sources.json').write_text(json.dumps(stats,separators=(',',':'))+'\n')
print('FINAL',json.dumps({**stats,'sides':len(stats['sides'])}),flush=True)

"""Verify registered receipts and source bytes in a single immutable Git pack."""
from pathlib import Path
import argparse,hashlib,json,subprocess
parser=argparse.ArgumentParser()
parser.add_argument("directory",type=Path)
args=parser.parse_args()
d=args.directory

p=d/'work.git';rev='bba72be37234317ff77c6d0bf4c7ff80b0c11626';p.mkdir(exist_ok=True)
git=['git','-C',str(p)]
def run(*args,stdin=None):
 return subprocess.run([*git,*args],input=stdin,stdout=subprocess.PIPE,check=True,timeout=140).stdout
if not (p/'config').is_file():
 run('init','--bare','--quiet');run('remote','add','origin','https://github.com/tharunekam/math-work.git')
 run('config','remote.origin.promisor','true');run('config','remote.origin.partialclonefilter','tree:0')
run('-c','fetch.negotiationAlgorithm=noop','fetch','--quiet','--depth=1','--filter=tree:0','--no-tags','origin',rev)
reg_bytes=run('show',rev+':verification/oma-publication/ready.json');(d/'registry.json').write_bytes(reg_bytes)
reg=json.loads(reg_bytes)
names={row[k] for row in reg['files'] for k in ['source','receipt']}
tree={line.split('\t')[1]:line.split()[2] for line in run('ls-tree',rev,'--',*sorted(names)).decode().splitlines()}
assert set(tree)==names
ids=sorted(set(tree.values()));run('-c','fetch.negotiationAlgorithm=noop','fetch','--quiet','--no-tags','--filter=tree:0','--stdin','origin',stdin=('\n'.join(ids)+'\n').encode())
pack=run('--no-lazy-fetch','cat-file','--batch',stdin=('\n'.join(ids)+'\n').encode());at=0;blobs={}
for oid in ids:
 stop=pack.index(b'\n',at);oid2,typ,size=pack[at:stop].split();assert oid==oid2.decode() and typ==b'blob'
 at=stop+1;size=int(size);b=pack[at:at+size];at+=size;assert pack[at]==10;at+=1
 assert hashlib.sha1(b'blob '+str(size).encode()+b'\0'+b).hexdigest()==oid
 blobs[oid]=b
assert at==len(pack)
records=[]
for row in reg['files']:
 src=blobs[tree[row['source']]];check=blobs[tree[row['receipt']]];ver=json.loads(check)
 assert tree[row['source']]==row['blob'] and hashlib.sha256(src).hexdigest()==row['sha256']
 assert hashlib.sha256(check).hexdigest()==row['receipt_sha256']
 assert ver['file']==row['path'] and ver['verdict']=='accepted' and ver['ok'] and not ver['errors']
 records.append({'path':row['path'],'source_blob':row['blob'],'source_sha256':row['sha256'],'bytes':len(src),
                 'receipt_blob':tree[row['receipt']],'receipt_sha256':row['receipt_sha256'],'prerequisite':ver.get('prerequisite'),'kind':row['kind']})
out={'head':rev,'registry_blob':run('rev-parse',rev+':verification/oma-publication/ready.json').decode().strip(),
     'total':len(records),'source_bytes':sum(q['bytes'] for q in records),'records':records}
(d/'registered-receipts.json').write_text(json.dumps(out,indent=2)+'\n');print('Verified',len(records),out['source_bytes'],flush=True)

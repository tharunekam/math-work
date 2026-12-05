"""Create the concrete checked whole-guard inputs and preserve the original four-case invocation."""
from pathlib import Path
import gzip,hashlib,json,sys,subprocess,tempfile
here=Path(__file__).resolve().parent;prior=here.parent/'regional-first-four';pair=here/'complete-pair';pair.mkdir(exist_ok=True)
source=next(p for p in here.parents if (p/'input/inputs/formula.cnf').exists())/'input/inputs/formula.cnf'
H=lambda b:hashlib.sha256(b).hexdigest();git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest();meta=[]
for i,entry in [(1211,here/'joined/case1211.u16.gz'),(1218,here/'canonical1218/case1218-whole.u16.gz'),(1705,here/'withheld/case1705-direct.u16.gz')]:
 packed=entry.read_bytes();raw=gzip.decompress(packed);parts=[]
 if i==1211:parts=['../joined/case1211.u16.gz']
 else:
  for n,offset in enumerate(range(0,len(packed),410000)):
   f=pair/f'case{i}.u16.gz.part{n}';f.write_bytes(packed[offset:offset+410000]);parts.append(f.name)
 with tempfile.NamedTemporaryFile(dir='/dev/shm')as f:
  f.write(raw);f.flush();observed=json.loads(subprocess.check_output(['node',str(prior/'check.cjs'),str(source),str(prior/'canonical-roster.json'),str(i),f.name],text=True))
 rec=dict(id=i,file='case'+str(i)+'.u16',gzip_parts=parts,packed_sha256=H(packed),sha256=H(raw),git=git(raw),bytes=len(raw),nodes=observed['nodes'],replay=observed);assert len(raw)==2*observed['nodes'];meta.append(rec)
(pair/'direct.json').write_text(json.dumps(meta,indent=2)+'\n')
kernel=(prior/'kernel.py').read_text();assert git(kernel.encode())=='efbbdb08893566acdb86eb5924b2440cddcfd2e9'
kernel=kernel.replace("assert id in [1201,1202,1203,1204]","assert id in [1201,1202,1203,1204,1211,1218,1705]")
kernel=kernel.replace("packet=source.parent/'regional-first-four'","shared=source.parent/'regional-first-four'\npacket=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else shared")
kernel=kernel.replace("raw=(packet/meta['file']).read_bytes();assert", """if 'gzip_parts' in meta:
 packed=b''.join((packet/name).read_bytes()for name in meta['gzip_parts'])
 assert sha(packed)==meta['packed_sha256']
 raw=gzip.decompress(packed)
 replay_file=out/meta['file'];replay_file.write_bytes(raw)
else:
 replay_file=packet/meta['file'];raw=replay_file.read_bytes()
assert""").replace("roster=packet/'canonical-roster.json'","roster=shared/'canonical-roster.json'").replace("str(packet/'check.cjs')","str(shared/'check.cjs')").replace("str(packet/meta['file'])","str(replay_file)")
compile(kernel,'kernel.py','exec');(pair/'kernel.py').write_text(kernel)
old=(here/'regional-first-four.yml').read_text();ew=old.replace('four previously open signed historical Green17 guards','canonical Green17 signed cases 1211, 1218 and 1705').replace('regional-first-four.yml','joined-1211-1218-1705.yml').replace('[1201, 1202, 1203, 1204]','[1211, 1218, 1705]').replace('regional-first-four/kernel.py','native-adaptive/complete-pair/kernel.py').replace('"${{ matrix.id }}"','"${{ matrix.id }}" "$root/full-kernel-partition/strongest/hitting/native-adaptive/complete-pair"');(pair/'joined-1211-1218-1705.yml').write_text(ew)
print(meta,flush=True)

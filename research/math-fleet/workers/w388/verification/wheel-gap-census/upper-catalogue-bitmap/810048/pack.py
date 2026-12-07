"""Read back every fresh certificate and build a reproducible source plus receipt bundle."""
import base64,gzip,hashlib,io,json,tarfile
from pathlib import Path
d=Path(__file__).parent
m=json.loads((d/'order.json').read_bytes())
files={};rows=[]
for name in m['modules']:
 f=d/(name+'.lean');o=d/(name+'.olean');log=d/(name+'.log');rec=d/(name+'.receipt.json')
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 j=json.loads(rec.read_bytes());assert sha(f)==m['hashes'][name]==j['source_sha256'] and j['accepted'] and j['exit']==0 and sha(o)==j['object_sha256'] and sha(log)==j['stdout_sha256']
 rows.append(dict(module=name,source_sha256=sha(f),object_sha256=sha(o),log_sha256=sha(log),audits=j['audits']))
 for p in (f,rec,log):files[p.name]=p.read_bytes()
for file in ('order.json','generate.py','check.py','Canonical810047.lean','LcmBlocks.lean'):files[file]=(d/file).read_bytes()
manifest=dict(version=next(iter(json.loads((d/(n+'.receipt.json')).read_bytes())['version']for n in m['modules'])),modules=len(rows),axiom_audits=sum(len(r['audits'])for r in rows),original_cover_archive_sha256='e934d996adec3fdadcbed52573b005c42e344a049f3a57d5d59ed6168086e02b',raw_vector_sha256=m['extended_raw'],compilation_scope='All listed finite and full simultaneous prime-class declarations passed; the separately supplied Canonical810047.lean binder awaits the full FormalConjectures catalogue gate.',final_audits=rows[-1]['audits'],entries=rows)
(d/'native-final.json').write_text(json.dumps(manifest,indent=2)+'\n');files['native-final.json']=(d/'native-final.json').read_bytes()
files['SHA256SUMS']=''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n'for k,v in sorted(files.items())).encode()
stream=io.BytesIO()
with tarfile.open(fileobj=stream,mode='w',format=tarfile.USTAR_FORMAT)as t:
 for k,v in sorted(files.items()):
  e=tarfile.TarInfo(k);e.mode=0o644;e.mtime=0;e.size=len(v);t.addfile(e,io.BytesIO(v))
raw=gzip.compress(stream.getvalue(),mtime=0);out=d/'810047-source-and-receipts.tar.gz';out.write_bytes(raw);(d/'810047-source-and-receipts.tar.gz.b64').write_bytes(base64.encodebytes(raw));print(len(files),len(raw),hashlib.sha256(raw).hexdigest(),len(rows),manifest['axiom_audits'])

import gzip,hashlib,json,subprocess,tarfile
from pathlib import PurePosixPath
from datetime import datetime,timezone
REPO='/workspace/scratch/0a03c6b9bb35/math-work-session-7a76'
COMMIT='827997a401c9cc0ed159c2be621002987720e7a4'
PREFIX='verification/erdos1052/session-7a76/rows643-646/hosted/runs/run-49233329691-attempt-1'
ARCHIVE='complete-evidence.tar.gz'
EXPECTED_SHA='1b1017e1b015c6f1644c649c8f9d13e1c3326a4ce62ecc588a5e5943ba5e78b3'
EXPECTED_BLOB='8318ee8ded16354824c6b0dcc1020a87a0847d25'
EXPECTED_BYTES=8011674
def need(condition,message):
    if not condition: raise RuntimeError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def get(path):
    result=subprocess.run(['git','show',COMMIT+':'+PREFIX+'/'+path],cwd=REPO,capture_output=True,check=True)
    need(not result.stderr,'Unexpected Git diagnostics: '+path)
    return result.stdout
def index(data):
    out={}
    for line in data.decode().splitlines():
        digest,path=line.split('  ',1)
        need(len(digest)==64 and all(c in '0123456789abcdef' for c in digest),'Invalid digest')
        need(path not in out,'Duplicate index path')
        out[path]=digest
    return out
class Reader:
    def __init__(self,stream):
        self.stream=stream;self.size=0;self.sha=hashlib.sha256()
        self.blob=hashlib.sha1(b'blob '+str(EXPECTED_BYTES).encode()+b'\0')
    def read(self,size=-1):
        data=self.stream.read(size);self.size+=len(data);self.sha.update(data);self.blob.update(data);return data
started=datetime.now(timezone.utc).isoformat()
metadata_raw=get('archive.json');metadata=json.loads(metadata_raw)
publication_raw=get('SHA256SUMS');publication=index(publication_raw)
need(metadata['bytes']==EXPECTED_BYTES and metadata['files']==554,'Wrong archive metadata')
need(metadata['sha256']==publication[ARCHIVE]==EXPECTED_SHA,'Archive SHA pins differ')
need(publication['archive.json']==sha(metadata_raw),'Archive metadata digest differs')
command=['git','show',COMMIT+':'+PREFIX+'/'+ARCHIVE]
process=subprocess.Popen(command,cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
reader=Reader(process.stdout);entries={};kept={}
try:
    with gzip.GzipFile(fileobj=reader,mode='rb') as gz:
        with tarfile.open(fileobj=gz,mode='r|') as archive:
            for member in archive:
                name=member.name;p=PurePosixPath(name)
                need(member.isfile(),'Nonregular member: '+name)
                need(not p.is_absolute() and '..' not in p.parts and str(p)==name and '\\' not in name,'Unsafe member: '+name)
                need(name not in entries,'Duplicate member: '+name)
                digest=hashlib.sha256();blob=hashlib.sha1(b'blob '+str(member.size).encode()+b'\0');size=0
                retained=[] if name.endswith('.json') or name.endswith('SHA256SUMS') else None
                with archive.extractfile(member) as stream:
                    while True:
                        data=stream.read(1048576)
                        if not data: break
                        digest.update(data);blob.update(data);size+=len(data)
                        if retained is not None: retained.append(data)
                need(size==member.size,'Truncated member: '+name)
                entries[name]={'bytes':size,'sha256':digest.hexdigest(),'git_blob':blob.hexdigest()}
                if retained is not None: kept[name]=b''.join(retained)
        while gz.read(1048576): pass
    while reader.read(1048576): pass
    stderr=process.stderr.read();code=process.wait(timeout=60)
finally:
    if process.poll() is None: process.kill();process.wait()
need(code==0 and not stderr,'Git archive retrieval failed')
need(reader.size==EXPECTED_BYTES and reader.sha.hexdigest()==EXPECTED_SHA,'Binary digest or size differs')
need(reader.blob.hexdigest()==EXPECTED_BLOB,'Binary Git blob differs')
need(len(entries)==metadata['files'],'Archive member count differs')
mirrors=0
for name,digest in publication.items():
    if name.startswith('raw/'):
        member=name[4:]
        need(member in entries and entries[member]['sha256']==digest,'Raw mirror differs: '+name);mirrors+=1
need(entries['summary.json']['sha256']==publication['summary.json'],'Summary differs')
rows=[]
for row in (643,646):
    base=f'evidence/row{row}/';ri=index(kept[base+'SHA256SUMS'])
    need(set(ri)=={n[len(base):] for n in entries if n.startswith(base) and n!=base+'SHA256SUMS'},'Canonical inventory mismatch')
    for name,digest in ri.items(): need(entries[base+name]['sha256']==digest,'Canonical member mismatch: '+name)
    result=json.loads(kept[base+'result.json']);manifest=json.loads(kept[base+'source-manifest.json'])
    for obj in result['objects']:
        found=entries[base+'project/'+obj['path']]
        need(found['bytes']==obj['bytes'] and found['sha256']==obj['sha256'],'Object mismatch: '+obj['path'])
    for src in manifest['sources']:
        for name in (base+'project/'+src['path'],f'inputs-{row}/'+src['path']):
            need(entries[name]=={k:src[k] for k in ('bytes','sha256','git_blob')},'Source mismatch: '+name)
    for src in manifest['inputs']:
        name=f'inputs-{row}/'+src['path']
        need(entries[name]=={k:src[k] for k in ('bytes','sha256','git_blob')},'Original-input mismatch: '+name)
    need(result['status']=='passed','Receipt status differs')
    rows.append({'row':row,'evidence_files_verified':len(ri),'compiled_objects_verified':len(result['objects']),'source_modules_verified':len(manifest['sources']),'original_inputs_verified':len(manifest['inputs']),'result_sha256':entries[base+'result.json']['sha256']})
inventory=(json.dumps(entries,indent=2,sort_keys=True)+'\n').encode()
report={'status':'PASSED_BINARY_ARCHIVE_AND_COMPLETE_MEMBER_INTEGRITY','session_id':'sess-20261214-0603-7a76','started_utc':started,'finished_utc':datetime.now(timezone.utc).isoformat(),'repository':'tharunekam/math-work','publication_commit':COMMIT,'repository_path':PREFIX+'/'+ARCHIVE,'command':command,'cwd':REPO,'exit_code':code,'stderr_bytes':len(stderr),'archive':{'bytes':reader.size,'sha256':reader.sha.hexdigest(),'git_blob':reader.blob.hexdigest(),'regular_files':len(entries),'uncompressed_file_bytes':sum(e['bytes'] for e in entries.values()),'complete_gzip_crc_validated':True},'publication_index_sha256':sha(publication_raw),'raw_publication_mirrors_verified':mirrors,'member_inventory_sha256':sha(inventory),'rows':rows,'scope':'Closes prior independent binary archive digest limitation. Read-only immutable Git retrieval and streaming hashes; no Lean execution, filesystem extraction, checkout/reset, or remote ref mutation.'}
print(json.dumps({'report':report,'inventory_text':inventory.decode()},sort_keys=True))

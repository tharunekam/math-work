"""Archive checked row groups with the exact source, command, output and artifact hashes."""
import base64,gzip,hashlib,io,json,tarfile
from pathlib import Path
p=Path(__file__).parent
out=p/'verified-archives';out.mkdir(exist_ok=True)
obj=Path('/dev/shm/w47-619c7e5ce9e8-shell32-small/official-oleans')
for start in range(0,355,16):
    group=f'CoreShell32Cover{start:03d}'
    if not (p/'logs'/(group+'.json')).is_file():continue
    modules=[n.stem for i in range(start,min(start+16,355)) for n in sorted(p.glob(f'CoreShell32Row{i:03d}*.lean'))]+[group]
    files={};members=[]
    for name in modules:
        src=p/(name+'.lean');receipt=p/'logs'/(name+'.json')
        if not receipt.is_file():break
        try:rec=json.loads(receipt.read_bytes())
        except ValueError:break
        if rec.get('exit')!=0 or rec.get('source_sha256')!=hashlib.sha256(src.read_bytes()).hexdigest():break
        if rec.get('olean_sha256')!=hashlib.sha256((obj/(name+'.olean')).read_bytes()).hexdigest():raise ValueError(name)
        assert 'sorryAx' not in rec['stdout'] and 'warning:' not in rec['stdout'] and not rec['stderr']
        files[src.name]=src.read_bytes();files['receipts/'+receipt.name]=receipt.read_bytes()
        members.append([name,rec['source_sha256'],rec['olean_sha256']])
    else:
        buffer=io.BytesIO()
        with tarfile.open(fileobj=buffer,mode='w',format=tarfile.USTAR_FORMAT) as tar:
            for name,data in sorted(files.items()):
                entry=tarfile.TarInfo(name);entry.size=len(data);entry.mode=0o644;entry.mtime=0
                tar.addfile(entry,io.BytesIO(data))
        binary=gzip.compress(buffer.getvalue(),compresslevel=9,mtime=0)
        prefix=f'rows-{start:03d}-{min(start+15,354):03d}'
        (out/(prefix+'.tar.gz.b64')).write_bytes(base64.b64encode(binary)+b'\n')
        manifest={'range':[start,min(start+16,355)],'raw_j_columns':179,'modules_checked':len(members),
                  'tar_gz_sha256':hashlib.sha256(binary).hexdigest(),'zipped_bytes':len(binary),
                  'kernel':'Lean 4.33.1, 819816b2e0a3bf405af45ae5c7af2491d8f5bee6','modules':members}
        (out/(prefix+'.json')).write_text(json.dumps(manifest,indent=2)+'\n')
        print(prefix,len(members),len(binary))

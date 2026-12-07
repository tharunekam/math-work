"""Authenticate the original Vega16 support theorem and the retained assembly objects."""
import ctypes
import ctypes.util
import hashlib
import io
import json
import re
import tempfile
import tarfile
import zipfile
from pathlib import Path

root=Path(__file__).resolve().parent
worker=next((p for p in root.parents if p.name=='w113'),root)
old_dir=worker/'release/all-weightings/native-47630315345'
def digest(data):
    return hashlib.sha256(data).hexdigest()
def read_json(archive,name):
    return json.loads(archive.read(name))
class Buffer(ctypes.Structure):
    _fields_=[('data',ctypes.c_void_p),('size',ctypes.c_size_t),('pos',ctypes.c_size_t)]

class ZstdReader(io.RawIOBase):
    """Read a single Zstandard frame with bounded input and output buffers."""
    def __init__(self,source):
        self.source=source
        self.z=ctypes.CDLL(ctypes.util.find_library('zstd'))
        self.z.ZSTD_createDStream.restype=ctypes.c_void_p
        self.z.ZSTD_initDStream.argtypes=[ctypes.c_void_p]
        self.z.ZSTD_initDStream.restype=ctypes.c_size_t
        self.z.ZSTD_decompressStream.argtypes=[ctypes.c_void_p,ctypes.POINTER(Buffer),ctypes.POINTER(Buffer)]
        self.z.ZSTD_decompressStream.restype=ctypes.c_size_t
        self.z.ZSTD_freeDStream.argtypes=[ctypes.c_void_p]
        self.z.ZSTD_isError.argtypes=[ctypes.c_size_t]
        self.z.ZSTD_isError.restype=ctypes.c_uint
        self.stream=self.z.ZSTD_createDStream()
        assert self.stream and not self.z.ZSTD_isError(self.z.ZSTD_initDStream(self.stream))
        self.incoming=Buffer(None,0,0)
        self.ended=False
    def readable(self):
        return True
    def readinto(self,target):
        if self.ended or not len(target):return 0
        array=(ctypes.c_char*len(target)).from_buffer(target)
        out=Buffer(ctypes.cast(array,ctypes.c_void_p),len(target),0)
        while out.pos<out.size and not self.ended:
            if self.incoming.pos==self.incoming.size:
                piece=self.source.read(131072)
                assert piece,'unexpected end of compressed frame'
                self.block=ctypes.create_string_buffer(piece)
                self.incoming=Buffer(ctypes.cast(self.block,ctypes.c_void_p),len(piece),0)
            remaining=self.z.ZSTD_decompressStream(self.stream,ctypes.byref(out),ctypes.byref(self.incoming))
            assert not self.z.ZSTD_isError(remaining),'bad zstd frame'
            if remaining==0:
                assert self.incoming.pos==self.incoming.size and self.source.read(1)==b''
                self.ended=True
        return int(out.pos)
    def close(self):
        if not self.closed:
            self.z.ZSTD_freeDStream(self.stream)
        super().close()

def streamed_hash(handle):
    sha=hashlib.sha256()
    for block in iter(lambda:handle.read(262144),b''):
        sha.update(block)
    return sha.hexdigest()

def archive_file(temp):
    original=root/'16024338633.zip'
    if original.is_file():
        return original
    manifest=json.loads((root/'archive.parts.json').read_bytes())
    assert manifest['artifact']==16024338633 and manifest['bytes']==57408078
    restored=Path(temp)/'16024338633.zip'
    with restored.open('wb') as target:
        for i,part in enumerate(manifest['parts']):
            name='16024338633.zip.part'+str(i).zfill(3)
            assert part['path']==name
            data=(root/name).read_bytes()
            assert len(data)==part['bytes'] and digest(data)==part['sha256']
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+bytes([0])+data).hexdigest()==part['git_blob']
            target.write(data)
    return restored

def main(raw_zip):
    outer_digest='36da3e93ea1e6c625b006ad31a84ea5394c61eb06a1a8dbd3f48b9cd75e29bfd'
    assert raw_zip.stat().st_size==57408078
    with raw_zip.open('rb') as f: assert streamed_hash(f)==outer_digest
    parent_copy=root/'parent-verified.json'
    if parent_copy.exists():
        raw_parent=parent_copy.read_bytes()
    else:
        original=old_dir/'15988973567-original.zip'
        with original.open('rb') as f: assert streamed_hash(f)=='a70f479062571bb70add29ab55e6a85408ba2e7bc6d794488ee0d3c387362470'
        with zipfile.ZipFile(original) as p:
            raw_parent=p.read('verified.json')
    assert digest(raw_parent)=='dbe0008f1d33f3efae38edfed163d717a0cd4cf71f7d7bee9590adf9347e3705'
    parent=json.loads(raw_parent)
    assert parent['verified'] is True and parent['exit']==0 and parent['light_original']==parent['light_replayed']
    with zipfile.ZipFile(raw_zip) as z:
        assert z.testzip() is None
        verdict=read_json(z,'original-support-verdict.json')
        local_job=root/'native-job-verdict.json'
        if not local_job.exists():local_job=root/'job-verdict.json'
        assert verdict==json.loads(local_job.read_bytes())
        assert verdict['verified'] is True and verdict['input_plan_sha256']=='3cbffb5d5111c0d2c3cf7815c77573c4ef0ad6070d9cb3cb09fafb2a8f23d71b'
        assert verdict['higher_source']=='bac67835c58b4004518adc79ef1bef5bb8550577'
        assert verdict['original_parent_receipt']==digest(raw_parent)
        weighted_path=root/'fully-weighted-verdict.json'
        if not weighted_path.exists():weighted_path=old_dir/'fully-weighted-verdict.json'
        weighted=weighted_path.read_bytes()
        assert digest(weighted)=='dba09fdd2ef81cd229789639c42ba6a0aea932f077934eaa31c3f437e0284d1f'
        assert verdict['normalized']==json.loads(weighted)['modules']
        physical=verdict['native']; source=(root/'Vega16SupportLift.lean').read_bytes()
        assert digest(source)==physical['source_sha256']=='0d5e5c49a3d5b5c045962e93eafea8c2d1e4eabedcd89d0cb2f1f85aae1cdbd1'
        assert physical['exit']==0 and physical['command']==['lean','-j1','-DautoImplicit=false','-o','Vega16SupportLift.olean','Vega16SupportLift.lean']
        assert z.read('Vega16SupportLift.lean')==source
        assert read_json(z,'Vega16SupportLift.json')==physical
        assert physical['olean_sha256']==digest(z.read('Vega16SupportLift.olean'))
        log=z.read('Vega16SupportLift.log');assert digest(log)==physical['stdout_sha256']
        declarations=['Vega16Weighted.original_edges','Vega16Weighted.sparse_half','Vega16Weighted.every_mapped_graph']
        assert re.findall(r'^#print axioms ([\w.]+)$',source.decode(),re.M)==declarations
        assert physical['axioms']=={n:(['propext'] if i==0 else ['Classical.choice','Quot.sound','propext']) for i,n in enumerate(declarations)}
        for n,axioms in physical['axioms'].items():
            hit=re.search(re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",log.decode())
            assert hit and set(hit[1].split(', '))==set(axioms), (n,log)
        upper=read_json(z,'upper-archive.json')
        assert upper['original_receipt']==digest(raw_parent)
        with z.open('upper-objects.tar.zst') as f: assert streamed_hash(f)==upper['sha256']
        files={}
        with z.open('upper-objects.tar.zst') as f, ZstdReader(f) as reader:
            with tarfile.open(fileobj=reader,mode='r|',bufsize=262144) as tar:
                for entry in tar:
                    if entry.isdir():continue
                    assert entry.isfile()
                    name=entry.name.removeprefix('./')
                    assert '/' not in name and name not in files
                    with tar.extractfile(entry) as part:files[name]=streamed_hash(part)
            while reader.read(262144):pass
            assert reader.ended
        assert files==upper['files']
        reports=read_json(z,'restored-upper.json')
        assert set(reports)==set(verdict['seven_upper_assembly_objects']) and len(reports)==7
        provenance={}
        for n,m in reports.items():
            official=parent['light_original']['modules'][n]
            assert m['exit']==0 and m['source_sha256']==official['source_sha256']==files[n+'.lean']
            assert m['olean_sha256']==official['olean_sha256']==files[n+'.olean']==verdict['seven_upper_assembly_objects'][n]
            assert m==read_json(z,n+'.json')
            assert m['source_sha256']==digest(z.read(n+'.lean'))
            assert m['stdout_sha256']==digest(z.read(n+'.log'))
            provenance[n]={'source':files[n+'.lean'],'object':files[n+'.olean']}
        assert read_json(z,'verified-heavy.json')==parent['heavy']
        return {'run':47710492630,'job':146274793924,'head':'caab040c42e0737cc347d727ca8396ff1879d557',
                'artifact':16024338633,'archive_bytes':raw_zip.stat().st_size,'archive_sha256':outer_digest,
                'artifact_members':len(z.infolist()),'assembly_archive_sha256':upper['sha256'],
                'verified_assembly_members':len(files),'assembly_origins':provenance,'original_half':physical,
                'verified_normalized_modules':sorted(verdict['normalized']),'canonical_regions':verdict['canonical_regions']}
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(main(archive_file(temp)),sort_keys=True,indent=2))

"""Measure and, if feasible, execute only the pinned release's native front end."""
import binascii
from datetime import datetime,timezone
import hashlib,json,os,re,struct,subprocess,tempfile,zlib
from pathlib import Path
URL='https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.zip'
BASE=Path(__file__).resolve().parent
def range_read(first,last):
    count=last-first+1
    return subprocess.check_output(['curl','-fsSL','--retry','1','--max-time','75','--max-filesize',str(count),'--range',f'{first}-{last}',URL])
def index():
    raw=range_read(893903495,896280622)
    i=0; entries={}
    while i<len(raw):
        j=struct.unpack_from('<4s6H3I5H2I',raw,i);assert j[0]==b'PK\x01\x02'
        z,size,n,e,c=j[8:13]; path=raw[i+46:i+46+n].decode();i+=46+n+e+c
        if path.endswith('/bin/lean') or '/lib/' in path and re.search(r'/[^/]+\.so(?:\.\d+)*$',path):
            entries[Path(path).name]=dict(path=path,comp=z,size=size,crc=j[7],offset=j[16],method=j[4])
    (BASE/'native-index.json').write_text(json.dumps(entries,indent=2)+'\n')
    return entries

class Probe:
    def __init__(self,idx,d):
        self.idx=idx;self.dir=d;self.loaded={};self.fds=[];self.ram=0
    def load(self,name):
        if name in self.loaded:return self.loaded[name]
        entry=self.idx[name];off=entry['offset'];comp=entry['comp'];size=entry['size']
        available=int(next(v for v in Path('/proc/meminfo').read_text().splitlines() if v.startswith('MemAvailable:')).split()[1])*1024
        if size>260_000_000 or self.ram+size>325_000_000 or available<650_000_000+size:raise RuntimeError(f'not enough available memory to stage {name}')
        head=range_read(off,off+29);signature,ver,fl,method,tm,dt,crc,z,ln,n,e=struct.unpack('<4s5H3I2H',head);assert signature==b'PK\x03\x04' and method==entry['method']
        first=off+30+n+e; data=range_read(first,first+comp-1)
        fd=os.memfd_create(name,flags=0); self.fds.append(fd); self.ram+=size
        obj=zlib.decompressobj(-15) if method==8 else None;hasher=hashlib.sha256();crc=0;written=0
        def append(chunk):
            nonlocal crc,written
            count=os.write(fd,chunk); assert count==len(chunk);written+=count;crc=binascii.crc32(chunk,crc);hasher.update(chunk)
        for pos in range(0,len(data),32768): append(obj.decompress(data[pos:pos+32768]) if obj else data[pos:pos+32768])
        if obj:append(obj.flush())
        assert written==size and crc==entry['crc']
        os.fchmod(fd,0o755);link=self.dir/name;link.symlink_to('/proc/self/fd/'+str(fd));self.loaded[name]=str(link)
        print('verified member',name,'bytes',size,'sha256',hasher.hexdigest(),flush=True)
        r=subprocess.run(['readelf','-d',str(link)],pass_fds=tuple(self.fds),capture_output=True,check=True)
        deps=re.findall(r'Shared library: \[([^]]+)\]',r.stdout.decode())
        print('runtime dependencies',name,deps,flush=True)
        for dep in deps:
            if dep.startswith(('liblean','libLean','libInit','libLake','libc++','libunwind')) and dep in self.idx: self.load(dep)
        return str(link)

if __name__ == '__main__':
    idx=json.loads((BASE/'native-index.json').read_bytes()) if (BASE/'native-index.json').exists() else index()
    with tempfile.TemporaryDirectory(dir=BASE) as folder:
     root=Path(folder)
     p=Probe(idx,root);binary=p.load('lean')
     # The launcher resolves the build root from its executable's ordinary directory.
     physical=root/'bin'/'lean';physical.parent.mkdir();physical.write_bytes(Path(binary).read_bytes());physical.chmod(0o755)
     (root/'lib/lean').mkdir(parents=True)
     env=dict(os.environ,LD_LIBRARY_PATH=folder,LEAN_SYSROOT=str(root))
     binary=str(physical)
     st=subprocess.run([binary,'--version'],env=env,pass_fds=tuple(p.fds),capture_output=True,timeout=18)
     out={'observed':datetime.now(timezone.utc).isoformat(),'command':'lean --version','stdout':st.stdout.decode(),'stderr':st.stderr.decode(),'exit_code':st.returncode,'release':URL,'staged_native_bytes':p.ram,'native_files':list(p.loaded),'is_proof_receipt':False}
     print(out['stdout'].strip(),'stderr:',out['stderr'][:100],flush=True)
     proof=root/'Smoke.lean';proof.write_text('prelude\nuniverse u\ntheorem native_identity (P : Prop) (h : P) : P := h\n')
     target=next((BASE.parent/'variant-shared/proofs').glob('*.lean'))
     for label,path in [('bare_kernel',proof),('candidate_without_dependency_cache',target)]:
      v=subprocess.run([binary,str(path)],env=env,pass_fds=tuple(p.fds),capture_output=True,timeout=30)
      out[label]={'exit_code':v.returncode,'stdout':v.stdout.decode()[:1200],'stderr':v.stderr.decode()[:1200]}
      print(label,out[label],flush=True)
     (BASE/'version-clean.json').write_text(json.dumps(out,indent=2)+'\n')

from pathlib import Path
from urllib.request import Request,urlopen
import concurrent.futures, subprocess, struct, tarfile, threading, os, hashlib, json, time, ctypes, ctypes.util
base=Path('/workspace/scratch/659b5f8257d7/native-runtime-renewal')
index=json.loads((base/'sidecar-database/index.json').read_text())
which={'pack-001','pack-002'}
goals={k:v for k,v in index.items() if v[0] and Path(v[0]).name in which}
remain={t:sum(Path(v[0]).name==t for v in goals.values()) for t in which}
output=Path('/tmp/659b-w113-sidecars');output.mkdir(exist_ok=True);staging=Path('/tmp/w47-rank-pack-recovery');staging.mkdir(exist_ok=True)
handles={s:(staging/(s+'.part')).open('w+b') for s in which}
url='https://nightly.link/tharunekam/math-work/actions/artifacts/15987791827.zip'
chunk=8388608; total=1876191096
z=ctypes.CDLL(ctypes.util.find_library('zstd'));z.ZSTD_compressBound.restype=ctypes.c_size_t;z.ZSTD_compress.restype=ctypes.c_size_t;z.ZSTD_compress.argtypes=(ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t,ctypes.c_int)
def get(i):
 a=i*chunk;b=min(total,(i+1)*chunk)-1
 for retry in range(5):
  try:
   r=urlopen(Request(url+'?rank_packs_12='+str(i),headers={'Range':f'bytes={a}-{b}','User-Agent':'Mozilla/5.0'}),timeout=40)
   assert r.status==206 and r.headers['Content-Range'].startswith(f'bytes {a}-{b}/')
   data=r.read();assert len(data)==b-a+1;return data
  except Exception as e:
   if retry==4:raise
   time.sleep(retry+1)
dec=subprocess.Popen(['zstd','-qdc'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
done=threading.Event();problem=[]
def send():
 try:
  with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
   queue={i:pool.submit(get,i) for i in range(4)}
   for i in range((total+chunk-1)//chunk):
    b=queue.pop(i).result()
    if done.is_set():break
    if i+4<((total+chunk-1)//chunk):queue[i+4]=pool.submit(get,i+4)
    if i==0:
     off=0
     for name in [b'15933753073-original.zip',b'kernel-shared.tar.zst']:
      head=struct.unpack_from('<IHHHHHIIIHH',b,off);assert head[0]==0x04034b50 and head[3]==0;size=head[-2];assert b[off+30:off+30+size]==name;off+=30+size+head[-1]
     assert b[off:off+4]==bytes.fromhex('28b52ffd');b=b[off:]
    dec.stdin.write(b)
    if i%8==0: print('ranges delivered',i+1,flush=True)
 except Exception as e:
  if not done.is_set():problem.append(repr(e))
 finally:
  try:dec.stdin.close()
  except:pass
t=threading.Thread(target=send,daemon=True);t.start()
seen=set()
try:
 with tarfile.open(fileobj=dec.stdout,mode='r|') as tf:
  for member in tf:
   name=member.name.removeprefix('./')
   if name not in goals:continue
   dest,off,enc,raw,sha=goals[name];key=Path(dest).name
   assert name not in seen;data=tf.extractfile(member).read();assert len(data)==raw and hashlib.sha256(data).hexdigest()==sha
   tmp=ctypes.create_string_buffer(z.ZSTD_compressBound(raw));n=z.ZSTD_compress(tmp,len(tmp),data,len(data),1);assert n==enc,(name,n,enc)
   f=handles[key];f.seek(off);f.write(tmp.raw[:n]);remain[key]-=1;seen.add(name)
   if remain[key]==0:
    f.flush();os.fsync(f.fileno());f.close();old=staging/(key+'.part');new=output/key
    if new.exists():assert hashlib.sha256(old.read_bytes()).digest()==hashlib.sha256(new.read_bytes()).digest()
    else:os.replace(old,new)
    print('VERIFIED entire',key,new.stat().st_size,hashlib.sha256(new.read_bytes()).hexdigest(),flush=True)
   if len(seen)%250==0:print('recovered',len(seen),'/',len(goals),flush=True)
   if len(seen)==len(goals):break
finally:
 done.set();dec.terminate()
assert not problem and len(goals)==len(seen),(problem,remain)
print('Both packs are exact, with',len(seen),'source sidecar SHA256 attestations',flush=True)

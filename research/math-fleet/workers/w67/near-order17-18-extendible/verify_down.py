import argparse,ctypes,gzip,hashlib,itertools,json,math
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--source',type=Path,required=True);a=p.parse_args()
meta=json.loads((a.root/'handles.json').read_bytes());n=meta['n'];w=meta['raw_bytes_per_mask'];hw=meta['bytes_per_handle'];bits=(n-1).bit_length();pw=(n*bits+7)//8
orig=gzip.decompress(a.source.read_bytes())
sha={17:'67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9',18:'c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257'}[n]
assert hashlib.sha256(orig).hexdigest()==sha and hw==pw+5
parents=[orig[j:j+w] for j in range(0,len(orig),w)]
C=ctypes.CDLL(str(Path('rebuild_deleted.so').resolve()));C.rebuild_deleted.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_uint,ctypes.c_char_p,ctypes.c_void_p]
original_size={17:405,18:485}[n];old_best={17:335,18:405}[n]
tri=list(itertools.combinations(range(n),3));extrema=[]
for row in parents:
 b=int.from_bytes(row,'little')
 d=[0]*n
 for j,t in enumerate(tri):
    if b>>j&1:
       for x in t:d[x]+=1
 extrema.append(set(v for v,x in enumerate(d) if x==original_size-old_best))
out=ctypes.create_string_buffer(w);h=hashlib.sha256();last=-1;count=0
for part in meta['parts']:
 z=(a.root/part['file']).read_bytes();assert hashlib.sha256(z).hexdigest()==part['gzip_sha256']
 buf=gzip.decompress(z);assert hashlib.sha256(buf).hexdigest()==part['raw_sha256'] and len(buf)==(part['past_last']-part['first'])*hw and part['first']==count
 for j in range(0,len(buf),hw):
    f=buf[j:j+hw];r=int.from_bytes(f[:2],'little');e=int.from_bytes(f[2:4],'little')
    s=int.from_bytes(f[4:4+pw],'little');pi=bytes((s>>(bits*i))&((1<<bits)-1) for i in range(n))
    assert 0<=r<len(parents) and 0<=e<len(tri) and f[-1]==len(extrema[r].intersection(tri[e]))
    assert C.rebuild_deleted(n,parents[r],e,pi,out)==original_size-1
    z=out.raw;key=int.from_bytes(z,'little');assert key>last;last=key;h.update(z);count+=1
assert count==meta['classes'] and h.hexdigest()==meta['raw_sorted_mask_sha256']
print(json.dumps({'n':n,'verified_all_explicit_child_masks':count,'mask_sha256':h.hexdigest(),'input_sha256':sha}))

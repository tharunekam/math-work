from pathlib import Path
import ctypes as C,sys,struct,re,functools
base=Path(__file__).resolve().parent
lib=C.CDLL(str(base/'lean-4.33.1-linux/lib/lean/libleanshared.so'))
lib.lean_initialize_runtime_module()
lib.lean_mk_string_from_bytes.argtypes=[C.c_char_p,C.c_size_t];lib.lean_mk_string_from_bytes.restype=C.c_void_p;lib.lean_string_hash.argtypes=[C.c_void_p];lib.lean_string_hash.restype=C.c_uint64;lib.lean_dec_ref_cold.argtypes=[C.c_void_p]
mask=(1<<64)-1;m=0xc6a4a7935bd1e995
def H(b):
 if isinstance(b,str):b=b.encode()
 x=lib.lean_mk_string_from_bytes(b,len(b));v=lib.lean_string_hash(x);lib.lean_dec_ref_cold(x);return v
def L(ls):
 h=7
 for k in ls:
  k=(k*m)&mask;k^=k>>47;k^=m;h=((h^k)*m)&mask
 return h
pkg=base/'formal/.lake/packages';math=pkg/'mathlib';known={}
for f in (Path.home()/'.cache/mathlib').glob('*.ltar'):
 v=f.open('rb').read(700);e=v.find(b'.trace\0'); st=v.find(b'lib/lean/');
 if v.startswith(b'LTR3') and 0<st<e: known[v[st+9:e].decode().replace('/','.')]=int(f.stem,16)
root=L([5]+[H((math/f).read_bytes().replace(b'\r\n',b'\n')) for f in ['lakefile.lean','lean-toolchain','lake-manifest.json']])
@functools.cache
def calc(n):
 parts=n.split('.');parts[-1]+='.lean';p=next((q.joinpath(*parts) for q in pkg.iterdir() if q.joinpath(*parts).is_file()),None)
 if not p:raise FileNotFoundError(n)
 data=p.read_bytes().replace(b'\r\n',b'\n');txt=data.decode();txt=re.sub(r'/-[\s\S]*?-/','',txt)
 imps=re.findall(r'^\s*(?:(?:meta|public|private|all)\s+)*import\s+(?:(?:all|meta)\s+)?([A-Za-z0-9_.]+)',txt,re.M)
 imps=[i for i in imps if i.split('.')[0] not in ['Init','Lean','Std','Lake']]
 vals=[known[i] if i in known else calc(i) for i in imps]
 return L([root,L(map(H,parts)),H(data)]+vals)
print('known cached',len(known),'anchor Mathlib.Init',hex(known.get('Mathlib.Init',0)),'Aesop',hex(known.get('Aesop',0)),flush=True)
for arg in sys.argv[1:]:
 res=calc(arg);print(arg,f'{res:016x}',f'{known.get(arg,0):016x}',flush=True);known[arg]=res

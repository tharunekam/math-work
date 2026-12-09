from pathlib import Path
import concurrent.futures,ctypes,functools,hashlib,json,os,re,subprocess,sys,tempfile
base=Path(__file__).resolve().parents[2]
formal=base/'formal'
packages=list((formal/'.lake/packages').iterdir())
config=json.loads((formal/'lake-manifest.json').read_text())['packages']
versions={v['name']:v['rev'] for v in config}
urls='https://lakecache.blob.core.windows.net/mathlib4-master/f/'
destination=Path.home()/'.cache/w47-sun-replay'
view=base/'read-only-lean-path'
scratch=Path('/tmp')/'w631-livedep-cache';scratch.mkdir(exist_ok=True)
known={}
for f in (base/'local-graph-cache/archives').glob('*.ltar'):
    h=f.read_bytes()[:1000]
    if h.startswith(b'LTR3') and b'.trace\0' in h:
        name=h[12:h.index(b'.trace\0')].decode().split('/lib/lean/')[-1].replace('/','.')
        known[name]=int(f.stem,16)
hashing=(base/'cache-target-hashes.py').read_text().split('pkg=base/')[0]
C=ctypes
exec(hashing[hashing.index('lib='):],globals())
math=formal/'.lake/packages/mathlib'
root=L([5]+[H((math/f).read_bytes().replace(b'\r\n',b'\n')) for f in ['lakefile.lean','lean-toolchain','lake-manifest.json']])
roots={c.name:p for p in packages for c in p.iterdir() if c.is_dir() and c.name[0:1].isupper()}
for p in packages:
    for c in p.glob('*.lean'):roots[c.stem]=p
prefix={'Mathlib','Batteries','BatteriesRecycling','Aesop','Cli','ImportGraph','LeanSearchClient','Plausible','Qq','ProofWidgets','Archive','Counterexamples','MathlibTest'}
linepat=re.compile(r'(?:(?:public|private|meta|all)\s+)*import\s+(?:(?:all|meta)\s+)?([A-Za-z0-9_.]+)')
def header(data):
    lines=[];depth=0
    for row in data.decode().splitlines():
        i=0;clean=[]
        while i<len(row):
            if row.startswith('/-',i):depth+=1;i+=2
            elif depth and row.startswith('-/',i):depth-=1;i+=2
            elif depth:i+=1
            elif row.startswith('--',i):break
            else:clean.append(row[i]);i+=1
        s=''.join(clean).strip()
        if not s or s in {'module','prelude'}:continue
        m=linepat.fullmatch(s)
        if not m:break
        if m[1].split('.')[0] in prefix:lines.append(m[1])
    return lines
hashes={};sources={}; graph={}
def calculate(n):
    if n in hashes:return hashes[n]
    pkg=roots[n.split('.')[0]]
    parts=n.split('.');parts[-1]+='.lean'
    src=pkg.joinpath(*parts)
    data=src.read_bytes().replace(b'\r\n',b'\n')
    deps=header(data);graph[n]=deps
    value=L([root,L(map(H,parts)),H(data)]+[calculate(d) for d in deps])
    hashes[n]=value;sources[n]=(pkg,src)
    return value
args=sys.argv[1:];rootswanted=[n for n in args if not n.startswith('--')]
for n in rootswanted:calculate(n)
pairs=[(n,hex(hashes[n]),hex(v)) for n,v in known.items() if n in hashes and hashes[n]!=v]
print('modules',len(hashes),'independent known comparisons',len(set(known)&set(hashes)),'mismatches',pairs[:8],flush=True)
for n in rootswanted:print(n,f'{hashes[n]:016x}',flush=True)
if pairs:raise SystemExit('bad cache key calculation')
if '--check' in args:raise SystemExit(0)
version='0df444a360eaa60ab8c11dca51a86af692955474';leantar=str(base/'lean-4.33.1-linux/bin/leantar')
for pkg in {x[0] for x in sources.values()}:
    assert subprocess.check_output(['git','-C',str(pkg),'rev-parse','HEAD'],text=True).strip()==versions[pkg.name]
def fetch(n):
    rel=Path(*n.split('.'))
    cached=view/rel.with_suffix('.olean')
    if cached.is_file():return (n,'existing',0)
    key=f'{hashes[n]:016x}'; file=scratch/(key+'.ltar')
    subprocess.run(['curl','-fsS','--retry','2','--max-time','35','-o',str(file),urls+file.name],check=True)
    b=file.read_bytes()
    module=b[12:b.index(b'.trace\0')].decode().split('/lib/lean/')[-1].replace('/','.')
    assert module==n and subprocess.check_output([leantar,'-k',str(file)],text=True).strip()=='git=mathlib4@'+version,(module,n)
    subprocess.run([leantar,'-C',str(destination),'-x',str(file)],check=True,stdout=subprocess.DEVNULL)
    pkg=sources[n][0].name
    lib=(destination if pkg=='mathlib' else destination/'.lake/packages'/pkg)/'.lake/build/lib/lean'
    assert (lib/rel.with_suffix('.olean')).is_file()
    if not cached.is_file():
        for a in (lib/rel.parent).glob(rel.name+'.*'):
            if a.name.endswith(('.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean')):
                y=view/rel.parent/a.name;y.parent.mkdir(exist_ok=True,parents=True)
                if not y.exists():
                    if y.is_symlink():y.unlink()
                    y.symlink_to(a)
    assert cached.is_file()
    file.unlink()
    return (n,hashlib.sha256(b).hexdigest(),len(b))
destination.mkdir(exist_ok=True,parents=True)
records=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
    for f in concurrent.futures.as_completed([pool.submit(fetch,n) for n in hashes]):
        try:
            r=f.result();records.append(r)
            if r[1]!='existing' and len(records)%10==0:print('verified',len(records),r[0],flush=True)
        except Exception as e:print('error',str(e),flush=True)
log=base/'local-packets/reconnect-cache/receipt.json'
log.write_text(json.dumps({'pinnedMathlib':version,'requested':rootswanted,'total':len(hashes),'checked':records},indent=2)+'\n')
print('finished',len(records),'of',len(hashes),'missing',[n for n in hashes if not (view/Path(*n.split('.')).with_suffix('.olean')).is_file()][:20],flush=True)

"""Measure the exact direction maxima across three previously archived collections."""
import hashlib,io,itertools,json,lzma,subprocess,sys,tarfile
from pathlib import Path
p=Path(__file__).resolve().parent
repo=sys.argv[1];arc=sys.argv[2]
def blob(oid):
    v=subprocess.check_output(['git','--git-dir='+repo,'cat-file','blob',oid])
    assert hashlib.sha1(b'blob '+str(len(v)).encode()+b'\x00'+v).hexdigest()==oid
    return v
def rows(v):
    assert len(v)%102==0
    return {v[i:i+102] for i in range(0,len(v),102)}
def arc_source(name):
    return subprocess.run([arc,'18',str(name)],input=data,capture_output=True,check=True)
two='33897bd8ad4577ed0c5fcbd27d42beb7415c7f06'
u405='aed64ca630c800daf0a695f7534218a722982613'
manifest='53008feb19e5e0548b0791e7e4b99cd2d405b6c8'
with tarfile.open(fileobj=io.BytesIO(blob(two)),mode='r:xz') as t:
    raw=t.extractfile('two-complete-new.bin').read()
    assert hashlib.sha256(raw).hexdigest()==json.load(t.extractfile('reach-summary.json'))['allnew_sha256']
    more=rows(raw)
unique=rows(lzma.decompress(blob(u405)))
children=set();appear=0
for name,m in sorted(json.loads(blob(manifest)).items()):
    v=blob(m['oid']);assert hashlib.sha256(v).hexdigest()==m['sha256']
    with tarfile.open(fileobj=io.BytesIO(v)) as t:
        for b in lzma.decompress(t.extractfile('verified.jsonl.xz').read()).splitlines():
            appear+=1;children.add(bytes.fromhex(json.loads(b)['canonical_le']))
T=list(itertools.combinations(range(18),3)); Ti={t:k for k,t in enumerate(T)}
Qs=[sum(1<<Ti[t] for t in itertools.combinations(q,3)) for q in itertools.combinations(range(18),4)]
report={'input_git_blobs':[two,u405,manifest],'verified_extension_records':appear,'catalogues':{}}
for label,vs in [('two_exchanges',more),('unique_405',unique),('saturated_335',children),('canonical_union',more|unique|children)]:
    arr=[int.from_bytes(v,'little') for v in sorted(vs)]
    assert all(x.bit_count()==484 and all(x&q!=q for q in Qs) for x in arr)
    data=''.join(format(x,'0816b')[::-1]+'\n' for x in arr).encode()
    d=report['catalogues'][label]={'distinct':len(vs),'input_sha256':hashlib.sha256(data).hexdigest(),'checks':{}}
    for threshold in range(113,99,-1):
        res=arc_source(threshold)
        winners=res.stdout.splitlines()
        d['checks'][threshold]={'count':len(winners),'stdout_sha256':hashlib.sha256(res.stdout).hexdigest(),'stderr':res.stderr.decode().strip()}
        if winners:
            d['max_arcs']=threshold
            d['sharp_ordinary_word']=winners[0].decode()
            break
    print(label, d['distinct'], d.get('max_arcs'),flush=True,file=sys.stderr)
    (p/'extended-rosters.json').write_text(json.dumps(report,indent=2)+'\n')

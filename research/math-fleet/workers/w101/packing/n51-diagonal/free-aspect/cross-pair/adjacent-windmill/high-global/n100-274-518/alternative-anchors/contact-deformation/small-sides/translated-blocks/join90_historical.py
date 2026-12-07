"""Stream every source from the physical census, retaining only disjoint square masks."""
from hashlib import sha1,sha256
import json,subprocess,os,sys
from math import isqrt
from pathlib import Path
from functools import cache
root=Path(__file__).resolve().parent
archive=root.parent/'w101-pattern'
sys.path.insert(0,str(archive))
from load_corpus import inventories
os.environ['GIT_NO_LAZY_FETCH']='1'
manifest=json.loads((archive/'full-mask-manifest.json').read_bytes())
git=archive.parent/'w101-remote-write'
forced=0xffffff8
found=set()
maxlabel=0
counts=[]
dissection_candidates={'outer90':0,'secondRaw190':0,'secondCollapsed190':0,'exactMiddle90':0}
required=sum(1<<(k-1) for k in [1,2,3,*range(29,51)])
collapsed=sum(1<<(k-1) for k in [4,*range(29,51)])
def source(h):
    raw=subprocess.check_output(['git','--git-dir',str(git),'cat-file','blob',h])
    assert sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==h
    return raw
def ingest(it):
    global maxlabel
    n=0
    for m in it:
        n+=1;maxlabel=max(maxlabel,m.bit_length())
        if not m&forced:found.add(m)
        if m==forced:dissection_candidates['exactMiddle90']+=1
        if m==required:dissection_candidates['secondRaw190']+=1
        if m==collapsed:dissection_candidates['secondCollapsed190']+=1
    return n
for rec in manifest['files']:
    n=ingest(inventories(rec,source(rec['blob'])))
    assert n==rec['rows']
    counts.append([rec['blob'],n,len(found)])
extra=['53405078e9e2ec493af590353f9039b7756d3f16','f3e0b5da86f07132b1ff0b9739a6e07b8d6b6f2a','450dabdaeda199a32f9cd9a5ea5cd49bc26f93fb','0efe899230dd8d14ef6235cd3f9b6c5459ae1a29','5ac60f36e70445311bbedb9362ecfd13b5139f7c']
for h in extra:
    sq=json.loads(source(h))['squares']
    def rows():
        for r in sq:
            w,v,m=r[0].split('/');assert w==v;yield int(m,16)
    n=ingest(rows())
    counts.append([h,n,len(found)])
eligible=sorted(found);by={}
def labels(m):
    while m:
        bit=m&-m;yield bit.bit_length();m^=bit
for m in eligible:
    for k in labels(m):by.setdefault(k,[]).append(m)
area={m:sum(k*(k+1) for k in labels(m)) for m in eligible}
nodes=0
@cache
def solve(p):
    global nodes
    nodes+=1
    if not p:return ()
    opts=None
    for k in labels(p):
        q=[m for m in by.get(k,[]) if m&p==m]
        if not q:return None
        if opts is None or len(q)<len(opts):opts=q
    for m in opts:
        sol=solve(p^m)
        if sol is not None:return (m,*sol)
    return None
covers=[];tails=[]
for N in range(28,maxlabel+1):
    p=((1<<N)-1)^forced;r=solve(p)
    if r is not None:covers.append([N,[format(m,'x') for m in r]])
    mass=N*(N+1)*(N+2)//3-8100
    for m in [0,*eligible]:
        if m.bit_length()>N or m==p: continue
        a=mass-area.get(m,0);s=isqrt(a)
        if s*s==a and (p^m).bit_length()+1<=s:tails.append([N,format(m,'x'),s,format(p^m,'x')])
out={'originalUniqueMaskCountPreviouslyVerified':1452589,'originalManifestHash':sha256((archive/'full-mask-manifest.json').read_bytes()).hexdigest(),'sourceRows':counts,'forcedMask':'ffffff8','maximumHistoricalLabel':maxlabel,'disjointPhysicalMasks':[format(m,'x') for m in eligible],'conditionalCompleteCovers':covers,'coverStates':nodes,'oneAdditionalUnknownSquare':tails,'registeredGeometry':'The 90-square on precisely labels 4..28 is an unverified premise.','specificMatchOccurrences':{k:v for k,v in dissection_candidates.items() if k!='outer90'}}
(root/'translated90-historical-joins.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(counts),sum(r[1] for r in counts),maxlabel,len(eligible),nodes,len(covers),len(tails),flush=True)

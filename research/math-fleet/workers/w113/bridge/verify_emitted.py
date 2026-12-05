"""Read the generated Lean literals back and replay all integer obligations."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd, lcm
from pathlib import Path
import ast
import base64
import lzma
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
WORK = HERE.parent.parent
MON = list(combinations_with_replacement(range(13), 2))
ATOM = r'(?:0x[0-9a-f]+|[0-9]+)'
VEC = r'!\[[-,0-9]+\]'
def literal(s):
    return ast.literal_eval(s.replace('!', '').replace('false','False').replace('true','True'))
def row_norm(v):
    return sum(map(abs, v))
def product(x,y):
    return [x[i]*y[j] + (x[j]*y[i] if i != j else 0) for i,j in MON]
def add(acc, a, v):
    for i, z in enumerate(v):
        acc[i] += a*z
def extract(source, name):
    return re.search(r'^def '+name+r' : .*? := (.*)$',source,re.M)[1]
def decode_proof(raw,forms):
    it=iter(raw)
    def u():
        x=s=0
        for byte in it:
            x += (byte % 128) << s
            if byte < 128:
                return x
            s += 7
        raise ValueError('unterminated integer')
    def direction():
        code=u()
        denom=u() if code%2 else 1
        total=[0]*13
        for term in range(code//2):
            i,a=u(),u()
            assert i<len(forms) and a>0
            add(total,a,forms[i])
        assert denom>0 and all(x%denom==0 for x in total)
        return [x//denom for x in total]
    low,high=direction(),direction()
    assert next(it,None) is None
    return low,high
def policy(decl, forms):
    mat=[]
    D,a,tags,extras=re.fullmatch(r'⟨('+ATOM+r'),('+ATOM+r'),('+ATOM+r'),\[(.*?)\]⟩',decl).groups()
    D,a,tags=[int(v,0) for v in (D,a,tags)]
    extra=[] if not extras else extras.split(',')
    for i in range(13):
        tag=(tags>>(4*i))%16
        r=extra[tag-2] if tag>=2 else '.diag '+str(tag*D)
        if r.startswith('.diag '):
            z=int(r.split()[1],0);assert 0<=z<=D
            row=[z*(j==i) for j in range(13)]
        else:
            cmd,bits,v,nbytes,z=r.split();assert cmd=='.raw'
            bits,v,nbytes,z=[int(x,0) for x in (bits,v,nbytes,z)]
            row=[((v>>(bits*j))%(2**bits)) - 2**(bits-1) for j in range(13)]
            lo,hi=decode_proof(z.to_bytes(nbytes,'little'),forms)
            assert lo==row and hi==[D*(j==i)-row[j] for j in range(13)]
        mat.append(row)
    assert D>0 and a>0 and all(2*sum(row[j] for row in mat)==D for j in range(13))
    return D,a,mat

def source_text(path):
    if not path.is_dir():return path.read_text()
    manifest=json.loads((path/'manifest.json').read_text())
    for f,want in manifest['file_sha256'].items():
        assert hashlib.sha256((path/f).read_bytes()).hexdigest()==want,f
    def module(name):return (path/(name+'.lean')).read_text()
    def body(source):return source[re.search(r'^namespace W113Vega13\.',source,re.M).start():]
    chunks=[module(manifest['context'])]
    for m,part in manifest['modules'].items():
        text=module(m)
        assert text.startswith('import '+manifest['context']+'\n')
        assert [int(i) for i in re.findall(r'^namespace [\w.]+\.N(\d+)$',text,re.M)]==part['leaves']
        chunks.append(body(text))
    join=module(manifest['entry']);assert re.findall(r'^import (\w+)$',join,re.M)==list(manifest['modules'])
    chunks.append(body(join));text=''.join(chunks)
    assert hashlib.sha256(text.encode()).hexdigest()==manifest['original_sha256']
    return text

def main():
    f=HERE/'H1Bridge.lean'
    bridge=f.read_text() if f.exists() else lzma.decompress(base64.b64decode(f.with_suffix('.lean.xz.b64').read_bytes())).decode()
    source=source_text(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'H1Cells.lean')
    flat=bridge.split('namespace W113Vega13.FlatCases\n',1)[1].split('end W113Vega13.FlatCases',1)[0]
    base,low,high,masks,strict=[literal(extract(flat,k)) for k in ['base','low','high','masks','strict']]
    assert strict==[i==4 or 13<=i<34 for i in range(38)]
    assert base[-1]==[-1]*5+[1]*8
    edges=[(i,j) for i in range(13) for j in range(13) if masks[i]>>j&1]
    assert len(edges)==56 and all((j,i) in edges for i,j in edges)
    unit=[1]*13
    s2=product(unit,unit)
    reports={}
    for label in re.findall(r'^namespace W113Vega13\.(C\d\d(?:Subtree\d+)?)\nopen QuadraticCertificate FlatCases$',source,re.M):
        code=int(label[1:3]); ns='W113Vega13.'+label
        root=re.search(r'^namespace '+ns+r'\n(.*?)^end '+ns+r'$',source,re.M|re.S)[1]
        bits=[bool(code>>j&1) for j in range(4,-1,-1)]
        contexts={0:base+[high[i] if bits[i] else low[i] for i in range(5)]+[[-v for v in low[i]] for i in range(5) if bits[i]]}
        splits,childset={},set();stricty={0:strict+[False]*(len(contexts[0])-38)}
        if 'Subtree' in label:
            assert re.search(r'^def domain0 := roots '+str(code)+r' true$',root,re.M)
            stages={int(i):literal(v) for i,v in re.findall(r'^def stage(\d+) : Linear 13 := ('+VEC+r')$',root,re.M)}
            prior=0
            for z,sg,parent,sz in re.findall(r'^def domain(\d+) := AffineClosure\.(positive|negative) domain(\d+) stage(\d+)$',root,re.M):
                j,p,k=map(int,[z,parent,sz]);assert j==k==prior+1 and p==prior
                v=[(1 if sg=='positive' else -1)*x for x in stages[k]]
                R=contexts[0]
                if v in R[38:]:stricty[0][38+R[38:].index(v)] |= sg=='negative'
                else:contexts[0]=R+[v];stricty[0]=stricty[0]+[sg=='negative']
                prior=j
            assert prior==len(stages)>0 and re.search(r'^def t0 := domain'+str(prior)+r'$',root,re.M)
        for line in root.splitlines():
            if m:=re.fullmatch(r'def l(\d+) : Linear 13 := ('+VEC+')',line):
                splits[int(m[1])]=literal(m[2])
            if m:=re.fullmatch(r'def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)',line):
                i,sg,parent,sz=int(m[1]),m[2],int(m[3]),int(m[4]);assert parent==sz
                assert i not in childset;childset.add(i)
                v=[(1 if sg=='positive' else -1)*x for x in splits[parent]]
                fs=contexts[parent];contexts[i]=fs if v in fs[38:] else fs+[v]
                if v in fs[38:]:
                    k=38+fs[38:].index(v);stricty[i]=stricty[parent].copy()
                    stricty[i][k] |= sg=='negative'
                else:stricty[i]=stricty[parent]+[sg=='negative']
        nodes=0;pols=0;rows=0;least=[];closed=0
        for m in re.finditer(r'^namespace '+ns+r'\.N(\d+)\n(.*?)^end '+ns+r'\.N\1$',source,re.M|re.S):
            node=int(m[1]);s=m[2];fs=contexts[node]
            if 'def witness :' in s:
                kind=re.search(r'check t\d+ \.(negativeTotal|strictPositiveZero) witness',s)[1]
                dec=re.fullmatch(r'⟨(\d+),(\[.*\])⟩',extract(s,'witness'));den=int(dec[1]);ts=literal(dec[2])
                assert den>0 and all(a>0 and 0<=i<=len(fs) for a,i in ts)
                vs=[[1]*13]+fs;stricts=[True]+stricty[node]
                assert kind=='negativeTotal' or any(stricts[i] for a,i in ts)
                wanted=-den if kind=='negativeTotal' else 0
                assert all(sum(a*vs[i][k] for a,i in ts)==wanted for k in range(13))
                closed+=1;nodes+=1;continue
            ps=[policy(t,fs) for t in re.findall(r'⟨[^⟩]*⟩',extract(s,'p'))]
            pts,sqs=literal(extract(s,'pts')),literal(extract(s,'sqs'))
            scale,bits=int(extract(s,'scale'),0),int(extract(s,'width'),0)
            residual=[0]*91;bound=0
            for D,a,A in ps:
                assert a*scale % D**2==0
                mix=a*scale//D**2
                assert mix>0
                C=[D**2*y for y in s2]
                for i,j in edges:
                    add(C,-25,product(A[i],A[j]))
                add(residual,mix,C)
                bound+=mix*(D**2+25*sum(map(row_norm,A))**2)
            for a,i,j in pts:
                assert a>0
                add(residual,-a*scale,product(fs[i],fs[j]))
                bound+=a*scale*row_norm(fs[i])*row_norm(fs[j])
            for a,v in sqs:
                assert a>0
                add(residual,-a*scale,product(v,v));bound+=a*scale*row_norm(v)**2
            assert min(residual)>=0 and 2*bound<2**bits
            nodes+=1;pols+=len(ps);rows+=13*len(ps);least.append(min(residual))
        assert nodes==len(contexts)-len(splits) and 1+2*len(splits)==len(contexts)
        reports[label]={'tree_nodes':len(contexts),'leaves':nodes,'policies':pols,'verified_rows':rows,'quadratic_coefficients':(nodes-closed)*91,'minimum_residual':min(least,default=None),**({'contradictions':closed} if closed else {})}
    assert reports, 'no supported source blocks found'
    out={'lean_sha256':hashlib.sha256(source.encode()).hexdigest(),'checked':reports}
    print(json.dumps(out,indent=2),flush=True)
if __name__=='__main__':main()

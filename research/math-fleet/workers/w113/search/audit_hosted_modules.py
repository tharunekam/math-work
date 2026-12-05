"""Replay the actual source modules with bounded memory and exact sparse polynomial products."""
import argparse
import base64
from functools import lru_cache
import hashlib
import importlib.util
import json
import lzma
from pathlib import Path
import re
import sys

CHECKS=91
PAIRS={(i,j):n for n,(i,j) in enumerate((i,j) for i in range(13) for j in range(i,13))}


@lru_cache(maxsize=8192)
def product(x,y):
    total={}
    for i,a in enumerate(x):
        if a:
            for j,b in enumerate(y):
                if b:
                    k=PAIRS[min(i,j),max(i,j)]
                    total[k]=total.get(k,0)+a*b
    return tuple((k,v) for k,v in total.items() if v)


def accumulate(vec,a,poly):
    for m,z in poly:vec[m]+=a*z


def audit(path,bridge):
    if sys.flags.optimize:raise RuntimeError('exact check requires enabled assertions')
    spec=importlib.util.spec_from_file_location('literal_reader',bridge/'verify_emitted.py')
    V=importlib.util.module_from_spec(spec);spec.loader.exec_module(V)
    manifest=json.loads((path/'manifest.json').read_bytes())
    namespace=manifest['namespace'];label=namespace.split('.')[-1];code=int(label[1:])
    assert namespace==f'W113Vega13.C{code:02}' and 0<=code<32
    def text(name):
        file=name+'.lean'
        data=(path/file).read_bytes()
        assert hashlib.sha256(data).hexdigest()==manifest['file_sha256'][file]
        return data.decode()
    def body(source):return source[re.search(r'^namespace W113Vega13\.',source,re.M).start():]
    original=hashlib.sha256()
    shared=bridge/'H1Bridge.lean'
    content=shared.read_text() if shared.exists() else lzma.decompress(base64.b64decode(shared.with_suffix('.lean.xz.b64').read_bytes())).decode()
    flat=content.split('namespace W113Vega13.FlatCases\n',1)[1].split('end W113Vega13.FlatCases',1)[0]
    base,low,high,masks,strict=[V.literal(V.extract(flat,k)) for k in ['base','low','high','masks','strict']]
    assert strict==[i==4 or 13<=i<34 for i in range(38)] and base[-1]==[-1]*5+[1]*8
    edges=[(i,j) for i in range(13) for j in range(13) if masks[i]>>j&1]
    assert len(edges)==56 and all((j,i) in edges for i,j in edges)
    bits=[bool(code>>j&1) for j in range(4,-1,-1)]
    contexts={0:base+[high[i] if bits[i] else low[i] for i in range(5)]+[[-v for v in low[i]] for i in range(5) if bits[i]]}
    stricts={0:strict+[False]*(len(contexts[0])-38)};splits={}
    root=text(manifest['context']);original.update(root.encode())
    for line in root.splitlines():
        if m:=re.fullmatch(r'def l(\d+) : Linear 13 := ('+V.VEC+')',line):splits[int(m[1])]=V.literal(m[2])
        if m:=re.fullmatch(r'def t(\d+) := AffineClosure\.(positive|negative) t(\d+) l(\d+)',line):
            n,sg,pr,k=int(m[1]),m[2],int(m[3]),int(m[4]);assert n not in contexts and pr==k
            fs=contexts[pr];v=[(1 if sg=='positive' else -1)*j for j in splits[k]]
            if v in fs[38:]:
                i=38+fs[38:].index(v);s=stricts[pr].copy();s[i]|=sg=='negative'
                contexts[n]=fs;stricts[n]=s
            else:contexts[n]=fs+[v];stricts[n]=stricts[pr]+[sg=='negative']
    unit=(1,)*13;s2=product(unit,unit);namespace_re=re.escape(namespace)
    visited=set();qcount=policies=rows=closed=0;lo=None
    for module,group in manifest['modules'].items():
        t=text(module)
        assert t.startswith('import '+manifest['context']+'\n')
        original.update(body(t).encode());ids=[]
        for m in re.finditer(r'^namespace '+namespace_re+r'\.N(\d+)\n(.*?)^end '+namespace_re+r'\.N\1$',t,re.M|re.S):
            n=int(m[1]);ids.append(n);assert n not in visited and n in contexts and n not in splits;visited.add(n)
            s=m[2];fs=contexts[n]
            if 'def witness :' in s:
                mode=re.search(r'check t\d+ \.(negativeTotal|strictPositiveZero) witness',s)[1]
                dec=re.fullmatch(r'⟨(\d+),(\[.*\])⟩',V.extract(s,'witness'));den=int(dec[1]);terms=V.literal(dec[2])
                assert den>0 and all(a>0 and 0<=i<=len(fs) for a,i in terms);vs=[list(unit)]+fs;ss=[True]+stricts[n]
                assert mode=='negativeTotal' or any(ss[i] for a,i in terms)
                assert all(sum(a*vs[i][k] for a,i in terms)==(-den if mode=='negativeTotal' else 0) for k in range(13));closed+=1;continue
            ps=[V.policy(p,fs) for p in re.findall(r'⟨[^⟩]*⟩',V.extract(s,'p'))]
            pts,sqs=V.literal(V.extract(s,'pts')),V.literal(V.extract(s,'sqs'))
            scale,width=int(V.extract(s,'scale'),0),int(V.extract(s,'width'),0)
            residual=[0]*CHECKS;bound=0
            for D,a,A in ps:
                assert a*scale%D**2==0
                mix=a*scale//D**2;assert mix>0
                tv=[tuple(r) for r in A]
                accumulate(residual,mix*D**2,s2)
                for i,j in edges:accumulate(residual,-25*mix,product(tv[i],tv[j]))
                bound+=mix*(D**2+25*sum(map(V.row_norm,A))**2)
            for a,i,j in pts:
                assert a>0 and 0<=i<len(fs) and 0<=j<len(fs)
                accumulate(residual,-a*scale,product(tuple(fs[i]),tuple(fs[j])))
                bound+=a*scale*V.row_norm(fs[i])*V.row_norm(fs[j])
            for a,v in sqs:
                assert a>0
                accumulate(residual,-a*scale,product(tuple(v),tuple(v)))
                bound+=a*scale*V.row_norm(v)**2
            least=min(residual);assert least>=0 and 2*bound<2**width
            lo=least if lo is None else min(lo,least);policies+=len(ps);rows+=13*len(ps);qcount+=CHECKS
        assert ids==group['leaves']
    assert visited==set(contexts)-set(splits) and 1+2*len(splits)==len(contexts) and len(visited)==manifest['leaves']
    join=text(manifest['entry']);assert re.findall(r'^import (\w+)$',join,re.M)==list(manifest['modules'])
    original.update(body(join).encode());assert original.hexdigest()==manifest['original_sha256']
    stat={'tree_nodes':len(contexts),'leaves':len(visited),'policies':policies,'verified_rows':rows,'quadratic_coefficients':qcount,'minimum_residual':lo}
    if closed:stat['contradictions']=closed
    return {'lean_sha256':original.hexdigest(),'checked':{label:stat}}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('modules',type=Path);p.add_argument('bridge',type=Path)
    a=p.parse_args();print(json.dumps(audit(a.modules,a.bridge),indent=2),flush=True)

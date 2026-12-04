"""Necessary support sieve: globally no pure unit, rainbows on one triple."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,subprocess

root=Path(__file__).parent
def norm(v):
    s=next((1 if x>0 else -1 for x in v if x),1)
    return tuple(s*x for x in v),s
def proj(v):return -2*v[0]+v[1]-v[3],v[2]-v[3]
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m-=b
def parity(v):return sum((x%2)<<i for i,x in enumerate(v))
def main():
    raw=json.loads((root/'full-catalog-input.json').read_text());allts=list(map(tuple,raw['types']))
    take=[i for i,v in enumerate(allts)if not(v[0]and sum(bool(x)for x in v)==3)]
    whole=sum(1<<i for i in take);ts=[allts[i]for i in take];ix={i:j for j,i in enumerate(take)}
    rels=defaultdict(set)
    for r,ms in raw['relations']:
        for m in ms:
            if m&~whole:continue
            rels[tuple(r[i]for i in take)].add(sum(1<<ix[i]for i in bits(m)))
    assert len(ts)==36 and len(rels)==117
    noout=sum(1<<i for i,v in enumerate(ts)if not(v[0]==1 and sum(bool(x)for x in v)==2))
    pa=ts.index((3,0,0,0));r0=[r for r,ms in rels.items()if any(not(m&~noout)for m in ms)]
    assert len(r0)==96 and all(r[pa]==0 for r in r0)
    us=sorted({norm(proj(v))[0]for v in ts if any(proj(v))});ui={v:i for i,v in enumerate(us)}
    vp=[(ui[u],s)if any(u)else(None,0)for v in ts for u,s in [norm(proj(v))]]
    pr=defaultdict(set)
    for r,ms in rels.items():
        rr=[0]*len(us)
        for c,(i,s)in zip(r,vp):
            if i is not None:rr[i]+=s*c
        if not any(rr):continue
        rr=norm(rr)[0]
        for m in ms:pr[rr].add(sum(1<<i for i in {vp[j][0]for j in bits(m)}if i is not None))
    assert all(all(sum(r[i]*us[i][j]for i in range(len(us)))==0 for j in range(2))for r in pr)
    ds=[[abs(v[0]*w[1]-v[1]*w[0])for w in us]for v in us]
    inp=[f'{len(us)} {len(pr)}']+[' '.join(map(str,row))for row in ds]
    for r,ms in pr.items():inp.append(' '.join(map(str,[parity(r),len(ms),*sorted(ms)])))
    with TemporaryDirectory()as tmp:
        binary=str(Path(tmp)/'sieve')
        subprocess.run(['g++','-O2','-std=c++17',str(root/'projected.cpp'),'-o',binary],check=True)
        p=subprocess.run([binary],input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True)
    first,*rows=p.stdout.splitlines();counts=list(map(int,first.split()));survivors=list(map(int,rows));assert len(survivors)==counts[2]
    # Descending inclusion removes a mask only when an explicit surviving superset is retained.
    maxima=[]
    for m in sorted(survivors,key=lambda m:(-m.bit_count(),m)):
        if not any(not(m&~x)for x in maxima):maxima.append(m)
    def serial(rs):return[{'relation':r,'face_masks':sorted(ms)}for r,ms in sorted(rs.items())]
    out={'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'input_sha256':hashlib.sha256((root/'full-catalog-input.json').read_bytes()).hexdigest(),'original_types':ts,'original_relations':serial(rels),'no_outgoing_allowed_mask':noout,'no_outgoing_relation_count':len(r0),'no_outgoing_Pa_relations':0,'fixed_pivots':[(1,2,0,0),(0,1,1,1)],'projected_types':us,'projected_relations':serial(pr),'counts':dict(zip(('no_unit_supports','primitive_supports','binary_kernel_survivors'),counts)),'survivors':survivors,'maximal_survivors':maxima,'status':'Necessary support conditions only; no geometric completion theorem inferred.'}
    (root/'stage1.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'types':len(us),'relations':len(pr),'counts':out['counts'],'maxima':len(maxima),'max_sizes':[m.bit_count()for m in maxima]}))
if __name__=='__main__':main()

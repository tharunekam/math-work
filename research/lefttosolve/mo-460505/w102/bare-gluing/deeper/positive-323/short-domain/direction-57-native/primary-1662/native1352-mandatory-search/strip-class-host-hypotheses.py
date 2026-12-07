"""Prove host-independent signed exclusions from original-coordinate membership traces."""
import argparse,base64,gzip,hashlib,json,struct,zlib
from collections import Counter
from functools import lru_cache
from pathlib import Path

N=2187
def check(p,msg):
    if not p:raise ValueError(msg)
def sha(x):return hashlib.sha256(x).hexdigest()
@lru_cache(maxsize=80000)
def add(a,b):
    res=0
    for k in range(7):
        a,x=divmod(a,3);b,y=divmod(b,3);res+=(x+y)%3*3**k
    return res
def neg(a):return add(a,a)
def rep(a):return min(a,neg(a))
def direction(x,y):return rep(add(x,neg(y)))
def key(d,t):return N*min(rep(d),rep(add(d,t)),rep(add(d,neg(t))))+t
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('checkout',type=Path);p.add_argument('data',type=Path)
    p.add_argument('transcripts',type=Path);p.add_argument('output',type=Path)
    o=p.parse_args()
    z=o.checkout/'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'
    F=bytearray(N*3481)
    for i in (0,1150,2300,3450):
        s=json.loads((z/f'short-domain/bare-physical-flags-{i}.json').read_bytes())
        b=zlib.decompress(base64.b64decode(s['flags_zlib_base64']))
        check(sha(b)==s['sha256'],'base flags')
        F[i*N:i*N+len(b)]=b
    check(sha(F)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0','complete unconditional flags')
    j=json.loads(next(z.rglob('bare-physical-class-4586-overlay.json')).read_bytes())
    for k in j['new_exterior_indices']:
        check(F[k]!=1,'original memberships');F[k]=2
    check(sha(F)==j['physical_sha256'],'unconditional point exterior overlay')
    K=(o.data/'classes.u32').read_bytes();check(sha(K)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981','unconditional equalities')
    b=(o.data/'bare.txt').read_bytes();check(sha(b)=='797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635','109 original signed axes')
    bare={key(d,t) for d,t in (map(int,v.split()) for v in b.splitlines())}
    evidence={};histo=Counter();tested=0
    for row in map(json.loads,o.transcripts.read_bytes().splitlines()):
        if 'terminal' not in row:continue
        tested+=1;seen=set(); extra=set();ok=True;steps=[]
        def have(i,t):return 0<=i<len(F) and (F[i]==t or (i,t) in seen)
        for q in row['steps']:
            x,y,z,w=q[:4];tflag=q[4] if len(q)==5 else 1
            if not have(x,1) or not have(y,tflag):ok=False;break
            check(len({x,y,z})==3 and x//N==y//N==z//N,'genuine ternary line')
            check(0<=w<len(F) and K[4*w:4*w+4]==K[4*z:4*z+4],'bare class transport')
            total=add(add(x%N,y%N),z%N);code=key(direction(x%N,y%N),total)
            if code not in bare:extra.add(code)
            seen.add((w,tflag));steps.append([x,y,z,w,tflag])
        if not ok:continue
        if 'physical_ids' in row:
            pts=row['physical_ids']
            if row['terminal']=='exterior':end=[(pts[0],1),(pts[0],2)]
            else:end=[(p,1) for p in pts]
        else:end=[(v//2,1+v%2) for v in row['literals']]
        if not all(have(i,t) for i,t in end):continue
        if len(end)==2:check(end[0][0]==end[1][0] and {t for _,t in end}=={1,2},'opposite signed incidence')
        else:check(len(end)==len(set(end))==28 and {t for _,t in end}=={1} and len({i//N for i,_ in end})==1,'overcapacity')
        k=tuple(sorted(extra));check(k,'bare contradictions require a complete separate check')
        rec={'signed':list(k),'physical_endpoints':end,'steps':steps,'discovery_only':[row['mark'],row['id']]}
        if k not in evidence or len(steps)<len(evidence[k]['steps']):evidence[k]=rec
    minimal=[k for k in sorted(evidence,key=lambda k:(len(k),k)) if not any(set(q)<set(k) for q in evidence)]
    out={'scope':'Unconditional rooted specimen 323; a listed conjunction of signed families is impossible. Each proof starts solely from unconditional signed and physical premises.','classes_sha256':sha(K),'physical_sha256':sha(F),'source_transcript_sha256':sha(o.transcripts.read_bytes()),'source_obstructions':tested,'distinct':len(evidence),'minimal':len(minimal),'proofs':[evidence[k] for k in minimal]}
    o.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps({'proven':len(minimal),'arities':dict(Counter(map(len,minimal))),'unary':[k[0] for k in minimal if len(k)==1]}))
if __name__=='__main__':main()

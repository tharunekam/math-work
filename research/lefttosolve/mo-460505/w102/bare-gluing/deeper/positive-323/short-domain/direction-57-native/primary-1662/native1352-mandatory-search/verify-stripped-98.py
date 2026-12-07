"""Verify the 98 signed incompatibilities directly on the original rooted specimen."""
import argparse,base64,hashlib,json,zlib
from collections import Counter
from functools import lru_cache
from pathlib import Path

N=2187; F=3481
def need(p,label):
    if not p:raise ValueError(label)
def sha(b):return hashlib.sha256(b).hexdigest()
@lru_cache(maxsize=50000)
def add(a,b):
    out=0
    for i in range(7):
        a,x=divmod(a,3);b,y=divmod(b,3);out+=(x+y)%3*3**i
    return out
def neg(a):return add(a,a)
def rep(a):return min(a,neg(a))
def sub(a,b):return add(a,neg(b))
def axis(a,b):return rep(sub(a,b))
def arms(d,t):return {d,rep(add(d,t)),rep(sub(d,t))}
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('repo',type=Path);ap.add_argument('proof',type=Path);ap.add_argument('receipt',type=Path)
    args=ap.parse_args();z=args.repo/'research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323'
    flags=bytearray(N*F)
    for i in [0,1150,2300,3450]:
        o=json.loads((z/f'short-domain/bare-physical-flags-{i}.json').read_bytes())
        b=zlib.decompress(base64.b64decode(o['flags_zlib_base64']))
        need(sha(b)==o['sha256'],'source physical shard');flags[i*N:i*N+len(b)]=b
    need(sha(flags)=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0','physical ground bytes')
    extra=json.loads(next(z.rglob('bare-physical-class-4586-overlay.json')).read_bytes())
    for i in extra['new_exterior_indices']:
        need(flags[i]!=1,'consistent unconditional physical overlay');flags[i]=2
    need(sha(flags)==extra['physical_sha256'],'final unconditional flags')
    ban=json.loads(next(z.rglob('absolute-665319.json')).read_bytes())
    banned=zlib.decompress(base64.b64decode(ban['bitmask_zlib_base64']))
    need(sha(banned)==ban['bitmask_sha256'] and sum(b.bit_count() for b in banned)==665319,'bare signed negative bitmap')
    catalogue=json.loads((z/'short-domain/direction-33-native/fixed-host-quotient.json').read_bytes())['catalogue']
    bare={1:0};labels=[sum(3**(5-i)*v for i,v in enumerate(row)) for row in catalogue['rows']]
    for tri in catalogue['specification']:
        s=[labels[k]*3+(catalogue['phases'][k]+(i==2))%3 for i,k in enumerate(tri)]
        t=add(s[0],add(s[1],s[2]))
        for i in range(3):
            a=axis(s[i],s[(i+1)%3]);need(bare.get(a,t)==t,'coherent original');bare[a]=t
    need(len(bare)==109,'exact signed specimen')
    raw=args.proof.read_bytes();j=json.loads(raw);counts=Counter();terminal=Counter();steps=0;unaries=[]
    for proof in j['proofs']:
        D=dict(bare);inside=set()
        def know(f,x):
            return 0<=f<F and 0<=x<N and (flags[f*N+x]==1 or (f,x) in inside)
        def outside(f,x):
            return 0<=f<F and 0<=x<N and flags[f*N+x]==2
        def prescribe(d,t):
            for a in arms(d,t):
                need(D.get(a,t)==t,'compatible stated signed cells');D[a]=t
        for k in proof['signed']:
            d,t=divmod(k,N);need(d==min(arms(d,t)),'canonical signed orbit');prescribe(d,t)
        if len(proof['signed'])==1:
            k,=proof['signed'];d,t=divmod(k,N);absent=all(not((banned[(a*N+t)//8]>>((a*N+t)%8))&1) for a in arms(d,t));unaries.append({'axis':d,'sum':t,'all_arms':sorted(arms(d,t)),'new_to_665319':absent})
        ended=False
        for step in proof['trace']:
            need(not ended,'unexpected step after terminal');op,*r=step;steps+=1
            if op=='join':
                f,x,y,third=r;need(know(f,x) and know(f,y) and len({x,y,third})==3,'physical join inputs')
                need(D.get(axis(x,y))==add(add(x,y),third),'physical signed join');inside.add((f,third));continue
            if op=='outside':f,x=r;need(know(f,x) and outside(f,x),'contradictory physical point')
            elif op=='capacity':
                f,P=r;need(len(set(P))>=28 and all(know(f,x) for x in P),'28 actual members')
            else:
                a,b,w,side,u,common,*params=r
                sep=know(a,u) and outside(b,add(u,w)) if side==0 else side==1 and know(b,u) and outside(a,sub(u,w))
                need(sep,'separated translated marked planes')
                need(len(common)==len(set(common)) and all(know(a,x) and know(b,add(x,w)) for x in common),'shared translated point list')
                if op=='cross_four':need(len(common)>=4,'four common points')
                else:
                    need(len(common)==3,'three common points');x,y,zp=common;t=add(add(x,y),zp)
                    A={axis(x,y),axis(y,zp),axis(zp,x)}
                    if op=='cross_line':
                        dirs,t1=params;need(t1==t and set(dirs)==A,'specified common line')
                        for d in dirs:prescribe(d,t)
                        continue
                    if op=='cross_negative':
                        d,t1=params;k=d*N+t;need(d in A and t==t1 and ((banned[k//8]>>(k%8))&1),'unconditional noncollinearity')
                    elif op=='cross_physical':
                        d,t1,h,p,q,y3=params
                        need(d in A and t==t1 and p!=q and axis(p,q)==d and know(h,p) and know(h,q) and outside(h,y3) and add(add(p,q),y3)==t,'incompatible third point')
                    else:raise ValueError(op)
            ended=True;terminal[op]+=1
        need(ended,'incomplete trace');counts[len(proof['signed'])]+=1
    rec={'source_sha256':sha(raw),'proofs':sum(counts.values()),'arities':dict(counts),'primitive_steps':steps,'terminal':dict(terminal),'unary':unaries,'physical_sha256':sha(flags),'signed_mask_sha256':sha(banned),'checker_sha256':sha(Path(__file__).read_bytes())};args.receipt.write_text(json.dumps(rec,sort_keys=True)+'\n');print(json.dumps(rec,sort_keys=True))
if __name__=='__main__':main()

"""Physically replay affine and signed-join rejections on the two D1297=1834 templates."""
from argparse import ArgumentParser
from array import array
from pathlib import Path
from hashlib import sha256
import struct
import json
import sys

N,F=2187,3481
def need(p,m):
    if not p:raise ValueError(m)
def small(n):
    T=[[0]*n for _ in range(n)]
    for x in range(n):
        for y in range(n):T[x][y]=(x+y)%3+3*T[x//3][y//3]
    return T
low,high=small(81),small(27)
def add(a,b):return low[a%81][b%81]+81*high[a//81][b//81]
neg=[add(x,x) for x in range(N)]
rep=[min(x,neg[x]) for x in range(N)]
def sub(a,b):return add(a,neg[b])
def bit(m,i):return m[i//8]>>(i%8)&1
def verify(w):
    with (w/'conditional-groups.bin').open('rb') as f:
        K=array('I');K.fromfile(f,N*F)
    if sys.byteorder!='little':K.byteswap()
    base=(w/'model-projected-flags.bin').read_bytes()
    status=bytearray(N*F)
    for i,val in enumerate(base):
        if val:status[K[i]]|=val
    need(3 not in status,'input consistency')
    data=(w/'geometry.bin').read_bytes()
    D=list(struct.unpack('<2187h',data[:2*N]));native_ns=set(i for i,x in enumerate(data[2*N:3*N]) if x)
    M={int(a):int(b) for a,b in (l.split() for l in (w/'model.tsv').read_text().splitlines())}
    H={0,*M,*[neg[x] for x in M]}
    need(len(M)==13 and len(H)==27,'one full vector plane')
    for d,t in M.items():D[d]=D[neg[d]]=t
    old=(w/'model-forbidden-sums.bin').read_bytes()
    for d,t in enumerate(D):
        if t>0:native_ns.update([rep[d],rep[t]])
    ns=native_ns|{d for d in range(1,N) if bit(old,d*N)}
    rows=(w/'affine-horn-events.txt').read_text().splitlines()
    for line in rows:
        q,f,x,code,a,b,c=map(int,line.split());off=f*N
        need(f!=2 and K[off+x]==q and status[q]==0,'fresh physical class')
        flag=lambda z:status[K[off+z]]
        pos=lambda z:flag(z)==1
        possible=lambda z:pos(z) or K[off+z]==q
        if code==2:
            labels=K[off:off+N]
            need(sum(p==q for p in labels)==a and sum(status[p]==1 for p in labels)==b and a+b>27,'plane capacity')
        else:
            need(a!=b,'distinct pair')
            d=rep[sub(a,b)];t=D[d];z=neg[add(a,b)]
            if code in (0,1):need(pos(a) and pos(b) and c==x,'original mandatory pair')
            else:need(possible(a) and possible(b),'conditional pair')
            if code in (0,3):
                need(c==z and d in ns and (code==0 or possible(c)),'nonshort affine triple')
            elif code==4:
                need(t>=0 and c==add(t,z) and flag(c)==2,'compulsory third exterior')
            elif code in (1,5):
                need(d in M and t>=0 and c not in (a,b,add(t,z)) and sub(c,a) in H,'distinct vector plane intersects on its line')
                if code==5:need(possible(c),'conditional common vector-coset point')
            else:raise ValueError('unknown derivation')
        status[q]=2
    result=json.loads(json.loads((w/'out.json').read_text())['stdout'])
    need(len(rows)==result['excluded_incidence_classes'],'class count')
    mask=bytearray(len(old));flhash=sha256();nlong=nshort=newext=alloutside=0
    for f in range(F):
        row=K[f*N:f*N+N]
        values=bytes(N) if f==2 else bytes(status[q] for q in row)
        flhash.update(values)
        if f==2:continue
        X=[i for i,v in enumerate(values) if v==1]
        Z=[i for i,v in enumerate(values) if v==2 and base[f*N+i]!=2]
        allext=values.count(2);alloutside+=allext;newext+=len(Z)
        for j,y in enumerate(X):
            for x in X[:j]:
                d=rep[sub(x,y)];xy=add(x,y)
                for z in Z:
                    t=add(xy,z)
                    if t and D[rep[t]]==0 or bit(old,d*N+t) or bit(mask,d*N+t):continue
                    A=[d,rep[sub(x,z)],rep[sub(y,z)]]
                    if any((not t and a in native_ns) or D[a] not in [-1,t] or bit(old,a*N+t) for a in A):continue
                    if t:nlong+=1
                    else:nshort+=1
                    for a in A:
                        i=a*N+t;mask[i//8]|=1<<(i%8)
    expected=(w/'model-feedback-delta.bin').read_bytes()
    need(mask==expected and len(mask)==597872,'all signed exclusions independently reconstructed')
    need(flhash.hexdigest()==sha256((w/'model-feedback-flags.bin').read_bytes()).hexdigest(),'all physical flags independently reconstructed')
    need([nlong,nshort,newext,alloutside]==[result[k] for k in ['new_long_orbits','new_short_directions','new_exteriors','all_model_exteriors']],'all four geometric counts')
    print(json.dumps({'directory':w.name,**result,'delta_sha256':sha256(mask).hexdigest(),'flags_sha256':flhash.hexdigest()}),flush=True)
if __name__=='__main__':
    ap=ArgumentParser(description=__doc__);ap.add_argument('directories',nargs='+',type=Path)
    for p in ap.parse_args().directories:verify(p)

"""Interpret literal projective host counts for a fixed donor without fixing another mandatory host."""
from pathlib import Path
from collections import Counter
import argparse,array,base64,hashlib,json,sys,zlib
def digest(b):return hashlib.sha256(b).hexdigest()
N=2187
def add(x,y):
    return sum(((x//w+y//w)%3)*w for w in (1,3,9,27,81,243,729))
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('workdir',type=Path);p.add_argument('facts',type=Path);a=p.parse_args();b=a.workdir
    roots=dict(tuple(map(int,l.split())) for l in a.facts.read_bytes().splitlines())
    mask=(b/'input.bin').read_bytes();out=bytearray(mask)
    rc=(b/'carriers.u16').read_bytes();c=array.array('H');c.frombytes(rc)
    if sys.byteorder!='little':c.byteswap()
    assert len(c)==N*N and c.itemsize==2
    info=json.loads((b/'run.json').read_bytes());assert info['universe']==925771
    neg=[add(j,j) for j in range(N)];dlist=[x for x in range(1,N) if x<neg[x]];rep=[min(x,neg[x]) for x in range(N)]
    excluded=[];unique=[];hist=Counter();inputfixed=[]
    for d in dlist:
        for t in range(N):
            arms={d,rep[add(d,t)],rep[add(d,neg[t])]}
            if min(arms)!=d or 0 in arms or len(arms)!=(3 if t else 1):continue
            if any(q in roots and roots[q]!=t for q in arms) or (t and roots.get(rep[t])==0):continue
            keys=sorted(q*N+t for q in arms);bits=[mask[k//8]>>(k%8)&1 for k in keys];assert len(set(bits))==1
            if bits[0]:continue
            n=c[keys[0]]
            assert all(c[k]==n for k in keys) and 0<=n<=(121 if t else 11011)
            k=keys[0];hist[(bool(t),n)]+=1
            if d in roots:inputfixed.append([d,t,n]);assert n
            if n==1:unique.append(k)
            if n==0:
                excluded.append(k)
                for k2 in keys:out[k2//8]|=1<<(k2%8)
    payload=dict(condition='Specimen 323, native 7#1352 (equivalently D393=1865); no native 19 choice',input_signed_cells=sum(x.bit_count() for x in mask),signed_input=digest(mask),stock_counts=digest(rc),allowed_geometries=digest((b/'allowed.u16').read_bytes()),solver=info,raw_short_maximum=11011,raw_long_maximum=121,hist=[[int(t),n,v] for (t,n),v in sorted(hist.items())],prescribed_families=inputfixed,new_unsupported_families=excluded,unique_geometry_families=unique,updated_cells=sum(x.bit_count() for x in out),bitmask_sha256=digest(out),bitmask_zlib_base64=base64.b64encode(zlib.compress(out,9)).decode())
    (b/'carrier-deficits.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
    print('not supported:',sum(k%N>0 for k in excluded),'long and',sum(k%N==0 for k in excluded),'short; unique:',len(unique),'new',payload['updated_cells'],payload['bitmask_sha256'])
if __name__=='__main__':main()

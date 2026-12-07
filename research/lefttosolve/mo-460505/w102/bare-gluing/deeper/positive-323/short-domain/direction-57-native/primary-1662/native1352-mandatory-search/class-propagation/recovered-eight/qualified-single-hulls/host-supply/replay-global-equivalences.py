"""Verify positive/exterior and capacity contradictions produced by cross-plane signed-line equivalences."""
import array,base64,collections,hashlib,json,sys,zlib
from pathlib import Path
N=2187
def sha(x):return hashlib.sha256(x).hexdigest()
def add(a,b):return sum(((a//k+b//k)%3)*k for k in (1,3,9,27,81,243,729))
neg=[add(a,a) for a in range(N)]
def axis(a,b):return min(add(a,neg[b]),add(b,neg[a]))
def arms(k):
    d,s=divmod(k,N);return {d,axis(d,s),axis(d,neg[s])}
def main():
    gd,roots,census,mask_in=map(Path,sys.argv[1:])
    flags=(gd/'physical-1352-saturated.u8').read_bytes();raw=(gd/'classes-1352.u32').read_bytes();labels=array.array('I');labels.frombytes(raw)
    assert sha(flags)=='155cedd988dac3abf156017a33bb0b325e9c3ec94fe4a48b4015e234eb3198e9' and sha(raw)=='76ebfc25d49f67978013a77db9b5e7d4541c1d9038ec93eda69abd203929efa4'
    if sys.byteorder!='little':labels.byteswap()
    known=dict(tuple(map(int,line.split())) for line in (gd/'known.tsv').read_text().splitlines())
    mask=mask_in.read_bytes();out=bytearray(mask);requested=[int(k) for k in roots.read_text().split()]
    seen=[];proofs={};hist=collections.Counter();totals=collections.Counter()
    for l in census.open():
        w=iter(l.split());k=int(next(w));checks=int(next(w));gains=int(next(w));status=next(w)
        assert k not in seen;seen.append(k);hist[status]+=1;totals['checked_edges']+=checks;totals['uncontradicted_new_interiors']+=gains
        if status=='U':
            assert next(w,None) is None;continue
        if status=='E':p,e=int(next(w)),int(next(w));terminal=['exterior',p,e]
        else:
            assert status=='C';m=int(next(w));pts=[int(next(w)) for _ in range(28)];assert len(set(pts))==28 and all(v//N==m for v in pts);terminal=['capacity',m,pts]
        parent={};pos={}
        def root(a):
            vs=[]
            while a in parent:vs.append(a);a=parent[a]
            for x in vs:parent[x]=a
            return a
        def lab(x):
            i=root(labels[x])
            if flags[x]==1:pos[i]=True
            return i
        temp=dict(known);s=k%N;ax=arms(k)
        assert min(ax)==k//N and len(ax)==(3 if s else 1)
        for d in ax:assert d not in temp;temp[d]=s
        edges=[]
        for _ in range(int(next(w))):
            m,x,y,z,t,src=(int(next(w)) for i in range(6));assert 0<=m<3481 and max(x,y,z)<N and min(x,y,z)>=0
            v=N*m+x;assert flags[src]==1 and lab(src)==lab(v)
            assert len({x,y,z})==3 and add(add(x,y),z)==t and all(temp.get(q)==t for q in (axis(x,y),axis(y,z),axis(x,z)))
            b=lab(N*m+y);c=lab(N*m+z)
            if b!=c:parent[c]=b;pos[b]=pos.get(b,False) or pos.get(c,False)
            edges.append([m,x,y,z,t,src])
        assert next(w,None) is None
        if status=='E':assert flags[p]==1 and flags[e]==2 and lab(p)==lab(e)
        else:
            # A positive endpoint can be any base-class representative. Looking up
            # all original positives once proves every such capacity premise.
            components={lab(v) for v,f in enumerate(flags) if f==1}
            assert all(lab(v) in components for v in pts)
        for d in ax:
            i=d*N+s;assert not (out[i//8]>>(i%8)&1);out[i//8]|=1<<(i%8)
        proofs[k]=[terminal,edges];totals['verified_edges']+=len(edges)
    assert seen==requested
    payload=(json.dumps(proofs,separators=(',',':'))+'\n').encode()
    data=dict(condition='Specimen 323, original 7#1352',input_signed=sha(mask),physical_sha256=sha(flags),physical_class_sha256=sha(raw),requested=len(seen),requested_sha256=sha(roots.read_bytes()),statistics=dict(hist),operations=dict(totals),signed_keys=sorted(proofs),proof_sha256=sha(payload),proof_zlib_base64=base64.b64encode(zlib.compress(payload,9)).decode(),updated_cells=sum(x.bit_count() for x in out),bitmask_sha256=sha(out),bitmask_zlib_base64=base64.b64encode(zlib.compress(out,9)).decode())
    census.with_suffix('.verified.json').write_text(json.dumps(data,separators=(',',':'))+'\n');print(len(seen),dict(hist),len(proofs),data['updated_cells'],data['bitmask_sha256'])
if __name__=='__main__':main()

"""Replay donor-free positive-site derivations and verify every resulting original-specimen short/line conflict."""
import argparse
import base64
import hashlib
import json
import mmap
from pathlib import Path
import struct
import zlib
import numpy as np
N=2187
def dec(s):return zlib.decompress(base64.b64decode(s))
def enc(b):return base64.b64encode(zlib.compress(b,9)).decode()
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('geometry','classes','signed109','archive','output'):p.add_argument(n,type=Path)
    a=p.parse_args();src=a.archive;dst=a.output;g=read(dst/'bare-positive-sites.json');b=dec(g['trace_json_zlib_base64'])
    assert sha(b)==g['trace_json_sha256'];cases=json.loads(b)
    f=(dst/'bare.u8').read_bytes();assert sha(f)==g['bare_flags_sha256'];F=np.frombuffer(f,dtype=np.uint8)
    fd=a.classes.open('rb');mm=mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ);assert sha(mm)==g['bare_class_sha256'];C=memoryview(mm).cast('I')
    raw=a.signed109.read_bytes();assert sha(raw)==g['original_signed_entries_sha256'];native={int(a):int(b) for a,b in (l.split() for l in raw.splitlines())}
    shortPositive={};links=0;gained=0
    def add(x,y):return sum(p*((x//p+y//p)%3) for p in (1,3,9,27,81,243,729))
    opp=[add(x,x) for x in range(N)]
    def diff(x,y):return min(add(x,opp[y]),add(y,opp[x]))
    for rk,proof in cases.items():
        k=int(rk);s,t=divmod(k,N);assert t==0 and s not in native
        D={**native,s:0};parent={}
        def root(v):
            v=C[v]
            while v in parent:v=parent[v]
            return v
        for m,x,y,z,t,source in proof['replayed_links']:
            ax={diff(x,y),diff(x,z),diff(y,z)};assert 0 not in ax and {D[d] for d in ax}=={t} and add(x,add(y,z))==t
            assert F[source]==1 and root(source)==root(m*N+x)
            left,right=root(m*N+y),root(m*N+z);assert left!=right;parent[right]=left;links+=1
        for v,source in proof['new_positives']:assert F[v]==0 and F[source]==1 and root(v)==root(source)
        pts=sorted(v for v,w in proof['new_positives']);assert pts==sorted(set(pts));shortPositive[k]=np.asarray(pts,dtype='int32');gained+=len(pts)
    sdoc=read(src/'complete.json');W=np.dtype([('k','<u4'),('m','<u2'),('x','<u2'),('y','<u2'),('z','<u2')])
    small=np.asarray([[sum(p*((x//p+y//p)%3) for p in (1,3,9,27,81)) for y in range(243)] for x in range(243)],dtype='int32')
    def plus(x,y):return small[x%243,y%243]+243*small[x//243,y//243]
    def ax(x,y):
        d=plus(x,plus(y,y));return np.minimum(d,plus(d,d))
    rawsha=hashlib.sha256();msk=bytearray();groups=[];both=0;bidirectional=set();allkeys=hashlib.sha256()
    flat=0;survivors=0;pairs=0;sharows=[];fresh_sources=0
    with (src/'proofs.bin').open('rb') as fh:
        for k,n,nshort,_ in sdoc['root_counts']:
            head=fh.read(8);assert struct.unpack('<II',head)==(k,n);blob=fh.read(n*12);rawsha.update(head);rawsha.update(blob)
            arr=np.frombuffer(blob,dtype=W);m,x,y,z=(arr[q].astype('int32') for q in ('m','x','y','z'));ids=[N*m+c for c in (x,y,z)];aug=shortPositive[k]
            v=((F[ids[0]]==1)|np.isin(ids[0],aug))&((F[ids[1]]==1)|np.isin(ids[1],aug))&(F[ids[2]]==2)
            entries=np.flatnonzero(v);bs=np.packbits(v,bitorder='little').tobytes();msk+=bs
            s,m0,x0,y0,z0=arr['k'][v],m[v],x[v],y[v],z[v]
            total=plus(x0,plus(y0,z0));d=np.minimum(ax(x0,y0),np.minimum(ax(y0,z0),ax(x0,z0)))
            assert np.array_equal(s,d*N+total) and np.all(s[1:]>s[:-1]) and not np.any(k==s)
            pcount=len(s);gshort=s[s%N==0];pairs+=pcount
            for j in gshort.tolist():
                pair=(min(k,j),max(k,j));both+=pair in bidirectional;bidirectional.add(pair)
            sharows.append([k,n,pcount,len(gshort)]);flat+=n;survivors+=bool(pcount)
            canon=struct.pack('<II',k,pcount)+s.astype('<u4').tobytes();allkeys.update(canon)
            groups.append(s)
        assert not fh.read(1)
    assert rawsha.hexdigest()==sdoc['source_witness_bytes_sha256']
    out=dict(condition='Bare specimen 323, any completion',meaning='Each tested short/companion pair cannot occur simultaneously. All archived proof links use original 109 signed values plus that short alone.',source_witness_sha256=rawsha.hexdigest(),bare_gain_proof_sha256=g['trace_json_sha256'],replayed_bare_membership_links=links,replayed_new_incidences=gained,original_candidate_sites=flat,certified_directed_pair_count=pairs,distinct_unordered_pair_count=pairs-both,short_hypotheses_with_bare_companions=survivors,short_short_distinct=len(bidirectional),short_short_reverse_duplicates=both,stable_candidate_order='For k ascending, pass mask is LSB first, one independently padded byte vector for each row in root_counts.',root_counts=sharows,condition_free_pair_list_sha256=allkeys.hexdigest(),bare_witness_selector_sha256=sha(msk),bare_witness_selector_zlib_base64=enc(msk))
    (dst/'full-bare-projection.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    # Portable row/key-only sums support downstream inference without decoding witness fragments.
    def leb(v,out):
        while v>=128:out.append((v&127)|128);v>>=7
        out.append(v)
    packed=bytearray()
    for (k,n,ns,nsh),rs in zip(sharows,groups):
        leb(k,packed);leb(ns,packed);last=0
        for j in rs.tolist():leb(j-last,packed);last=j
    opts=dict(encoding='Unsigned LEB128 records (absolute short key, count, successive nonnegative companion-key differences from zero)',canonical_root_count_list_sha256=allkeys.hexdigest(),roots=len(groups),directed_pairs=pairs,distinct_unordered_pairs=pairs-both,uleb_sha256=sha(packed),uleb_zlib_base64=enc(packed))
    (dst/'bare-pairs.json').write_text(json.dumps(opts,separators=(',',':'))+'\n')
    print(flat,pairs,pairs-both,len(bidirectional),both,links,gained,allkeys.hexdigest())
if __name__=='__main__':main()

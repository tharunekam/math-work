"""Verify the self-contained bare companion archive directly from the original incidence and signed data."""
import argparse,base64,hashlib,json,mmap,struct,zlib
from pathlib import Path
import numpy as np
def doc(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def decode(s):return zlib.decompress(base64.b64decode(s))
def leb(b):
    value=n=0
    for c in b:
        value|=(c&127)<<n
        if c&128:n+=7
        else:yield value;value=n=0
    assert not n
N=2187
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('packet','original_flags','classes','signed109','out'):p.add_argument(n,type=Path)
    a=p.parse_args();spec=doc(a.packet/'manifest.json');assert sha((a.packet/'bare-positive-sites.json').read_bytes())==spec['positive_gain_packet_sha256']
    notes=doc(a.packet/'bare-positive-sites.json');f=b''
    for i in (0,1150,2300,3450):
        j=doc(a.original_flags/'short-domain'/f'bare-physical-flags-{i}.json');b=decode(j['flags_zlib_base64']);assert sha(b)==j['sha256'];f+=b
    F0=bytearray(f);del f,b,j;deco=doc(a.original_flags/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
    for v in deco['new_exterior_indices']:assert F0[v]!=1;F0[v]=2
    assert sha(F0)==spec['bare_flags_sha256']==notes['bare_flags_sha256']=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    F=np.frombuffer(F0,'uint8').reshape(3481,N)
    fd=a.classes.open('rb');mm=mmap.mmap(fd.fileno(),0,access=mmap.ACCESS_READ);assert sha(mm)==notes['bare_class_sha256']=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
    labels=np.frombuffer(mm,dtype='<u4')
    raw=a.signed109.read_bytes();assert sha(raw)==notes['original_signed_entries_sha256']=='797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635'
    bare=dict(tuple(map(int,l.split())) for l in raw.splitlines());assert len(bare)==109
    # Run in small stripes to keep the public checker within a low-memory worker.
    tbl=np.fromfunction(lambda a,b:sum(((a//p+b//p)%3)*p for p in (1,3,9,27)),(81,81),dtype=np.int32)
    def plus(a,b):return tbl[a%81,b%81]+81*tbl[a//81,b//81]
    digits=np.arange(N,dtype='int32');op=plus(digits,digits);canonical=np.minimum(digits,op)
    raw=decode(notes['trace_json_zlib_base64']);assert sha(raw)==notes['trace_json_sha256']
    byroot={};nlinks=0
    for rk,r in json.loads(raw).items():
        k=int(rk);s,t=divmod(k,N);assert s not in bare and t==0 and canonical[s]==s
        D={**bare,s:0};parent={}
        def root(i):
            v=int(labels[i])
            while v in parent:
                v=parent[v]
            return v
        for m,x,y,z,total,support in r['replayed_links']:
            assert int(plus(x,plus(y,z)))==total and len({x,y,z})==3
            assert all(D[int(canonical[plus(u,op[v])])]==total for u,v in [(x,y),(y,z),(z,x)])
            assert F.flat[support]==1 and root(m*N+x)==root(support)
            u,v=root(m*N+y),root(m*N+z);assert u!=v;parent[u]=v;nlinks+=1
        for site,seed in r['new_positives']:assert F.flat[site]==0 and F.flat[seed]==1 and root(site)==root(seed)
        gains=np.array([site for site,seed in r['new_positives']],dtype='int32');assert np.all(gains[1:]>gains[:-1]);byroot[k]=gains
    expected={k:(c,s) for k,_,c,s in spec['by_short']};ordered=hashlib.sha256();canon=hashlib.sha256();inverse_pairs=set();symmetric=0;handled=0;records=0
    for name,want in spec['proof_shards']:
        f=a.packet/name;assert sha(f.read_bytes())==want;part=doc(f);buf=decode(part['packed_zlib_base64']);assert sha(buf)==part['raw_sha256'];it=iter(leb(buf))
        for k in it:
            n=next(it);v=np.fromiter(it,dtype=np.uint32,count=2*n).reshape(n,2);keys=np.cumsum(v[:,0],dtype=np.uint32);assert np.all(keys[1:]>keys[:-1])
            aug=byroot[k];m,x=np.divmod(aug[v[:,1]//27],N);y=np.empty(n,dtype='int32')
            for mk in np.unique(m):
                setindex=(m==mk);listp=np.sort(np.concatenate((np.flatnonzero(F[mk]==1),aug[aug//N==mk]%N)));assert len(listp)<=27
                y[setindex]=listp[v[setindex,1]%27]
            t=keys%N;z=plus(t,op[plus(x,y)])
            assert np.all(F[m,z]==2) and np.all((x!=y)&(x!=z)&(y!=z)) and np.all(np.isin(m*N+x,aug)) and np.all((F[m,y]==1)|np.isin(m*N+y,aug))
            mdir=np.minimum(canonical[plus(x,op[y])],np.minimum(canonical[plus(x,op[z])],canonical[plus(y,op[z])]))
            assert np.array_equal(keys,N*mdir+t)
            shorts=keys[t==0].tolist();assert expected.pop(k)==(n,len(shorts))
            for q in shorts:
                pair=tuple(sorted((q,k)));assert pair[0]!=pair[1];symmetric+=pair in inverse_pairs;inverse_pairs.add(pair)
            head=struct.pack('<II',k,n);bb=np.empty((n,6),dtype='<u2');bb[:,0]=keys%65536;bb[:,1]=keys//65536
            for j,arr in enumerate((m,x,y,z),2):bb[:,j]=arr
            ordered.update(head);ordered.update(bb.tobytes());canon.update(head);canon.update(keys.astype('<u4').tobytes());handled+=n;records+=1
    assert not expected and handled==spec['directed_cases'] and handled-symmetric==spec['distinct_unordered_pairs'] and canon.hexdigest()==spec['canonical_signed_sha256'] and ordered.hexdigest()==spec['coordinate_witness_sha256']
    out=dict(original_signed_facts=len(bare),bare_incidence_class_sha256=sha(mm),bare_flags_sha256=sha(F0),hypothetical_short_groundings=records,positive_line_class_steps=nlinks,positive_incidence_consequences=sum(map(len,byroot.values())),checked_original_coordinate_triples=handled,distinct_bare_signed_incompatibilities=handled-symmetric,unique_short_short_pairs=len(inverse_pairs),signed_coordinates_sha256=ordered.hexdigest(),rooted_signed_keys_sha256=canon.hexdigest())
    a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(json.dumps(out,sort_keys=True))
if __name__=='__main__':main()

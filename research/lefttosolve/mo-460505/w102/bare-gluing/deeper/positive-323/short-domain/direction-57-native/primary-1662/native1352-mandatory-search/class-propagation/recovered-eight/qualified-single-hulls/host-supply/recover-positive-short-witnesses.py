"""Recover every original signed 12-byte physical witness from the public variable-length witness archive."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import struct
import zlib
import numpy as np

N=2187
def digest(b):return hashlib.sha256(b).hexdigest()
def dec(s):return zlib.decompress(base64.b64decode(s))
def doc(p):return json.loads(p.read_bytes())
def numbers(raw):
    n=0;mult=1
    for b in raw:
        n+=mult*(b&127)
        if b<128:yield n;n=0;mult=1
        else:mult*=128
    assert mult==1
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for x in ('geometry','archive','receipt'):p.add_argument(x,type=Path)
    a=p.parse_args();h=a.geometry/'host-supply/global-short';domain=doc(a.archive/'complete.json')
    f=(a.geometry/'physical-1352-saturated.u8').read_bytes();assert digest(f)==domain['physical_flags']
    F=np.frombuffer(f,'uint8').reshape(3481,N)
    j=doc(h/'all-positive-23839.json');gains=dec(j['positive_sites_zlib_base64']);assert digest(gains)==domain['previously_certified_new_positive_site_sets']
    gains={int(s):np.array(v,'int32') for s,v in json.loads(gains).items()}
    b=dec(doc(h/'native-first12.json')['bitmask_zlib_base64']);assert digest(b)==domain['frozen_signed']
    mask=np.unpackbits(np.frombuffer(b,'uint8'),bitorder='little')
    # Each F3^7 label has a four-trit low half and a three-trit high half.
    small=np.fromfunction(lambda a,b:sum(((a//i+b//i)%3)*i for i in (1,3,9,27)),(81,81),dtype=np.int32)
    def plus(x,y):return small[x%81,y%81]+81*small[x//81,y//81]
    def minus(x,y):return plus(x,plus(y,y))
    def axis(x,y):
        u=minus(x,y);return np.minimum(u,plus(u,u))
    result=hashlib.sha256();normalized=hashlib.sha256();rowCount=outside=0;shortcounts={};all_gains=0
    for n,expected in domain['witness_shards']:
        source=a.archive/n;assert digest(source.read_bytes())==expected;raw=dec(doc(source)['payload_zlib_base64']);it=iter(numbers(raw))
        for s in it:
            cnt=next(it);assert s not in shortcounts and s%N==0 and not mask[s];vb=np.fromiter(it,dtype=np.uint32,count=2*cnt).reshape(cnt,2)
            keys=np.cumsum(vb[:,0],dtype=np.uint32);assert np.all(keys[1:]>keys[:-1]) and np.all(mask[keys]==0)
            aug=gains[s];all_gains+=len(aug);ix=vb[:,1]//27;j=vb[:,1]%27
            physical=aug[ix];m,x=np.divmod(physical,N);y=np.empty(cnt,'int32')
            for mm in set(m.tolist()):
                take=m==mm;ps=sorted(np.flatnonzero(F[mm]==1).tolist()+[int(v%N) for v in aug if v//N==mm])
                y[take]=np.array(ps)[j[take]]
            t=keys%N;z=minus(t,plus(x,y))
            assert np.all(F[m,x]==0) and np.all(F[m,z]==2) and np.all((x!=y)&(x!=z)&(y!=z))
            assert np.array_equal(N*np.minimum(axis(x,y),np.minimum(axis(x,z),axis(y,z)))+t,keys)
            assert np.all((F[m,y]==1)|np.isin(N*m+y,aug))
            words=np.zeros((cnt,6),dtype='<u2');words[:,0]=keys&65535;words[:,1]=keys>>16
            for i,arr in enumerate([m,x,y,z],2):words[:,i]=arr
            header=struct.pack('<II',s,cnt);result.update(header);result.update(words.tobytes())
            normalized.update(header);normalized.update(keys.astype('<u4').tobytes());rowCount+=cnt
            shortcounts[s]=(cnt,int(np.count_nonzero(t==0)))
    assert shortcounts=={k:(cnt,short) for k,cnt,short,fixed in domain['root_counts']}
    assert result.hexdigest()==domain['source_witness_bytes_sha256'] and normalized.hexdigest()==domain['canonical_root_count_key_u32_sha256']
    out=dict(condition='D393=1865 and specified short',orig_conditional_physical_witnesses_restored=rowCount,source_short_hypotheses=len(shortcounts),compact_shards=len(domain['witness_shards']),source_short_incidence_gains=all_gains,restored_coordinate_bytes_sha256=result.hexdigest(),normalized_signed_pairs_sha256=normalized.hexdigest())
    a.receipt.write_text(json.dumps(out,separators=(',',':'))+'\n');print(rowCount,len(shortcounts),result.hexdigest())
if __name__=='__main__':main()

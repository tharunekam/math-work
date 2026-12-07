"""Replay cross-plane positive membership and exterior triples, and archive independently decodable witnesses."""
import argparse,base64,hashlib,json,struct,zlib
from pathlib import Path
import numpy as np
N=2187;M=3481
def sha(b):return hashlib.sha256(b).hexdigest()
def decode(s):return zlib.decompress(base64.b64decode(s))
def encode(b):return base64.b64encode(zlib.compress(b,9)).decode()
def read(p):return json.loads(p.read_bytes())
def leb(k,out):
    while k>=128:out.append(128+(k%128));k//=128
    out.append(k)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('geometry',type=Path);p.add_argument('output',type=Path);a=p.parse_args()
    full=a.geometry/'host-supply/global-short';a.output.mkdir(parents=True,exist_ok=True)
    rootarchive=read(full/'all-positive-23839.json');gainbytes=decode(rootarchive['positive_sites_zlib_base64'])
    assert sha(gainbytes)==rootarchive['positive_sites_sha256']
    gains={int(k):np.array(v,dtype='int32') for k,v in json.loads(gainbytes).items()}
    phys=(a.geometry/'physical-1352-saturated.u8').read_bytes()
    assert sha(phys)==rootarchive['physical_sha256']
    F=np.frombuffer(phys,dtype='uint8').reshape(M,N)
    base=read(full/'native-first12.json');maskraw=decode(base['bitmask_zlib_base64']);assert sha(maskraw)==base['bitmask_sha256']
    mask=np.unpackbits(np.frombuffer(maskraw,dtype='uint8'),bitorder='little')
    signs=np.full(N,-1,dtype='int16')
    for l in (a.geometry/'known.tsv').read_bytes().splitlines():
        d,t=map(int,l.split());signs[d]=t
    vv=np.arange(N,dtype='int32');q=np.zeros((N,N),dtype='int16')
    for p3 in (1,3,9,27,81,243,729):
        dd=(vv//p3)%3;q+=(p3*((dd[:,None]+dd[None,:])%3)).astype('int16')
    inv=q[vv,vv];rep=np.minimum(vv,inv);f=a.output/'proofs.bin';summary=[];pack=bytearray();initial=None;shards=[];counts=[0,0]
    form=np.dtype([('key','<u4'),('m','<u2'),('x','<u2'),('y','<u2'),('z','<u2')]);hashes=hashlib.sha256();canonical=hashlib.sha256()
    def flush():
        nonlocal initial,pack
        if not pack:return
        file='proofs-from-%04d.json'%initial;record=dict(start_short_direction=initial,format='per root ULEB128 signed_root, count, then pairs (delta canonical key, 27*index_new_site + index_other_positive)',uncompressed_sha256=sha(pack),uncompressed_bytes=len(pack),payload_zlib_base64=encode(pack))
        archive=(json.dumps(record,separators=(',',':'))+'\n').encode();(a.output/file).write_bytes(archive);shards.append([file,sha(archive)]);pack=bytearray();initial=None
    with f.open('rb') as src:
        for expected,aug in sorted(gains.items()):
            if mask[expected]:continue
            header=src.read(8);k,n=struct.unpack('<II',header);assert k==expected;buf=src.read(12*n);assert len(buf)==12*n
            hashes.update(header);hashes.update(buf);ar=np.frombuffer(buf,dtype=form)
            keys=ar['key'];m,x,y,z=(ar[nm].astype('int32') for nm in ('m','x','y','z'))
            assert np.all(keys[1:]>keys[:-1]) and np.all(mask[keys]==0)
            assert np.all((x!=y)&(x!=z)&(y!=z)) and np.all(F[m,z]==2)
            assert np.all(F[m,x]==0) and np.all(F.flat[aug]==0) and np.all(aug[1:]>aug[:-1])
            xis=np.searchsorted(aug,N*m+x);assert np.array_equal(aug[xis],N*m+x)
            assert np.all((F[m,y]==1)|np.isin(N*m+y,aug))
            dirs=np.stack((rep[q[x,inv[y]]],rep[q[z,inv[x]]],rep[q[y,inv[z]]]))
            totals=q[x,q[y,z]].astype('int32');assert np.array_equal(keys,N*dirs.min(axis=0)+totals)
            assert np.all((signs[dirs]==-1)|(signs[dirs]==totals))
            fixed_count=int(np.count_nonzero(np.any(signs[dirs]==totals,axis=0)))
            ids=np.empty(n,dtype='int32')
            for mm in np.unique(m):
                take=(m==mm);pos=np.union1d(np.where(F[mm]==1)[0],aug[(aug//N)==mm]%N)
                assert pos.size<=27;ys=np.searchsorted(pos,y[take]);assert np.array_equal(pos[ys],y[take]);ids[take]=27*xis[take]+ys
            if initial is None:initial=k//N
            leb(k,pack);leb(n,pack);last=0
            for current,idx in zip(keys.tolist(),ids.tolist()):
                leb(current-last,pack);last=current;leb(idx,pack)
            canonical.update(header);canonical.update(keys.tobytes())
            summary.append([k,n,int(np.count_nonzero(totals==0)),fixed_count]);counts[0]+=n;counts[1]+=summary[-1][2]
            if len(pack)>=520000:flush()
        assert src.read(1)==b''
    flush();out=dict(condition='Native 7#1352 and one additional signed short direction',frozen_signed=sha(maskraw),physical_flags=sha(phys),previously_certified_new_positive_site_sets=sha(gainbytes),source_witness_bytes_sha256=hashes.hexdigest(),root_counts=summary,total_directed_conditional_companion_exclusions=counts[0],of_which_companion_short=counts[1],fixed_signed_contradictions=sum(a[-1] for a in summary),distinct_roots=len(summary),canonical_root_count_key_u32_sha256=canonical.hexdigest(),witness_shards=shards)
    (a.output/'complete.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(summary),counts,out['fixed_signed_contradictions'],len(shards),hashes.hexdigest(),canonical.hexdigest())
if __name__=='__main__':main()

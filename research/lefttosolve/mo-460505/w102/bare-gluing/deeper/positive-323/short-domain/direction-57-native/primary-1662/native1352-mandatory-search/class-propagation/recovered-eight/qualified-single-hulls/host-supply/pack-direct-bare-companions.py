"""Pack the donor-free witnesses in bare physical coordinates. Receiver needs only bare data."""
import argparse,base64,hashlib,json,struct,zlib
from pathlib import Path
import numpy as np
N=2187
def read(p):return json.loads(p.read_bytes())
def dec(s):return zlib.decompress(base64.b64decode(s))
def sha(b):return hashlib.sha256(b).hexdigest()
def leb(v,out):
    while v>=128:out.append(128+(v&127));v>>=7
    out.append(v)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('qual',type=Path);p.add_argument('bare',type=Path);a=p.parse_args()
    j=read(a.bare/'bare-positive-sites.json');P={int(k):np.array([v for v,_ in r['new_positives']],dtype='int32') for k,r in json.loads(dec(j['trace_json_zlib_base64'])).items()}
    F=np.frombuffer((a.bare/'bare.u8').read_bytes(),dtype=np.uint8).reshape(3481,N)
    sel=read(a.bare/'full-bare-projection.json');src=dec(sel['bare_witness_selector_zlib_base64']);assert sha(src)==sel['bare_witness_selector_sha256'];selector=memoryview(src)
    ofs=0;block=bytearray();initial=None;shards=[];canonical=hashlib.sha256();ordered=hashlib.sha256();partnum=0;sourcehash=hashlib.sha256()
    def flush():
        nonlocal initial,block
        if not block:return
        file='bare-from-%04d.json'%initial;obj=dict(first_short=initial,raw_sha256=sha(block),packed_zlib_base64=base64.b64encode(zlib.compress(block,9)).decode())
        b=(json.dumps(obj,separators=(',',':'))+'\n').encode();(a.bare/file).write_bytes(b);shards.append([file,sha(b)]);block=bytearray();initial=None
    typ=np.dtype([('k','<u4'),('m','<u2'),('x','<u2'),('y','<u2'),('z','<u2')])
    with (a.qual/'proofs.bin').open('rb') as fh:
        for k,n,count,ss in sel['root_counts']:
            if initial is None:initial=k//N
            head=fh.read(8);assert struct.unpack('<II',head)==(k,n)
            raw=fh.read(n*12);sourcehash.update(head);sourcehash.update(raw);ar=np.frombuffer(raw,dtype=typ);nbytes=(n+7)//8
            passed=np.unpackbits(np.frombuffer(selector[ofs:ofs+nbytes],dtype=np.uint8),bitorder='little')[:n].astype(bool);ofs+=nbytes
            v=ar[passed];assert len(v)==count;keys=v['k'];m,x,y,z=(v[name].astype('int32') for name in ('m','x','y','z'));aug=P[k];i=np.searchsorted(aug,N*m+x)
            assert np.array_equal(aug[i],N*m+x)
            j=np.empty(count,dtype='int32')
            for mark in set(m.tolist()):
                rows=(m==mark);choices=np.union1d(np.flatnonzero(F[mark]==1),aug[aug//N==mark]%N);assert len(choices)<=27
                ix=np.searchsorted(choices,y[rows]);assert np.array_equal(choices[ix],y[rows]);j[rows]=ix
            addr=27*i+j;leb(k,block);leb(count,block);prev=0
            for key,pos in zip(keys.tolist(),addr.tolist()):leb(key-prev,block);leb(pos,block);prev=key
            header=struct.pack('<II',k,count);canonical.update(header);canonical.update(keys.tobytes());ordered.update(header);ordered.update(v.tobytes())
            if len(block)>=510000:flush()
        assert not fh.read(1)
    flush();assert ofs==len(selector) and sourcehash.hexdigest()==sel['source_witness_sha256'] and canonical.hexdigest()==sel['condition_free_pair_list_sha256']
    out=dict(scope='Every completion of bare specimen 323, without a native table premise',codec='Rows encode unsigned LEB128 absolute short key, count, and (successive companion-key difference, 27*index_in_sorted_bare_gain_sites + index_in_sorted_positive_plane_points). The exterior is recovered as total minus both positives in F3^7.',signed_native_facts=109,optional_signed_cells_per_obstruction=2,positive_gain_packet_sha256=sha((a.bare/'bare-positive-sites.json').read_bytes()),bare_flags_sha256=sel.get('bare_flags_sha256',sha(F)),coordinate_witness_sha256=ordered.hexdigest(),canonical_signed_sha256=canonical.hexdigest(),distinct_unordered_pairs=sel['distinct_unordered_pair_count'],directed_cases=sel['certified_directed_pair_count'],by_short=sel['root_counts'],proof_shards=shards)
    (a.bare/'manifest.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(out['directed_cases'],len(shards),ordered.hexdigest())
if __name__=='__main__':main()

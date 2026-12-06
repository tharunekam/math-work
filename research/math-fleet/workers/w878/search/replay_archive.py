"""Decode every detailed output row from the compact W878 result archive."""
import argparse,base64,gzip,hashlib,json
from pathlib import Path
from partial_patterns import representatives

def decode(buf):
    acc=0;shift=0
    for v in buf:
        acc|=(v&127)<<shift
        if not v&128:
            yield acc;shift=0;acc=0
        else:shift+=7
    assert shift==0

def verify(directory):
    receipt=json.loads((directory/'enumeration-22-receipt.json').read_text())
    data=json.loads((directory/'enumeration-data.json').read_text())
    assert all(x['mask']==y['mask'] for x,y in zip(receipt['cases'],data['cases'],strict=True))
    for expected,raw in zip(receipt['cases'],data['cases'],strict=True):
        m=raw['mask'];packed=gzip.decompress(base64.b64decode(raw['uleb128_gzip_b64']))
        counts=iter(decode(packed));cases=hashlib.sha256();rows=hashlib.sha256()
        n=nodes=nfound=0
        for p,q in representatives(m):
            case=(str(m)+' '+''.join(format(x,'x') for x in p)+' '+''.join(format(x,'x') for x in q)).encode()
            a,b=next(counts),next(counts)
            n+=1;nodes+=a;nfound+=b
            cases.update(case+b'\n');rows.update(case+b' complete '+str(a).encode()+b' '+str(b).encode()+b'\n')
        assert next(counts,None) is None
        assert cases.hexdigest()==expected['cases_sha256'] and rows.hexdigest()==expected['rows_uncompressed_sha256']
        assert (n,nodes,nfound)==(expected['representatives'],expected['nodes'],expected['solutions'])
        sol=gzip.decompress(base64.b64decode(raw['solutions_gzip_b64']))
        assert hashlib.sha256(sol).hexdigest()==expected['solutions_sha256']
        assert len(sol.splitlines())==nfound
    print('All 22 case lists, detailed rows, counts and positive completions match their receipt digests.')

if __name__=='__main__':verify(Path(__file__).resolve().parent)

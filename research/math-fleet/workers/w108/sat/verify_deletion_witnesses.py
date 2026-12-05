"""Verify every one-clause deletion witness for a finite subset of the Erdős 107 geometric CNF."""
import argparse,base64,hashlib,json,zlib
from pathlib import Path
from finite_case import generate

def verify(file):
    manifest=json.loads(file.read_text())
    rows=list(generate())
    ids=manifest['input_ids_in_order']
    assert len(rows)==146335 and len(ids)==len(set(ids)) and all(1<=i<=len(rows) for i in ids)
    evidence=manifest['deletion_witnesses']
    payload=zlib.decompress(base64.b64decode(evidence['zlib_b64'],validate=True))
    assert len(payload)==70*len(ids)
    assert hashlib.sha256(payload).hexdigest()==evidence['uncompressed_sha256']
    # Bit j of a column says whether the sign is true in countermodel j.
    signs=[0]*560
    for i in range(len(ids)):
        model=int.from_bytes(payload[70*i:70*(i+1)],'little')
        while model:
            low=model & -model
            signs[low.bit_length()-1]|=1<<i
            model^=low
    all_models=(1<<len(ids))-1
    for i,cid in enumerate(ids):
        _,_,lits=rows[cid-1]
        satisfies=0
        for lit in lits:
            values=signs[abs(lit)-1]
            satisfies|=values if lit>0 else all_models^values
        assert all_models^satisfies == 1<<i, (cid,'incorrect deletion witness')
    print(f'Every one of the {len(ids)} clauses is falsified by its own 560-bit model, and by no other supplied model.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('manifest',type=Path);verify(p.parse_args().manifest)

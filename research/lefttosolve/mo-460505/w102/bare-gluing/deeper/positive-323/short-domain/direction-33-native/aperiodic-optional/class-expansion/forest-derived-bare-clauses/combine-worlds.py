#!/usr/bin/env python3
"""Intersect both proved primary exclusions so only consequences of D(1297)=33 survive."""
import argparse
import base64
import hashlib
import json
import zlib
from pathlib import Path

def digest(b):return hashlib.sha256(b).hexdigest()
def add(x,y):return (x%3+y%3)%3+3*add(x//3,y//3) if x or y else 0
def rep(x):return min(x,add(x,x))
def checked(before,projection,receipt):
    r=json.loads(projection.read_bytes());v=json.loads(receipt.read_bytes());prior=before.read_bytes();after=bytearray(prior)
    assert r['primary']==v['primary'] and digest(prior)==r['absolute_and_previous_sha256']
    for d,t,s,n in r['signed_representatives_with_native_witness']:
        arms=[d,rep(add(d,t)),rep(add(d,add(t,t)))];assert len(set(arms))==3 and min(arms)==d
        for a in arms:
            cell=a*2187+t;after[cell//8]|=1<<(cell%8)
    assert digest(after)==r['updated_sha256']==v['confirmed_signed_mask_sha256']
    return prior,after
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('before1660','result1660','verified1660','before1664','result1664','verified1664','output'):p.add_argument(n,type=Path)
    a=p.parse_args();b0,n0=checked(a.before1660,a.result1660,a.verified1660);b1,n1=checked(a.before1664,a.result1664,a.verified1664)
    old=bytes(x&y for x,y in zip(b0,b1));new=bytes(x&y for x,y in zip(n0,n1));extra=bytes(y^x for x,y in zip(old,new))
    assert all((x&y)==x for x,y in zip(old,new))
    result={'specimen':323,'condition':[1297,33],'exhaustive_primary_ids':[1660,1664],
      'world_partition':'4a84bc8ac3c7e4f20198cc3d1c984f2b0a20ca5c','prior_cells':sum(b.bit_count() for b in old),'prior_sha256':digest(old),
      'new_common_cells':sum(b.bit_count() for b in extra),'delta_sha256':digest(extra),'delta_zlib_base64':base64.b64encode(zlib.compress(extra,9)).decode(),
      'consequent_cells':sum(b.bit_count() for b in new),'consequent_sha256':digest(new),
      'verified_model_receipt_sha256':[digest(a.verified1660.read_bytes()),digest(a.verified1664.read_bytes())]}
    a.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in result.items() if 'base64' not in k}))
if __name__=='__main__':main()

"""Exhaust the native bank for the forced pairs in worlds 132/138; replay each direct obstruction.

Arguments: rare-worlds-132-138-third.json, pair19-24/roster.json, fixed-host-quotient.json,
native-59984-physical.json, unique-primary-1660-forbidden-cells-full.json, bare flag directory.
Put verify-first-59.py alongside this script (or one directory above it).
"""
import base64
from functools import cache
import hashlib
import itertools
import json
from pathlib import Path
import runpy
import struct
import sys
import zlib

here=Path(__file__).resolve().parent
helper=here/'verify-first-59.py'
if not helper.exists(): helper=here.parent/'verify-first-59.py'
G=runpy.run_path(str(helper))
load,add,axis,opp,rep=[G[k] for k in ('load','add','axis','opp','rep')]


def scan(db, index):
    raw=zlib.decompress(base64.b64decode(db['grouped_zlib_base64'],validate=True))
    assert hashlib.sha256(raw).hexdigest()==db['grouped_sha256']
    pos=0
    for s in range(36):
        row,ng=struct.unpack_from('<BH',raw,pos); pos+=3
        assert row==s
        for _ in range(ng):
            *axes,n=struct.unpack_from('<14H',raw,pos); pos+=28
            for _ in range(n):
                number,k,l,m,b=struct.unpack_from('<HBBBI',raw,pos);pos+=9
                if s!=index: continue
                colors=[0]+[opp[axes[q&15]] if q&16 else axes[q&15] for q in (k,l,m)]
                yield number,dict(zip(axes,(colors[b>>(2*i)&3] for i in range(13))))
    assert pos==len(raw)


@cache
def third_axes(x,y):
    return {rep[add(x,y)],axis(x,y)}


def valid(table, fixed, neg):
    for d,t in table.items():
        i=d*2187+t
        if (neg[i//8]>>(i%8))&1:return False
    for other in fixed:
        common=table.keys()&other.keys()
        if any(table[d]!=other[d] for d in common):return False
        if common and len(common)!=13 and (len(common)>1 or any(table[d]!=0 for d in common)):return False
    short={d for H in [*fixed,table] for d,t in H.items() if t==0}
    return all(not (third_axes(d,e)&short) for d,e in itertools.combinations(short,2))


def main():
    data,roster,catalog,bank,threshold=map(load,sys.argv[1:6])
    flags=bytearray(3481*2187)
    for k in (0,1150,2300,3450):
        q=load(Path(sys.argv[6])/f'bare-physical-flags-{k}.json')
        a=zlib.decompress(base64.b64decode(q['flags_zlib_base64'],validate=True))
        flags[k*2187:k*2187+len(a)]=a
    assert hashlib.sha256(flags).hexdigest()=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0'
    neg=zlib.decompress(base64.b64decode(threshold['zlib_base64'],validate=True))
    assert hashlib.sha256(neg).hexdigest()==threshold['sha256']==data['mask']['sha256']
    bare=G['bare_table'](catalog['catalogue'])
    result=[]
    for case in data['cases']:
        mark=case['mandated']; assert mark!=case['original_pending_hosted_support']
        fixed=[dict(roster['native_tables'][k]) for k in case['keys']]
        candidates={i:H for i,H in scan(bank,mark) if valid(H,fixed,neg)}
        assert sorted(candidates)==sorted(case['required_initial_ids'])
        assert candidates=={r['id']:dict(r['cells']) for r in case['candidate_tables']}
        joins=0; open_rows=[]; by={}
        records={int(r['keys'][-1].split(':')[1]):r for r in case['direct']}
        assert len(records)==len(case['direct']) and set(records)==set(candidates)
        for i in sorted(candidates):
            r=records[i]
            assert r['keys']==case['keys']+[f'{mark}:{i}']
            status,n=G['replay']({'reason':None,'proof':r['record']},
                [H.items() for H in [*fixed,candidates[i]]],bare,flags)
            joins+=n; by[status]=by.get(status,0)+1
            if status=='unclassified':open_rows.append(i)
        result.append({'world':case['world'],'native_support':mark,'complete_ids':len(candidates),'results':by,
                      'signed_joins':joins,'remaining_ids':open_rows})
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':main()

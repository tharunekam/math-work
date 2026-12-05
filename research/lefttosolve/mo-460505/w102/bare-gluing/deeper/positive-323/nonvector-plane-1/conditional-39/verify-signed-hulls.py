"""Replay trial-plane joins, translated physical fragments and period contradictions in original ternary coordinates."""
import argparse
import base64
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import sys
import zlib


def need(ok,reason):
    if not ok:raise ValueError(reason)


def read(path):return json.loads(path.read_bytes())


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('geometry','canonical','fragments','initial','physical','output'):
        p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--mask',type=Path,action='append',required=True)
    p.add_argument('--native-models',type=Path)
    
    a=p.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    import verify_wide as V
    D=V.source_table(a.canonical,323)
    plus=lru_cache(65536)(V.add);sub=lru_cache(65536)(V.sub);neg=lru_cache(2200)(V.neg);rep=lru_cache(2200)(V.rep)
    inp=read(a.initial);cert=read(a.physical)
    t=cert['t'];base=inp['required_points'];numeric_allowed=set(base+inp['eligible_points'])
    expected_out={224,707,806,1015,1022,1508,1579}
    outside=(set(range(2187))-numeric_allowed)|expected_out
    need(cert['newly_excluded_by_proved_p1_exterior']==[p for p in base+inp['eligible_points'] if p in expected_out] and len(numeric_allowed)==659,'Corrupt plane domain')
    need(cert['sample']==323 and cert['plane']==1 and cert['dir']==1334 and 0<=t<2187, 'Incorrect conditional root')
    if a.native_models is not None or 'native_id' in cert:
        need(a.native_models is not None and 'native_id' in cert,'Missing native catalogue binding')
        table=read(a.native_models)
        found=[r for g in table['groups'] if g['signed_sum']==t for r in g['rows'] if r['signed_id']==cert['native_id']]
        need(len(found)==1 and len(found[0]['signed_native_table'])==13,'Unregistered conditional native model')
        for axis,total in found[0]['signed_native_table']:
            need(rep(axis)==axis,'Noncanonical native direction')
            for sign in (axis,neg(axis)):
                need(sign not in D or D[sign]==total,'Conflicting native signed total')
                D[sign]=total
    x,y=1132,530
    need({x,y}<=set(base) and sub(x,y)==1334, 'Missing mandatory root pair')
    z=sub(t,plus(x,y));need(len({x,y,z})==3,'Degenerate assumed line')
    newdirs={rep(sub(i,j)) for i in (x,y,z) for j in (x,y,z) if i!=j}
    need(newdirs==set(cert['dirs']),'Wrong signed orbit')
    for k in newdirs:
        for d in (k,neg(k)):
            need(d not in D or D[d]==t,'Contradictory original assignment')
            D[d]=t
    fixed=set(inp['certified_nonshort'])
    for k,s in D.items():
        if s:fixed.update((rep(k),rep(s)))
    masks={}
    for path in a.mask:
        doc=read(path);b=zlib.decompress(base64.b64decode(doc['bitmask_zlib_base64']))
        h=sha256(b).hexdigest();need(h==doc['bitmask_sha256'],'Mask digest failed');masks[h]=b
    F=read(a.fragments);need(sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad','Wrong physical fragment archive')
    def nonlinear(points,why):
        x,y,z=points;kind,r,t=why
        need(r in (rep(sub(x,y)),rep(sub(x,z)),rep(sub(y,z)))and t==plus(x,plus(y,z)),'Incorrect collinearity equation')
        if kind=='prescribed':return r in D and D[r]!=t
        if kind=='nonshort':return r in fixed and t==0
        k=r*2187+t;return kind in masks and bool(masks[kind][k//8]&(1<<(k%8)))
    checked=[];outcomes=Counter();actions=Counter();witnesses=[]
    support=cert['base'];records=cert['records']
    need(support['point'] is None,'Missing unconditional root')
    expected=sorted(numeric_allowed-outside-set(support['points'])) if not support['terminal'] else []
    need([v['point'] for v in records]==expected, 'Incomplete optional sweep')
    for r in [support,*records]:
            pt=r['point'];checked.append(pt);P=list(base)+([] if pt is None else [pt]);S=set(P);periods=set();end=None
            def insert(z):
                nonlocal end
                if z not in S:
                    P.append(z);S.add(z)
                    if z in outside:end={'type':'known-outside','point':z}
                    elif len(P)==28:end={'type':'oversized'}
            for op,*args in r['actions']:
                need(end is None,'Trace continues after an obstruction');actions[op]+=1
                if op=='join':
                    i,j,z=args;need(i!=j and {i,j}<=S and sub(i,j) in D and z==sub(D[sub(i,j)],plus(i,j)) and z not in S,'Unproved join');insert(z)
                elif op=='glue':
                    idx,shift,shared,reason=args;copy=[plus(u,shift)for u in F[idx][1]]
                    need(set(shared)<=S and set(shared)<=set(copy)and len(set(shared))==len(shared) and ((len(shared)==4)or(len(shared)==3 and nonlinear(shared,reason))),'Insufficient fragment intersection')
                    for z in copy:
                        insert(z)
                        if end:break
                elif op=='period':
                    d,shared,why=args
                    need(d==rep(d)and all(z in S and sub(z,d)in S for z in shared)and len(set(shared))==len(shared) and (len(shared)==4 or len(shared)==3 and nonlinear(shared,why)),'Unproved translation period')
                    periods.add(d)
                    if d in fixed:end={'type':'nonshort-period','direction':d}
                    elif len(periods)>1:end={'type':'two-periods','direction':d}
                elif op=='translate':
                    i,d,z=args;need(i in S and rep(d)in periods and z==plus(i,d)and z not in S,'Unsupported period translation');insert(z)
                else:raise ValueError('Unknown trace action')
            terminal=r['terminal']
            if terminal and terminal['type']=='nonshort-affine-triple':
                x,y,z=terminal['points'];d=terminal['direction'];need({x,y,z}<=S and len({x,y,z})==3 and plus(x,plus(y,z))==0 and d==rep(sub(x,y))and d in fixed,'Not a nonshort affine triple');end=terminal
            need(end==terminal and P==r['points'] and r['status']==('EXCLUDED'if end else 'UNRESOLVED'),'Translated proof conclusion differs')
            outcomes[end['type']if end else 'unresolved']+=1
            if end:witnesses.append(pt)
    result={'sample':323,'plane':1,'conditional_point':39,'direction':1334,'sum':t,
            'physical_sha256':sha256(a.physical.read_bytes()).hexdigest(),'base_obstruction':support['terminal'],
            'base_points':support['points'],'optional_tested':len(records),'rejections':sum(bool(k['terminal']) for k in records),
            'remaining_optional':sum(not k['terminal'] for k in records),'actions':dict(actions),'ambient_completion_proved':False}
    a.output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')

if __name__=='__main__':main()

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
    for k in ('geometry','canonical','corpus','translated','fragments','initial','intervals','output'):
        p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--mask',type=Path,action='append',required=True)
    p.add_argument('--extra-verified-direction',type=int,action='append',default=[])
    a=p.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
    import verify_wide as V
    D=V.source_table(a.canonical,323)
    plus=lru_cache(65536)(V.add);sub=lru_cache(65536)(V.sub);neg=lru_cache(2200)(V.neg);rep=lru_cache(2200)(V.rep)
    fixed=set(read(a.corpus)['excluded_short_directions'])|set(read(a.translated)['additional_forbidden_shorts'])|{1446,123,409,1123,443,326,1058}
    need(len(fixed)==132,'Incorrect independently proved nonshort domain')
    extras=set(a.extra_verified_direction)
    need(extras <= {52,484}, 'Unrecognized additional short obstruction')
    fixed.update(extras)
    for k,s in D.items():
        if s:fixed.update((rep(k),rep(s)))
    masks={}
    for path in a.mask:
        doc=read(path);b=zlib.decompress(base64.b64decode(doc['bitmask_zlib_base64']))
        h=sha256(b).hexdigest();need(h==doc['bitmask_sha256'],'Mask digest failed');masks[h]=b
    F=read(a.fragments);need(sha256(json.dumps(F,separators=(',',':')).encode()).hexdigest()=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad','Wrong physical fragment archive')
    prior=read(a.initial);base=prior['protected_plane_points'];outside=set(prior['excluded_points'])
    whole=sorted(set(range(2187))-set(base)-outside)
    def nonlinear(points,why):
        x,y,z=points;kind,r,t=why
        need(r in (rep(sub(x,y)),rep(sub(x,z)),rep(sub(y,z)))and t==plus(x,plus(y,z)),'Incorrect collinearity equation')
        if kind=='prescribed':return r in D and D[r]!=t
        if kind=='nonshort':return r in fixed and t==0
        k=r*2187+t;return kind in masks and bool(masks[kind][k//8]&(1<<(k%8)))
    checked=[];outcomes=Counter();actions=Counter();witnesses=[]
    for path in sorted(a.intervals.glob('points-*.json')):
        doc=read(path);l,h=doc['unknown_index_range']
        need(doc['manifest']['input_outside_sha256']==sha256(a.initial.read_bytes()).hexdigest() and set(doc['manifest']['negative_masks'])==set(masks),'Input file or masks differ')
        need([r['point'] for r in doc['cases']]==whole[l:h],'Incorrect sorted point domain')
        for r in doc['cases']:
            pt=r['point'];checked.append(pt);P=list(base)+[pt];S=set(P);periods=set();end=None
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
    need(checked==whole,'Scope not exhaustive')
    result={'sample':323,'plane':1,'required_at_start':base,'precluded_at_start':len(outside),'initial_input_sha256':sha256(a.initial.read_bytes()).hexdigest(),
            'tested_point_hypotheses':len(whole),'outcomes':dict(outcomes),'proof_steps':dict(actions),'new_proven_outside_points':witnesses,'ambient_completion_proved':False}
    a.output.write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
    print(result['tested_point_hypotheses'],dict(outcomes),dict(actions),flush=True)

if __name__=='__main__':main()

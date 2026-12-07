"""Explore compatible partial native packings under the single donor 7#1426."""
import argparse
from collections import defaultdict, Counter
from itertools import combinations
from pathlib import Path
import json
import random
import runpy
import time

N=2187

def calc_tables():
    neg=[0]*N
    for i in range(1,N):
        neg[i]=(3-i%3)%3+3*neg[i//3]
    def add(a,b,k=1):
        t=0
        for p in range(7):
            a,x=divmod(a,3);b,y=divmod(b,3)
            t+=(x+k*y)%3*3**p
        return t
    def rep(x):return min(x,neg[x])
    def sec(a,b):return rep(add(a,b)),rep(add(a,b,-1))
    return sec

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--nodes',type=int,default=1600)
    parser.add_argument('--random',type=int,default=1)
    parser.add_argument('--seconds',type=int,default=160)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    previous=Path('../native1426-current')
    utils=runpy.run_path(str(previous/'check-conditional.py'))
    cache=previous/'inputs'
    get=lambda n:json.loads((cache/(n+'.json')).read_bytes())
    files=json.loads(Path('conditional-20526.json').read_bytes())
    ids=sorted((s,n) for s,part in enumerate(files['eligible_ids']) for n in part)
    assert len(ids)==20526
    scalar=utils['read_bank'](get('bank'),set(ids));sec=calc_tables()
    short=[set(x//N for x in scalar[t] if x%N==0) for t in ids]
    axes=[set(d for k in scalar[t] if k%N for d in utils['arms'](*divmod(k,N))) for t in ids]
    model=[tuple(sorted(scalar[t])) for t in ids]
    fixed=[d for d,t in get('start')['signed'] if not t]
    family=defaultdict(int);shorts=defaultdict(int);longs=defaultdict(int)
    sec_of=defaultdict(int);same=defaultdict(int);domain=[0]*36;cap=[]
    for i,(mark,n) in enumerate(ids):
        bit=1<<i;domain[mark]|=bit;same[model[i]]|=bit
        for k in model[i]:family[k]|=bit
        for d in short[i]:shorts[d]|=bit
        for d in axes[i]:longs[d]|=bit
        q={e for a,b in combinations(short[i],2) for e in sec(a,b)}
        assert not q&short[i];cap.append(q)
        for e in q:sec_of[e]|=bit
    forbidden=defaultdict(int);binary=0
    def ingest(row):
        nonlocal binary
        if len(row)!=2:return
        a,b=row
        if a in family and b in family:
            forbidden[a]|=family[b];forbidden[b]|=family[a];binary+=1
    for tag in ['old','triangles','p0','p1','p2','p3']:
        for row in utils['decode_rows'](tag,get(tag)):ingest(row)
    for f in ('peer-pairs2424.json','peer-pairs5035.json'):
        for row in json.loads((previous/f).read_bytes())['pairs']:ingest(row)
    for row in json.loads(Path('recent-9873.json').read_bytes()):ingest(row)
    # Each finitary signed fact in the root is present everywhere.
    root=ids.index((7,1426));rootkeys=model[root]
    allowed=(1<<len(ids))-1;neighbors=[];intrinsic=[]
    cross={}
    for d in list(shorts):
        b=0
        for a in fixed:
            if a!=d:
                for e in sec(a,d):b|=shorts.get(e,0)
        cross[d]=b
    events0=json.loads(Path('sparse-288.json').read_bytes())+[[1273,21,x]for x in json.loads(Path('frozen-1273-request.json').read_bytes())['original_native21_ids']]
    at={v:i for i,v in enumerate(ids)}
    needed={root}|{at[m,x]for r,m,t in events0 for m,x in [(19,r),(m,t)] if (m,x) in at}
    neighbors={}
    for i in sorted(needed):
        bad=0
        for d in axes[i]:bad|=longs[d]|shorts[d]
        for d in short[i]:bad|=longs[d]
        bad &= ~same[model[i]]
        for d in cap[i]:bad|=shorts[d]
        for d in short[i]:bad|=sec_of[d]|cross[d]
        for k in (*model[i],*rootkeys):bad|=forbidden[k]
        if bad&(1<<i):intrinsic.append(i)
        neighbors[i]=allowed^bad
    valid=allowed
    for i in intrinsic:valid^=1<<i
    valid &= neighbors[root]
    import base64,zlib,hashlib,struct
    read=lambda name:json.loads(Path(name).read_bytes())
    exact=read('/tmp/w102-jointaudit-1426-exact/export.json')
    index={p:i for i,p in enumerate(ids)}
    for m,i,_ in exact['removed']:valid &= ~(1<<index[m,i])
    assert len(ids)-len(exact['removed'])==20517
    events=read('sparse-288.json')+[[1273,21,x]for x in read('frozen-1273-request.json')['original_native21_ids']]
    assert len(events)==326 and len({e[0]for e in events})==46
    worlds=[]; empties=[]
    for r,m,t in events:
        if (19,r) not in index or (m,t) not in index:
            empties.append([r,m,t,'not_in_upper_roster']);continue
        i,j=index[19,r],index[m,t];ri,rj=1<<i,1<<j
        if not(valid&ri and valid&rj and neighbors[i]&rj):
            empties.append([r,m,t,'two_table_conflict']);continue
        S=short[i]|short[j]|set(fixed)
        secants={y for a,b in combinations(S,2)for y in sec(a,b)}
        if S&secants:
            empties.append([r,m,t,'three_collinear_shorts']);continue
        live=valid & neighbors[i] & neighbors[j]
        live &= (~domain[m]|rj)&(~domain[19]|ri)
        for a in secants:live &= ~shorts[a]
        for a in S:live &= ~sec_of[a]
        dlist=[g&live for g in domain]
        if not all(dlist):
            empties.append([r,m,t,'empty_mark',dlist.index(0)]);continue
        # Scan first the marks with the fewest available signed tables.
        bysize=sorted(range(36),key=lambda z:dlist[z].bit_count())
        worlds.append(([r,m,t],[(z,dlist[z])for z in bysize]))
    print('annotated secondary worlds',len(worlds),'conflicts',len(empties),flush=True)
    # Candidate family h can be present in a particular native if their projective
    # supports are disjoint, or it is one of the native's signed families itself.
    allaxes={a:shorts[a]|longs[a]for a in range(N)}
    code=read('/tmp/w102-jointaudit-1426-exact/carrier-deficits.json')
    cube=zlib.decompress(base64.b64decode(code['bitmask_zlib_base64']))
    assert hashlib.sha256(cube).hexdigest()==code['bitmask_sha256']
    signed=dict(get('start')['signed']);neg=[0]*N
    for i in range(1,N):neg[i]=(3-i%3)%3+3*neg[i//3]
    small=[[sum((((a//(3**j))%3+(b//(3**j))%3)%3)*3**j for j in range(4))for b in range(81)] for a in range(81)]
    add=lambda a,b:small[a%81][b%81]+81*small[a//81][b//81]
    rep=lambda a:min(a,neg[a]);holes={rep(t) for t in signed.values() if t}
    newly=[];proofs=[];tested=0
    ranges=Counter();first=Counter();short=0
    for a in range(1,N):
        if a!=rep(a) or a in signed:continue
        for t in range(1,N):
            k=N*a+t
            if (cube[k//8]>>(k%8))&1:continue
            h=rep(t)
            if h in holes or signed.get(h)==0:continue
            b=rep(add(a,t));c=rep(add(a,neg[t]))
            if a>=min(b,c) or b==c or b in signed or c in signed:continue
            tested+=1
            bad=((allaxes[a]|allaxes[b]|allaxes[c]|allaxes[h])&~family.get(k,0))|forbidden.get(k,0)
            if not bad:continue
            allow=allowed^bad; proof=[]
            for original,dlist in worlds:
                blocker=next((m for m,pool in dlist if not pool&allow),None)
                if blocker is None:break
                proof.append(blocker)
            else:
                newly.append(k);proofs.append(bytes(proof))
            if tested%50000==0:print('tested',tested,'new',len(newly),flush=True)
    flat=b''.join(proofs)
    state=dict(source_cube=code['bitmask_sha256'],native_root=1426,
       domain='All 326 certified third-native alternatives for the 46 remaining original mark-19 IDs.',
       old_native_count=len(ids),direct_native_count=exact['eligible'],worlds=[root for root,_ in worlds],
       empty_worlds=empties,stage_sizes=[sum(p.bit_count() for m,p in groups)for _,groups in worlds],
       candidate_signed_longs=tested,newly_rejected_signed_longs=newly,reason_width=len(worlds),reason_u8_zlib=base64.b64encode(zlib.compress(flat,9)).decode(),reason_sha256=hashlib.sha256(flat).hexdigest(),
       root_domain_assumption='A full selection must use the fixed #1426 and one listed mark19/additional mark combination, followed by at least one compatible candidate on every other compulsory mark.')
    args.output.write_text(json.dumps(state,separators=(',',':'))+'\n');print('final',tested,len(newly),len(worlds),len(empties),flush=True)
if __name__=='__main__':main()

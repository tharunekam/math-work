"""Recheck the 31 signed native hosts against the marked-plane point equations."""
from pathlib import Path
import base64
import hashlib
import json
import zlib

def add(a,b):
    return (a+b)%3+3*add(a//3,b//3) if a or b else 0

def neg(x):
    return add(x,x)

def rep(x):
    return min(x,neg(x))

def read(path):
    return json.loads(path.read_bytes())

def main():
    here=Path(__file__).resolve().parent
    cond=here.parent
    study=cond.parent.parent
    source=read(cond/'signed-input-39.json')
    previous=read(cond/'partial-signed-39.json')
    models=read(study/'template-bank/joint-independent/global-cap/native-1334-seven.json')
    doc=read(here/'conditional-table-roots.json')
    arrows=read(cond/'conditional-39-implications.json')
    required=set(source['required_points'])
    allowed=required|set(source['eligible_points'])
    assert len(required)==17 and 39 in required and len(allowed)==659
    root=read(study/'global-vector-hosts/all-hosts-forbidden-sums.json')
    delta=zlib.decompress(base64.b64decode(root['bitmask_zlib_base64'],validate=True))
    assert hashlib.sha256(delta).hexdigest()==root['bitmask_sha256']
    def forbidden(d,s):
        k=2187*d+s
        return bool(delta[k//8]&(1<<(k%8)))
    assert set(previous['open_signed_roots'])=={27,28,62,140,755,981,983,1233,1528,1816}
    assert all(forbidden(1334,t) for t in [27,28,981])
    assert {x['signed_sum']for x in models['groups']}==set(previous['open_signed_roots'])-{27,28,981}
    D0={1:0}
    rec=source['catalogue']
    def point(i,h):
        coords=rec['rows'][i]+[(rec['phases'][i]+h)%3];v=0
        for t in coords:v=3*v+t
        return v
    for i,j,k in rec['specification']:
        p=[point(i,0),point(j,0),point(k,1)];s=add(p[0],add(p[1],p[2]))
        for a in p:
            for b in p:
                if a!=b: assert D0.setdefault(rep(add(a,neg(b))),s)==s
    rows={row['id']:row for row in doc['outcomes']}
    assert len(D0)==109 and len(rows)==31
    completed={};validRoots={};physical=0
    for g in models['groups']:
        t=g['signed_sum'];completed[t]=[]
        for model in g['rows']:
            i=model['signed_id'];row=rows[i];assert row['t']==t
            D=D0.copy()
            for d,s in model['signed_native_table']:assert D.setdefault(d,s)==s
            points=required.copy()
            for op in row['root']['ops']:
                if op[0]=='join':
                    _,a,b,z=op;assert a!=b and a in points and b in points and z not in points
                    assert D[rep(add(a,neg(b)))]==add(a,add(b,z));physical+=1
                elif op[0]=='prior':
                    _,a,z=op;assert a in points and z in arrows[str(a)] and z not in points
                else: raise AssertionError(op)
                points.add(z)
            assert points==set(row['root']['points']);validRoots[i]=points
            terminal=row['root']['end']
            if terminal:
                tag,z=terminal;assert tag=='outside' and z in points and z not in allowed
                completed[t].append(i)
    archive=read(study/'short-domain/nonvector-fragments.json')
    raw=zlib.decompress(base64.b64decode(archive['data']))
    assert hashlib.sha256(raw).hexdigest()=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad'
    F=json.loads(raw); proof=read(here/'signed-983-fragment.json')
    shared=proof['common_points'];d,s=proof['forbidden_signed_cell'];h=proof['shift']
    assert [d,s]==[1430,1956] and add(shared[0],add(shared[1],shared[2]))==s
    assert d in {rep(add(x,neg(y))) for x in shared for y in shared if x!=y}
    # This compact earlier signed mask records the same negative in one of its certified additions.
    mask_files=['nonvector','bose','pencil','symmetric','implication','conditional']
    masks=[read(study/'short-domain'/(n+'-forbidden-sums.json')) for n in mask_files]
    for n in ['signed-singleton-union','post-p1-class-orbits','post-p1-affine-orbits','general-pair-forbidden-sums']:
        masks.append(read(study/'short-domain'/(n+'.json')))
    k=2187*d+s
    assert any(zlib.decompress(base64.b64decode(m['bitmask_zlib_base64']))[k//8]&(1<<(k%8)) for m in masks)
    translate={add(x,h) for x in F[proof['fragment']][1]}
    assert set(shared)<=translate and proof['outside'] in translate and proof['outside'] not in allowed
    for i in proof['native_ids']:
        assert rows[i]['t']==983 and set(shared)<=validRoots[i];completed[983].append(i)
    eliminated={t for t,ids in completed.items() if len(ids)==len(next(g['rows']for g in models['groups']if g['signed_sum']==t))}
    assert eliminated=={755,983,1816}
    print(json.dumps({'native_models':len(rows),'replayed_pair_joins':physical,'global_excluded':[27,28,981],
      'conditional_excluded':sorted(eliminated),'remaining_sums':[62,140,1233,1528],'remaining_native_models':sum(len(g['rows'])-len(completed[g['signed_sum']])for g in models['groups'])}))

if __name__=='__main__':
    main()

"""Extract strict original-only positive LRAT witnesses for every measured marginal projection."""
import collections
import hashlib
import json
import sys
from pathlib import Path

def sha(data): return hashlib.sha256(data).hexdigest()
def positive(db,row,hints):
    a=set(-x for x in row)
    for i,h in enumerate(hints):
        c=db[h-1]
        if any(x in a for x in c):raise ValueError(("satisfied",h))
        u=[x for x in c if -x not in a]
        if len(u)==1:a.add(u[0])
        elif not u and i==len(hints)-1:return
        else:raise ValueError(("nonunit",h))
    raise ValueError("missing terminal conflict")
def extractor(db):
    occ=collections.defaultdict(list)
    units=[]
    for i,c in enumerate(db,1):
        for x in c:occ[x].append(i)
        if len(c)==1:units.append(i)
    lengths=bytearray(map(len,db))
    def reduce(guard):
        a={}
        trail=[]
        left=lengths.copy()
        def put(x,r):
            if x in a:return
            if -x in a:raise ValueError(("inconsistent trail",x))
            a[x]=r
            trail.append(x)
        for x in guard:put(x,0)
        fail=None
        for h in units:
            x=db[h-1][0]
            if -x in a:fail=h;break
            put(x,h)
        for x in trail:
            if fail:break
            for h in occ[-x]:
                left[h-1]-=1
                if left[h-1]>1:continue
                r=db[h-1]
                if any(v in a for v in r):continue
                u=[v for v in r if -v not in a]
                if not u:fail=h;break
                if len(u)!=1:raise ValueError(h)
                put(u[0],h)
        if not fail:raise ValueError(("missed expected conflict",guard))
        needed={-x for x in db[fail-1]}
        hints=[]
        core=set()
        for x in reversed(trail):
            if x not in needed:continue
            h=a[x]
            if not h:core.add(x);continue
            hints.append(h)
            needed.update(-y for y in db[h-1] if y!=x)
        result=[-x for x in guard if x in core]
        hints=list(reversed(hints))+[fail]
        positive(db,result,hints)
        return result,hints
    return reduce
def main():
    root,geo,profile,out=map(Path,sys.argv[1:])
    source=(root/'original.cnf').read_bytes()
    D=[list(map(int,l.split()[:-1])) for l in source.splitlines()[1:]]
    rows=(geo/'affine-9000.cnf').read_bytes()
    lrat=(geo/'affine-9000.lrat').read_bytes()
    assert sha(source)=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    assert sha(rows)=="bc951f4fac51a897df1506b2d2d30477d2cbe021be253c0ba99ccde640c43722"
    assert sha(lrat)=="d79fd6f31e2708f1041215928c0d335ee6a998392ba507a5aca5d3a52f903c89"
    extra=[list(map(int,l.split()[:-1])) for l in rows.splitlines()]
    proofs={}
    for n,line in enumerate(lrat.splitlines(),len(D)+1):
        p=list(map(int,line.split()));sep=p.index(0)
        c,hs=p[1:sep],p[sep+1:-1]
        assert p[0]==n and p[-1]==0 and c==extra[n-len(D)-1] and max(hs)<=len(D)
        positive(D,c,hs);proofs[n]=(c,hs)
    aug=D+extra
    get=extractor(aug)
    report=json.loads((profile/'summary.json').read_text())
    allrow=[('historical',report['root_inputs'])]+[(str(c['canonical_id']),c) for c in report['cases']]
    derivations=[]
    needed=set()
    for case,part in allrow:
        g=[list(map(int,l.split()[:-1])) for l in (profile/(case+'.guards')).read_text().splitlines()]
        for line in part['changes']:
            pieces=line.split();idx=int(pieces[0]);claim=int(pieces[2]) if len(pieces)==3 else None
            signed=g[idx]+([] if claim is None else [-claim])
            row,hs=get(signed)
            if claim is not None:assert claim in row
            needed.update(h for h in hs if h>len(D))
            derivations.append(dict(case=case,index=idx,guard=g[idx],forces=claim,row=row,hints=hs))
    mapping={h:len(D)+i+1 for i,h in enumerate(sorted(needed))}
    db2=D.copy()
    checked=[]
    for h in sorted(needed):
        c,hs=proofs[h];positive(db2,c,hs);checked.append((c,hs));db2.append(c)
    for r in derivations:
        hs=[mapping.get(h,h) for h in r.pop('hints')]
        positive(db2,r['row'],hs)
        r['compact_source_id']=len(db2)+1
        checked.append((r['row'],hs));db2.append(r['row'])
    out.mkdir(exist_ok=True,parents=True)
    tape=''.join(f"{len(D)+i} {' '.join(map(str,c))} 0 {' '.join(map(str,hs))} 0\n" for i,(c,hs) in enumerate(checked,1)).encode()
    (out/'actual-projections.lrat').write_bytes(tape)
    receipt=dict(original_sha256=sha(source),geometry_cnf_sha256=sha(rows),original_geometry_proof_sha256=sha(lrat),
                 projections=len(derivations),used_affine_rows=sorted(needed),base_hint_counts=sum(len(proofs[h][1]) for h in needed),
                 projection_hints=sum(len(hs) for _,hs in checked[len(needed):]),proof_sha256=sha(tape),proof_bytes=len(tape),
                 rows=derivations,ordinary_lean=False,whole_H4_proved=False)
    (out/'actual-projections.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('TRUE_ORIGINAL_SOURCE',len(derivations),sorted(needed),receipt['projection_hints'],sha(tape),len(tape))
if __name__=='__main__':main()

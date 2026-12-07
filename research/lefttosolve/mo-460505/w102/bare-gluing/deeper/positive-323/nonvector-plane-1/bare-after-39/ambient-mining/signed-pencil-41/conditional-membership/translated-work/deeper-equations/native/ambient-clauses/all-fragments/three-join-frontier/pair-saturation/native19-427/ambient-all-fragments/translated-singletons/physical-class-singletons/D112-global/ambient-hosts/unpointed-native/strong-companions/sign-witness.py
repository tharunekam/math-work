"""Find explicit translation-invariant Steiner planes above a selected geometric packing."""
from itertools import combinations,product
from pathlib import Path
import argparse,base64,hashlib,json,zlib
from verify import op,rep,pilot

def local_templates(plane,zeros,blocked,fixed):
    H=frozenset(plane['axes']);short=frozenset(plane['marked']);long=H-short
    def allowed(a,t):
        i=2187*a+t
        return fixed.get(a,t)==t and not(blocked[i>>3]&(1<<(i%8)))
    assert all(allowed(a,0) for a in short)
    lines={frozenset([a,b,rep(op(a,b,1)),rep(op(a,b,-1))]) for a,b in combinations(H,2)}
    assert len(lines)==13
    triples=[]
    for L in lines:
        for h in L:
            A=L-{h}
            if A<=long:
                for v in (h,op(0,h,-1)):
                    k=min(A)*2187+v
                    if k not in zeros and all(allowed(a,v) for a in A):triples.append((L,A,v))
    out=[]
    for T in combinations(triples,3):
        if len(set.union(set(T[0][1]),set(T[1][1]),set(T[2][1])))!=9:continue
        if any(not any(L!=K and A&K for L,A,v in T) for K in lines):continue
        D={a:0 for a in short}
        for L,A,v in T:
            for x in A:D[x]=v
        out.append(tuple(sorted(D.items())))
    return sorted(set(out))

def check_joins(p,table):
    D=dict(table);H={0,*p['axes'],*(op(0,x,-1) for x in p['axes'])};P=sorted(H);assert len(P)==27
    ordered={(x,y):op(D[rep(op(x,y,-1))],op(x,y,1),-1) for x in H for y in H if x!=y}
    assert all(z in H and z not in (x,y) and ordered[y,x]==z and ordered[x,z]==y for (x,y),z in ordered.items())
    # It suffices to verify the translate of each nonline triangle at the origin.
    triangles=0
    for x,y in combinations(sorted(H-{0}),2):
        if ordered[0,x]==y:continue
        reached={0,x,y}
        while True:
            old=len(reached);reached|={ordered[a,b] for a,b in combinations(reached,2)}
            if len(reached)==old:break
        assert reached==H
        triangles+=1
    assert triangles==312
    return triangles

def load_extra(roots,archive):
    j=json.loads(archive.read_bytes());raw=zlib.decompress(base64.b64decode(j['uleb_zlib_base64']))
    assert hashlib.sha256(raw).hexdigest()==j['uleb_sha256']=='f76ae6892e2ed3cff141982c32f8e6b751601ce7a30aa798ca3feda880770e1e'
    def ints():
        v=k=0
        for b in raw:
            v|=(b&127)<<k
            if b<128:yield v;v=k=0
            else:k+=7
        assert k==0
    it=iter(ints());bad=set();n=0
    for root in it:
        ct=next(it);k=0
        for i in range(ct):
            k+=next(it)
            if root in roots:bad.add(k)
            if k in roots:bad.add(root)
        n+=ct
    assert n==j['directed_pairs'] and bad.isdisjoint(roots)
    return bad

def main():
    p=argparse.ArgumentParser()
    p.add_argument('witness',type=Path);p.add_argument('out',type=Path);p.add_argument('--all-companions',type=Path)
    a=p.parse_args();W=json.loads(a.witness.read_bytes())
    j=json.loads((pilot/'D112-signed-bare665610.json').read_bytes())
    mask=zlib.decompress(base64.b64decode(j['bitmask_zlib_base64']))
    assert hashlib.sha256(mask).hexdigest()==j['raw_sha256']=='20b9b2cb7cb42081f3668378b39449a11e99bc17035a59e46825241b60a34688'
    assert sum(v.bit_count() for v in mask)==908233
    known={int(x):int(y) for x,y in (s.split() for s in (pilot/'D112-signed.txt').read_text().splitlines())}
    roots={2187*d for d in W['physical_short_axes']}
    bad=load_extra(roots,a.all_companions) if a.all_companions else set()
    choices=[];D={};missing=[]
    for plane in W['selected_planes']:
        opts=local_templates(plane,bad,mask,known)
        if not opts:
            missing.append([plane['host'],plane['quad']]);continue
        tab=opts[0];check_joins(plane,tab)
        for d,t in tab:
            assert d not in D or D[d]==t
            assert d not in known or known[d]==t
            D[d]=t
        choices.append({'h':plane['host'],'q':plane['quad'],'num_local_tables':len(opts),'D':tab})
    # The separately fixed native signed facts may involve axes outside the chosen planes.
    forced={min(d,rep(op(d,t,1)),rep(op(d,t,-1)))*2187+t for d,t in known.items()}
    assert not forced&bad
    r={'sample':323,'assumption':'D112=1637','groups':W['covered_groups'],'input_geometric_witness_sha256':hashlib.sha256(a.witness.read_bytes()).hexdigest(),
       'full_signed_mask_sha256':j['raw_sha256'],'extra_bare_companion_check':bool(a.all_companions),
       'companion_keys_forbidden_by_actual_shorts':len(bad),'all_hosts_signed_simultaneously':not missing,'failed_hosts':missing,
       'distinct_signed_axes':len(D),'line_join_pairs_checked':len(choices)*351,'normalized_noncollinear_triangles_checked':len(choices)*312,'local_signed_tables':choices}
    a.out.write_text(json.dumps(r,indent=2)+'\n')
    print(W['covered_groups'],len(choices),len(missing),len(D),len(bad),missing)
if __name__=='__main__':main()

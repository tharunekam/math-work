"""Independent integer readback of the compact all-index Vega block count reduction.

The proof of coverage/degree is in Degree-compact-geometry.md. This fixture
checks its exact pair maps on full uncompressed source matrices.
"""
from itertools import product
import json
import numpy as np
from vega_signed_inverse import vega_dual, boundary_rays
from verify_degree_threshold import original_rows


def snapshot(i, mu, nu):
    live, mass, D, pairs = vega_dual(i, mu, nu)
    sparse = [[(live[j], count) for j, count in enumerate(b) if count]
              for b in boundary_rays(D, pairs)]
    local = {v:k for k,v in enumerate(live)}
    raw = np.array([[sum(row[local[v]]*a for v,a in b) for row in D]
                    for b in sparse], dtype=np.int64)
    core = 3*i-1
    row = original_rows(i)
    adj = np.array([[row[v] >> w & 1 for w in live] for v in live], dtype=np.int64)
    labels = [v//i if v<core else 3+(v-core) for v in live]
    groups = [np.flatnonzero(np.array(labels)==g) for g in sorted(set(labels))]

    def label(v):
        if v>=core:
            return (3,v-core)
        g,r=divmod(v,i)
        return (g,r if r<=7 else r-i)

    ordinary = {(v//i,v%i):k for k,b in enumerate(sparse)
                if len(b)==1 for v,a in b if a==1 and v<core and 1<=v%i<=i-3}
    exceptional = sorted(set(range(len(raw))) - set(ordinary.values()))
    ordinary_site = {k:(g,r) for (g,r),k in ordinary.items()}
    assert len(ordinary)==3*(i-3)
    compact = sorted((tuple((label(v),a) for v,a in b),k) for k,b in enumerate(sparse)
                     if all(v>=core or v%i<=7 or v%i>=i-5 for v,_ in b))
    keep = [k for key,k in compact]

    for k,(b,r) in ordinary_site.items():
        loc = [r,r,r-1] if b==0 else [r,r,r] if b==1 else [r+1,r,r]
        expected = {g*i+t for g,t in enumerate(loc)} | set(range(core,core+6))
        assert all(int(raw[k,j]) == int(v in expected) for j,v in enumerate(live))

    for k in exceptional:
        for g in range(3):
            bulk=raw[k,local[g*i+5]]
            assert bulk in (0,1)
            for r in range(i-(g==2)):
                v=g*i+r
                value=raw[k,local[v]] if v in local else 0
                if r not in (0,1,i-3,i-2,i-1):
                    assert value==bulk

    pairs_original=[];pairs_mapped=[];sparse_in=[];sparse_lo=[];sparse_hi=[];lam=[]
    for (a,r),ka in ordinary.items():
        for (b,s),kb in ordinary.items():
            pairs_original.append((ka,kb))
            t=max(-3,min(3,s-r))
            pairs_mapped.append((ordinary[a,4],ordinary[b,4+t]))
        if 3 <= r <= i-5:
            for ke in exceptional:
                sparse_in.append((ka,ke))
                sparse_lo.append((ordinary[a,3],ke))
                sparse_hi.append((ordinary[a,i-5],ke))
                lam.append(r-3)
    def ij(values): return tuple(np.array(values,dtype=int).T)
    pair0,pair1 = ij(pairs_original),ij(pairs_mapped)
    mixed, left, right = ij(sparse_in),ij(sparse_lo),ij(sparse_hi)
    den = i-8
    lam = np.array(lam,dtype=np.int64)
    tables=[]
    for a in groups:
        for b in groups:
            p=(raw[:,a] @ adj[np.ix_(a,b)]) @ raw[:,b].T
            assert np.array_equal(p[pair0],p[pair1])
            assert np.array_equal(den*p[mixed],(den-lam)*p[left]+lam*p[right])
            tables.append(p[np.ix_(keep,keep)])
    totals = np.stack([raw[:,a].sum(axis=1)[keep] for a in groups])
    counters = {"index":i,"variant":[mu,nu],"all_rays":len(sparse),"retained":len(keep),
          "ordered_sparse_comparison_checks":len(pairs_original)*len(groups)**2,
          "ordered_sparse_dense_interpolation_checks":len(sparse_in)*len(groups)**2}
    return [k for k,_ in compact],np.stack(tables),totals,counters


def main():
    receipts=[]
    for mu,nu in product(range(2),repeat=2):
        samples=[]
        for n in (20,21,22,27,39,51):
            keys,p,t,receipt=snapshot(n,mu,nu)
            if len(samples)<3:
                samples.append((keys,p,t))
            else:
                assert keys==samples[0][0]==samples[1][0]==samples[2][0]
                (_,p0,t0),(_,p1,t1),(_,p2,t2)=samples
                h=n-20
                assert np.array_equal(2*p,2*p0+2*h*(p1-p0)+h*(h-1)*(p2-2*p1+p0))
                assert np.array_equal(t,t0+h*(t1-t0))
                receipt["quadratic_group_controls"]=int(p.size)
                receipt["affine_group_masses"]=int(t.size)
            receipts.append(receipt)
    print(json.dumps({"indexed_cases":receipts,"totals":{key:sum(r.get(key,0) for r in receipts)
        for key in ("ordered_sparse_comparison_checks","ordered_sparse_dense_interpolation_checks",
                    "quadratic_group_controls","affine_group_masses")}},indent=2))

if __name__=='__main__':
    main()

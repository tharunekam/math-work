"""Replay the single-triple theorem from six physical edges and all Boolean subsets."""
from collections import Counter,defaultdict
from hashlib import sha256
from importlib.util import module_from_spec,spec_from_file_location
from itertools import combinations,product
from pathlib import Path
import json
import subprocess
import sys
import tempfile
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form


HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
author=ROOT/'four-no-pure-single-rainbow'
earlier=ROOT/'four-pure-independent-review'
sys.dont_write_bytecode=True
spec=spec_from_file_location('previous_pure_review',earlier/'verify.py')
pure=module_from_spec(spec);spec.loader.exec_module(pure)
E,F,norm,det,bit_ids,parity=pure.E,pure.F,pure.orient,pure.det,pure.bits,pure.parity
values=tuple(range(-4,5))
pivots=((1,2,0,0),(0,1,1,1))


def proj(v):
    a,i,j,k=v
    return (i-k-2*a,j-k)


def make_face(q):
    bins=defaultdict(list)
    for i,x in enumerate(q):
        if x: bins[abs(x)].append((i,pure.sign(x)))
    l=sum(map(len,bins.values()))
    if l==1 or (l==2 and len(bins)>1): return
    group=[];ordinary=None
    if l==3:
        for g in bins.values():
            if len({s for _,s in g})>1:return
            if len(g)>1:group=[k for k,s in g]
    if l==2:
        (i,x),(j,y)=next(iter(bins.values()));ordinary=(i,j,x==y)
    return tuple(sum(s for k,s in bins[i]) for i in range(1,5)),group,ordinary


def physical_catalog():
    lookup={q:f for q in product(values,repeat=3) if (f:=make_face(q)) is not None}
    full=sorted({norm(v)[0] for v,_,_ in lookup.values() if any(v)})
    original=[v for v in full if not (v[0] and sum(bool(x) for x in v)==3)]
    projected=sorted({norm(proj(v))[0] for v in original if any(proj(v))})
    types=(full,original,projected)
    keys=[{v:i+1 for i,v in enumerate(t)} for t in types]
    def ids(v):
        w,s=norm(v)
        if not any(v):return (0,0,0)
        z,t=norm(proj(v))
        return keys[0][w]*s,keys[1].get(w,0)*s,keys[2].get(z,0)*t
    data={q:(ids(v),g,o,not any(v) or norm(v)[0] in keys[1]) for q,(v,g,o) in lookup.items()}
    close={(u,v):{w for w in values if (u,w,-v) in data} for u,v in product(values,repeat=2)}
    relations=[defaultdict(set) for _ in types]
    physical=defaultdict(list)
    counts=Counter()
    for ab,ac in product(values,repeat=2):
        for bc in close[ab,ac]:
            for ad in values:
                for bd in close[ab,ad]:
                    for cd in close[ac,ad]&close[bc,bd]:
                        edge=(ab,ac,ad,bc,bd,cd)
                        fs=[data[edge[u],edge[v],-edge[w]] for u,v,w in F]
                        counts['faces']+=1
                        groups=[{j} for j in range(6)]
                        ordinary=[]
                        for fid,(_,g,o,_) in zip(F,fs):
                            if g:
                                union=set.union(*(groups[fid[z]] for z in g))
                                for j in union: groups[j]=union
                            if o: ordinary.append((fid[o[0]],fid[o[1]],o[2]))
                        bridge=defaultdict(list)
                        for i,j,unsat in ordinary:
                            a,b=sorted((min(groups[i]),min(groups[j])))
                            if a==b and unsat:break
                            bridge[a,b].append(unsat)
                        else:
                            if any(len(q)>1 and any(q) for q in bridge.values()):continue
                            counts['blocks']+=1
                            restricted=all(f[-1] for f in fs)
                            if restricted:counts['single_triple_assignments']+=1
                            for it in range(3 if restricted else 1):
                                cs=[f[0][it] for f in fs]
                                raw=Counter()
                                for j,t in enumerate(cs):
                                    if t:raw[abs(t)-1]+=(-1)**j*pure.sign(t)
                                if not any(raw.values()):continue
                                if it==0:counts['full_nonzero']+=1
                                r=norm(tuple(raw[i] for i in range(len(types[it]))))[0]
                                m=sum(1<<i for i in raw)
                                relations[it][r].add(m)
                                if it==1:physical[r,m].append((edge,cs))
    return types,relations,physical,counts


def bool_search(dim,types,rs,starts,exe):
    units=[sum(1<<i for i in c) for c in combinations(range(len(types)),dim) if abs(det(tuple(types[i] for i in c)))==1]
    if dim==2:
        largest=max(abs(det(tuple(c))) for c in combinations(types,2))
        primes=[p for p in range(2,largest+1) if all(p%q for q in range(2,p))]
        lines={sum(1<<i for i,(x,y) in enumerate(types) if (u*x+v*y)%p==0)
               for p in primes for u,v in [(0,1)]+[(1,s) for s in range(p)]}
    else:
        lines={sum(1<<i for i,v in enumerate(types) if sum(a*b for a,b in zip(v,normal))%2==0)
               for normal in product((0,1),repeat=4) if any(normal)}
    rec={(f,parity(r)) for r,masks in rs.items() for f in masks}
    lines=sorted(lines);records=sorted(rec)
    inp=[f'{len(types)} {dim} {len(units)} {len(lines)} {len(records)} {len(starts)}',
         ' '.join(map(str,units)),' '.join(map(str,lines))]
    inp += [f'{m} {r}' for m,r in records] + [f'{a} {b}' for a,b in starts]
    output=subprocess.run([str(exe)],input='\n'.join(inp)+'\n',text=True,capture_output=True,check=True).stdout
    survivors=set();stats=[]
    for (fixed,domain),row in zip(starts,output.splitlines(),strict=True):
        u,l,n,*good=map(int,row.split());assert len(good)==n
        survivors.update(good);stats.append([u,l,n])
    return units,sorted(survivors),stats


def main():
    fullraw=json.loads((author/'full-catalog-input.json').read_text())
    s1,s2,s3,s4=[json.loads((author/f'stage{i}.json').read_text()) for i in range(1,5)]
    (full,old,cut),(fr,orr,cr),physical,counts=physical_catalog()
    assert list(map(list,full))==fullraw['types'] and fr=={tuple(r):set(fs) for r,fs in fullraw['relations']}
    for ts,rs,k in [(old,orr,'original'),(cut,cr,'projected')]:
        assert list(map(list,ts))==s1[k+'_types']
        assert rs=={tuple(rec['relation']):set(rec['face_masks']) for rec in s1[k+'_relations']}
    permitted=sum(1<<i for i,v in enumerate(old) if v[0]!=1)
    node=old.index((3,0,0,0))
    noout=[r for r,ms in orr.items() if any(m&~permitted==0 for m in ms)]
    assert permitted==s1['no_outgoing_allowed_mask'] and len(noout)==96 and all(r[node]==0 for r in noout)
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'allsets'
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'allsets.cpp'),'-o',str(exe)],check=True)
        pu,sol,quotcounts=bool_search(2,cut,cr,[(0,(1<<len(cut))-1)],exe)
        assert sol==sorted(s1['survivors'])
        maximal=sorted(m for m in sol if all(m==other or m&~other for other in sol))
        assert maximal==sorted(s1['maximal_survivors'])
        fixed=sum(1<<old.index(u) for u in pivots)
        starts=[]
        for m in s1['maximal_survivors']:
            allowed=sum(1<<i for i,v in enumerate(old) if not any(proj(v)) or (m>>cut.index(norm(proj(v))[0]))&1)
            starts.append((fixed,allowed))
        units,oldsurvivors,origstats=bool_search(4,old,orr,starts,exe)
    assert oldsurvivors==s2['survivors'] and len(units)==384 and set(units)==set(s2['unit_four_masks'])
    maps=pure.actions(old,4)
    can=sorted({pure.canon(m,maps) for m in oldsurvivors})
    assert can==s3['orbits']
    prim=[]
    for m in can:
        idx=list(bit_ids(m))
        hit=abs(int(hermite_normal_form(Matrix([old[i] for i in idx]).T).det()))
        if hit!=1: continue
        prim.append(m)
        # HNF gives a basis of the *actual* relation-column lattice; the transpose
        # then computes its full determinantal divisor without enumerating minors.
        rs=[[r[i] for i in idx] for r,ms in orr.items() if any(not(f&~m) for f in ms)]
        B=hermite_normal_form(Matrix(rs).T)
        assert B.cols==len(idx)-4 and abs(hermite_normal_form(B.T).det())==1
    assert prim==s3['primitive']==s3['saturated']
    for m in prim:
        S=[old[i] for i in bit_ids(m)]
        assert sum(all(v[i] for i in (1,2,3)) for v in S)==4 and any(v[0]==1 for v in S)
    verdict,patterns,physical_count=pure.geometry(old,orr,physical,prim)
    bymask={r['mask']:r for r in s4['orbits']}
    ordered=sorted(orr)
    for r in verdict:
        o=bymask[r['mask']]
        S={old[i] for i in bit_ids(r['mask'])}
        deleted=[]
        for i,v in enumerate(ordered):
            if not any(not(f&~r['mask']) for f in orr[v]):continue
            active={t for t,n in zip(old,v) if n}
            if any(not t[0] and 3 in t for t in active):
                deleted.append([i,'monochrome']);continue
            if sum(map(abs,v))!=4 or len(active)!=4:continue
            for f,g in [r['reciprocal_labels'],r['reciprocal_labels'][::-1]]:
                exterior={t for t in S if t[0]==1 and abs(t[g])==2}
                if len(exterior)==2 and all(abs(t[f])==2 and (abs(t[g])==1 or t[0]==1) for t in active):
                    deleted.append([i,'exchange']);break
        assert deleted==o['removed']
        assert (r['reciprocal_labels'],r['residual_binary_rank'],r['required_rank'],r['removed'])==(
            o['reciprocal_pair'],o['remaining_binary_rank'],o['required'],Counter(s for _,s in o['removed']))
    deficits=Counter(t['required_rank']-t['residual_binary_rank'] for t in verdict)
    monos=Counter(sum(v[0]==0 and max(map(abs,v))==3 for v in (old[j] for j in bit_ids(m))) for m in prim)
    files=[author/'SINGLE-RAINBOW-TRIPLE.md',author/'SHA256SUMS',author/'receipt.json',earlier/'SHA256SUMS',
           ROOT/'four-no-rainbow-independent-review'/'SHA256SUMS']
    return dict(inputs={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in files},
                physical_counts=counts,full_and_single_and_quotient_types=list(map(len,[full,old,cut])),
                full_and_single_and_quotient_relations=list(map(len,[fr,orr,cr])),
                full_mask_occurrences=[sum(map(len,r.values())) for r in (fr,orr,cr)],
                extra_canceled_masks=[sum(sum(1<<i for i,n in enumerate(rel) if n)!=m for rel,fs in r.items() for m in fs) for r in (fr,orr,cr)],
                absent_outgoing_relations=len(noout),nonzero_Pa_coefficients=sum(bool(r[node]) for r in noout),
                quotient_all_boolean_subsets=1<<len(cut),quotient_statistics=quotcounts[0],
                quotient_maxima=sorted(maximal),original_preimage_sizes=[b.bit_count() for _,b in starts],
                original_per_start=origstats,original_unique=len(oldsurvivors),signed_orbits=len(can),primitive=len(prim),
                saturated_before_deletions=len(prim),deficit_histogram=dict(deficits),monochrome_histogram=dict(monos),
                removed_signatures=patterns,removed_physical_realizations=physical_count,
                all_source_catalogs_face_masks_and_support_lists_equal=True)


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))

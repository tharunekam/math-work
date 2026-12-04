"""Independent physical tetrahedron incidence and two-stage support classification."""
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations,permutations,product
from math import gcd
from pathlib import Path
import json
import subprocess
import tempfile


HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
AUTHOR=ROOT/'dense-geometry'/'four-rainbow'
ZERO=(0,0,0,0)
W=(1,0,0,0)
R=(0,1,1,1)
E=tuple(combinations(range(4),2))
F=[[E.index((i,j)),E.index((j,k)),E.index((i,k))]
   for omitted in range(4) for i,j,k in [tuple(n for n in range(4) if n!=omitted)]]
SYM=tuple(range(-4,5))


def sign(x):
    return int(x>0)-int(x<0)


def orient(v):
    s=next((sign(t) for t in v if t),1)
    return tuple(t*s for t in v),s


def quotient(v):
    return (v[1]-v[3],v[2]-v[3])


def bits(mask):
    while mask:
        i=mask.bit_length()-1
        yield i
        mask^=1<<i


def signed_type(q):
    live=[x for x in q if x]
    g=Counter(abs(x) for x in live)
    if len(live)==1 or (len(live)==2 and len(g)!=1):
        return
    if len(live)==3:
        if len(g)==3 and 1 in g:
            return
        if len(g)==1 and len(set(live))!=1:
            return
        if len(g)==2:
            target=next(k for k in g if g[k]==2)
            if target==1 or (1 not in g and target in q and -target in q):
                return
    return tuple(sum(sign(x) for x in live if abs(x)==i) for i in range(1,5))


def check_clusters(faces):
    clusters=[1<<i for i in range(6)]
    ordinary=[]
    for ids,q in zip(F,faces):
        live=[(i,x) for i,x in zip(ids,q) if x]
        if len(live)==2:
            (i,x),(j,y)=live
            ordinary.append((i,j,sign(x)==sign(y)))
        if len(live)==3:
            counts=Counter(abs(x) for i,x in live)
            if len(counts)==3 or (len(counts)==2 and 1 in counts):
                continue
            group=next(k for k in counts if counts[k]>=2)
            united=0
            for i,x in live:
                if abs(x)==group: united|=clusters[i]
            for i in bits(united): clusters[i]=united
    pairs=defaultdict(list)
    for i,j,unsatisfied in ordinary:
        if clusters[i]==clusters[j] and unsatisfied: return False
        pairs[tuple(sorted([clusters[i],clusters[j]]))].append(unsatisfied)
    return all(not any(v) or len(v)==1 for v in pairs.values())


def catalog():
    vals={q:signed_type(q) for q in product(SYM,repeat=3)}
    yes={q:v for q,v in vals.items() if v is not None}
    charts=(quotient,lambda x:x)
    types=[sorted({orient(f(v))[0] for v in yes.values() if any(f(v))}) for f in charts]
    code=[]
    for ts,proj in zip(types,charts):
        ix={v:i+1 for i,v in enumerate(ts)}
        code.append({q:ix.get(orient(proj(v))[0],0)*orient(proj(v))[1] for q,v in yes.items()})
    between={(ab,ac):{bc for bc in SYM if (ab,bc,-ac) in yes} for ab,ac in product(SYM,repeat=2)}
    catalogs=[defaultdict(set),defaultdict(set)]
    physical=defaultdict(list)
    counts=Counter()
    for ab,ac in product(SYM,repeat=2):
        for bc in between[ab,ac]:
            for ad in SYM:
                for bd in between[ab,ad]:
                    for cd in between[ac,ad]&between[bc,bd]:
                        edge=(ab,ac,ad,bc,bd,cd)
                        faces=[(edge[u],edge[v],-edge[w]) for u,v,w in F]
                        counts['admissible_faces']+=1
                        if not check_clusters(faces): continue
                        counts['balanced_cluster_conditions']+=1
                        for idx in range(2):
                            cs=[code[idx][q] for q in faces]
                            multiplicities=Counter()
                            for i,k in enumerate(cs):
                                if k: multiplicities[abs(k)-1]+=(-1)**i*sign(k)
                            if not any(multiplicities.values()):continue
                            mask=sum(1<<i for i in multiplicities)
                            rel,_=orient([multiplicities[i] for i in range(len(types[idx]))])
                            catalogs[idx][rel].add(mask)
                            if idx==1: physical[rel,mask].append((edge,cs))
    return types,catalogs,physical,counts


@cache
def det(v):
    if not v:return 1
    return sum((-1)**k*x*det(tuple(tuple(r[:k]+r[k+1:]) for r in v[1:])) for k,x in enumerate(v[0]) if x)


def parity(r):
    return sum(1<<i for i,n in enumerate(r) if n%2)


def rank(rows):
    independent={}
    for x in rows:
        while x:
            lo=x&-x
            if lo not in independent:
                independent[lo]=x
                break
            x^=independent[lo]
    return len(independent)


def actions(ts,dimension):
    idx={v:i for i,v in enumerate(ts)}
    def perm(v,p,sg):
        if dimension==2:
            a,b,c=[(v+(0,))[j] for j in p]
            return orient((a-c,b-c))[0]
        u=(v[0],*(v[1+k] for k in p))
        return orient([x*s for x,s in zip(u,sg)])[0]
    return {tuple(idx[perm(v,p,sg)] for v in ts) for p in permutations(range(3))
            for sg in (product((-1,1),repeat=4) if dimension==4 else [(1,)])}


def canon(m,maps):
    ids=list(bits(m))
    return min(sum(1<<tr[i] for i in ids) for tr in maps)


def stage1(ts,rels):
    d=[(sum(1<<j for j in p),abs(det(tuple(ts[j] for j in p)))) for p in combinations(range(len(ts)),2)]
    ok=0
    res=[]
    for S in range(1<<len(ts)):
        g=0
        for m,v in d:
            if m&S==m:
                if v==1: break
                g=gcd(g,v)
        else:
            if g==1:
                ok+=1
                if rank(parity(r) for r,fs in rels.items() if any(z&S==z for z in fs))==S.bit_count()-2:
                    res.append(S)
    maps=actions(ts,2)
    can=sorted({canon(m,maps) for m in res})
    assert len(maps)==6
    return ok,res,can


def stage2(ts,us,rels,rep):
    qidx={v:i for i,v in enumerate(ts)}
    fixed=sum(1<<us.index(v) for v in (W,R))
    groups=defaultdict(int)
    for j,u in enumerate(us):
        v,_=orient(quotient(u))
        groups[qidx.get(v,-1)]|=1<<j
    freezero=groups[-1]^fixed
    assert {us[j] for j in bits(freezero)}=={(2,0,0,0),(3,0,0,0)}
    units=[sum(1<<j for j in c) for c in combinations(range(len(us)),4) if abs(det(tuple(us[j] for j in c)))==1]
    # Separate physical masks even if they yield the same row of the binary matrix.
    rr=sorted({(fm,parity(r)) for r,masks in rels.items() for fm in masks})
    lines=[f'{fixed} {freezero} {len(units)} {len(rr)} {len(rep)}',' '.join(map(str,units))]
    lines.extend(f'{fm} {pm}' for fm,pm in rr)
    for m in rep:
        fs=[groups[i] for i in bits(m)]
        lines.append(' '.join(map(str,[m,len(fs),*fs])))
    with tempfile.TemporaryDirectory() as temp:
        exe=str(Path(temp)/'enumerate')
        subprocess.run(['g++','-std=c++17','-O2',str(HERE/'enumerate.cpp'),'-o',exe],check=True)
        out=subprocess.run([exe],input='\n'.join(lines)+'\n',capture_output=True,text=True,check=True).stdout
    total=[0,0,0]
    survivors=[]
    per_rep=[]
    for m,line in zip(rep,out.splitlines(),strict=True):
        tag,valid,nounit,good,*masks=map(int,line.split())
        assert m==tag and good==len(masks)
        total=[t+j for t,j in zip(total,(valid,nounit,good))]
        survivors.extend(masks)
        per_rep.append(dict(mask=m,exact_projection=valid,no_unit=nounit,full_binary_rank=good))
    assert len(set(survivors))==len(survivors)
    maps=actions(us,4)
    assert len(maps)==48
    return units,sorted(survivors),sorted({canon(m,maps) for m in survivors}),total,per_rep


def check_physical(kind,focus,other,r,us,occ):
    for edge,cs in occ:
        if kind=='exchange':
            labels=[abs(x)-1 for x in edge]
            assert sorted(labels)==sorted([0,other,focus,focus,focus,focus])
            ea=labels.index(0)
            eo=labels.index(other)
            assert not set(E[ea])&set(E[eo])
            assert all(abs(us[abs(k)-1][focus])==2 for k in cs)
        else:
            monos=[i for i,k in enumerate(cs) if abs(us[abs(k)-1][focus])==3]
            assert len(monos)==1
            mono=monos[0]
            mono_nodes=set(F[mono])
            assert all(abs(edge[k])-1==focus for k in mono_nodes)
            meet=[set(face)&mono_nodes for i,face in enumerate(F) if i!=mono]
            assert all(len(s)==1 for s in meet) and set.union(*meet)==mono_nodes
            for i,q in enumerate(cs):
                if i==mono: continue
                t=us[abs(q)-1]
                assert abs(t[focus])==1
                assert {z for z in F[i] if abs(edge[z])-1==focus}==set(F[i])&mono_nodes


def geometry(us,records,physical,orbits):
    proofs=[]
    physical_checks=set()
    for m in orbits:
        types={us[j] for j in bits(m)}
        gains=[v for v in types if not v[0] and sorted(map(abs,v))==[0,0,1,2]]
        pair=sorted({i for i in range(1,4) if any(v[i] for v in gains)})
        assert len(pair)==2 and len(gains)==4
        assert {tuple(abs(v[i]) for i in pair) for v in gains}=={(1,2),(2,1)}
        unused=next(i for i in range(1,4) if i not in pair)
        assert not any(abs(v[unused])==3 for v in types)
        rain={v for v in types if all(v[i] for i in (1,2,3))}
        remaining=[]
        removed=Counter()
        for r,masks in records.items():
            eligible=[f for f in masks if f&m==f]
            if not eligible:continue
            members={us[i] for i,value in enumerate(r) if value}
            kind=None
            if len(rain)==4 and (mono:=[v for v in members if not v[0] and max(map(abs,v))==3]):
                assert len(mono)==1 and len(members&rain)==2
                f=mono[0].index(3)
                assert f in pair and len(members&set(gains))==1
                assert abs(next(iter(members&set(gains)))[f])==1
                kind='monochrome'
                g=next(i for i in pair if i!=f)
            if not kind:
                for f,g in permutations(pair):
                    target_g=[v for v in types if v[0]==1 and abs(v[g])==2]
                    if len(target_g)!=2: continue
                    am=[v for v in members if v[0]==1 and abs(v[f])==2]
                    gm=[v for v in members if abs(v[g])==1 and abs(v[f])==2]
                    if len(am)==len(gm)==2:
                        kind='exchange'
                        break
            if kind:
                assert len(members)==4 and sum(map(abs,r))==4
                for fm in eligible:
                    assert fm==sum(1<<us.index(v) for v in members)
                    key=(kind,f,g,r,fm)
                    if key not in physical_checks:
                        check_physical(kind,f,g,r,us,physical[r,fm])
                        physical_checks.add(key)
                removed[kind]+=1
            else: remaining.append(parity(r))
        rk=rank(remaining); required=m.bit_count()-4
        assert rk<required
        proofs.append(dict(mask=m,reciprocal_labels=pair,removed=dict(removed),
                           residual_binary_rank=rk,required_rank=required))
    ac=Counter();cases=Counter()
    for typ,f,g,r,m in physical_checks:
        ac[typ]+=1
        cases[typ]+=len(physical[r,m])
    return proofs,dict(ac),dict(cases)


def cuts():
    inc_hist=[]
    for isolated,h in product(range(4),range(2)):
        row=[int(i==isolated) for i in range(4)]
        x,y,z,w=row
        v=((1,2,x+y),(1,-2,-z-w),(0,2,x+z),(0,-2,-y-w),(2,1,h),(-2,1,h),(2,0,0),(0,0,1))
        hits=[(p,det(tuple(v[i] for i in p))) for p in combinations(range(8),3)]
        inc_hist.append([list(p)+[n] for p,n in hits if abs(n)==1])
    assert all(inc_hist)
    third=((0,1,-2),(0,1,2),(0,2,-1),(0,2,1),(1,-1,-1),(1,-1,1),(1,1,-1),(1,1,1),(0,3,0))
    possible=[[sign(v[1])*k for k in range(abs(v[1])+1)] for v in third]
    possible[-1]=[1,2]
    choices=list(combinations(range(9),4))
    co=[[(-1)**(i+3)*det(tuple(third[k] for k in c if k!=j)) for i,j in enumerate(c)] for c in choices]
    hist={}
    for g in (0,1):
        for n,p in product((4,5),(6,7)):
            if tuple(a-b+c for a,b,c in zip(third[g],third[n],third[p]))!=third[-1]:continue
            H=Counter()
            for d in product(*possible):
                if -d[n]==d[p] or d[-1]!=d[g]-d[n]+d[p]:continue
                num=sum(abs(sum(q*d[k] for k,q in zip(c,weights)))==1 for c,weights in zip(choices,co))
                H[num]+=1
            assert sum(H.values())==288 and min(H)==2
            hist[g,n,p]=H
    return inc_hist,hist


def main():
    author=json.loads((AUTHOR/'pure_chart_classifier.json').read_text())
    (ts,us),(qr,rs),physical,counts=catalog()
    assert counts==author['local_counts']
    for name,vec,rr in [('projected',ts,qr),('original',us,rs)]:
        assert list(map(list,vec))==author[name+'_types']
        assert rr=={tuple(d['relation']):set(d['face_masks']) for d in author[name+'_relations']}
        assert all(all(sum(c*v[i] for c,v in zip(r,vec))==0 for i in range(len(vec[0]))) for r in rr)
    ok,surv,reps=stage1(ts,qr)
    assert (ok,surv,reps)==(author['projected_primitive_no_unit'],author['projected_binary_rank_candidate_masks'],author['projected_orbit_representatives'])
    units,orig,orbits,total,per=stage2(ts,us,rs,reps)
    assert set(units)==set(author['forbidden_original_unit_masks'])
    assert (orig,total)==(author['original_binary_rank_survivors'],author['lift_counts'])
    proofs,physical_signatures,checked=geometry(us,rs,physical,orbits)
    assert proofs==author['geometric_orbit_certificates']
    inc,mono=cuts()
    old=json.loads((AUTHOR/'pure_rainbow_split.json').read_text())
    assert inc==[[c+[d] for c,d in r['unit_minors']] for r in old]
    nh=author['nine_type_monochrome_cut']
    assert {tuple(t):{int(k):v for k,v in h.items()} for t,h in zip(nh['tetrahedra'],nh['unit_minor_histograms'])}==mono
    inputs=[AUTHOR/'FOUR-COMPONENTS-WITH-A-PURE-UNIT.md',AUTHOR/'PURE-UNIT-AND-INCIDENT-RAINBOW.md',
            AUTHOR/'pure_chart_classifier.py',AUTHOR/'pure_chart_lifts.cpp',AUTHOR/'pure_chart_classifier.json',
            AUTHOR/'pure_rainbow_split.py',AUTHOR/'pure_rainbow_split.json',
            AUTHOR.parent/'four-components'/'SAFE-ELIMINATION-AND-DIRECT-SUM.md',
            ROOT/'four-no-rainbow-independent-review'/'SHA256SUMS',ROOT/'three-component-review'/'SHA256SUMS',
            ROOT/'two-component-lean'/'SHA256SUMS']
    return dict(inputs={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in inputs},
                local=counts,chart_sizes=[len(ts),len(us)],relation_counts=[len(qr),len(rs)],
                face_masks=[sum(map(len,rr.values())) for rr in (qr,rs)],
                extra_canceled_face_masks=[sum(sum(1<<i for i,z in enumerate(r) if z)!=m for r,ms in rr.items() for m in ms) for rr in (qr,rs)],
                projected_primitive_no_unit=ok,projected_survivors=len(surv),projected_orbit_count=len(reps),
                forbidden_unit_foursets=len(units),lifting_totals=total,per_representative=per,
                original_symmetry_representatives=len(orbits),
                removed_classes=dict(Counter('+'.join(sorted(t['removed'])) for t in proofs)),
                deficit_histogram=dict(Counter(t['required_rank']-t['residual_binary_rank'] for t in proofs)),
                exact_physical_checks=dict(signatures=physical_signatures,raw_lifts=checked),
                incident_cut_unit_counts=[len(i) for i in inc],
                monochrome_cut=[dict(pattern=list(k),rows=sum(v.values()),minimum=min(v)) for k,v in sorted(mono.items())],
                compared_all_signed_relations_full_masks_original_survivors_and_individual_orbit_certificates=True)


if __name__=='__main__':
    print(json.dumps(main(),indent=2,sort_keys=True))

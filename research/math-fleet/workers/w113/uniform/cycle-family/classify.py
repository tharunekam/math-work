"""Exhaust the balanced induced five-cycle supports in the registered Vega13 C00 cone."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import ast
import json
import re
import sys

V = range(13)


def bitmask(vertices):
    return sum(1 << i for i in vertices)


def bits(mask):
    return [i for i in V if mask >> i & 1]


def truth(row, mask):
    return sum(row[i] for i in bits(mask))


def original_data(bridge):
    source = bridge.read_bytes()
    assert sha256(source).hexdigest() == '779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
    source = source.decode()
    def read(decl):
        literal = re.search(decl+r' := (![\[\]!, \-0-9a-z]+)\n',source).group(1)
        return ast.literal_eval(literal.replace('!','').replace('true','True').replace('false','False'))
    masks = read(r'def masks : Fin 13 → ℕ')
    base = read(r'def base : Fin 38 → Linear 13')
    strict = read(r'def strict : Fin 38 → Bool')
    low = read(r'def low : Fin 5 → Linear 13')
    assert len(masks)==13 and len(base)==len(strict)==38 and len(low)==5
    assert masks == read(r'namespace W113Vega13.FlatVega\n[^\n]*\n[^\n]*\ndef masks : Fin 13 → ℕ')
    return masks, base, strict, low


def graph_automorphisms(masks):
    colors = tuple(x.bit_count() for x in masks)
    while True:
        keys=[(colors[i],tuple(sorted(colors[j] for j in bits(masks[i])))) for i in V]
        lut={k:i for i,k in enumerate(sorted(set(keys)))}
        new=tuple(lut[k] for k in keys)
        if len(set(colors))==len(set(new)):
            colors=new
            break
        colors=new
    cands={i:[j for j in V if colors[j]==colors[i]] for i in V}
    result=[]
    def walk(mapping,used):
        if len(mapping)==13:
            perm=tuple(mapping[i] for i in V)
            assert all(((masks[i]>>j)&1)==((masks[perm[i]]>>perm[j])&1) for i in V for j in V)
            result.append(perm)
            return
        def choices(i):
            return [j for j in cands[i] if j not in used and
                    all(((masks[i]>>a)&1)==((masks[j]>>b)&1) for a,b in mapping.items())]
        candidates=[(choices(i),i) for i in V if i not in mapping]
        ys,i=min(candidates,key=lambda pair:(len(pair[0]),pair[1]))
        for j in ys:
            walk({**mapping,i:j},used|{j})
    walk({},set())
    return sorted(result)


def image(x, p):
    return bitmask(p[i] for i in bits(x))


def orbits(subsets, group):
    need=set(subsets)
    result=[]
    while need:
        m=min(need)
        orb=sorted({image(m,p) for p in group})
        intersection=[s for s in orb if s in subsets]
        need.difference_update(intersection)
        result.append({"representative":m,"ambient_size":len(orb),"members":intersection})
    return result


def cycle_order(m, masks):
    inside=bits(m)
    if any((masks[i]&m).bit_count()!=2 for i in inside):
        return None
    seq=[inside[0],min(bits(masks[inside[0]]&m))]
    while len(seq)<5:
        nbr=set(bits(masks[seq[-1]]&m))-{seq[-2]}
        seq.append(nbr.pop())
    assert len(set(seq))==5
    assert all(bool((masks[i]>>j)&1)==((a-b)%5 in (1,4)) for a,i in enumerate(seq) for b,j in enumerate(seq))
    return seq


def main(bridge,out):
    masks,base,strict,low=original_data(bridge)
    rows=base+low
    # On these five rows both uniform and every admitted boundary have strict slack.
    whole=(1<<13)-1
    U=[truth(r,whole) for r in rows]
    flags=strict+[False]*5
    # Below we additionally verify strict slack on all five low rows.
    assert all(x>0 if fl else x>=0 for x,fl in zip(U,flags,strict=True))
    assert all((masks[i]>>i)&1==0 for i in V)
    assert all(((masks[i]>>j)&1)==((masks[j]>>i)&1) for i in V for j in V)
    independent=[x for x in range(1<<13) if all(not(x&masks[i]) for i in bits(x))]
    maximal=[x for x in independent if all(x|1<<i not in independent for i in V if not (x>>i&1))]
    assert len(independent)==177 and len(maximal)==21 and max(x.bit_count() for x in independent)==5
    assert set(maximal)=={bitmask(i for i in V if c[i]==-3) for c in base[13:34]}
    d=sum(m.bit_count() for m in masks)
    assert d==56
    aut=graph_automorphisms(masks)
    matrix=Counter((tuple(row),flag) for row,flag in zip(rows,flags))
    def preserve(p):
        return Counter((tuple(row[p[i]] for i in V),flag) for row,flag in zip(rows,flags))==matrix
    subgroup=[p for p in aut if preserve(p)]
    C={}
    bad=Counter()
    independent_sizes=[m.bit_count() for m in independent]
    for a in combinations(V,5):
        m=bitmask(a);order=cycle_order(m,masks)
        if order is None:continue
        r=[truth(v,m) for v in rows]
        failed=[i for i,x in enumerate(r) if x<0]
        degree_sum=sum(masks[i].bit_count() for i in a)
        full=[Q(2,5),Q(degree_sum,65),Q(d,169)]
        assert min(full)>Q(4,25)
        cap=[(m&j).bit_count() for j in independent]
        assert max(cap)==2
        assert all(Q(k,5)<=Q(2,5) and Q(l,13)<Q(2,5) for k,l in zip(cap,independent_sizes))
        for i in failed:bad[i]+=1
        C[m]={"mask":m,"vertices":list(a),"cycle_order":order,"admitted":not failed,
              "negative_rows":failed,"boundary_row_numerators":r,
              "independent_intersection_sizes":cap,"ordered_full_coefficients":list(map(str,full))}
    admitted={m for m in C if C[m]['admitted']}
    # For weak rows the cone allows equality. For strict rows equality at c is harmless
    # because all corresponding uniform slacks are positive.
    assert all(all(x>0 for x in C[m]['boundary_row_numerators'][-5:]) for m in admitted)
    all_orbits=orbits(C,aut);good_orbits=orbits(admitted,aut)
    preserve_adm=[p for p in aut if {image(m,p) for m in admitted}==admitted]
    oriented={}
    def paths(seq):
        if len(seq)==5:
            m=bitmask(seq)
            if masks[seq[-1]]>>seq[0]&1 and all(bool(masks[a]>>b&1)==((i-j)%5 in (1,4))
                    for i,a in enumerate(seq) for j,b in enumerate(seq)):
                oriented[m]=oriented.get(m,0)+1
            return
        for nxt in bits(masks[seq[-1]]):
            if nxt not in seq:paths(seq+[nxt])
    for i in V:paths([i])
    assert set(oriented)==set(C) and set(oriented.values())=={10}
    ident=tuple(V)
    def compose(p,q):return tuple(p[q[i]] for i in V)
    def order(p):
        cur=p;k=1
        while cur!=ident:cur=compose(cur,p);k+=1
        return k
    rotation=next(p for p in aut if order(p)==4)
    rotation2=compose(rotation,rotation);inverse=compose(rotation2,rotation)
    refl=next(q for q in aut if order(q)==2 and compose(q,compose(rotation,q))==inverse)
    powers=[ident,rotation,rotation2,inverse]
    assert set(aut)==set(powers+[compose(refl,r) for r in powers])
    endpoints=[]
    def weight(full,pivot):
        return tuple(1 if i==pivot else 2 if i in full else 0 for i in V)
    def energy(x,y):
        return sum(x[i]*sum(y[j] for j in bits(masks[i])) for i in V if x[i])
    for full in combinations(V,6):
        for p in set(V)-set(full):
            x=weight(full,p)
            e=energy(x,x)
            assert e>=24
            if e==24:endpoints.append(x)
    assert len(endpoints)==76
    for m,rec in C.items():
        if m not in admitted:continue
        boundary=[]
        for full in combinations(rec['vertices'],2):
            for p in set(rec['vertices'])-set(full):
                s=weight(full,p)
                e=energy(s,s)
                assert e>=4
                if e==4:boundary.append(s)
        assert boundary
        best,s,x=min((energy(s,x),s,x) for s in boundary for x in endpoints)
        assert Q(best,260)<Q(1,25) and Q(24,676)<Q(1,25)
        rec['strict_half_witness']={'boundary_units_per_10':s,'uniform_units_per_26':x,
            'ordered_cc_cu_uu':[str(Q(4,100)),str(Q(best,260)),str(Q(24,676))],
            'boundary_minimizer_endpoints':len(boundary),'uniform_minimizer_endpoints':len(endpoints)}
    data={"bridge_sha256":sha256(bridge.read_bytes()).hexdigest(),"tested_five_subsets":1287,
          "independent_masks":independent,"independent_sizes":independent_sizes,
          "maximal_independent_masks":maximal,"row_strict_in_open_ray":flags,
          "uniform_row_numerators":U,"induced_cycles":len(C),"admitted_count":len(admitted),
          "rejected_count":len(C)-len(admitted),"negative_row_frequency":dict(bad),
          "graph_automorphisms":aut,"guard_family_automorphisms":subgroup,
          "admitted_set_automorphisms":preserve_adm,"all_graph_orbits":all_orbits,
          "admitted_graph_orbits":good_orbits,"admitted_guard_orbits":orbits(admitted,subgroup),
          "admitted_set_orbits":orbits(admitted,preserve_adm),
          "directed_chordless_cycles":sum(oriented.values()),"dihedral_generators":{"rotation":rotation,"reflection":refl},
          "low_row_strict_on_all_admitted":True,
          "cycles":[C[m] for m in sorted(C)]}
    out.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    print(json.dumps({"cycles":len(C),"admitted":len(admitted),"graph_group_size":len(aut),
          "guard_group_size":len(subgroup),"admitted_set_group_size":len(preserve_adm),
          "all_graph_orbits":len(all_orbits),"admitted_graph_orbits":good_orbits,
          "admitted_vertices":[bits(m) for m in sorted(admitted)],
          "failed":dict(bad),"graph_automorphisms":aut},indent=2))


if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))

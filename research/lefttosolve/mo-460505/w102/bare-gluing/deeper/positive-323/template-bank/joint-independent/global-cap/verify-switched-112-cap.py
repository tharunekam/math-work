"""Verify an explicit noncone 112-cap in PG(6,3) and all 26,380 candidate vector planes, independently of any chosen root."""
from itertools import combinations, product
from collections import Counter
import argparse,json


def add(a,b):
    if not (a or b): return 0
    return (a+b)%3 + 3*add(a//3,b//3)


def neg(x):
    return add(x,x)


def rep(x):
    return min(x,neg(x))


def line(a,b):
    return (a,b,rep(add(a,b)),rep(add(a,neg(b))))


def encode(v):
    n=0
    for x in v:n=3*n+x
    return n


def digits(x):
    return tuple((x//3**i)%3 for i in reversed(range(7)))


def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--out');args=ap.parse_args()
    triads={'134','136','145','235','246','125','126','234','356','456'}
    base=set()
    for u in product(range(3),repeat=6):
        axes=''.join(str(i+1)for i,z in enumerate(u)if z)
        if axes in triads or (len(axes)==6 and u.count(2)%2==0):base.add(rep(encode(u)))
    holes={13,14,16,17,117,126,144,153,271,272,298,299,327,330,408,411}
    outsiders={37,38,46,47,93,96,102,105,247,248,250,251,351,378,432,459}
    assert len(base)==56 and holes<=base and not outsiders&base
    cap=sorted({rep(3*x+k) for x in base|outsiders for k in ([0] if x in holes|outsiders else [1,2])})
    assert len(cap)==112
    pg=[i for i in range(1,2187)if i==rep(i)];S=set(cap)
    secants=Counter()
    for a,b in combinations(cap,2):
        _,_,c,d=line(a,b);assert c not in S and d not in S
        secants[c]+=1;secants[d]+=1
    sech=Counter(secants[r] for r in pg if r not in S)
    vec={z:digits(z)for z in pg}
    sections=Counter(sum(sum(i*j for i,j in zip(vec[x],vec[h]))%3==0 for x in cap) for h in pg)
    # Each three noncollinear cap points span a unique plane; emit each four-cap plane once.
    # The digitwise addition table speeds up the independent projective span test.
    negs=list(map(neg,range(2187)))
    lo=[[add(x,y) for y in range(81)]for x in range(81)]
    def third(x,y):
        z=lo[x%81][y%81]+81*lo[x//81][y//81]
        return min(z,negs[z])
    def others(x,y):
        return (third(x,y),third(x,negs[y]))
    nplanes=0;degrees=Counter();sd=Counter();all_triples=0
    excess=Counter();test_weights=Counter();signed={5:-1,6:-1,16:1,20:1,36:2,40:3}
    for x,y,z in combinations(cap,3):
        L=(x,y,*others(x,y));H=(z,*L,*(v for q in L for v in others(q,z)))
        inside=sorted(S.intersection(H))
        assert len(set(H))==13 and 3<=len(inside)<=4
        if len(inside)==4:
            all_triples+=1
            if inside[:3]==[x,y,z]:
                nplanes+=1
                nonshort=[v for v in H if v not in S]
                assert len(nonshort)==9
                excess[sum(secants[v] for v in nonshort)-108]+=1
                test_weights[sum(signed.get(secants[v],0) for v in nonshort)]+=1
                for v in H:
                    if v in S:sd[v]+=1
                    else:degrees[v]+=1
    assert nplanes==26380 and all_triples==4*nplanes
    assert min(sections)==20 and max(sech)==40
    assert min(excess)==8 and 109*min(excess)>660
    assert min(test_weights)==0 and sum(signed.get(secants[r],0)for r in pg if r not in S)==-15
    d={'ambient_projective_space':'PG(6,3)','experimental_scope':'unrooted short-direction cap relaxation',
       'cap':cap,'size':len(cap),'projective_pairs_checked':len(cap)*(len(cap)-1)//2,
       'chosen_projection_vertex':1,'double_fibres':40,'singleton_fibres_over_Hill':sorted(holes),
       'singleton_fibres_outside_Hill':sorted(outsiders),'hyperplane_section_histogram':dict(sorted(sections.items())),
       'external_secant_degree_histogram':dict(sorted(sech.items())),'four_short_projective_planes':nplanes,
       'candidate_host_degree_at_nonshort_points':dict(sorted(Counter(degrees[r]for r in pg if r not in S).items())),
       'candidate_host_degree_at_short_points':dict(sorted(Counter(sd.values()).items())),
       'host_excess_histogram':dict(sorted(excess.items())),'host_excess_sum_required':660,'minimum_total_host_excess':109*min(excess),
       'alternative_signed_weight_by_secant_degree':signed,'alternative_host_weight_histogram':dict(sorted(test_weights.items())),
       'alternative_nonshort_weight_sum':-15,'vector_host_partition_proved_impossible':True,'ambient_solution':False}
    text=json.dumps(d,sort_keys=True,separators=(',',':'))
    if args.out:
        with open(args.out,'w') as f:f.write(text+'\n')
    print(text)
if __name__=='__main__':main()

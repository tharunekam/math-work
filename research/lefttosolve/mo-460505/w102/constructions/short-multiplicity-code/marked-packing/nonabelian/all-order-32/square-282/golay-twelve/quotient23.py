"""Test the 27-point affine quotient forced by the two-medium Golay section."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def add(a,b):return (a+b)%3+3*((a//3+b//3)%3)+9*((a//9+b//9)%3)
neg=[add(a,a) for a in range(27)];canon=lambda a:min(a,neg[a]);D=[a for a in range(1,27) if a==canon(a)]
mask=lambda it:sum(1<<i for i in it)
L={d:sorted({mask([a,add(a,d),add(a,neg[d])]) for a in range(27)}) for d in D}
alllines=[line for lines in L.values()for line in lines];incident=[[l for l in alllines if l&(1<<a)]for a in range(27)]
E={d:sorted({mask((a,add(a,d))) for a in range(27)}) for d in D}

def lines_only(T):
    if not T:yield ();return
    valid=[l for l in alllines if l&T==l]
    pivot=min((a for a in range(27)if T>>a&1),key=lambda a:sum(1 for l in valid if l>>a&1))
    for l in valid:
        if l>>pivot&1:
            for r in lines_only(T^l):yield (l,*r)

def matching(T,directions,barred,m2ends,used_light_coords=(),prior_blocks=()):
    def ok(b):return all((b&c).bit_count()<=1 for c in barred) and all((b&c).bit_count()<=1 for c in prior_blocks)
    opts=[tuple(l for l in alllines if l&T==l and ok(l))]
    for j,d in enumerate(directions):
        old=m2ends if j==len(directions)-1 else 0
        if used_light_coords:old|=used_light_coords[j]
        opts.append(tuple(e for e in E[d] if e&T==e and not(e&old) and ok(e)))
    slots=list(range(len(opts)));assign=[None]*len(opts)
    def walk(left,open_slots):
        if not open_slots:
            assert not left;yield tuple(assign);return
        domains={s:tuple(b for b in opts[s] if b&left==b)for s in open_slots};sel=min(open_slots,key=lambda s:len(domains[s]));tail=[s for s in open_slots if s!=sel]
        for b in domains[sel]:
            assign[sel]=b
            for out in walk(left^b,tail):yield out
    yield from walk(T,slots)

def base_scan():
    results={};allQ=set(range(27));fullmask=mask(allQ)
    cast=json.loads((ROOT/'golay-support.json').read_bytes());directions=[canon(x//27) for x in cast['projective_ray_numbers'][3:]];assert len(set(directions))==9
    sections=json.loads((ROOT/'small-section-results.json').read_bytes())['2']['surviving_orbits']
    for (m1,m2),mult,nopt in sections:
        w=canon(m2//27);count=Counter();examples=[]
        for three in combinations(range(1,27),3):
            holes=(0,*three);T=fullmask^mask(holes);count['all_hole_sets']+=1;hsum=0
            for h in holes:hsum=add(hsum,h)
            # The sum of all 27 quotient vectors is zero. The M1--M2 pair center equals the sum of the four holes.
            ab=mask([add(hsum,w),add(hsum,neg[w])]);
            if ab&T!=ab:continue
            count['pair_present']+=1;first=next(lines_only(T^ab),None)
            if first is None:continue
            count['seven_line_covers_exist']+=1
            if len(examples)<3:examples.append({'holes':holes,'common_pair':ab,'medium_triples':first,'q':w})
        results[m2]={'labeled_count':mult,'direction_of_medium':w,'counts':dict(count),'examples':examples};print(m2,dict(count),flush=True)
    (ROOT/'quotient23-first.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
if __name__=='__main__':base_scan()

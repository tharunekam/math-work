"""Exhaustively verify the two-HH-per-pole odd-radius family for the frozen C181 prefix."""
import hashlib,json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
from paired_audit import context,group,acyclic
from reconstruct_general import residues
from reciprocal_obstruction import is_zero_function,BULK
H=Path(__file__).parent
def halfjumps(r):
    # All integer solutions follow from (2m-r)(2n-r)=r^2.
    out=set()
    for f in range(1,isqrt(r*r)+1):
        if r*r%f:continue
        for d in (f,-f):
            x,y=(d+r)//2,(r*r//d+r)//2
            if x!=y and x and y and max(abs(x),abs(y))<=93:
                assert 2*x*y==r*(x+y)
                out.add(tuple(sorted((x,y))))
    return sorted(out)
def main():
    pre,tail,O,I,_,out,inc,_=context();base=pre+tail;usedO={a for a,b in base};usedI={b for a,b in base}
    primary={u:group(u,1,True) for u in range(3,184,2) if all(x in out and y in inc and y!=143 for x,y in group(u,1,True)) and acyclic(base+group(u,1,True))}
    counts=Counter();validated=Counter();max_actual=0;example=[(71,-5),(63,69),(51,81),(66,86),(78,74)];example_primary=None;rows=[];full_src=[]
    for r in range(1,39,2):
        for f in (True,False):
            if -r in (usedI if f else usedO):continue
            for u in sorted(O if f else I-{143}):
                for xy,ab in product(halfjumps(r),repeat=2):
                    es=[(u,-r)]+[(u-r-m,u-r+m)for m in xy]+[(u+r+n,u+r-n)for n in ab]
                    if not f:es=[(b,a) for a,b in es]
                    if any(min(e)<0 for e in es[1:]) or not all((x<0 or x in O) and(y<0 or y in I-{143})for x,y in es):continue
                    if not acyclic(base+es):continue
                    counts[r,f]+=1
                    c=[z for z,ps in primary.items() if acyclic(base+ps+es)]
                    if not c:continue
                    assert not residues(es) and is_zero_function(es)
                    assert sum(1 for x,y in es if x>=0)==4+f and sum(1 for x,y in es if y>=0)==5-f
                    assert sum(x%2 for x,y in es if x>=0)-sum(y%2 for x,y in es if y>=0)==(1 if f else -1)*(u%2)
                    validated[r,f]+=1;max_actual=max(max_actual,*map(abs,xy),*map(abs,ab))
                    canonical=sorted(es);full_src.extend(canonical)
                    if canonical==sorted(example):example_primary=c
                    rows.append({'radius':r,'center':u,'forward':f,'edges':es,'compatible_primary':c})
    assert example_primary and not residues(example) and is_zero_function(example)
    for t in range(61,69):
        assert all(r<t+min(a for a,b in BULK) and r<t+min(b for a,b in BULK) for r in range(1,39,2))
    p=H/'C181-odd-arm-library.json';p.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    meta={'scope':'Odd low labels 1..37, source143/mobile sink, fixed translated C77 and F82/R87, one odd primary F(u,1). Independent of original even-only direct sweep.',
          'counts_before_primary':{f'{r}/'+('F' if f else 'R'):v for (r,f),v in sorted(counts.items())},
          'total_before_primary':sum(counts.values()),'total_with_compatible_primary':sum(validated.values()),
          'radii_by_orientation':{str(f):[r for r in range(1,39,2) if counts[r,f]]for f in (True,False)},
          'max_actual_absolute_halfjump':max_actual,'jump_proof':'(2m-r)(2n-r)=r^2, all signed factor pairs enumerated; |m|,|n|<=93 by high coordinate roof186.',
          'example':example,'successful_example_primaries':example_primary,'example_at_lower_pole':'1/12+1/60=1/10','example_at_upper_pole':'1/40−1/8=−1/10',
          'odd_low_free_in_both_lower_directions_t61_to68':True,'preoccupied_odd_upper_low_out':[5],'preoccupied_odd_upper_low_in':[],
          'lower_matching_size':'t−5−q_total for matched optional F/R counts (one low consumed per side per pair). More available radius labels invalidate the old q<=13 bound.',
          'compiled_automata_cover_odd_lows':False,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'library_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
    print(json.dumps(meta,indent=2))
if __name__=='__main__':main()

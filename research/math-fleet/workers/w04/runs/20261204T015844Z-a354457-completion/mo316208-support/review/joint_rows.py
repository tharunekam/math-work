"""Neutral five-edge C181 groups sharing a real low vertex and one pole."""

import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

from paired_audit import acyclic, context, group
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues


def terms(u,r):
    return [(u,-r),(-r,u+2*r),(u-3*r//2,u-r//2),
            (u+5*r//4,u+3*r//4),(u+5*r//2,u+7*r//2)]


def build():
    prefix,tail,O,I,_,out,inc,_=context()
    cap=prefix+tail
    def eligible(es):
        return all(a in out and b in inc and b!=143 for a,b in es) and acyclic(cap+es)
    primary={u:group(u,1,True) for u in range(3,184,2) if eligible(group(u,1,True))}
    assert len(primary)==40
    rows=[]
    possible_radii=[r for r in range(4,39,4) if -r in out and -r in inc]
    for r in possible_radii:
        for u in range(3*r//2,187-7*r//2):
            original=terms(u,r)
            assert residues(original[:2])=={Q(u-r):-Q(1,2*r),Q(u+r):Q(1,r),Q(u+3*r):-Q(1,2*r)}
            for reverse in [False,True]:
                es=[(b,a) for a,b in original] if reverse else original
                if not eligible(es):continue
                compatible=[c for c,base in primary.items() if acyclic(cap+base+es)]
                if not compatible:continue
                assert not residues(es) and is_zero_function(es)
                assert len({a for a,b in es if a>=0})==len({b for a,b in es if b>=0})==4
                assert [a for a,b in es if a<0]==[b for a,b in es if b<0]==[-r]
                assert len(es)==5
                odd=sum((a%2 if a>=0 else 0)-(b%2 if b>=0 else 0) for a,b in es)
                rows.append({'edges':es,'u':u,'radius':r,'orientation':'reverse' if reverse else 'forward',
                           'compatible_mandatory_centers':compatible,'odd_high_out_minus_in':odd})
    return rows,possible_radii,sorted(primary)


def main():
    here=Path(__file__).resolve().parent;rows,low,primary=build()
    menu=here/'C181-joint-rows.json'
    menu.write_text(json.dumps(rows,indent=2)+'\n')
    counts=Counter((r['radius'],r['orientation']) for r in rows)
    meta={'source':143,'mobile_high_sink':True,'candidate_low_radii_open_both_directions':low,
          'primary_centers':primary,'count':len(rows),'counts_by_radius_orientation':{f'{r}/{o}':n for (r,o),n in sorted(counts.items())},
          'radii_with_eligible_row':sorted({r['radius'] for r in rows}),
          'odd_high_out_minus_in_counts':dict(Counter(r['odd_high_out_minus_in'] for r in rows)),
          'each_group':{'edges':5,'high_out_used':4,'high_in_used':4,'extra_low_in':1,'extra_low_out':1},
          'radii_scope':'Positive labels r<=38, r divisible by 4, both low slots free. u is smaller high long-edge center; reflection about u+r is identical as a set to whole reversal.',
          'eligibility':'Fixed upper seed plus infinite bulk (cutoff482), source143, floating sink, at least one legal mandatory odd F(c,1); compatible_mandatory_centers records joint degree/acyclicity.',
          'cost':'For u -> -r -> u+2r, residues at u-r,u+r,u+3r are -1/(2r),1/r,-1/(2r). HH jumps r,-r/2,r at the respective midpoints cancel all residues. Whole reversal negates the sum.',
          'rows_sha256':hashlib.sha256(menu.read_bytes()).hexdigest(),'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (here/'C181-joint-summary.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(json.dumps(meta))


if __name__=='__main__': main()

"""Individually neutral F/R arms with exactly one original HH split by the exact divisor equation."""
import json,hashlib
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from paired_audit import group,context,acyclic
from reconstruct_general import residues
from reciprocal_obstruction import is_zero_function
from joint_rows_v2 import jump_choices,hh

def main():
    here=Path(__file__).parent;ctx=context();prefix,tail,O,I,_,outs,ins,_=ctx;base=prefix+tail
    def ok(es):return all(a in outs and b in ins and b!=143 for a,b in es) and acyclic(base+es)
    primary={u:base+group(u,1,True) for u in range(3,184,2) if ok(group(u,1,True))}
    rows=[];saw=set()
    for f in (True,False):
        for r in range(4 if f else 2,39,2):
            if -r not in (ins if f else outs):continue
            for side in (-1,1):
                d=-side*r if f else side*r
                for ds in jump_choices(Q(1,d),2):
                    for u in range(187):
                        # The shared sign convention is the jump required at p=u+side*r.
                        long=(u,-r) if f else (-r,u);es=[long,hh(u-side*r,-d),*[hh(u+side*r,j) for j in ds]]
                        if any(min(e)<0 or max(e)>186 for e in es[1:]) or not ok(es):continue
                        key=tuple(sorted(es));assert key not in saw
                        c=[z for z,g in primary.items() if acyclic(g+es)]
                        if not c:continue
                        saw.add(key);assert not residues(es) and is_zero_function(es)
                        out={a for a,b in es if a>=0};inc={b for a,b in es if b>=0}
                        assert (len(out),len(inc))==((4,3) if f else (3,4))
                        odd=sum(v%2 for v in out)-sum(v%2 for v in inc)
                        assert odd==(1 if f else -1)*(u%2)
                        rows.append({'u':u,'k':r//2,'radius':r,'forward':f,'edges':es,'split_pole_side':side,
                               'replace_jump':d,'replacement_jumps':ds,'odd_high_out_minus_in':odd,'compatible_mandatory_centers':c})
    output=here/'C181-refined-single-arms.json';output.write_text(json.dumps(rows,separators=(',',':'))+'\n')
    counts=Counter((x['radius'],x['forward']) for x in rows)
    meta={'count':len(rows),'forward':sum(x['forward'] for x in rows),'reverse':sum(not x['forward'] for x in rows),
          'by_radius_F_R':{str(r):[counts[r,True],counts[r,False]] for r in range(2,39,2)},
          'degree_counts':{'forward':[4,3],'reverse':[3,4]},'extra_slots_per_arm_rel_to_original':1,
          'signed_divisor_equation':'1/x+1/y=1/d, (x-d)(y-d)=d^2, signed even x and y, distinct and in [-186,186].',
          'scope':'One split pole, one untouched canonical HH; original low menu; fixed odd mandatory F; source143, mobile sink.',
          'confirmed_individually_rational_zero_acyclic_cutoff482':True,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'library_sha256':hashlib.sha256(output.read_bytes()).hexdigest()}
    (here/'C181-refined-single-arms-summary.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps(meta))
if __name__=='__main__':main()

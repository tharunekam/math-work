"""Verify an actual paired-cap payload for every attainable number of pairs."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from paired_audit import context,eligible,acyclic
from reconstruct_general import residues,verified_cap
from reciprocal_obstruction import is_zero_function


def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);args=p.parse_args();raw=args.input.read_bytes();r=json.loads(raw)
    ctx=context();known=ctx[0];tail=ctx[1];options=eligible(ctx);mandatory=(r['center'],1,True);optional=list(map(tuple,r.get('optional_rows',[])))
    assert mandatory in options and all(k in options and k[1:]!=(1,True) for k in optional)
    q=sum(1 for _,_,f in optional if f);assert len(optional)==2*q==len(set(optional)) and q<=13
    special=known+[e for key in [mandatory]+optional for e in options[key]]
    if 'hh_edges' in r:hh=list(map(tuple,r['hh_edges']))
    else:
        counts=Counter(map(tuple,r['edges']));counts.subtract(special);assert all(c>=0 for c in counts.values());hh=list(counts.elements())
    assert all(a>=0 and b>=0 for a,b in hh) and not residues(hh)
    full=special+hh;phys=tail+full;assert acyclic(phys) and not residues(full) and is_zero_function(full)
    outs=set(range(187))-{a for a,b in phys};ins=set(range(187))-{b for a,b in phys};assert 131 in outs and 143 in ins
    score=5*q+len(hh);assert score==r.get('score',score) and len(outs-{131})==len(ins-{143})==100-score
    lin=sorted(-b for a,b in full if b<0);lout=sorted(-a for a,b in full if a<0);assert len(lin)==7+q and len(lout)==6+q
    done=score==100
    if done:assert verified_cap(181,full,143,131)
    print(json.dumps({'input_sha256':hashlib.sha256(raw).hexdigest(),'score':score,'q':q,'ordinary':len(hh),'center':r['center'],
                      'optional_arms':optional,'low_in':lin,'low_out':lout,'extra_unfilled_out':sorted(outs-{131}),
                      'extra_unfilled_in':sorted(ins-{143}),'exact_rational_zero':True,'infinite_tail_acyclic':True,
                      'full_cap':done,'actual_edges':full if done else None},indent=2))

if __name__=='__main__':main()

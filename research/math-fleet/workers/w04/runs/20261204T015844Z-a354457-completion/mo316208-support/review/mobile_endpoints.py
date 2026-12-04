"""Independently replay a source143/mobile-sink C181 partial or whole cap."""
import argparse,hashlib,json
from collections import Counter
from pathlib import Path
from paired_audit import context,group,acyclic
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues,verified_cap

def main():
    p=argparse.ArgumentParser();p.add_argument('candidate',type=Path);args=p.parse_args()
    raw=args.candidate.read_bytes();r=json.loads(raw);prefix,tail,O,I,_,outs,ins,_=context()
    rows={}
    for f in (False,True):
        for k in range(1,20):
            for u in range(3*k,187-3*k):
                es=group(u,k,f)
                if f and k==1 and u%2==0:continue
                if all(a in outs and b in ins and b!=143 for a,b in es) and acyclic(prefix+tail+es):
                    rows[u,k,f]=es
    primary=(r['center'],1,True);optional=list(map(tuple,r['optional_rows']));q=sum(f for u,k,f in optional)
    assert primary in rows and all(row in rows and row[1:]!=(1,True) for row in optional)
    assert len(optional)==len(set(optional))==2*q and q<=13
    special=prefix+[e for row in [primary]+optional for e in rows[row]]
    if 'hh_edges' in r:hh=list(map(tuple,r['hh_edges']))
    else:
        counts=Counter(map(tuple,r['edges']));counts.subtract(special);assert min(counts.values())>=0;hh=list(counts.elements())
    assert all(min(e)>=0 for e in hh) and not residues(hh)
    cap=special+hh;assert acyclic(tail+cap) and not residues(cap) and is_zero_function(cap)
    high=set(range(187));freeo=high-{a for a,b in tail+cap};freei=high-{b for a,b in tail+cap}
    score=5*q+len(hh);assert len(freeo)==len(freei)==101-score and score==r.get('score',score)
    assert 143 in freei and 143 not in O
    complete=score==100
    if complete:
        sink,=freeo;source,=freei
        assert sink==r.get('sink',sink) and source==r.get('source',source) and verified_cap(181,cap,source,sink)
    lin={-b for a,b in cap if b<0};lout={-a for a,b in cap if a<0};assert len(lin)==7+q and len(lout)==6+q
    hr=json.loads((Path(__file__).parent/'lower-readiness-highq.json').read_bytes())
    assert {2*k for u,k,f in rows if f and k!=1}==set(hr['optional_in'])
    assert {2*k for u,k,f in rows if not f}==set(hr['optional_out'])
    for s in hr['phases']:assert lin<=set(s['eligible_cap_low_in']) and lout<=set(s['eligible_cap_low_out'])
    print(json.dumps({'input_sha256':hashlib.sha256(raw).hexdigest(),'score':score,'q':q,'ordinary_HH':len(hh),
          'primary_optional_F_optional_R_counts':[sum(f and k==1 for u,k,f in rows),sum(f and k!=1 for u,k,f in rows),sum(not f for u,k,f in rows)],
          'mandatory':primary,'optional':optional,'low_in':sorted(lin),'low_out':sorted(lout),
          'free_high_out':sorted(freeo),'free_high_in':sorted(freei),'source143_already_has_fixed_outgoing':True,
          'any_final_high_sink_distinct_from_source143':True,'full_upper_cap':complete,'exact_rational_zero':True,
          'infinite_tail_acyclic':True,'infinite_tail_cycle_cutoff':482,'lower_start':61,
          'eight_lower_matching_sizes':[s['matching_sizes_by_pair_count'][str(q)] for s in hr['phases']],
          'lower_forests_constructed':0},indent=2))
if __name__=='__main__':main()

"""Replay a candidate against raw C181 slots, literal edges, and an identified joint menu."""
import argparse,hashlib,json
from collections import Counter
from pathlib import Path
from paired_audit import acyclic,context,group
from reciprocal_obstruction import is_zero_function
from reconstruct_general import residues,verified_cap

def main():
    p=argparse.ArgumentParser();p.add_argument('witness',type=Path);p.add_argument('menu',type=Path);p.add_argument('--float-source',action='store_true');a=p.parse_args()
    wb=a.witness.read_bytes();mb=a.menu.read_bytes();r=json.loads(wb);menu=json.loads(mb)
    prefix,tail,O,I,_,out,inc,_=context();sel=list(map(tuple,r['optional_rows']));primary=(r['center'],1,True);jids=r.get('joint_ids',[])
    assert len(jids)==len(set(jids)) and all(type(i) is int and 0<=i<len(menu) for i in jids)
    joints=[list(map(tuple,menu[i]['edges'])) for i in jids]
    assert Counter(e for es in joints for e in es)==Counter(map(tuple,r.get('joint_edges',[])))
    qs=sum(f for u,k,f in sel);assert len(sel)==len(set(sel))==2*qs
    assert primary[0]%2 and all(1<=k<=19 and not(f and k==1) for u,k,f in sel)
    gs=[group(*key) for key in [primary]+sel]
    for es in gs+joints:
        assert all(u in out and v in inc for u,v in es) and not residues(es) and acyclic(prefix+tail+es)
    extra=prefix+[e for es in gs+joints for e in es];q=qs+len(joints)
    if 'hh_edges' in r:hh=list(map(tuple,r['hh_edges']))
    else:
        rest=Counter(map(tuple,r['edges']));rest.subtract(extra);assert min(rest.values())>=0;hh=list(rest.elements())
    assert all(min(e)>=0 for e in hh) and not residues(hh)
    cap=extra+hh;graph=tail+cap;assert acyclic(graph) and is_zero_function(cap) and not residues(cap)
    oo=set(range(187))-{x for x,y in graph};ii=set(range(187))-{y for x,y in graph}
    score=len(hh)+5*qs+sum(len(es)-1 for es in joints)
    assert score==r.get('score',score) and 101-score==len(oo)==len(ii) and (a.float_source or 143 in ii)
    lin=sorted(-b for a,b in cap if b<0);lout=sorted(-a for a,b in cap if a<0)
    assert len(set(lin))==len(lin)==7+q and len(set(lout))==len(lout)==6+q
    phases=json.loads((Path(__file__).parent/'lower-readiness-highq.json').read_bytes())['phases']
    for x in phases:assert set(lin)<=set(x['eligible_cap_low_in']) and set(lout)<=set(x['eligible_cap_low_out'])
    done=score==100
    if done:
        source,=ii;sink,=oo;assert source==r.get('source',source) and sink==r.get('sink',sink) and verified_cap(181,cap,source,sink)
    print(json.dumps({'candidate_sha256':hashlib.sha256(wb).hexdigest(),'menu_sha256':hashlib.sha256(mb).hexdigest(),
         'q_total':q,'q_separate':qs,'joint_sizes':[len(es) for es in joints],'ordinary':len(hh),'score':score,
         'source143_reserved':not a.float_source,'free_high_out':sorted(oo),'free_high_in':sorted(ii),
         'low_in':lin,'low_out':lout,'lower_start61_sizes':[x['matching_sizes_by_pair_count'][str(q)] for x in phases],
         'degree_unique':True,'rational_identity_interpolation':True,'true_bulk_cycle_cutoff':482,'acyclic_through_infinite_bulk':True,
         'complete_upper_cap':done,'full_edges_if_complete':cap if done else None},indent=2))
if __name__=='__main__':main()

"""Check direct upper caps using literal edges, exact rational interpolation and a proved infinite-tail cutoff."""
import argparse,hashlib,json
from collections import Counter
from pathlib import Path
from paired_audit import acyclic,context,group
from reconstruct_general import residues,verified_cap
from reciprocal_obstruction import is_zero_function
HERE=Path(__file__).resolve().parent

def main():
    p=argparse.ArgumentParser();p.add_argument('candidate',type=Path);a=p.parse_args();raw=a.candidate.read_bytes();r=json.loads(raw)
    pre,tail,O,I,_,out,inc,_=context()
    if 'direct_edges' in r:
        center=r['center'];extras=list(map(tuple,r['direct_edges']));cap=pre+group(center,1,True)+extras
    else:
        cap=list(map(tuple,r['edges']));extra=Counter(cap);extra.subtract(pre);assert min(extra.values())>=0
        centers=[u for u in range(3,184,2) if all(extra[e]==1 for e in group(u,1,True))]
        center,=centers;extra.subtract(group(center,1,True));assert min(extra.values())>=0;extras=list(extra.elements())
    prim=group(center,1,True);assert center%2 and all(x in out and y in inc and y!=143 for x,y in prim+extras)
    longs=[(x,y) for x,y in extras if min(x,y)<0];assert all(max(x,y)>=0 and 2<=-min(x,y)<=38 and min(x,y)%2==0 for x,y in longs)
    assert not any(y==-2 for x,y in longs)
    nF=sum(y<0 for x,y in longs);assert len(longs)==2*nF and nF<=13
    assert acyclic(cap+tail) and not residues(cap) and is_zero_function(cap)
    freeo=set(range(187))-{u for u,v in cap+tail};freei=set(range(187))-{v for u,v in cap+tail}
    score=len(extras)-nF;assert score==r.get('score',score) and len(freeo)==len(freei)==101-score and 143 in freei
    if score==100:
        source,=freei;sink,=freeo;assert source==r.get('source',source) and sink==r.get('sink',sink) and verified_cap(181,cap,source,sink)
    print(json.dumps({'candidate_sha256':hashlib.sha256(raw).hexdigest(),'center':center,'low_pairs':nF,'direct_HH':len(extras)-2*nF,'score':score,
                      'low_in':sorted(-v for u,v in cap if v<0),'low_out':sorted(-u for u,v in cap if u<0),'free_high_out':sorted(freeo),'free_high_in':sorted(freei),
                      'rational_interpolation_identically_zero':True,'physical_unique_degrees':True,'true_infinite_tail_acyclic':True,
                      'complete_cap':score==100,'edges_if_complete':cap if score==100 else None},indent=2))
if __name__=='__main__':main()

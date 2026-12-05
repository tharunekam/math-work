"""Independently derive the P1 consequences and minimize each direct physical oversized hull proof."""
import argparse,hashlib,itertools,json,runpy
from collections import Counter,defaultdict
from pathlib import Path

def packed(o):return json.dumps(o,sort_keys=True,separators=(',',':')).encode()
def read(p):return json.loads(Path(p).read_bytes())
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('frontier','native_implications','census','physical','output'):p.add_argument('--'+n,type=Path,required=True)
    a=p.parse_args();g=runpy.run_path(str(a.physical));add,sub,neg,pg,arms=g['add'],g['sub'],g['neg'],g['proj'],g['arms']
    def norm(r,t):return min(arms(r,t)),t
    front=read(a.frontier);bare=dict(front['bare']);cases={(q['support'],q['signed_id']):q for q in front['follow']}
    edges=defaultdict(set)
    for row in read(a.native_implications)['certificates']:
        if row['end'] is None:
            for b,u in row['newFacts']:edges[norm(row['d'],row['t'])].add(norm(b,u))
    def table(facts):
        D=dict(bare);proof=[];todo=list(facts);done=set()
        for r,t in todo:
            k=(r,t)
            if k in done:continue
            done.add(k)
            for u in arms(r,t):
                assert u not in D or D[u]==t
                D[u]=t
            for v in sorted(edges[k]):
                if v not in done and v not in todo:todo.append(v);proof.append([k,v])
        return D,proof
    def direct(D,root):
        target=add(root[0],add(root[1],root[2]))
        w=next(((x,y,D[pg(sub(x,y))])for x,y in itertools.combinations(root,2)if pg(sub(x,y))in D and D[pg(sub(x,y))]!=target),None)
        if not w:return None
        S=list(root);seen=set(S);steps=[]
        for i,x in enumerate(S):
            for y in S[:i]:
                d=pg(sub(x,y))
                if d not in D:continue
                z=sub(D[d],add(x,y))
                if z not in seen:
                    seen.add(z);S.append(z);steps.append([x,y,z])
                    if len(S)==28:return {'noncollinear_known_pair':w,'new_points_by_join':steps,'distinct_points':S}
        return None
    # Work with entire translation orbits as premises. Each native geometry contributes six.
    counts=Counter();case_proofs=[];unique=defaultdict(list);samples={};prefix_checks=0;total=0
    for line in a.census.read_text().splitlines():
        support,sid,trials,status,*tail=map(int,line.split());total+=trials;counts[status]+=1
        if status==0:continue
        assert status==1 and len(tail)==32
        d,t,x,n,*pts=tail;root=[0,d,x];assert n==28 and len(set(pts))==28
        row=cases[support,sid];facts=sorted({norm(r,s)for r,s in row['new_native_facts']})
        assert len(facts)==6
        D,full_inference=table(facts)
        assert all(D[rep]==u for b,u in row['forced_signed_orbits'] for rep in arms(b,u))
        proof=direct(D,root)
        assert proof and proof['distinct_points']==pts
        minimum=[]
        for num in range(7):
            for subfacts in itertools.combinations(facts,num):
                if any(set(prev)<=set(subfacts)for prev in minimum):continue
                dct,consequences=table(subfacts);prefix_checks+=1;h=direct(dct,root)
                if not h:continue
                minimum.append(subfacts);unique[subfacts].append([support,sid])
                if subfacts not in samples:samples[subfacts]={'root':root,'implied_line_derivations':consequences,'direct_proof':h}
        assert minimum
        case_proofs.append({'support':support,'signed_id':sid,'root':root,'full_inference':full_inference,'minimal_orbit_sets':minimum})
    assert counts=={0:659,1:171} and len(case_proofs)==171
    result={'sample':323,'scope':'830 live original native signings with a newly forced P1 signed line',
            'hypothesis_cases':830,'total_third_point_tests':total,'rejected':len(case_proofs),'bounded_survivors':counts[0],
            'minimality_subset_replays':prefix_checks,'distinct_sufficient_clauses':len(unique),
            'arity_distribution':dict(Counter(len(k)for k in unique)),'results':case_proofs,
            'clauses':[{'required_extra_projective_defects':k,'derived_on_cases':unique[k],**samples[k]}for k in sorted(unique,key=lambda v:(len(v),v))],
            'frontier_sha256':hashlib.sha256(a.frontier.read_bytes()).hexdigest(),'search_output_sha256':hashlib.sha256(a.census.read_bytes()).hexdigest(),'ambient_solution':False}
    a.output.write_bytes(packed(result)+b'\n')
    print('Tested',total,'roots; replayed',len(case_proofs),'hulls; found',len(unique),'sufficient conjunctions of arities',result['arity_distribution'])
    print('New unaries',[k for k in unique if len(k)==1])
if __name__=='__main__':main()

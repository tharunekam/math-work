"""Verify physical period deductions and extract sufficient native signed-orbit conjunctions."""
import argparse,hashlib,itertools,json,runpy
from collections import defaultdict
from pathlib import Path
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('frontier','implications','search','mask','nonshort','physical','output'):p.add_argument('--'+name,type=Path,required=True)
    a=p.parse_args();g=runpy.run_path(str(a.physical));add,sub,neg,rep,arms=g['add'],g['sub'],g['neg'],g['proj'],g['arms']
    get=lambda f:json.loads(f.read_bytes());scope=get(a.frontier);bare=dict(scope['bare']);cases={(r['support'],r['signed_id']):r for r in scope['follow']}
    mask=a.mask.read_bytes();assert hashlib.sha256(mask).hexdigest()=='4175352d65ff12fbcff83540ee40b2b02b0832cbd8a4273046a71cd53525d7f8'
    fixed_ns=set(map(int,a.nonshort.read_text().split()));q=defaultdict(set)
    norm=lambda r,t:(min(arms(r,t)),t)
    for z in get(a.implications)['certificates']:
        if z['end'] is None:
            for d,t in z['newFacts']:q[norm(z['d'],z['t'])].add(norm(d,t))
    def build(premises):
        facts=dict(bare);todo=list(premises);used=set();der=[]
        for r,t in todo:
            if (r,t) in used:continue
            used.add((r,t))
            for d in arms(r,t):
                assert d not in facts or facts[d]==t;facts[d]=t
            for v in q[r,t]:
                if v not in todo:todo.append(v);der.append([[r,t],v])
        return facts,der
    def rerun(facts,seed,moves):
        ns=fixed_ns|{r for r,t in facts.items()if t}|{rep(t)for t in facts.values()if t}
        def nonline(tri):
            t=add(add(*tri[:2]),tri[2])
            for x,y in itertools.combinations(tri,2):
                r=rep(sub(x,y));idx=2187*r+t
                if r in facts and facts[r]!=t:return ['assigned',r,facts[r],t]
                if t==0 and r in ns:return ['nonshort',r]
                if mask[idx//8]>>(idx%8)&1:return ['negative-cell',r,t]
        w=nonline(seed)
        if w is None:return None
        pts=list(seed);seen=set(pts);steps=[]
        def insert(x):
            if x not in seen:pts.append(x);seen.add(x);return True
            return False
        def close():
            for i,x in enumerate(pts):
                for y in pts[:i]:
                    r=rep(sub(x,y))
                    if r in facts:
                        z=sub(facts[r],add(x,y))
                        if insert(z):steps.append(['join',x,y,z])
                        if len(seen)>=28:return True
            return False
        for d,tops in moves:
            if close():break
            if any(x not in seen or sub(x,d)not in seen for x in tops):return None
            assert len(set(tops))==len(tops) and len(tops)in (3,4)
            reason=['four-points']if len(tops)==4 else nonline(tops)
            if not reason:return None
            old=pts[:];steps.append(['period',d,tops,reason])
            for x in old:
                insert(add(x,d));insert(sub(x,d))
                if len(seen)>=28:break
            if len(seen)>=28:break
        if len(seen)<28 and not close():return None
        return {'seed':seed,'seed_noncollinearity':w,'physical_steps':steps,'distinct_28':pts[:28]}
    details=[];sparse=defaultdict(list);samples={};total=0;allrows=[]
    for line in a.search.read_text().splitlines():
        vals=list(map(int,line.split()));support,sid,trials,status=vals[:4];total+=trials;allrows.append([support,sid,trials,status])
        if not status:continue
        d,t,x,k=vals[4:8];offset=8;moves=[]
        for _ in range(k):
            r,c=vals[offset:offset+2];tops=vals[offset+2:offset+2+c];offset+=2+c;moves.append((r,tops))
        original=vals[offset:];assert len(set(original))==28
        row=cases[support,sid];allfacts=sorted({norm(r,t)for r,t in row['new_native_facts']});assert len(allfacts)==6
        full,der=build(allfacts);proof=rerun(full,[0,d,x],moves);assert proof
        best=[]
        for n in range(7):
            for fs in itertools.combinations(allfacts,n):
                if any(set(prev)<=set(fs)for prev in best):continue
                tab,derive=build(fs);p=rerun(tab,[0,d,x],moves)
                if not p:continue
                best.append(fs);sparse[fs].append([support,sid]);samples.setdefault(fs,{'derive':derive,'proof':p})
        details.append({'support':support,'signed_id':sid,'forced_orbits':row['forced_signed_orbits'],'minimal_native_premises':best,'original_hull_order':original,'full_orbit_derivations':der,'verified_full_proof':proof})
    assert len(cases)==len(allrows)==613 and len(details)==4
    out={'sample':323,'cases_tested':len(allrows),'third_point_tests':total,'newly_excluded':len(details),'bounded_unclassified':len(allrows)-len(details),
         'per_case_results':allrows,'positive_obstructions':details,'distinct_new_clauses':len(sparse),'clauses':[{'required_extra_projective_defects':f,'signed_hosts':sparse[f],**samples[f]}for f in sorted(sparse)],
         'source_output_sha256':hashlib.sha256(a.search.read_bytes()).hexdigest(),'ambient_solution':False}
    a.output.write_text(json.dumps(out,separators=(',',':'),sort_keys=True)+'\n')
    print(total,'tests;',len(details),'independent 28-point period obstructions;',len(sparse),'sufficient conjunctions',list(sparse))
if __name__=='__main__':main()

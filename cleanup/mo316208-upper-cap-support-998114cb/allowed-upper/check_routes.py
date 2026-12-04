"""Deterministic degree-valid synthetic fixtures for the wiring reader. They have no neutrality guarantee."""
import json
from fractions import Fraction
from pathlib import Path
from replay_allowed import BASE,checker,extract_upper,selected_records

def fixture(U):
    C=70;sink=0
    out,ins=checker.slot_sets(C)
    # Express boundary components independently in final Q-translate coordinates.
    outY={C-u for u in out};inY={C-u for u in ins}
    up=[-192,-184,-190,-182];down=[-191,-183,-175]
    frozen={8*j+a:8*j+b for j in range(-80,1) for a,b in checker.Q}
    starts=[(-2,-2),(-4,-4)];ends=[(sink,sink),(-1,-1),(-4,-4)]
    mids=[];toward_down={}
    for y in sorted(inY|set(up)):
        v=y
        while v not in outY and v not in down:v=frozen[v]
        a=C-y;b=C-v
        if y in up:
            assert v in outY and b!=sink;starts.append((up.index(y),b))
        elif v in down:toward_down[down.index(v)]=(a,None)
        elif b==sink:ends[0]=(a,sink)
        else:mids.append((a,b))
    starts=starts[:2]+sorted(starts[2:])
    ends+= [toward_down[i] for i in range(3)]
    assert len(mids)>6
    es=[]
    for i,v in enumerate(U):
        seq=[starts[i],*([mids[i]] if i else [mids[0],*mids[6:]]),ends[v]]
        es.extend((a[1],b[0]) for a,b in zip(seq,seq[1:]))
    return C,sink,es
def main():
    maps=json.loads((BASE/'allowed_maps.json').read_bytes());fixtures=0;paths=0;rejections=0
    for u in maps:
        C,z,es=fixture(u)
        assert extract_upper(C,es,z)==u
        try:checker.degree_check({'C':C,'edges':es,'sink':z})
        except ValueError as e:assert 'nonzero rational pole' in str(e)
        else:raise AssertionError('unexpectedly neutral fixture')
        for r in selected_records(u):
            try:checker.finite_orbit(C,es,z,r)
            except ValueError as e:assert 'cost ' in str(e)
            else:raise AssertionError('unexpected zero-cost fixture')
            paths+=1
        try:extract_upper(C,es[:-1],z)
        except ValueError:rejections+=1
        else:raise AssertionError('missing edge was accepted')
        fixtures+=1
    print(json.dumps({'status':'routing, rejection and full finite graph traversal checks passed','synthetic_non_neutral_maps':fixtures,'full_synthetic_permutation_traversals_stopping_at_cost_check':paths,'broken_route_rejections':rejections,'actual_zero_cost_caps':0}))
if __name__=='__main__':main()

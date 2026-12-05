"""Verify a globally minimal cover of all 48 labelled deletion constraints."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
audit = run_path(str(here/'convex-check.py'))
cases = [(k,d) for k in range(1,4) for d in range(16)]
blockers = [(k,d) for k in range(1,4) for d in (7,15)]

def forced(case, deleted):
    return {a-int(deleted<a):sgn for a,sgn in audit['TURNS'][case].items()
            if not a<=deleted<=a+2}

def verify_list(points):
    stats = audit['check_geometry'](points)
    vertices = range(15)
    signs = {q: 1 if audit['area'](*(points[i] for i in q))>0 else -1
             for q in combinations(vertices,3)}
    for ordered in combinations(vertices,4):
        values = [signs[t] for t in combinations(ordered,3)]
        assert sum(a!=b for a,b in zip(values,values[1:]))<=1
    chain_ends = {}
    chains = {}
    for size,sign in ((3,1),(4,1),(4,-1),(5,1),(5,-1),(6,-1)):
        rows=[s for s in combinations(vertices,size) if all(signs[t]==sign for t in zip(s,s[1:],s[2:]))]
        chains[size,sign]=rows
        chain_ends[size,sign]={(s[0],s[-1]) for s in rows}
    assert not chains[5,1] and not chains[6,-1]
    assert chain_ends[4,-1].isdisjoint(chain_ends[4,1])
    assert chain_ends[5,-1].isdisjoint(chain_ends[3,1])
    cap=next(s for s in chains[5,-1] if all(signs[t]==-1 for t in combinations(s,3)))
    turns=[signs[i,i+1,i+2] for i in range(13)]
    covered=[key for key in cases if all(turns[a]==v for a,v in forced(*key).items())]
    return dict(turn_word=sum(1<<i for i,v in enumerate(turns) if v>0),covers=covered,
                negative_five=cap,convex_six_count=stats['hull_size_for_six']['6'],
                max_coordinate_abs=max(abs(v) for p in points for v in p))

def main():
    raw=(here/'six-lists.json').read_bytes()
    src=json.loads(raw)
    records=[]
    for m,points in zip(src['maps'],src['coordinates'],strict=True):
        a,b,c,d=(m[k] for k in 'ABCD')
        assert a*d-b*c!=0 and a*c+b*d==0 and a*a+b*b==c*c+d*d
        projected=sorted((a*x+b*y,c*x+d*y) for x,y in src['seed'])
        assert projected==list(map(tuple,points))
        row=verify_list(points)
        assert row['turn_word']==m['word']
        records.append(row)
    assert len(records)==6 and set().union(*(set(r['covers']) for r in records))==set(cases)
    conflicts=[]
    for a,b in combinations(blockers,2):
        a_turns,b_turns=forced(*a),forced(*b)
        i=next(i for i in sorted(a_turns.keys()&b_turns.keys()) if a_turns[i]!=b_turns[i])
        conflicts.append(dict(left=a,right=b,start=i,left_sign=a_turns[i],right_sign=b_turns[i]))
    assert len(conflicts)==15
    result=dict(input_sha256=sha256(raw).hexdigest(),globally_minimal_ordered_lists=6,
                cases_covered=48,pairwise_incompatible_cases=blockers,conflicts=conflicts,lists=records)
    (here/'six-cover.json').write_text(json.dumps(result,indent=2)+'\n')
    print('six lists, 48 cases, 15 incompatible pairs',[(r['turn_word'],len(r['covers'])) for r in records])
if __name__=='__main__':
    main()

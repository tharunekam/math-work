"""Build-only controls for the archived-map selector and joint partial routing."""
from itertools import permutations
import json
from pathlib import Path
import numpy as np
from allowed_arc_search import (EXITS, MAP_FILE, ROOT, SOURCES, build, chain_domains,
                                validated_maps)


def main():
    maps = validated_maps(json.loads(MAP_FILE.read_bytes()))
    # Each implication holds individually. A single selector must support both.
    conflict = next((i,j,k,l) for i,k in permutations(range(6),2)
                    for j,l in permutations(range(6),2)
                    if any(u[i]==j for u in maps) and any(u[k]==l for u in maps)
                    and not any(u[i]==j and u[k]==l for u in maps))
    i,j,k,l = conflict
    partial = {SOURCES[i]:100,200:EXITS[j],SOURCES[k]:EXITS[l]}
    *_,initial = chain_domains(partial,{100},{200},maps)
    assert (100,200) not in initial
    del partial[SOURCES[k]]
    *_,initial = chain_domains(partial,{100},{200},maps)
    assert (100,200) in initial
    complete = {SOURCES[k]:EXITS[j] for k,j in enumerate(maps[1])}
    _,_,_,eligible,_ = chain_domains(complete,set(),set(),maps)
    assert eligible==[1]
    *_,initial = chain_domains({101:100},{100},{101},maps)
    assert (100,101) not in initial

    cores = json.loads((ROOT/"triage-upper/eight-corrections.json").read_bytes())
    fixtures = [(90,0,0,None)]
    fixtures.extend((*core["first_partial"],i) for i,core in enumerate(cores))
    fixtures.append((90,4,0,0))
    summaries = []
    for C,shift,sink,core in fixtures:
        problem, arcs, selectors, info = build(C,shift,sink,maps,core)
        constraint = problem["constraints"]
        M = constraint.A.tocsr()
        # Check actual assembled coefficients, including the inverse direction.
        np.testing.assert_array_equal(M[0:1,selectors].toarray(),np.ones((1,30)))
        assert constraint.lb[0]==constraint.ub[0]==1
        np.testing.assert_array_equal(problem["integrality"][selectors],np.ones(30))
        for j in range(6):
            row = M[j+1:j+2,:].toarray().ravel()
            np.testing.assert_array_equal(row[selectors],[-u.index(j) for u in maps])
            assert constraint.lb[j+1]==constraint.ub[j+1]==0
            assert np.count_nonzero(row>0)==1 and max(row)==1
        for k,v in enumerate(selectors):
            assert problem["bounds"].ub[v]==int(k in info["eligible_maps"])
        summaries.append({k:info[k] for k in ("C","shift","sink","core_id","arcs","variables","constraints")})
    print(json.dumps({"status":"pass","simultaneous_pair_conflict":conflict,
                      "nonoriginal_map_selected":1,"build_only":True,"models":summaries},sort_keys=True))


if __name__=="__main__":
    main()

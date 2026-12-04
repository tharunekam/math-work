"""Topology, unrestricted source-domain and archival-branch controls. No cap solve."""
from collections import Counter
from itertools import permutations
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import any_circuit_search as any_cap
from any_circuit_search import IN5,OUT5,MAP_FILE,build,free_chains,load_engine,validated_maps
from arc_search import propagate


def project(u):
    assert u[1]!=2
    return tuple(u[1] if u[i]==2 else u[i] for i in IN5)


def toy(cp,detached):
    # One pre-completed path has its source and exit on the same chain.
    # The five surviving paths have identity index order, outside the archive.
    starts=[0,1,2,3,4]
    ends=[0,5,6,7,8]
    model=cp.CpModel()
    yes=model.new_bool_var("yes")
    model.add(yes==1)
    real=[(2,6),(3,7),(4,8)]
    real.extend([(1,5),(9,10),(10,9)] if detached else [(1,9),(9,10),(10,5)])
    circuit=[(a,b,yes) for a,b in real]
    v={}
    for j,a in enumerate(ends):
        for i,b in enumerate(starts):
            if a!=b:
                v[j,i]=model.new_bool_var(f"close_{j}_{i}")
                circuit.append((a,b,v[j,i]))
    assert len(v)==24
    model.add_circuit(circuit)
    solver=cp.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.max_time_in_seconds=2
    status=solver.solve(model)
    assert status==(cp.INFEASIBLE if detached else cp.OPTIMAL)
    if not detached:
        chosen=[(j,i) for (j,i),x in v.items() if solver.value(x)]
        assert len(chosen)==5 and len({i for j,i in chosen})==len({j for j,i in chosen})==5
    return solver.status_name(status)


def main():
    cp,_=load_engine()
    maps=validated_maps(json.loads(MAP_FILE.read_bytes()))
    all_u=list(permutations(range(6)))
    valid=[u for u in all_u if u[1]!=2]
    fibers=Counter(project(u) for u in valid)
    assert len(valid)==600 and len(fibers)==120 and set(fibers.values())=={5}
    assert len({project(u) for u in maps})==6
    assert tuple(OUT5) not in {project(u) for u in maps}
    C,shift,sink=90,0,10
    model,arcs,variables,virtual,info=build(C,shift,sink,None,cp)
    comp,nc,starts,ends,outs,ins=free_chains(C,shift,sink,None)
    unrestricted=sorted((a,b) for a in outs for b in ins if a!=b and comp[a]!=comp[b])
    assert arcs==propagate(unrestricted)[0]
    expected=Counter((comp[a],comp[b],v.index) for (a,b),v in zip(arcs,variables))
    for j,a in zip(OUT5,ends):
        for i,b in zip(IN5,starts):
            if a!=b:expected[a,b,virtual[j,i].index]+=1
    assert sum(r.has_circuit() for r in model.proto.constraints)==1
    record=model.proto.constraints[len(model.proto.constraints)-1].circuit
    assert expected==Counter(zip(record.tails,record.heads,record.literals))
    assert {n for a,b,_ in expected for n in (a,b)}==set(range(nc))
    assert all(v.name.startswith(("hh_","pole_","close_")) for v in model.proto.variables)
    # Test only the persistence/dispatch branch here. The stub supplies an
    # unrouted fixture; it is neither saved outside this directory nor certified.
    unarchived=next(u for u in valid if u not in maps)
    runinfo={"C":C,"shift":shift,"sink":sink,"core_id":None,"cap_full_replay":False}
    with TemporaryDirectory() as d:
        p=Path(d)/"mock"
        with patch.object(any_cap,"check_physical",return_value=(list(unarchived),list(project(unarchived)))):
            any_cap.save_incumbent(runinfo,p,[])
        assert p.with_suffix(".upper.json").exists() and not p.with_suffix(".replay.json").exists()
        assert runinfo["in_archived_30"] is False and runinfo["cap_full_replay"] is False
    print(json.dumps({"status":"pass","model":info,"six_port_permutations":720,
                      "physical_compatible_six_port_permutations":600,"physical_wirings":120,
                      "archived_physical_wirings":6,"lifts_per_physical_wiring":5,
                      "outside_archive_persistence_stub":"pass",
                      "nonarchived_toy":toy(cp,False),"detached_toy":toy(cp,True),
                      "physical_cap_solves":0},sort_keys=True))


if __name__=="__main__":main()

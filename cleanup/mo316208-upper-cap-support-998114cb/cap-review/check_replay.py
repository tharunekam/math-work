"""Replay-checker controls: known neutral tile, malformed inputs, full nonneutral fixture."""
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from cap_replay_review import Q, U, SELECTED_DIGEST, degree_check, finite_orbit, partial_fractions, route_upper, slot_sets


def rejects(function, needle):
    try:
        function()
    except ValueError as err:
        assert needle in str(err), (needle,str(err))
        return
    raise AssertionError(f"accepted control expected to reject for {needle}")


def synthetic():
    C = 31
    outs, ins = slot_sets(C)
    out_y = {C-u for u in outs}
    in_y = {C-u for u in ins}
    up = [-192,-184,-190,-182]
    down = [-191,-183,-175]
    terminals = out_y | set(down)
    graph = {8*j+a:8*j+b for j in range(-60,1) for a,b in Q}
    def end(y):
        while y not in terminals: y=graph[y]
        return y
    ups = [C-end(y) for y in up]
    dns = [next(C-u for u in in_y if end(u)==d) for d in down]
    chains = sorted((C-y,C-end(y)) for y in in_y if end(y) in out_y)
    def stitch(start,finish,path):
        edges = []
        for a,b in path:
            edges.append((start,a))
            start = b
        if finish is not None: edges.append((start,finish))
        return edges
    es = stitch(-2,None,chains[:-1]) + stitch(-4,-1,chains[-1:])
    es += [(ups[0],dns[0]),(ups[1],dns[1]),(ups[2],-4),(ups[3],dns[2])]
    sink = chains[-2][1]
    return C, es, sink


def main():
    tile = [(-4,6),(-2,10),(4,0),(7,9),(9,-1),(11,13),(12,8),(13,7),(14,-4),(16,4),(20,16)]
    assert not partial_fractions(tile)
    assert partial_fractions(tile[:-1])
    C,edges,sink = synthetic()
    assert route_upper(C,edges,sink)==U
    def degree(es,**kw): return degree_check({"C":C,"edges":es,**kw})
    bad = [
        ([(1,1)], "self-loop"),
        ([(-2,-1)], "low-to-low"),
        ([(0,1),(0,2)], "duplicate directed slot"),
        ([(0,1),(2,1)], "duplicate directed slot"),
        ([(-3,2)], "low outgoing slots"),
        ([(False,1)], "noninteger endpoint"),
        ([e for e in edges if e[1]!=-4], "low incoming slots"),
        ([(a,1000 if i==0 else b) for i,(a,b) in enumerate(edges)], "high incoming slots"),
        (edges, "nonzero rational pole coefficients"),
    ]
    for es,msg in bad: rejects(lambda:degree(es),msg)
    rejects(lambda:degree(edges,sink=sink+1),"reported sink")
    swapped = edges[:]
    a,b = swapped[-4]
    c,d = swapped[-3]
    swapped[-4],swapped[-3] = (a,d),(c,b)
    rejects(lambda:route_upper(C,swapped,sink),"upper routing")
    # Bypass an interior part of the low2 path and close its middle subpath.
    cycled = edges[:]
    a,b = cycled[0]
    c,d = cycled[3]
    cycled[0],cycled[3] = (a,d),(c,b)
    rejects(lambda:route_upper(C,cycled,sink),"outside six anchored walks")
    menu_bytes = (ROOT/"cap_replay_review_input.json").read_bytes()
    assert sha256(menu_bytes).hexdigest()==SELECTED_DIGEST
    records = json.loads(menu_bytes)["selected"]
    for r in records:
        rejects(lambda:finite_orbit(C,edges,sink,r),"cost")
    print(json.dumps({"status":"pass","neutral_tile_exact_poles":True,
                      "damaged_tile_nonzero":True,"fixture_C":C,"fixture_wiring":U,
                      "full_finite_paths_passed_degree_and_coverage":len(records),
                      "full_finite_paths_rejected_nonzero_cost":len(records),
                      "malformed_or_nonneutral_cases_rejected":len(bad)+3,
                      "selected_sha256":SELECTED_DIGEST},sort_keys=True))


if __name__=="__main__": main()

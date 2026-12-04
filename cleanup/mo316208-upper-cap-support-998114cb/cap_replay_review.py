"""Independent replay for the fixed forward MO316208 physical upper cap.

Usage: python cap_replay_review.py candidate.json [selected-48-abstract.json]
A candidate has integer C, edges in reflected coordinates (negative = fixed
low label), and optionally sink (a high offset). Success emits all 48 paths.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


Q = ((10, -2), (-3, 11), (-10, 18), (25, -17),
     (7, 5), (4, 8), (3, 9), (0, 12))
U = [0, 1, 3, 4, 2, 5]
SELECTED_DIGEST = "1030d9e918cc38256ecc3a796b9aab58390572939916a0599d703061f18a55d6"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def slot_sets(C):
    return [set(u for e in Q for u in range(C - e[k] - 8, -1, -8))
            for k in (0, 1)]


def partial_fractions(edges):
    charges = defaultdict(Fraction)
    for a, b in edges:
        if a >= 0 and b >= 0:
            charges[a + b] += Fraction(1, b - a)
        else:
            u, label, sign = (a, -b, 1) if a >= 0 else (b, -a, -1)
            charges[2*(u + label)] += Fraction(sign, label)
            charges[2*(u - label)] -= Fraction(sign, label)
    return {p:str(q) for p,q in sorted(charges.items()) if q}


def degree_check(candidate):
    C = candidate["C"]
    check(type(C) is int and C >= 25, "C must be an integer at least 25")
    edges = [tuple(e) for e in candidate["edges"]]
    outgoing, incoming = {}, set()
    for a, b in edges:
        check(type(a) is int and type(b) is int, "noninteger endpoint")
        check(a != b and not (a < 0 and b < 0), "self-loop or low-to-low edge")
        check(a not in outgoing and b not in incoming, "duplicate directed slot")
        outgoing[a] = b
        incoming.add(b)
    check({-a for a in outgoing if a < 0} == {2, 4}, "low outgoing slots")
    check({-b for b in incoming if b < 0} == {1, 4}, "low incoming slots")
    out, inc = slot_sets(C)
    used_out = {a for a in outgoing if a >= 0}
    check({b for b in incoming if b >= 0} == inc, "high incoming slots")
    check(used_out <= out and len(out - used_out) == 1, "high outgoing slots/sink")
    sink, = out - used_out
    check(candidate.get("sink", sink) == sink, "reported sink differs")
    residues = partial_fractions(edges)
    check(not residues, f"nonzero rational pole coefficients {residues}")
    return C, edges, sink


def route_upper(C, edges, sink):
    # In coordinates relative to the final bulk translate, y=C-u is high.
    # Separate the input and output at shared low label 4.
    hi = lambda y: ("H", y)
    low_in = lambda i: ("LI", i)
    low_out = lambda i: ("LO", i)
    cap = {(hi(C-a) if a >= 0 else low_out(-a)):
           (hi(C-b) if b >= 0 else low_in(-b)) for a,b in edges}
    # The four upper and three lower cuts lie on orbit representatives. The
    # -60 cutoff supplies additional bulk below the cuts for bounded probing.
    nxt = {hi(8*j+a): hi(8*j+b) for j in range(-60,1) for a,b in Q}
    check(set(nxt).isdisjoint(cap), "cap shares outgoing slot with bulk")
    nxt.update(cap)
    starts = [low_out(2),low_out(4),hi(-192),hi(-184),hi(-190),hi(-182)]
    exits = [hi(C-sink),low_in(1),low_in(4),hi(-191),hi(-183),hi(-175)]
    used = set()
    result = []
    for x in starts:
        while x not in exits:
            check(x not in used and x in nxt, f"upper chain collides, cycles or is open at {x}")
            used.add(x)
            x = nxt[x]
        result.append(exits.index(x))
    check(result == U, f"upper routing {result} differs from target {U}")
    check(set(cap) <= used, "cap edges outside six anchored walks")
    return result


def finite_orbit(C, edges, sink, record):
    t, m = record["t"], record["m"]
    n = t+C+8*m
    def actual(v):
        return -v if v < 0 else n-v
    all_edges = [tuple(e) for e in record["lower"]["edges"]]
    all_edges.extend((t+8*j+a,t+8*j+b) for j in range(m+1) for a,b in Q)
    all_edges.extend((actual(a),actual(b)) for a,b in edges)
    starts = {a for a,b in all_edges}
    ends = {b for a,b in all_edges}
    vertices = set(range(1,n+1))
    source = record["lower"]["source"]
    check(len(all_edges) == n-1, f"{t,m} wrong edge count")
    check(starts == vertices - {n-sink} and ends == vertices - {source}, f"{t,m} wrong degrees")
    nxt = dict(all_edges)
    path, visited = [source], {source}
    while path[-1] in nxt:
        y = nxt[path[-1]]
        check(y not in visited, f"{t,m} directed cycle")
        path.append(y)
        visited.add(y)
    check(visited == vertices and path[-1] == n-sink, f"{t,m} isolated component or wrong sink")
    cost = sum((Fraction(1,a*a-b*b) for a,b in zip(path,path[1:])),Fraction())
    check(cost == 0, f"{t,m} cost {cost}")
    return {"t":t,"m":m,"n":n,"source":source,"sink":n-sink,"cost":"0","path":path}


def replay(candidate, menu_file):
    C, edges, sink = degree_check(candidate)
    wiring = route_upper(C, edges, sink)
    menu_bytes = menu_file.read_bytes()
    check(sha256(menu_bytes).hexdigest() == SELECTED_DIGEST, "wrong selected-48 input digest")
    menu = json.loads(menu_bytes)
    records = menu["selected"]
    check(len(records)==48 and {(r["t"],r["m"]) for r in records}
          == {(t,m) for t in range(22,30) for m in range(2,8)}, "missing phase/spin")
    paths = [finite_orbit(C,edges,sink,r) for r in records]
    check({r["n"] for r in paths}==set(range(C+38,C+86)), "base window")
    return {"C":C,"sink_offset":sink,"wiring":wiring,"zero_poles":True,
            "selected_sha256":SELECTED_DIGEST,"finite_orbits":paths}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("selected",type=Path,nargs="?",
                        default=Path(__file__).with_name("cap_replay_review_input.json"))
    args = parser.parse_args()
    print(json.dumps(replay(json.loads(args.candidate.read_bytes()),args.selected)))

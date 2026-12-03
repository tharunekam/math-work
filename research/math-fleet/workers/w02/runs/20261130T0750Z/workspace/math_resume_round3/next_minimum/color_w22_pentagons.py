"""Finite five-color certificate search and edge verification for W22 only."""
import json
import subprocess
import sys
import tempfile
import time
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from enumerate_w22_pentagons import HERE, WITNESS, EXPECTED_SHA256

CERTIFICATES = HERE / "W22_SINGLE_CERTIFICATES.json"


def instance():
    raw = WITNESS.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_SHA256
    data = json.loads(raw)
    n = data["vertices"]
    adjacency = [set() for _ in range(n)]
    for u, v in data["edges"]:
        adjacency[u].add(v)
        adjacency[v].add(u)
    cycles = [list(subset) for subset in combinations(range(n),5)
              if all(len(adjacency[u].intersection(subset)) == 2 for u in subset)]
    assert len(cycles) == 600
    return adjacency, data["five_coloring"], cycles


def target(adjacency, cycle):
    d = frozenset(cycle)
    cycle_mask = sum(1 << v for v in d)
    singles = [1 << v for v in cycle]
    pairs = sorted(sum(1 << v for v in adjacency[u] & d) for u in cycle)
    assert len(set(pairs)) == 5
    states = []
    marked = []
    for v, row in enumerate(adjacency):
        if v in d:
            marked.append(len(states)); states.append((v,-1))
            continue
        old = sum(1 << w for w in row & d)
        options = [0] if old==0 else (singles if old.bit_count()==1 else pairs)
        marked.append(len(states)+options.index(old))
        states.extend((v, mask) for mask in options)
    edges = []
    for i,(u,first) in enumerate(states):
        for j in range(i):
            v,second=states[j]
            if first==-1:
                adjacent = v in adjacency[u] if second==-1 else bool(second & (1<<u))
            elif second==-1:
                adjacent = bool(first & (1<<v))
            else:
                adjacent = v in adjacency[u] and first & second == 0
            if adjacent: edges.append((j,i))
    return len(states), edges, marked


def check_record(record, graph, base):
    n, edges, marked = graph
    if "colors" not in record:
        return
    c = list(map(int,record["colors"]))
    assert len(c)==n and all(0<=a<5 for a in c)
    assert all(c[u]!=c[v] for u,v in edges)
    if record["marked_status"]==1:
        assert [c[i] for i in marked] == base


def search():
    adjacency, base, cycles = instance()
    deadline = time.monotonic()+165
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        binary = Path(temp)/"color"
        subprocess.run(["g++","-std=c++17","-O2",str(HERE/"bounded_color.cpp"),"-o",str(binary)],
                       check=True,timeout=20)
        solver=subprocess.Popen([str(binary)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
        records=[]
        try:
            for cycle in cycles:
                if time.monotonic()>=deadline: break
                graph=target(adjacency,cycle)
                n,edges,marked=graph
                fixed=[-1]*n
                for u,i in enumerate(marked):fixed[i]=base[u]
                payload=[n,len(edges),*(x for pair in edges for x in pair),*fixed]
                solver.stdin.write(" ".join(map(str,payload))+"\n")
                solver.stdin.flush()
                result=list(map(int,solver.stdout.readline().split()))
                a,b,*c=result
                record={"cycle":cycle,"marked_status":a,"free_status":b}
                if c: record["colors"]="".join(map(str,c))
                check_record(record,graph,base)
                records.append(record)
        finally:
            solver.stdin.close(); solver.wait(timeout=3)
    report={"source_sha256":EXPECTED_SHA256,"palette_size":5,"state_order":
            "Host labels ascending. A cycle vertex has one state. Exterior states are ascending masks of their cycle footprints (singleton or independent pair), with bit v denoting original vertex v.",
            "status_codes":{"1":"five-color certificate","0":"exhausted within cap","-1":"limit reached","-2":"not attempted"},
            "bounds":{"total_seconds_including_compilation":165,"marked_nodes":32000,
                      "marked_milliseconds":50,"free_nodes":90000,"free_milliseconds":125},
            "cycles":records}
    CERTIFICATES.write_text(json.dumps(report,separators=(",",":"))+"\n")
    return report


def verify(report):
    adjacency,base,cycles=instance()
    assert report["source_sha256"]==EXPECTED_SHA256
    records=report["cycles"]
    assert len(records)<=600
    assert [r["cycle"] for r in records]==cycles[:len(records)]
    for record in records:
        graph=target(adjacency,record["cycle"])
        check_record(record,graph,base)
    counts=Counter((r["marked_status"],r["free_status"]) for r in records)
    return {"all_cycles":len(cycles),"attempted":len(records),"verified_colorings":sum("colors" in r for r in records),
            "supplied_base_colorings_extended":sum(r["marked_status"]==1 for r in records),
            "total_seconds_cap":165,"outcome_counts":{str(key):v for key,v in sorted(counts.items())}}


if __name__=="__main__":
    data=json.loads(CERTIFICATES.read_text()) if "--verify" in sys.argv else search()
    print(json.dumps(verify(data),indent=2))

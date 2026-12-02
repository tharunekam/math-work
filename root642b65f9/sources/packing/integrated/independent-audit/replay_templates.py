#!/usr/bin/env python3
"""Independent check of compact side-labelled A350417 orientation templates."""
import argparse
import hashlib
import json
from pathlib import Path


def verify(traces, templates):
    assigned = []
    forks = leaves = 0
    for template in templates:
        width = template["width"]
        undirected = {tuple(e) for e in template["edges"]}
        assert len(undirected) == len(template["edges"])
        assert all(type(a) is int and type(b) is int and 0 < a < b < width for a,b in undirected)
        vertices = set()

        def go(node, oriented):
            nonlocal forks, leaves
            assert isinstance(node, list)
            if len(node) == 1:
                chain = node[0]
                assert isinstance(chain, list) and chain
                assert all(type(s) is int and 0 < s < width for s in chain)
                vertices.update(chain)
                assert all((a,b) in oriented for a,b in zip(chain,chain[1:]))
                assert sum(chain) > width
                leaves += 1
                return
            assert len(node) == 4
            a,b,left,right = node
            assert tuple(sorted((a,b))) in undirected
            vertices.update((a,b))
            forks += 1
            go(left,oriented|{(a,b)})
            go(right,oriented|{(b,a)})

        go(template["tree"],set())
        for ordinal in template["terminal_ordinals"]:
            assert type(ordinal) is int and 0 <= ordinal < len(traces)
            assigned.append(ordinal)
            trace = traces[ordinal]
            assert trace["width"] <= width
            jobs = {s:b["time"] for b in trace["batches"] for s in b["sides"]}
            assert vertices <= jobs.keys()
            for a,b in undirected:
                assert a in jobs and b in jobs
                y = max(jobs[a],jobs[b])
                assert y < min(jobs[a]+a,jobs[b]+b,trace["residual_target"])
    assert sorted(assigned) == list(range(len(traces)))
    assert leaves == forks + len(templates)
    return {"templates":len(templates),"assigned_traces":len(assigned),"forks":forks,"leaves":leaves}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("traces",type=Path)
    parser.add_argument("templates",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    assert __debug__
    traces=json.loads(args.traces.read_text());templates=json.loads(args.templates.read_text())
    result=verify(traces,templates)
    broken=json.loads(args.templates.read_text())
    broken[0]["terminal_ordinals"].append(broken[0]["terminal_ordinals"][0])
    rejected=False
    try: verify(traces,broken)
    except AssertionError: rejected=True
    assert rejected
    result.update({"status":"ALL_COMPACT_TEMPLATES_INDEPENDENTLY_REPLAYED", "trace_sha256":hashlib.sha256(args.traces.read_bytes()).hexdigest(),"template_sha256":hashlib.sha256(args.templates.read_bytes()).hexdigest(),"replay_source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),"duplicate_assignment_control_rejected":True,"scope":"All listed traces geometrically impossible; exhaustive enumeration remains separate."})
    args.output.write_text(json.dumps(result,indent=2)+"\n");print(json.dumps(result))


if __name__=="__main__": main()

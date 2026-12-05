"""Verify the literal terminal presentations of one deterministic 25-cell shard."""
import hashlib
import json
from pathlib import Path
import re
import sys


def verify(file):
    with file.open("rb") as source:
        h=hashlib.sha256(); counts={}
        for line in source:
            h.update(line)
            assert line.startswith(b"core ")
            faces=[int(x) for x in line.strip()[5:].split(b",") if x]
            assert 0<len(faces)<=25 and len(set(faces))==len(faces)
            assert all(x.bit_count()==4 and x.bit_length()<=12 for x in faces)
            incidences={}; pivots={}
            for top in faces:
                row={top^(1<<i) for i in range(top.bit_length()) if top>>i&1}
                for t in row:incidences[t]=incidences.get(t,0)+1
                while row:
                    pivot=max(row)
                    if pivot not in pivots:pivots[pivot]=row;break
                    row=row^pivots[pivot]
                assert row
            assert min(incidences.values())>=2
            root=sorted(t>>1 for t in faces if t&1)
            assert root==[14,22,26,28,97,161,193,224]
            counts[len(faces)]=counts.get(len(faces),0)+1
        return counts,h.hexdigest()


if __name__=="__main__":
    directory=Path(sys.argv[1]);piece=int(sys.argv[2]);source=sys.argv[3]
    log=(directory/"search.log").read_text().strip()
    match=re.fullmatch(r"d=8 cap=12 link=14,22,26,28,97,161,193,224, visits=(\d+) dependent=(\d+) closed=(\d+)",log)
    assert match
    visited,dependent,closed=map(int,match.groups())
    counts,checksum=verify(directory/"cores.txt");assert sum(counts.values())==closed
    data={"source_commit":source,"piece":piece,"pieces":16,"minimum_vertex_link":[14,22,26,28,97,161,193,224],
          "top_cap":25,"vertex_cap":12,"visits":visited,"binary_dependencies_pruned":dependent,
          "terminals_by_top_count":counts,"terminal_stream_sha256":checksum,"exit_status":0}
    output=json.dumps(data,sort_keys=True,indent=2)+"\n"
    (directory/"receipt.json").write_text(output);print(output,end="")

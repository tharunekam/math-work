"""Aggregate the nine-point triangle/tetrahedron census and verify both exchange directions."""
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SOURCE = {
    "specialized_generator": "e865ee40ae64867856335ed3644cd1367102856a84f0ec90abe4353e2bcc8cfd",
    "replay_all.cpp": "749d68e97192c98cf5082672d6702bfd8a75f844c9b3dbe83e402e7a4cc67005",
}


def aggregate(records, checker):
    expected={(k,16) for k in range(16) if k not in (0,2)}
    expected|={(k,128) for k in range(128) if k%16 in (0,2)}
    seen=set()
    seeds=set()
    totals=[0]*32
    examined=accepted=events=0
    shapes={}
    for rec in records:
        k,m=rec["part"],rec["modulus"]
        assert (k,m) in expected and (k,m) not in seen
        seen.add((k,m))
        assert rec["generator_exit"]==rec["auditor_exit"]==0 and rec["source_sha256"]==SOURCE
        representatives=set(range(k,2005,m))
        assert not seeds.intersection(representatives)
        seeds.update(representatives)
        gen=rec["generator_stderr"].splitlines()
        assert gen.count(f"seed partition {k} {m} 2005 {len(representatives)}")==1
        assert gen[-1]==f"final {k} {m} candidate {rec['examined']} accepted including interparent repetitions {rec['accepted']}"
        lines=rec["auditor_stdout"].splitlines()
        assert lines[-3]==f"families {rec['accepted']} only_degree_two_candidates 0"
        assert re.fullmatch(r"determinant_histogram(?: [0-9]+){32}",lines[-2])
        hist=list(map(int,lines[-2].split()[1:]))
        assert hist==rec["histogram"] and sum(hist[5:])==rec["uncapped_exceptions"]==len(lines)-3
        assert lines[-1]==f"exceptions {len(lines)-3}"
        assert not any(hist[6:])
        examined+=rec["examined"]
        accepted+=rec["accepted"]
        events+=rec["uncapped_exceptions"]
        totals=[a+b for a,b in zip(totals,hist)]
        for line in lines[:-3]:
            match=re.fullmatch(r"exception 5 rows((?: [0-9]+){11}) columns((?: [0-9]+){11})",line)
            assert match
            rows=tuple(sorted(map(int,match[1].split())))
            columns=tuple(sorted(map(int,match[2].split())))
            assert all(x<512 and x.bit_count()==3 for x in rows)
            assert all(x<512 and x.bit_count()==4 for x in columns)
            shapes[rows,columns]=shapes.get((rows,columns),0)+1
    assert seen==expected and seeds==set(range(2005)) and events==totals[5] and events>0
    exchanges=[]
    for (rows,columns),visits in sorted(shapes.items()):
        for direction,r,c in [("columns",list(rows),list(columns)),
                ("rows",sorted(511^t for t in columns),sorted(511^t for t in rows))]:
            witness=checker.verify(5,r,c)
            assert witness["outside_columns"]==witness["unit_replacements"]
            for test in witness["tests"]:
                kind,index=test["candidate"].split("-")
                probe=checker.boundary(r,int(index)) if kind=="coface" else [int(i==int(index)) for i in range(11)]
                j=test["replacement_index"]
                replaced=[checker.boundary(r,col) for col in c]
                replaced[j]=probe
                det=checker.determinant([list(line) for line in zip(*replaced)])
                assert abs(det)==1 and det==test["signed_determinants"][j]
            exchanges.append(dict(original_rows=rows,original_columns=columns,direction=direction,visits=visits,**witness))
    return {"partitions":len(seen),"seed_orbits":len(seeds),"examined":examined,
            "accepted_with_repetitions":accepted,"signed_square_visits":sum(totals),
            "histogram_0_to_5":totals[:6],"exceptions_above_5":0,"labeled_index_five_cases":len(shapes),
            "all_outsider_exchange_directions":len(exchanges),"exchanges":exchanges}


if __name__=="__main__":
    spec=importlib.util.spec_from_file_location("exchange",HERE.parent/"all-ground-order-eleven"/"exchange.py")
    checker=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    inputs=[HERE/"native"/f"part-{k:02}.json" for k in range(16) if k not in (0,2)]
    inputs += [HERE/"native"/"mod128"/f"part-{k:03}.json" for k in range(128) if k%16 in (0,2)]
    print(json.dumps(aggregate([json.loads(p.read_text()) for p in inputs],checker),indent=2))

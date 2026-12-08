"""Verify the complete signed candidate-cover up to seven pins and five hues."""
from collections import Counter
from pathlib import Path
import argparse
import hashlib
import json
import sys

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("source",type=Path)
    parser.add_argument("work",type=Path)
    parser.add_argument("level",type=int,choices=(5,6,7))
    args=parser.parse_args()
    source=args.source.resolve()
    sys.path.insert(0,str(source))
    import generate
    from check import lines,check
    n=args.level
    file=source / ("level5.jsonl" if n==5 else f"level{n}.jsonl.gz")
    digests={5:"d4564b0855a498d59a5f9136c49493fa3a59a329425ae7b706b36cecbc536f7a",
             6:"64a1448ddc027ed1464551385f9f41b9531724b55dfa5941dcc56625daca9fab",
             7:"c47aea92412ce3a73d6267934421489d3a283b7b00cde6b592d15fcc743652f3"}
    with file.open("rb") as stream:
        h=hashlib.file_digest(stream,"sha256").hexdigest()
    assert h==digests[n]
    certificates=set()
    counts=Counter()
    for line in lines(file):
        obj=json.loads(line);p=tuple(obj["pattern"])
        if len(set(p))>5:
            continue
        assert check(obj)
        counts[obj["n"]]+=1
        if obj["n"]==n:
            certificates.add(generate.canonical(p))
        else:
            assert n==5 and obj["n"]==4 and p==(0,)*6
    if n==5:
        assert counts[4]==1
    nodes={p for p in generate.candidates(n,jobs=2) if len(set(p))<=5}
    kept={generate.canonical(p) for p in generate.kept(n) if len(set(p))<=5}
    assert nodes==kept|certificates and not (kept&certificates)
    by_colors=Counter(len(set(p)) for p in kept)
    if n==7:
        bank=json.loads((Path(__file__).parent/"seven-anchor-word-banks.json").read_text())["seven"]
        rigid=json.loads((Path(__file__).parent/"seven-five-labelled-patterns.json").read_text())["patterns"]
        indices={i:"".join(map(str,p)) for i,p in enumerate(generate.kept(7)) if len(set(p))<=5}
        assert indices=={**{p["source_index"]:p["word"] for p in bank},**{p["idx"]:p["word"] for p in rigid}}
        assert by_colors=={3:2,4:34,5:362}
    args.work.mkdir(parents=True,exist_ok=True)
    receipt={"level":n,"signed_source_sha256":h,"checked_identities_by_size":counts,"candidate_count":len(nodes),
             "number_ruled_out":len(certificates),"kept_by_color_count":by_colors}
    (args.work/f"level-{n}.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt))
if __name__=="__main__":
    main()

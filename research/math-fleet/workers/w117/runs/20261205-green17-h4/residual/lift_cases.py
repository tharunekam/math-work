"""Use W02's 1,753 certified consequences as temporary solver input, then remove them."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from residual_rup import read_inputs, replay
from solve_shard import read_lrat


def consequences(original, directory):
    facts = []
    known = {frozenset(c) for c in original}
    for name in ("primary.lrat", "endpoint.lrat"):
        for line in (directory / name).read_text().splitlines():
            parts = list(map(int, line.split()))
            split = parts.index(0, 1)
            clause, hints = parts[1:split], parts[split+1:-1]
            assert parts[-1] == 0 and all(0 < h <= len(original) for h in hints)
            key = frozenset(clause)
            if key not in known:
                facts.append((clause,hints))
                known.add(key)
    assert len(facts) == 1753
    return facts


def lift(original, cube, facts, augmented_trace):
    base, count = len(original), len(facts)
    ext = base + count
    boundary = ext + len(cube)
    used = sorted({h for _, hs in augmented_trace for h in hs if base < h <= ext})
    selected = {h: base + len(cube) + j for j,h in enumerate(used,1)}
    trace = [facts[h-base-1] for h in used]

    def source(h):
        if h <= base:
            return h
        if h <= ext:
            return selected[h]
        if h <= boundary:
            return h - count
        return h - count + len(used)

    for clause, hints in augmented_trace:
        trace.append([clause,[source(h) for h in hints]])
    replay(original,cube,trace)
    return trace,len(used)


def main(args):
    database, ledger, left = read_inputs(args.root / "inputs")
    facts = consequences(database, args.facts)
    augmented = database + [tuple(c) for c, _ in facts]
    original_text = "".join(" ".join(map(str,c))+" 0\n" for c in augmented)
    stable_bytes = (f"p cnf 278 {len(augmented)}\n"+original_text).encode()
    assert hashlib.sha256(stable_bytes).hexdigest() == "36c9df77873b8d98fbce588ad0fcd3a121d3d84b4e4817229ba3cea62ba6ea31"
    args.out.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        cnf, proof = Path(tmp)/"guard.cnf", Path(tmp)/"proof.lrat"
        for k in args.index:
            assert k in left
            cube = ledger[k]["cube"]
            path = args.out/f"case-{k:03d}.json.gz"
            if path.exists():
                continue
            cnf.write_text(f"p cnf 278 {len(augmented)+len(cube)}\n"+original_text+
                           "".join(f"{v} 0\n" for v in cube))
            result = subprocess.run([args.solver,"--plain","--lrat","--no-binary","-q","-c",
                                     str(args.conflicts),str(cnf),str(proof)], capture_output=True,text=True)
            if result.returncode == 0:
                print(f"case {k} exhausted {args.conflicts} conflicts",flush=True)
                continue
            if result.returncode != 20:
                raise ValueError((k,result.returncode,result.stdout,result.stderr))
            derived = read_lrat(augmented,cube,proof)
            trace,used = lift(database,cube,facts,derived)
            row = {"ledger_index":k,"cube":cube,"original_clauses":len(database),"steps":trace}
            raw = (json.dumps(row,separators=(",",":"))+"\n").encode()
            temp = path.with_suffix(".tmp")
            temp.write_bytes(gzip.compress(raw,compresslevel=6,mtime=0))
            os.replace(temp,path)
            print(f"case {k}: {len(trace)} original-CNF steps; {used} certified consequences used",flush=True)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--root",type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument("--facts",type=Path,required=True)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--solver",required=True)
    parser.add_argument("--index",type=int,nargs="+",required=True)
    parser.add_argument("--conflicts",type=int,default=65000)
    main(parser.parse_args())

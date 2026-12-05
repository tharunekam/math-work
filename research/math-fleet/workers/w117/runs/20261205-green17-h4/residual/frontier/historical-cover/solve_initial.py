"""Produce source-bound original-CNF certificates for W02's 28 first external solver reports."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
sys.path[:0] = [str(root / "motifs"), str(root)]
from independent_rup_stream import check_bound
from lift_cases import consequences
from motif_catalogue import MotifCatalogue
from residual_rup import read_inputs
from stream_lift import assemble_guard
from verify import read_source


def search(args):
    original, _, _ = read_inputs(root / "inputs")
    slots = read_source()["externally_reported_28"]
    assert len(slots) == 28
    factsdir = root / "consequences"
    facts = [c for c, _ in consequences(original, factsdir)]
    augmented = original + facts + MotifCatalogue(root).clauses
    body = "".join(" ".join(map(str,c))+" 0\n" for c in augmented).encode()
    args.out.mkdir(exist_ok=True, parents=True)
    args.scratch.mkdir(exist_ok=True, parents=True)
    for index in args.index:
        assert 0 <= index < len(slots)
        cube = slots[index]
        identity = {"historical_initial_index":index}
        name = f"initial-{index:02d}"
        file = args.out / (name + ".json.gz")
        receipt = args.out / (name + ".receipt")
        if receipt.is_file():
            continue
        cnf, lrat = (args.scratch / (name + suffix) for suffix in [".cnf",".lrat"])
        raw = f"p cnf 278 {len(augmented)+len(cube)}\n".encode() + body + "".join(f"{v} 0\n" for v in cube).encode()
        cnf.write_bytes(raw)
        cmd = [args.solver,"--plain","--lrat","--no-binary","-q","-c",str(args.conflicts),str(cnf),str(lrat)]
        run = subprocess.run(cmd, capture_output=True, text=True)
        result = {**identity,"signed_guard":cube,"input_sha256":hashlib.sha256(raw).hexdigest(),
                  "solver_exit":run.returncode,"command":cmd,"original_refuted":False}
        if run.returncode == 20:
            assemble_guard(original, cube, identity, root, factsdir, lrat, file)
            def bind(meta):
                assert meta["historical_initial_index"] == index and meta["cube"] == slots[index]
                return identity
            result["independent_check"] = check_bound(original, file, bind)
            result["original_refuted"] = True
        elif run.returncode != 0:
            raise RuntimeError((index, run.returncode, run.stdout, run.stderr))
        temp = receipt.with_suffix(".partial")
        temp.write_text(json.dumps(result,indent=2)+"\n")
        os.replace(temp,receipt)
        print(json.dumps(result,separators=(",",":")),flush=True)
        cnf.unlink(missing_ok=True)
        lrat.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--index", nargs="+", type=int, required=True)
    parser.add_argument("--solver", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--conflicts", type=int, default=160000)
    search(parser.parse_args())

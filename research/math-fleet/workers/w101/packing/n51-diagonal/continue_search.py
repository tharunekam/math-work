"""Continue canonical N=51 checkpoints on the original ordinal tree."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def fields(raw):
    return dict(line.split("=",1) for line in raw.splitlines() if "=" in line)

def result(raw):
    return fields(raw)["status"], [line for line in raw.splitlines() if line.startswith("tile ")]

def check_fixture(run):
    fixture = []
    for k in [0,2,3,4,5,6,7,9]:
        baseline = run("original", ["fixture",k,100000])
        fresh = run("enhanced", ["fixture",k,100000])
        assert result(baseline) == result(fresh)
        initial = run("original", ["fixture",k,3])
        r = initial
        stages = 0
        while fields(r)["status"] == "partial":
            r = run("enhanced", ["fixture",k,11,fields(r)["resume"]])
            stages += 1
            assert stages < 10000
        assert result(r) == result(baseline)
        fixture.append(dict(first_corner=k,status=result(r)[0],nodes=int(fields(fresh)["nodes"]),
                            split_continuations=stages))
    return fixture

def search(args):
    base = Path(__file__).resolve().parent.parent
    coverage = base / "n51-skyline-receipts/47486919164/coverage.json"
    assert hashlib.sha256(coverage.read_bytes()).hexdigest() == "110a3d4ccbab8af448e10261ae18794a6e752fd83df43f1bbaf856dd096a29c9"
    cases = json.loads(coverage.read_bytes())["cases"]
    assert sorted(c["first_corner"] for c in cases) == list(range(1,52))
    def run(kind, cmd):
        return subprocess.check_output([getattr(args,kind), *map(str,cmd)],text=True)
    fixture = check_fixture(run)
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp) / "output.txt"
        for case in cases[args.shard::args.stride]:
            k = case["first_corner"]
            previous = case["next"]["raw"]
            old = fields(previous)
            assert old["status"] == "partial"
            raw = run("enhanced",["n51",k,args.budget,old["resume"]])
            output.write_text(raw)
            subprocess.run([sys.executable,str(base/"n51-skyline/audit.py"),"n51",str(output)],check=True)
            current = fields(raw)
            assert int(current["nodes"]) <= args.budget
            assert 0 <= int(current["fit_cuts"]) <= int(current["fit_checks"]) <= int(current["nodes"])
            results.append(dict(first_corner=k,previous=previous,next=raw))
    data = dict(parent_run="47486919164",budget=args.budget,
                fixture=fixture,cases=results)
    Path(args.output).write_text(json.dumps(data,indent=2)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for key in ("original","enhanced","output"):
        parser.add_argument("--"+key,required=True)
    for key in ("shard","stride","budget"):
        parser.add_argument("--"+key,type=int,required=True)
    search(parser.parse_args())

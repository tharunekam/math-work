"""Compute the unarchived late rank-five characters from the pinned common exponent."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json

def load_tools(base):
    f = base.parents[1] / "rank-five-18-spare" / "native_characters.py"
    spec = importlib.util.spec_from_file_location("e1052_characters", f)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("base", type=Path)
    ap.add_argument("shard", type=int, choices=range(10))
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    api = load_tools(args.base)
    plan = api.read(args.base / "trace-plan.json")
    assert len(plan["pool"]) == len(set(plan["pool"])) == 1011
    assert len(plan["fresh"]) == len(set(plan["fresh"])) == 211
    assert len(set(plan["discriminants"])) == 401
    assert set(plan["fresh"]).isdisjoint(plan["sources"])
    assert set(plan["fresh"]) | set(plan["sources"]) == set(plan["discriminants"])
    n = api.mpz((2**3328+1)//((2**256+1)*13313*39937))
    assert str(n) == plan["C"]
    prior = args.base.parents[1] / "rank-five-18-spare"
    old = api.read(prior / "trace-plan.json")
    api.self_test()
    control = api.read(prior / "traces" / "fresh-000.json")[0]
    assert api.evaluate(n,control["prime"],bin(api.common_exponent(n,old["pool"]))[2:]) == control
    bits = bin(api.common_exponent(n,plan["pool"]))[2:]
    assert len(bits) == plan["fullExponentBits"] == 257461
    # The first six entries are assigned to the independent JavaScript evaluator.
    start = 6 + 205*args.shard//10
    stop = 6 + 205*(args.shard+1)//10
    args.output.mkdir(parents=True,exist_ok=True)
    for i in range(start,stop):
        row = api.evaluate(n,plan["fresh"][i],bits)
        packet = dict(index=i,row=row)
        (args.output / ("character-%03d.json"%i)).write_text(json.dumps(packet,indent=2)+"\n")
        print("OMA_LATE_CHARACTER "+json.dumps(packet,separators=(",",":")),flush=True)
    meta = dict(start=start,stop=stop,shard=args.shard,engine=api.ENGINE,
                input_sha256=hashlib.sha256((args.base/"trace-plan.json").read_bytes()).hexdigest())
    (args.output/"range.json").write_text(json.dumps(meta,indent=2)+"\n")
    print("OMA_LATE_CHARACTER_SHARD "+json.dumps(meta),flush=True)

if __name__=="__main__":
    main()

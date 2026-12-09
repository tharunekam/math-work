"""Prepare stock Lean modules for both new weighted certificates.

The existing 83 case supplies the proof templates. The generated modules use the
registered values, concrete lower classes and independent upper weights below.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
TEMPLATE = HERE.parent / "weighted-83"


def replace_once_source(text, before, after):
    if before not in text:
        raise ValueError("Missing source template fragment: " + before)
    return text.replace(before, after)


def prepare(out, x, record):
    width = record["width"]
    half = (width + 1) // 2
    directory = out / ("weighted-" + str(x))
    directory.mkdir(parents=True, exist_ok=False)
    odd_primes = ",".join(str(p) for p in record["primes"])
    labels = record["labels"]
    old_weights = (HERE / f"weights-{x}.json").read_bytes()
    if hashlib.sha256(old_weights).hexdigest() != record["weight_sha256"]:
        raise ValueError("Weight identity")
    (directory / "weights.json").write_bytes(old_weights)
    lower = {"residues": labels, "surviving_endpoints": record["lower_endpoints"],
             "source": "Ziller and Morack, arXiv:1611.03310v2, ancillary remainders.txt"}
    (directory / "lower.json").write_text(json.dumps(lower, indent=2) + "\n")
    prefixes = ("Wheel", "Capacity", "Weight", "Half", "Parity", "Lower", "Canonical", "ExactCovered")
    def name(text):
        for prefix in prefixes:
            text = text.replace(prefix + "83", prefix + str(x))
        return text
    def sizes(text):
        for old, new in [("216",width+1), ("215",width), ("109",half+1), ("108",half)]:
            text = text.replace(old,str(new))
        return text
    def emit(old, text):
        (directory / name(old)).write_text(text)
    def original(old):
        return (TEMPLATE / old).read_text()
    generate = sizes(name(original("generate.py")))
    emit("generate.py", generate)
    replay = sizes(original("replay.py"))
    replay = replace_once_source(replay, "range(3,84,2)", f"range(3,{x+1},2)")
    replay = replace_once_source(replay, "range(217)", f"range({width+2})")
    emit("replay.py", replay)
    scoped = sizes(name(original("Weight83Scoped.lean")))
    old_primes = "3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83"
    scoped = replace_once_source(scoped, "[" + old_primes + "]", "[" + odd_primes + "]")
    emit("Weight83Scoped.lean", scoped)
    parity = sizes(name(original("Parity83.lean")))
    parity = replace_once_source(parity, "p ≤ 83", f"p ≤ {x}")
    parity = replace_once_source(parity, "List.range 84", f"List.range {x+1}")
    emit("Parity83.lean", parity)
    lo = sizes(name(original("Lower83.lean")))
    begin = lo.index("def residue : Nat")
    end = lo.index("private def checkedPrime")
    residue = "def residue : Nat → Nat\n" + "".join(
        f"  | {p} => {r}\n" for p,r in labels) + "  | _ => 0\n\n"
    prime_list = "def primes : List Nat := [" + ", ".join(str(p) for p,_ in labels) + "]\n\n"
    lo = lo[:begin] + residue + prime_list + lo[end:]
    lo = replace_once_source(lo, "p ≤ 83", f"p ≤ {x}")
    lo = replace_once_source(lo, "n = 23", f"n = {len(labels)}")
    lo = replace_once_source(lo, "private theorem finite_cover",
        "set_option maxRecDepth 8192 in\nprivate theorem finite_cover")
    emit("Lower83.lean", lo)
    exact = sizes(name(original("ExactCovered83.lean")))
    exact = replace_once_source(exact, "p ≤ 83", f"p ≤ {x}")
    emit("ExactCovered83.lean", exact)
    canonical = sizes(name(original("Canonical83.lean")))
    canonical = replace_once_source(canonical, "83", str(x))
    canonical = replace_once_source(canonical, "twenty-third prime",
        "twenty-fourth prime" if x == 89 else "twenty-fifth prime")
    emit("Canonical83.lean", canonical)
    stock = name(original("stock-replay.py"))
    stock = replace_once_source(stock, "2cca50b2cc0dd74df32c01c5edbaf650f0128c5421cbb92fb055693129c1137a",
                                record["weight_sha256"])
    stock = replace_once_source(stock, "counts['leaves']!=443", f"counts['leaves']!={record['leaves']}")
    stock = replace_once_source(stock, "env=dict(os.environ,LEAN_PATH=os.pathsep.join(filter(None,[str(source),os.environ.get('LEAN_PATH','')])))",
        "imports = [str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]\n"
        "    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(source), *imports]))")
    stock = replace_once_source(stock, "diags=[json.loads(line) for line in stdout.splitlines() if line.startswith('{')]",
        "lines = [line for line in stdout.splitlines() if line]; "
        "diags=[json.loads(line) for line in lines if line.startswith('{')]")
    stock = replace_once_source(stock, "pass_=r.returncode==0 and obj.is_file() and bool(diags)",
        "wanted = sum(line.startswith('#print axioms ') for line in src.read_text().splitlines())\n"
        "        pass_=r.returncode==0 and obj.is_file() and obj.stat().st_size>0 and len(lines)==len(diags)==wanted and wanted>0")
    emit("stock-replay.py", stock)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=False)
    shared = out / "weighted-cover"
    shared.mkdir()
    for name in ["WeightedCapacity.lean","WeightPacked.lean"]:
        shutil.copyfile(HERE.parent / "weighted-cover" / name, shared / name)
    records = json.loads((HERE / "certificates.json").read_bytes())
    for key, record in records.items():
        prepare(out,int(key),record)


if __name__ == "__main__":
    main()

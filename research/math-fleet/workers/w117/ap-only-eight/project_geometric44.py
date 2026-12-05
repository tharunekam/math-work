"""Project the W02 AP rows alone and with the published 418-row family onto the original F6 proof tree."""
from hashlib import sha256
from pathlib import Path
import argparse
import gzip
import json
import os
import subprocess
import tempfile
import time

def digest(raw):
    return sha256(raw).hexdigest()

def read_json(path):
    return json.loads(path.read_bytes())

def read_rows(path, expected):
    raw = path.read_bytes()
    assert digest(raw) == expected
    head, *lines = raw.decode("ascii").splitlines()
    clauses = []
    for line in lines:
        row = list(map(int, line.split()))
        assert row.pop() == 0 and all(-278 <= lit < 0 for lit in row)
        clauses.append(row)
    assert head == f"p cnf 278 {len(clauses)}"
    return clauses

def native_source(root):
    prior = root / "strengthened/pruning"
    baseline = (prior / "bench_incremental.py").read_text()
    code = baseline[baseline.index("native=(R/'original_tree.cpp')"):baseline.index("refs=[]")]
    scope = {"R": root, "D": prior}
    exec(code, scope)
    native = scope["native"]
    assert native.count("if(v>=0||v < -278)") == 1
    native = native.replace("if(v>=0||v < -278)", "if(v==0||v < -278||v>278)")
    line = "        replacement.push_back(0);"
    assert native.count(line) == 1
    return native.replace(line, """        if(i>first[i]) {
            static std::ofstream deltas(std::getenv("W117_CHANGED_SUBTREES"));
            if(!deltas)throw std::runtime_error("open delta fails");
            deltas << first[i] << " " << i+1 << "\\n";
        }
        replacement.push_back(0);""")

def run_case(binary, formula, original, metadata, rows, target, temp, checker_digest):
    tag = metadata["path"]
    path = target / (tag + ".json")
    row_digest = digest(rows.read_bytes())
    if path.exists():
        result = read_json(path)
        if result["cut_list_sha256"] == row_digest and result["checker_sha256"] == checker_digest:
            return result
    incoming = original.read_bytes()
    compressed = temp / "reduced"
    changes = temp / "changes"
    changes.write_bytes(b"")
    start = time.monotonic()
    checked = subprocess.run([str(binary), str(formula), str(original), str(rows), str(compressed),
                              *map(str, metadata["guard"])], text=True, capture_output=True, check=True,
                             env={**os.environ, "W117_CHANGED_SUBTREES": str(changes)})
    result = json.loads(checked.stdout)
    ranges = [list(map(int, item.split())) for item in changes.read_text().splitlines()]
    pieces = []
    at = 0
    for a,b in sorted(ranges):
        assert at <= a < b-1 and incoming[2*b-2:2*b] != bytes(2)
        pieces.extend([incoming[2*at:2*a], bytes(2)])
        at = b
    pieces.append(incoming[2*at:])
    reduced = compressed.read_bytes()
    assert reduced == b"".join(pieces) and len(reduced) == 2*result["retained_operations"]
    assert len(ranges) == len(set(map(tuple, ranges)))
    result.update(source_raw_sha256=metadata["raw_tree_sha256"], output_raw_sha256=digest(reduced),
                  cut_list_sha256=row_digest, checker_sha256=checker_digest, signed_guard=metadata["guard"],
                  delta_ranges=ranges, elapsed=round(time.monotonic()-start, 3))
    scratch = path.with_suffix(".writing")
    scratch.write_text(json.dumps(result, separators=(",", ":"))+"\n")
    scratch.replace(path)
    print(target.name, tag, result["saved_original_terminals"], len(ranges), flush=True)
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["frontier_root","geometric44","output"]:
        parser.add_argument(name, type=Path)
    parser.add_argument("--temp", type=Path, default=None)
    args = parser.parse_args()
    root = args.frontier_root.resolve()
    out = args.output.resolve()
    out.mkdir(exist_ok=True, parents=True)
    formula = root/"input/inputs/formula.cnf"
    assert digest(formula.read_bytes()) == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    parent = root/"full-kernel-partition"
    previous = parent/"strongest/hitting/complete-shifts"
    prior_summary = read_json(previous/"full-projection/summary.json")
    assert prior_summary["saved_original_leaves"] == 16225
    geo = read_rows(args.geometric44, "771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e")
    earlier = read_rows(previous/"family.cnf", "ff972313ba25e3da1ffd64d31a6bfe1157883c08f6f9e1bd007b9af3f493fb1a")
    groups = {"geometry44":geo, "combined462":[*earlier,*geo]}
    assert len({frozenset(c) for c in groups["combined462"]}) == 462
    cases = sorted((root/"complete-checked").glob("r?????-verified.json"), key=lambda p: read_json(p)["operations"])
    assert len(cases) == 32
    native = native_source(root)
    checker_digest = digest(native.encode())
    reference = read_json(previous/"full-projection"/(read_json(cases[0])["path"]+".json"))
    assert checker_digest == reference["checker_sha256"]
    totals = {label:[] for label in groups}
    with tempfile.TemporaryDirectory(dir=args.temp) as location:
        temp = Path(location)
        source = temp/"project.cpp"
        binary = temp/"project"
        source.write_text(native)
        subprocess.run(["g++","-O3","-std=c++20",str(source),"-o",str(binary)], check=True)
        for label, rows in groups.items():
            (out/label).mkdir(exist_ok=True)
            (temp/label).write_text("".join(" ".join(map(str,row))+"\n" for row in rows))
        for case in cases:
            metadata = read_json(case)
            incoming = gzip.decompress((root/"complete-checked"/(metadata["path"]+".ptree.gz")).read_bytes())
            assert digest(incoming) == metadata["raw_tree_sha256"]
            original = temp/"original"
            original.write_bytes(incoming)
            for label in groups:
                totals[label].append(run_case(binary,formula,original,metadata,temp/label,out/label,temp,checker_digest))
    target = {}
    for label, rows in totals.items():
        original = 31 + sum(r["original_operations"] for r in rows)
        reduced = 31 + sum(r["retained_operations"] for r in rows)
        saved = sum(r["saved_original_terminals"] for r in rows)
        assert original == 8400253 and original - reduced == 2*saved
        target[label] = {"original_operations":original,"retained_operations":reduced,"saved_leaves":saved,
                         "changes":sum(len(r["delta_ranges"]) for r in rows),
                         "cut_list_sha256":rows[0]["cut_list_sha256"]}
    assert target["combined462"]["saved_leaves"] >= max(16225, target["geometry44"]["saved_leaves"])
    target["comparison418"] = {"published_saved_leaves":16225,
                                "additional_leaves_removed_by_AP44":target["combined462"]["saved_leaves"]-16225}
    target["checker_sha256"] = checker_digest
    (out/"summary.json").write_text(json.dumps(target,indent=2)+"\n")

if __name__ == "__main__":
    main()

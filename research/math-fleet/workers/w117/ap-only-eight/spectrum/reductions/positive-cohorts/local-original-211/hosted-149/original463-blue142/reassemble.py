"""Restore the two original 463 AP tapes, verify their complete DFS coverage and replay the two source-RUP joins."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REDUCTIONS = HERE.parents[3]
ROOT = next(p for p in HERE.parents if (p / ".git").exists())
sys.path.insert(0, str(HERE.parent / "continue-six"))
from continue_existing import digest, make_formula, strict


def read(record):
    return json.loads((ROOT / record["path"]).read_text())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def group_data(record):
    chunks = []
    for part in record["parts"]:
        data = (ROOT / part["path"]).read_bytes()
        assert len(data) == part["bytes"] and sha(data) == part["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == part["git"]
        chunks.append(data)
    result = b"".join(chunks)
    assert sha(result) == record["raw_sha256"]
    return result


def restore(source, output):
    if source["color"] == 35:
        detailed = read(source)
        initial, groups = detailed["prefix"], detailed["ordered_source_groups"]
    else:
        initial, groups = source["initial"], source["groups"]
    root = read(initial)
    assert root["guard"] == source["guard"]
    entries = {}
    for locator in groups:
        record = read(locator)
        raw = group_data(record)
        assert sha(raw) == locator.get("group_sha256", locator.get("sha256"))
        for e in record["entries"]:
            guard = tuple(e["guard"])
            assert guard not in entries
            fragment = raw[e["offset"]:e["offset"]+e["bytes"]]
            assert sha(fragment) == e["raw_sha256"]
            assert bool(e["complete"]) == (not e["frontier"])
            entries[guard] = fragment, e["frontier"]
    with output.open("wb") as out:
        def visit(guard, raw, frontier):
            out.write(raw)
            for suffix in frontier:
                child = guard + tuple(suffix)
                fragment, remaining = entries.pop(child)
                visit(child, fragment, remaining)
        visit(tuple(root["guard"]), group_data(root), root["open"])
    assert not entries and output.stat().st_size == source["bytes"]
    assert digest(output) == source["raw_sha256"]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    record = json.loads((HERE / "complete-original-case.json").read_text())
    formula = args.output / "original.cnf"
    rows = make_formula(formula)
    assert digest(formula) == record["original_source_sha256"]
    auditor = args.output / "ap-audit"
    cpp = REDUCTIONS / "positive-cohorts/small-original-kernels/combined-1942/exterior-three/early-tail/audit.cpp"
    subprocess.run(["c++","-O3","-std=c++17",str(cpp),"-o",str(auditor)], check=True)
    for source in record["sources"]:
        raw = args.output / f"red{source['color']}.u16"
        restore(source, raw)
        result = json.loads(subprocess.check_output([str(auditor.resolve()),str(formula),str(raw),*map(str,source["guard"])]))
        assert result["open"] == [] and result["nodes"] == source["counts"]["nodes"]
        assert result["conflicts"] == source["counts"]["conflicts"]
        print(json.dumps({"color":source["color"],"sha256":digest(raw),"checked":result}),flush=True)
    unit = record["prior_unit"]
    strict(rows, unit["guard"], unit["hints"])
    additions = [unit["guard"], *record["remaining_partition"]]
    strict(rows + [[-x for x in g] for g in additions], record["canonical_guard"], record["strict_root_hints"])
    print("Canonical 463 verified from the original 21,602 clauses", record["words"], flush=True)


if __name__ == "__main__":
    main()

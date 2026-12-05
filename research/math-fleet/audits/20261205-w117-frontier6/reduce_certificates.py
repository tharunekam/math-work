"""Reduce original source guards by unit consequence, then replay each whole proof from the reduced guard."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path


def derive(original, source, case, replay):
    base = len(original)
    current = list(case["essential"])
    database = {lit: base + index for index, lit in enumerate(current, 1)}
    prefix = []
    for literal, previous, hints in reversed(case["removed"]):
        assert all(x in database for x in previous)
        renamed = [h if h <= base else database[previous[h - base - 1]] for h in hints]
        prefix.append(([literal], renamed))
        database[literal] = base + len(current) + len(prefix)
    assert set(database) == set(source["cube"]) == set(case["initial"])
    assert len(database) == len(source["cube"])
    old = source["cube"]
    new = list(prefix)
    for clause, hints in source["steps"]:
        # Equal cardinalities: each omitted original unit became a proved unit before step 1.
        translated = [database[old[h-base-1]] if base < h <= base + len(old) else h for h in hints]
        new.append((clause, translated))
    replay(original, current, new)
    return {"frontier":6, "source_path":source["path"],"cube":current,"steps":new,
            "formula_sha256":source["base_formula_sha256"], "frontier_sha256":source["frontier_sha256"]}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("inputs",type=Path)
    p.add_argument("data",type=Path)
    p.add_argument("output",type=Path)
    a = p.parse_args()
    sys.path.insert(0,str(a.inputs))
    from residual_rup import read_inputs,replay,OriginalFormula
    original,ledger,_ = read_inputs(a.inputs / "inputs")
    oracle = OriginalFormula(original)
    groups = json.loads((a.data / "reduced-guards.json").read_bytes())
    historical = json.loads((a.inputs / "frontier/signed-separation.json").read_bytes())["frontier"]
    a.output.mkdir(parents=True,exist_ok=True)
    record = {}
    for word in ["rTTT","rFTTT"]:
        zipped = (a.data / (word+"-joined.json.gz")).read_bytes()
        source = json.loads(gzip.decompress(zipped))
        result = derive(original,source,groups[word],replay)
        raw = (json.dumps(result,separators=(",",":"))+"\n").encode()
        compressed = gzip.compress(raw,compresslevel=6,mtime=0)
        (a.output / (word+"-reduced.json.gz")).write_bytes(compressed)
        record[word] = {
            "source_certificate_sha256":hashlib.sha256(zipped).hexdigest(),
            "original_guard_size":len(source["cube"]), "reduced_guard":result["cube"],
            "guard_implications_checked":len(groups[word]["removed"]), "replayed_steps":len(result["steps"]),
            "replayed_hints":sum(len(hs) for _,hs in result["steps"]), "output_bytes":len(compressed),
            "replayed_raw_sha256":hashlib.sha256(raw).hexdigest(), "output_sha256":hashlib.sha256(compressed).hexdigest(),
            "complete_original_frozen_guards_forced":[], "complete_historical_guards_forced":[]}
    scopes = [(ledger,"complete_original_frozen_guards_forced"),(historical,"complete_historical_guards_forced")]
    for guards, key in scopes:
        for j,entry in enumerate(guards):
            conflict, reasons, _ = oracle.propagate(entry['cube'],[])
            if conflict is None:
                for word, item in record.items():
                    if set(item["reduced_guard"]).issubset(reasons):
                        item[key].append(j)
    print(json.dumps(record,indent=2))


if __name__ == "__main__":
    main()

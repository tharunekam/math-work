"""Audit the original twelve W160 native ZIPs against regenerated Lean source bytes."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip_directory", type=Path)
    parser.add_argument("source_directory", type=Path)
    parser.add_argument("results", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    corpus = json.loads((here / "origins.json").read_bytes())
    origins = {row["id"]: row for row in corpus["rows"]}
    receipts = json.loads((here / "artifacts.json").read_bytes())
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    results = {}
    for archive in receipts["original_direct_shards"]:
        blob = args.zip_directory / (str(archive["id"]) + ".zip")
        raw = blob.read_bytes()
        check(len(raw) == archive["bytes"] and sha(raw) == archive["sha256"], str(blob))
        with ZipFile(blob) as z:
            check(len(z.namelist()) == len(set(z.namelist())) and z.testzip() is None, str(blob))
            native = json.loads(z.read("check.json"))
            catalogue = json.loads(z.read("catalogue.json"))
            check(native["worker_commit"] == catalogue["worker_commit"] == archive["source"], str(blob))
            check(corpus["compiler"] in native["lean"] and "version 4.33.1" in native["lean"], str(blob))
            check(catalogue["shard"] == archive["shard"], str(blob))
            check(set(map(int, catalogue["roots"])) == set(archive["ids"]), str(blob))
            for n in archive["ids"]:
                name = f"Root{n}"
                target = f"W160TenRoot{n}.sparse_root"
                record = native["modules"][name]
                source = z.read("sources/"+name+".lean")
                check(source == (args.source_directory / (name+".lean")).read_bytes(), name)
                row = origins[n]
                check(sha(source) == row["source"]["sha256"] == catalogue["roots"][str(n)]["source_sha256"] == record["source_sha256"], name)
                check(sha(source+f"\n#print axioms {target}\n".encode()) == record["checker_input_sha256"], name)
                check(record["exit"] == 0 and set(record["axioms"]) == {target}, name)
                check(set(record["axioms"][target]) <= allowed and len(record["object_sha256"]) == 64, name)
                check(target.encode() in z.read(name+".log"), name)
                check(n not in results, name)
                results[n] = {"artifact": archive["id"], "source_sha256": sha(source),
                              "checker_input_sha256": record["checker_input_sha256"],
                              "object_sha256": record["object_sha256"], "axioms": record["axioms"][target]}
    check(len(results) == 882, "expected 882 original accepted roots")
    report = json.dumps(results, sort_keys=True, indent=2)+"\n"
    if args.results.exists():
        check(args.results.read_text() == report, "existing results file differs")
    else:
        args.results.write_text(report)
    print(f"Verified source and native records for {len(results)} roots.")


if __name__ == "__main__":
    main()

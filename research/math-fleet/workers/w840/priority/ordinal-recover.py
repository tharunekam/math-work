"""Finish the exact ordinal-root audit from a verified per-shard checkpoint."""
from hashlib import sha256
import gzip
import importlib.util
import json
from pathlib import Path
import sys
from zipfile import ZipFile


def compressed(archive, name):
    return json.loads(gzip.decompress(archive.read(name + ".json.gz")))


def recover(source, roster_file, report_file, expected_zip):
    spec = importlib.util.spec_from_file_location("ordinal_scan", source)
    scan = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scan)
    assert sha256(report_file.read_bytes()).hexdigest() == expected_zip
    with ZipFile(roster_file) as z:
        raw = gzip.decompress(z.read("roster.jsonl.gz"))
    assert sha256(raw).hexdigest() == "0ae8e9f75eda3e10dec667ff837048cfaf8481909165e2dd4fa43686668ac318"
    with ZipFile(report_file) as z:
        old = json.loads(z.read("result.json"))
        commits = compressed(z, "commits")
        roots = compressed(z, "roots")
        directories = compressed(z, "directories")
    assert not (old["missing_heads"] or old["missing_roots"] or old["missing_directories"])
    assert old["roster_sha256"] == sha256(raw).hexdigest()
    rows = [json.loads(line) for line in raw.splitlines()]
    group = [r for r in rows if int(r["headRefOid"][:8], 16) % old["groups"] == old["shard"]]
    assert len(group) == old["prs"] and {r["headRefOid"] for r in group} == set(commits)
    assert set(commits.values()) == set(roots)
    unexpected = []
    required = set()
    for root, tree in roots.items():
        for name, (mode, oid) in tree.items():
            assert name in {"proofs", "reductions", "statements"}
            if mode not in {"40000", "040000"}:
                raise ValueError(("unexpected native Git mode", mode, root, name))
            if mode == "040000":
                unexpected.append([root, name, mode, oid])
            required.add(oid)
    assert sorted(unexpected) == sorted(old["non_directory_entries"])
    missing = sorted(required - set(directories))
    added, unresolved = scan.scan("recovered-directories", missing)
    if unresolved:
        raise ValueError(("unresolved physical directories", unresolved))
    directories.update(added)
    assert set(directories) == required
    matches = []
    for row in group:
        root = commits[row["headRefOid"]]
        for name, (mode, oid) in roots[root].items():
            for path, entry_mode, blob in directories[oid]:
                matches.append({"pr": row["number"], "head": row["headRefOid"], "root": root,
                                "directory": oid, "path": name + "/" + path, "blob": blob,
                                "mode": entry_mode})
    result = {"shard": old["shard"], "groups": old["groups"], "prs": len(group),
              "verified_heads": len(commits), "verified_roots": len(roots),
              "verified_directories": len(directories), "prior_directories": old["directory_trees"],
              "mode_entries": unexpected, "newly_verified_objects": sorted(added),
              "physical_matches": matches, "all_verified": True, "finished": scan.now(),
              "checkpoint_zip_sha256": expected_zip, "roster_sha256": sha256(raw).hexdigest()}
    scan.save("mode-recovered.json", result)
    print("ORDINAL_RECOVERED", json.dumps(result), flush=True)


if __name__ == "__main__":
    recover(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), sys.argv[4])

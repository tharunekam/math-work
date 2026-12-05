"""Independently reproduce, lint and audit the two immutable graph certificate formats."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile


def run(worker, canonical, result):
    result.mkdir(parents=True)
    failures = []
    records = []

    def invoke(label, command, cwd):
        completed = subprocess.run(command, cwd=cwd, capture_output=True)
        (result / f"{label}.stdout").write_bytes(completed.stdout)
        (result / f"{label}.stderr").write_bytes(completed.stderr)
        records.append({"label":label, "cwd":str(cwd), "command":command, "exit_status":completed.returncode})
        print(f"{label}: exit {completed.returncode}", flush=True)
        if completed.returncode:
            failures.append(label)
            print((completed.stdout + completed.stderr)[-3500:].decode(errors="replace"), flush=True)
        return completed

    old = json.loads((worker / "checker/seven-packet.json").read_bytes())
    alternate = json.loads((worker / "checker/subset-packet.json").read_bytes())
    paths = {item["path"] for item in old["cases"]}
    if paths != {item["path"] for item in alternate["cases"]} or len(paths) != 7:
        raise ValueError("mathematical target sets differ")
    if any((canonical / file).exists() for file in paths):
        raise ValueError("a proposed target already exists at the pinned upstream ancestor")
    with tempfile.TemporaryDirectory() as tmp:
        for manifest, name, script in ((old, "prefix", "seven_packet.py"), (alternate, "subsets", "subset_packet.py")):
            rebuilt = Path(tmp) / name
            proof = invoke("rebuild-" + name, [sys.executable, str(worker / "search" / script), str(worker), str(rebuilt)], worker)
            hashes = []
            by_role = {}
            for item in manifest["cases"]:
                path = Path(item["path"])
                if path.is_absolute() or len(path.parts) != 2 or path.parts[0] not in {"proofs","reductions"}:
                    raise ValueError(path)
                data = (worker / item["source"]).read_bytes()
                digest = hashlib.sha256(data).hexdigest()
                if len(data) != item["bytes"] or digest != item["sha256"] or len(data) > 512*1024:
                    raise ValueError("archived source changed: " + str(path))
                if not proof.returncode and (rebuilt / path).read_bytes() != data:
                    raise ValueError("independent generator produced different bytes: " + str(path))
                target = canonical / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
                hashes.append(digest + "  " + str(path))
                by_role[item["role"]] = target
            (result / (name + "-source-sha256.txt")).write_text("\n".join(hashes) + "\n")
            for item in manifest["cases"]:
                target = item["path"]
                label = f"lint-{name}-{Path(target).stem}"
                lint = invoke(label, [sys.executable, "-I", "tools/lint.py", target, "data/catalog.json"], canonical)
                if not lint.returncode and json.loads(lint.stdout).get("ok") is not True:
                    failures.append(label)
            if name == "subsets":
                rows = branches = 0
                for d in range(2, 10):
                    file = by_role[f"distance {d}"] if d <= 5 else by_role["distance six or greater"]
                    check = invoke(f"subset-witnesses-{d}", ["node",str(worker / "search/audit_subset_source.mjs"),str(file),str(d)], worker)
                    if not check.returncode:
                        output = json.loads(check.stdout)
                        rows += output["rows"]
                        branches += output["branch_witnesses"]
                if (rows, branches) != (71134, 1228587):
                    failures.append("incomplete-numerical-coverage")
    (result / "commands.json").write_text(json.dumps(records, indent=2) + "\n")
    (result / "result.json").write_text(json.dumps({"failures":failures, "ok":not failures}, indent=2) + "\n")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker", type=Path)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("result", type=Path)
    args = parser.parse_args()
    run(args.worker.resolve(), args.canonical.resolve(), args.result.resolve())

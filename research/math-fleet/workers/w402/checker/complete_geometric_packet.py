"""Build complete stock-check lanes from an original accepted geometric pilot."""
import argparse
import hashlib
import json
from pathlib import Path


PACKETS = {
    "growth": ("w402-growth-geometric", "growth-geometric-sha256.txt", 33),
    "marked": ("w402-geometric-stock", "marked-budget-sha256.txt", 161),
}
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def prepare(worker, request, packet, pilot, run_file, jobs_file):
    request = json.loads(request.read_bytes())
    name, binding, count = PACKETS[request["family"]]
    run = json.loads(run_file.read_bytes())
    if (run["repository"]["full_name"] != "tharunekam/math-work" or
            run["head_branch"] != "research/math-fleet/w402" or run["id"] != request["pilot_run"] or
            run["path"] != ".github/workflows/" + name + ".yml" or
            run["status"] != "completed" or run["conclusion"] != "success"):
        raise ValueError("an accepted original geometric run is required")
    jobs = json.loads(jobs_file.read_bytes())["jobs"]
    if {j["name"] for j in jobs} != {"prepare", "stock (pilot)"} or len(jobs) != 2 or any(
            j["run_id"] != run["id"] or j["status"] != "completed" or j["conclusion"] != "success" for j in jobs):
        raise ValueError("the original stock pilot has no complete successful job")
    manifest = json.loads((packet / "manifest.json").read_bytes())
    provided = (packet / "sha256.txt").read_bytes()
    if provided != (worker / "checker" / binding).read_bytes() or provided != (pilot / "source-sha256.txt").read_bytes():
        raise ValueError("the pilot and source manifest have different bytes")
    files = manifest["files"]
    sums = "".join(f["sha256"] + "  " + f["path"] + "\n" for f in files).encode()
    if len(files) != count or provided != sums or len({f["path"] for f in files}) != count:
        raise ValueError("incomplete or duplicate geometric cases")
    for f in files:
        path = f["path"]
        raw = (packet / "files" / path).read_bytes()
        if len(raw) != f["bytes"] or digest(raw) != f["sha256"]:
            raise ValueError("file changed after lint: " + path)
        checked = json.loads((packet / "lint" / (Path(path).name + ".json")).read_bytes())
        if checked.get("file") != path or checked.get("ok") is not True or checked.get("errors") != []:
            raise ValueError("a generated file has no accepted canonical lint receipt: " + path)
    selected = (packet / "pilot.txt").read_text().splitlines()
    if len(selected) != 1 or selected != (pilot / "selection.txt").read_text().splitlines():
        raise ValueError("the stock pilot selected a different file")
    stem = Path(selected[0]).stem
    raw = (pilot / (stem + "-verdict.json")).read_bytes()
    checked = json.loads(raw)
    lean_version = (pilot / "lean-version.txt").read_text()
    command = (pilot / (stem + "-command.txt")).read_text().strip()
    if (checked.get("file") != selected[0] or checked.get("verdict") != "accepted" or
            checked.get("ok") is not True or checked.get("errors") != [] or
            command != "bash /repo/tools/check.sh " + selected[0] + " /out/verdict.json" or
            (pilot / (stem + "-checker.exit")).read_text().strip() != "0" or LEAN not in lean_version or
            (pilot / "revisions.txt").read_text().splitlines() != [manifest["canonical"], FORMAL, MATHLIB, run["head_sha"]]):
        raise ValueError("missing original accepted pilot receipt")
    (packet / "accepted-pilot.json").write_bytes(raw)
    lanes = [[] for _ in range(8 if count == 33 else 16)]
    loads = [0] * len(lanes)
    candidates = [f for f in files if f["path"] != selected[0]]
    for f in sorted(candidates, key=lambda x: (-x.get("rows", 0), x["path"])):
        lane = min(range(len(lanes)), key=lambda i: (loads[i], i))
        lanes[lane].append(f["path"])
        loads[lane] += 100 + f.get("rows", 0)
    if {p for group in lanes for p in group} | set(selected) != {f["path"] for f in files}:
        raise ValueError("canonical stock scheduling lost a case")
    for lane, paths in enumerate(lanes):
        (packet / f"part{lane}.txt").write_text("".join(path + "\n" for path in paths), encoding="utf-8")
    audit = {"original_run": run["id"], "source": run["head_sha"], "canonical": manifest["canonical"],
             "pilot_path": selected[0], "original_verdict_sha256": digest(raw),
             "source_sha256_manifest": digest(provided), "file_count": count, "lanes": lanes}
    (packet / "checked-assignment.json").write_text(json.dumps(audit, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(audit), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for field in ["worker", "request", "packet", "pilot", "run_file", "jobs_file"]:
        cli.add_argument(field, type=Path)
    prepare(**vars(cli.parse_args()))

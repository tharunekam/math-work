"""Materialize the two original-artifact inputs only after their complete checks have succeeded."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
WORKER = HERE.parent
REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w382"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


class Pending(Exception):
    pass


class Unsuccessful(RuntimeError):
    pass


def api(path, binary=False):
    raw = subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/{path}"])
    return raw if binary else json.loads(raw)


def completed(number, worker):
    run = api(f"actions/runs/{number}")
    if (run["head_branch"], run["head_sha"]) != (BRANCH, worker):
        raise ValueError("source mismatch in run " + str(number))
    if run["status"] != "completed":
        raise Pending(f"run {number}: {run['status']}")
    if run["conclusion"] != "success":
        raise Unsuccessful(f"run {number}: {run['conclusion']}")
    result = {}
    page = 1
    while True:
        batch = api(f"actions/runs/{number}/artifacts?per_page=100&page={page}")["artifacts"]
        for a in batch:
            if a["expired"]:
                continue
            name = a["name"]
            if name in result or not re.fullmatch(r"sha256:[0-9a-f]{64}", a["digest"] or ""):
                raise ValueError("ambiguous or unauthenticated archive: " + name)
            result[name] = a
        if len(batch) < 100:
            return result
        page += 1


def identity(item):
    return {"id": item["id"], "digest": item["digest"]}


def original_json(item, filename):
    raw = api(f"actions/artifacts/{item['id']}/zip", binary=True)
    if len(raw) != item["size_in_bytes"] or "sha256:" + hashlib.sha256(raw).hexdigest() != item["digest"]:
        raise ValueError("archive checksum mismatch")
    with ZipFile(io.BytesIO(raw)) as archive:
        entries = [n for n in archive.namelist() if Path(n).name == filename]
        if len(entries) != 1:
            raise ValueError(f"missing unique {filename} in artifact {item['id']}")
        return json.loads(archive.read(entries[0]))


def verify_record(doc, number, worker):
    if (doc["worker"], int(doc["run"]), doc["exit_status"]) != (worker, number, 0):
        raise ValueError("receipt provenance mismatch")
    if "4.33.1" not in doc["compiler"] or COMPILER not in doc["compiler"]:
        raise ValueError("unexpected compiler")


def make42(run, worker):
    membership = json.loads((WORKER / "checker/population22-membership-ranges.json").read_bytes())
    geometry = json.loads((WORKER / "checker/full22-first-range-roots.json").read_bytes())
    if (membership["complete_ranges"], membership["prefixes"], membership["profiles"]) != (32, 1024, 265779):
        raise Pending("membership roots still outstanding")
    if sorted(r["index"] for r in geometry["ranges"] if r["kernel_root_exit"] == 0) != list(range(24)):
        raise Pending("geometric roots still outstanding")
    bank = completed(run, worker)
    item = bank["population22-catalogue-reindexing-" + worker]
    doc = original_json(item, "catalogue-routing.json")
    verify_record(doc, run, worker)
    sizes = (doc["profiles"], doc["initial_classes"], doc["numeric_ranges"], doc["census_ranges"])
    if sizes != (265779, 1024, 24, 32) or doc["physical_sha256"] != membership["physical_catalogue_sha256"]:
        raise ValueError("routing did not cover the two complete orders of the same physical catalogue")
    return {"routing": {"run": run, "worker": worker, **identity(item)}}


def accepted_density():
    worker = "166192e023bbec7702fabad4c932b04988e8f11a"
    run = 47609214320
    bank = completed(run, worker)
    pin = json.loads((WORKER / "checker/canonical44.json").read_bytes())
    item = bank["canonical-interval90-le44-" + worker]
    assert pin["artifact"]["id"] == item["id"] and pin["artifact"]["sha256"] == item["digest"]
    doc = original_json(item, "canonical44.receipt.json")
    verify_record(doc, run, worker)
    assert (doc["lower"], doc["upper"]) == (40, 44)
    name = "Erdos142Interval90.CertifiedContiguous.exact_density"
    assert name in doc["axioms"] and set(doc["axioms"][name]) <= {"propext", "Quot.sound", "Classical.choice"}
    return {"run": run, "worker": worker, **identity(item)}


def make40(fibre_run, fibre_worker, dense_run, dense_worker):
    if not (WORKER / "checker/thinning42-original-inputs.json").is_file():
        raise Pending("install the verified population-22 routing input first")
    fibres = completed(fibre_run, fibre_worker)
    root = fibres["fibre21-universal"]
    doc = original_json(root, "receipt-join.json")
    verify_record(doc, fibre_run, fibre_worker)
    if (doc["kind"], doc["parts"], doc["words"], doc["root"]) != ("joined", 96, 8281508, "Fibre21Universal"):
        raise ValueError("incomplete 21-point root")
    first = {"run": fibre_run, "worker": fibre_worker,
             "base": identity(fibres["fibre21-base"]), "root": identity(root),
             "parts": [identity(fibres[f"fibre21-part-{i}"]) for i in range(96)]}
    installed = WORKER / "checker/full90-original-inputs.json"
    if installed.is_file() and "density" in json.loads(installed.read_bytes()):
        return {"population21": first, "density": accepted_density()}
    try:
        dense = completed(dense_run, dense_worker)
    except (Pending, Unsuccessful):
        return {"population21": first, "density": accepted_density()}
    last = {"run": dense_run, "worker": dense_worker}
    for p, count in [(23, 2892), (24, 2)]:
        item = dense[f"dense-half-{p}-{dense_worker}"]
        rec = original_json(item, f"dense-{p}-receipt.json")
        verify_record(rec, dense_run, dense_worker)
        if (rec["population"], rec["count"]) != (p, count):
            raise ValueError("incomplete dense half classification")
        last[str(p)] = identity(item)
    return {"population21": first, "dense": last}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int, choices=[40, 42])
    parser.add_argument("--routing-run", type=int, default=47670662559)
    parser.add_argument("--routing-worker", default="abba72ad02a3d45f4be4be4e087bd92c23768c5d")
    parser.add_argument("--fibre-run", type=int, default=47682246203)
    parser.add_argument("--fibre-worker", default="2dbe9ba3273c9dc9e0fb668f1c5331d3790a3405")
    parser.add_argument("--dense-run", type=int, default=47682006774)
    parser.add_argument("--dense-worker", default="a4543f1bf41f6b7f74757aea52fed471ce1ef9a6")
    args = parser.parse_args()
    try:
        if args.bound == 42:
            result = make42(args.routing_run, args.routing_worker)
            name = "thinning42-original-inputs.json"
        else:
            result = make40(args.fibre_run, args.fibre_worker, args.dense_run, args.dense_worker)
            name = "full90-original-inputs.json"
    except Pending as pending:
        print(str(pending), file=sys.stderr)
        return 3
    target = WORKER / "checker" / name
    content = json.dumps(result, indent=2) + "\n"
    if target.exists():
        if json.loads(target.read_bytes()) != result:
            raise ValueError("existing inputs have a different verified provenance")
        return 0
    # A simultaneous publisher may have enrolled the same immutable manifest.
    staged = target.with_suffix(f".{os.getpid()}.tmp")
    try:
        staged.write_text(content, encoding="utf-8")
        try:
            os.link(staged, target)
        except FileExistsError:
            if json.loads(target.read_bytes()) != result:
                raise
    finally:
        staged.unlink(missing_ok=True)
    print(target, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())

"""Rebuild either complete theorem from its original certificate and pinned source worktree."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PLAN = json.loads((HERE / "two-complete-proofs.json").read_bytes())
SOURCE_PREFIX = "research/math-fleet/workers/w402/"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def head(directory):
    return subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()


def verify_source(proof, worker, canonical):
    row = PLAN["canonical"]["parent"]
    raw = (canonical / row["path"]).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if (blob != row["blob"] or head(worker) != proof["worker"]
            or head(canonical) != "e98e2cebef237e8c15e25dcb7941d65ce0a4a9ac"):
        raise ValueError("canonical input or worker checkout differs from the accepted run")
    source = (worker / proof["source"].removeprefix(SOURCE_PREFIX)).read_bytes()
    statement = raw.decode().split("def H1 : Prop :=\n")[1].split("\n\n")[0]
    if (sha(source) != proof["source_sha256"] or sha(statement.encode()) != PLAN["canonical"]["statement_sha256"]
            or source.count(("theorem bounded_two_defects :\n" + statement + " := by\n").encode()) != 1):
        raise ValueError("complete theorem has a different quantified statement")


def verify_archives(folder):
    paths = {}
    for row in PLAN["archives"]:
        filename = folder / (str(row["id"]) + ".zip")
        raw = filename.read_bytes()
        if len(raw) != row["bytes"] or sha(raw) != row["sha256"]:
            raise ValueError("original archive digest differs: " + filename.name)
        paths[row["id"]] = filename
    return paths


def verify_final(proof, result):
    published = result.get("olean_sha256") or result.get("objects", {}).get("W402Unrestricted.olean")
    if (not result["accepted"] or result["exit"] != 0 or result["command"]["exit"] != 0
            or result["source_sha256"] != proof["source_sha256"] or published != proof["olean"]
            or set(result["axioms"][proof["declaration"]]) != {"propext", "Classical.choice", "Quot.sound"}):
        raise ValueError("fresh compiler output differs from the original accepted theorem")
    return result


def replay_unrestricted(worker, mathlib, work, archives, proof, inputs_only):
    sys.path.insert(0, str(worker / "search"))
    import unrestricted_kernel as kernel

    manifest = json.loads((worker / "checker/unrestricted-kernel.json").read_bytes())
    if sha((worker / "search/shard_replay.py").read_bytes()) != manifest["generator_sha256"]:
        raise ValueError("row generator differs")
    data, receipts = work / "data", work / "receipts"
    data.mkdir(parents=True)
    receipts.mkdir()
    with zipfile.ZipFile(archives[PLAN["original_unrestricted_input"]]) as archive:
        status = json.loads(archive.read("status.json"))
        rows = json.loads(gzip.decompress(archive.read("certificate.json.gz")))
    if (not status["complete"] or status["bound"] != 21 or status["rows"] != len(rows)
            or len(rows) != manifest["rows"] or kernel.projection_count(rows, 21) != len(rows)):
        raise ValueError("unrestricted certificate has an incomplete reachable root")
    stages = kernel.generate(rows, 21, data, manifest["width"])
    if stages[1] != ["W402ShardDB"] or stages[3] != ["W402ShardFinal"]:
        raise ValueError("the original generator returned a different database layout")
    regions = kernel.regional_database(data, stages[0], manifest["width"], 21)
    base = []
    for item in manifest["helper_sources"]:
        name = item["module"]
        raw = (worker / "lean" / (name + ".lean")).read_bytes()
        if sha(raw) != item["sha256"]:
            raise ValueError("changed ordinary Lean helper: " + name)
        (data / (name + ".lean")).write_bytes(raw)
        base.append(name)
    final = (worker / "unrestricted/W402Unrestricted.lean").read_bytes()
    (data / "W402Unrestricted.lean").write_bytes(final)
    expected = {}
    for entry in PLAN["archives"]:
        if entry["run"] != proof["run"]:
            continue
        with zipfile.ZipFile(archives[entry["id"]]) as archive:
            for name in archive.namelist():
                if not name.endswith(".json"):
                    continue
                record = json.loads(archive.read(name))
                for row in record if isinstance(record, list) else [record]:
                    if not isinstance(row, dict) or "module" not in row or row.get("accepted") is not True:
                        continue
                    name = row["module"]
                    checksum = row["source_sha256"]
                    if row["exit"] != 0 or row["command"]["exit"] != 0 or expected.get(name, checksum) != checksum:
                        raise ValueError("inconsistent original compiler receipts for " + name)
                    expected[name] = checksum
    ordered = [[name] for name in base] + [stages[0], regions, stages[1], stages[2], stages[3], ["W402Unrestricted"]]
    for group in ordered:
        for name in group:
            if expected.get(name) != sha((data / (name + ".lean")).read_bytes()):
                raise ValueError("generated module differs from its archived original receipt: " + name)
    if inputs_only:
        return {"scope": "source regeneration", "mode": "unrestricted", "rows": len(rows),
                "original_module_receipts_verified": sum(len(group) for group in ordered),
                "registered_declaration": proof["declaration"]}
    env = kernel.environment(worker, mathlib, work, data, receipts, manifest, {"base": base})
    result = kernel.compile_stages(ordered, data, receipts, env)[-1]
    return verify_final(proof, result)


def replay_distance(worker, canonical, mathlib, work, archives, proof, lean_bin, inputs_only):
    sys.path.insert(0, str(worker / "search"))
    import finish_explicit

    packets = work / "original-distances"
    packets.mkdir(parents=True)
    for entry in PLAN["archives"]:
        if entry["run"] != proof["run"] or not entry["name"].startswith("w402-complete-distance-"):
            continue
        folder = packets / entry["name"]
        with zipfile.ZipFile(archives[entry["id"]]) as archive:
            for info in archive.infolist():
                relative = PurePosixPath(info.filename)
                if relative.is_absolute() or ".." in relative.parts or "\\" in info.filename:
                    raise ValueError("invalid relative name in original distance packet")
                if info.is_dir():
                    continue
                dest = folder.joinpath(*relative.parts)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(archive.read(info))
    result = work / "joined"
    result.mkdir()
    if inputs_only:
        manifest = json.loads((worker / "checker/explicit-final.json").read_bytes())
        positions = json.loads((worker / "checker/explicit-positions.json").read_bytes())
        positions["targets"] = json.loads((worker / "checker/clustered-positions.json").read_bytes())["targets"]
        verified = finish_explicit.install_distance_objects(packets, result, proof["worker"], positions, manifest)
        for distance in manifest["short_cases"]:
            target = next(row for row in positions["targets"] if row["distance"] == distance)
            if sha((worker / "clustered" / ("ExplicitDistance" + str(distance) + ".lean")).read_bytes()) != target["sha256"]:
                raise ValueError("unmatched remaining distance source")
        for row in manifest["structure"]:
            if sha((worker / "lean" / (row["module"] + ".lean")).read_bytes()) != row["sha256"]:
                raise ValueError("unmatched structural dependency")
        return {"scope": "source and compiled input verification", "mode": "eight-distances",
                "compiled_distance_rows": verified["rows"], "distances_checked": list(range(2, 10)),
                "original_module_receipts_verified": len(verified["modules"]),
                "distinct_objects_verified": len(verified["objects"]), "registered_declaration": proof["declaration"]}
    code = finish_explicit.main(worker, canonical, mathlib, packets, result, lean_bin, True)
    if code:
        raise RuntimeError("the original distance join did not compile")
    return verify_final(proof, json.loads((result / "receipts/W402Final.receipt.json").read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["unrestricted", "eight-distances"])
    for name in ("worker", "canonical", "mathlib", "work", "archives", "lean_bin"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--check-inputs", action="store_true",
                        help="reconstruct and verify original inputs without invoking Lean")
    args = parser.parse_args()
    proof, = (entry for entry in PLAN["proofs"] if entry["name"] == args.mode)
    worker, canonical, mathlib, work, folder, lean_bin = (
        getattr(args, name).resolve() for name in ("worker", "canonical", "mathlib", "work", "archives", "lean_bin"))
    verify_source(proof, worker, canonical)
    if not args.check_inputs and head(mathlib) != PLAN["mathlib"]:
        raise ValueError("unexpected Mathlib revision")
    os.environ["PATH"] = str(lean_bin) + os.pathsep + os.environ["PATH"]
    archives = verify_archives(folder)
    if work.exists():
        raise ValueError("choose a fresh work directory to preserve earlier receipts")
    if args.mode == "unrestricted":
        fresh = replay_unrestricted(worker, mathlib, work, archives, proof, args.check_inputs)
    else:
        fresh = replay_distance(worker, canonical, mathlib, work, archives, proof, lean_bin, args.check_inputs)
    output = "reconstructed-inputs.json" if args.check_inputs else "complete-theorem-receipt.json"
    (work / output).write_text(json.dumps(fresh, indent=2) + "\n")
    print(json.dumps(fresh, indent=2))


if __name__ == "__main__":
    main()

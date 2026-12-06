"""Authenticate the five final GitHub Actions artifacts for the W67 finite K4 work.

The pins are original GitHub artifact ZIP digests. Keep the archives intact.
Run with Python 3.10+ and zstd installed.
"""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import zipfile


def verify(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(z, member):
    return json.loads(z.read(member))


def check_lean(z, pin, edge_count):
    manifest = read_json(z, "manifest.json")
    verify(manifest["complete"] and not manifest["missing"], "incomplete cohort")
    verify(manifest["worker_commit"] == pin["head"], "wrong worker commit")
    expected_ids = list(range(4881, 4974)) if edge_count == 175 else list(range(4974))
    verify(sorted(manifest["parent_ids"]) == expected_ids, "parent coverage")
    export = "FleetHelpers.ThirteenE175Classification.refute" if edge_count == 175 else "FleetHelpers.ThirteenE174Classification.classified"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    verify(manifest["footprints"] == {export: axioms}, "unexpected footprint")

    compressed = z.read("oleans.tar.zst")
    verify(sha(compressed) == manifest["archive_sha256"], "wrong olean archive")
    payload = subprocess.run(["zstd", "-dq", "-c"], input=compressed,
                             stdout=subprocess.PIPE, check=True).stdout
    members = {}
    with tarfile.open(fileobj=io.BytesIO(payload)) as archive:
        for member in archive:
            if member.isdir():
                continue
            name = Path(member.name)
            if name.suffix != ".olean" or name.parent != Path("FleetHelpers"):
                raise ValueError(f"unexpected olean path {name}")
            verify(member.isfile() and name.stem not in members, "duplicate olean")
            members[name.stem] = sha(archive.extractfile(member).read())
    expected = {name: data if isinstance(data, str) else data["olean"]
                for name, data in manifest["oleans"].items()}
    verify(members == expected, "olean/member digest mismatch")
    if edge_count == 174:
        rows = dict(json.loads(line) for line in z.read("compiled.jsonl").splitlines())
        verify(rows == manifest["oleans"], "compiled dependency ledger mismatch")

    commands = [json.loads(line) for line in z.read("commands.jsonl").splitlines()]
    verify(all(cmd["exit"] == 0 for cmd in commands), "nonzero compiler exit")
    version = manifest["compiler"]
    verify("4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
           "unexpected toolchain")
    last = commands[-1]
    expected_msg = f"'{export}' depends on axioms: [{', '.join(axioms)}]"
    verify(json.loads(last["stdout"])["data"] == expected_msg and last["stderr"] == "",
           "axiom diagnostic differs from the manifest")
    return {"parents": len(expected_ids), "kernel_export": export,
            "axioms": axioms, "lean": version, "zero_exit_commands": len(commands),
            "verified_olean_files": len(members), "prior_archives": len(manifest["prior_archives"]),
            "audit_command": last["argv"], "audit_stdout": last["stdout"], "audit_exit": last["exit"]}


def check_native(z, pin, i):
    if i == 0:
        result = read_json(z, "summary.json")
        verify(result["complete"] and result["total"] == 1365, "incomplete 14 replay")
        verify(result["classes"] == {"52": 1337, "53": 26, "54": 2}, "root counts")
        verify(result["head"] == pin["head"] and int(result["run"]) == pin["run"], "head/run")
        verify([r["shard"] for r in result["shards"]] == list(range(16)), "missing shard")
        verify(sum(r["count"] for r in result["shards"]) == 1365, "wrong shard total")
        verify(result["levels"]["11"]["children"] == 0, "residual extension")
        return result
    verify(z.read("commit.txt").decode().strip() == pin["head"], "wrong native checkout")
    node = z.read("node.txt").decode().strip()
    if i == 1:
        result = {k: read_json(z, k + ".json") for k in ("weighted", "orbits", "four", "residual")}
        verify(result["weighted"]["assignments"] == 75214 and result["weighted"]["passes"] == 0,
               "weighted subset bound")
        orbits = result["orbits"]
        verify(orbits["unlabelled"] == 4277 and orbits["minimumForced"] == 10 and
               orbits["labelled"] == orbits["expected"] == "41698891230360" and
               orbits["eligible"] == 78 and orbits["possible"] == 0, "orbit completeness")
        verify(len(result["four"]["types"]) == 7 and result["four"]["survivors"] == 0 and
               result["four"]["calls"] == 46977, "four-hole residual")
    else:
        result = json.loads(z.read("replay.txt"))
        verify(result == {"complete": True, "counts": {
            "173": {"parents": 13577, "nodes": 6978045, "completions": 188},
            "174": {"parents": 138, "nodes": 9197792, "completions": 1619}
        }, "ordinary_types": 286}, "ordinary generation mismatch")
    return {"node": node, "result": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs=5, type=Path)
    options = parser.parse_args()
    pins = json.loads(Path(__file__).with_name("pins.json").read_text())
    report = []
    for i, (pin, filename) in enumerate(zip(pins, options.archives, strict=True)):
        payload = filename.read_bytes()
        verify(len(payload) == pin["zip_size"] and sha(payload) == pin["zip_sha256"],
               f"wrong artifact bytes for {pin['run']}")
        verify(pin["completed_jobs"] == pin["job_count"], "unfinished run")
        with zipfile.ZipFile(io.BytesIO(payload)) as z:
            verify(z.testzip() is None, "invalid ZIP CRC")
            result = check_native(z, pin, i) if i < 3 else check_lean(z, pin, (175, 174)[i - 3])
            report.append({"run": pin["run"], "artifact_id": pin["artifact_id"],
                           "archive_sha256": sha(payload), "verified": result})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

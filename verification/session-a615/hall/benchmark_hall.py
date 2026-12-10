"""Measure only: partial-Hall search counts; no proof status is implied."""
import argparse, base64, gzip, hashlib, json, subprocess, time
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--capsule", type=Path, required=True)
p.add_argument("--search", type=Path, required=True)
args = p.parse_args()
raw = args.capsule.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "841c82930c10503ba1382dc451166365e4c3ea46f23e045b257bec6902ea9136"
cap = json.loads(raw)["files"]
src = args.search.read_bytes()
assert hashlib.sha1(b"blob " + str(len(src)).encode() + b"\0" + src).hexdigest() == "4e530b65bfdc4de5aced0f8caf78fe4ca8c9e857"
text = src.decode()
for old, new in [
    ("if(pop(layer)==6)", "if(0 < pop(layer) && pop(layer) <= 6)"),
    ("subset<64", "subset<(1u<<at)"),
    ("code=30000+35*s+v;", "code=30000+64*(35*s+v)+subset;"),
]:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
out = Path("results")
out.mkdir(exist_ok=True)
source = out / "sym_search_partial.cpp"
source.write_text(text)
binary = out / "sym_search_partial"
command = ["c++", "-O3", "-std=c++17", str(source), "-o", str(binary)]
subprocess.run(command, check=True)
fixture = json.loads(gzip.decompress(base64.b64decode(cap["sym-enumeration.json"]["gzip_base64"], validate=True)))
baseline = {r["mask"]: r for r in fixture["cases"]}
report = {
    "status": "NUMERICAL_DIAGNOSTIC",
    "scope": "The search is not trusted. Hall and radius pruning require independent Lean replay.",
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "original_source_sha256": hashlib.sha256(src).hexdigest(),
    "original_git_blob": "4e530b65bfdc4de5aced0f8caf78fe4ca8c9e857",
    "compile_command": command,
    "cases": [],
}
for mask in [4459, 4458, 4970, 4681, 4680]:
    start = time.monotonic()
    cmd = [str(binary.resolve()), str(mask), "0", "-", "extras", "hall"]
    row = {"mask": mask, "command": cmd, "baseline": baseline[mask]}
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=850)
        row.update(exit_status=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)
        if proc.returncode == 0:
            row["result"] = json.loads(proc.stdout)
            if row["result"]["complete"]:
                assert row["result"]["models"] == baseline[mask]["models"], row
    except subprocess.TimeoutExpired:
        row["status"] = "TIMEOUT_850_SECONDS"
    row["seconds"] = time.monotonic() - start
    report["cases"].append(row)
    (out / "hall-benchmark.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(row), flush=True)
binary.unlink()

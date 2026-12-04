"""Prepare actual lower forests for the fixed score89 menu only.

Uses the unmodified pinned owner search and verifier. No upper cap, Hamiltonian
base orbit, full root, or exhaustive lower-wiring coverage is claimed.
"""
import concurrent.futures
import hashlib
import json
import pathlib
import subprocess
import time
from datetime import datetime, timezone
from verify import verify, check_packet

ROOT = pathlib.Path(__file__).resolve().parent
IN = (2, 6, 8, 10, 12, 16, 20, 24, 38, 52)
OUT = (2, 5, 6, 8, 14, 16, 18, 28, 46)
check_packet()

def phase(t):
    cmd = [str(ROOT / "search"), str(t), "1", "80000", "16", "65",
           ",".join(map(str, IN)), ",".join(map(str, OUT))]
    started = time.monotonic()
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
        code, stdout, stderr = p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired as e:
        code = 124
        stdout, stderr = (e.stdout or b"").decode(), (e.stderr or b"").decode()
    (ROOT / f"phase{t}.raw.txt").write_text(stdout)
    (ROOT / f"phase{t}.stderr.txt").write_text(stderr)
    rows = []
    for line in stdout.splitlines():
        ts, ds, *pairs = line.split()
        assert int(ts) == t
        edges = [tuple(map(int, s.split(","))) for s in pairs]
        wiring = verify(t, int(ds), edges, IN, OUT)
        rows.append({"denominator": int(ds), "edges": edges, "wiring": wiring})
    assert len({tuple(row["wiring"]) for row in rows}) == len(rows)
    result = {"phase": t, "command": cmd, "exit_code": code,
              "elapsed_seconds": time.monotonic()-started, "records": rows,
              "status": "verified finite lower forests" if rows else "UNKNOWN, no lower forest found within budget"}
    (ROOT / f"phase{t}.json").write_text(json.dumps(result, separators=(",", ":")) + "\n")
    return result

started = datetime.now(timezone.utc).isoformat()
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    rows = list(pool.map(phase, range(61, 69)))
menu = {"missing_in": IN, "missing_out": OUT,
        "phases": {str(row["phase"]): row["records"] for row in rows}}
(ROOT / "lower-menu89.json").write_text(json.dumps(menu, separators=(",", ":")) + "\n")
receipt = {
    "scope": "conditional lower forests for preserved score89 low interface only",
    "upper_complete": False, "actual_periodic_bases": 0, "all_n_proof": False,
    "started_utc": started, "finished_utc": datetime.now(timezone.utc).isoformat(),
    "incoming": IN, "outgoing": OUT,
    "phase_counts": {str(row["phase"]): len(row["records"]) for row in rows},
    "all_phases_have_a_forest": all(row["records"] for row in rows),
    "exact_replay": "Pinned owner verifier: Fraction sum, degrees, coverage and finite cut wiring",
    "source_manifest_sha256": hashlib.sha256((ROOT / "source-manifest.json").read_bytes()).hexdigest(),
    "menu_sha256": hashlib.sha256((ROOT / "lower-menu89.json").read_bytes()).hexdigest(),
    "generator_sha256": hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
}
(ROOT / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)

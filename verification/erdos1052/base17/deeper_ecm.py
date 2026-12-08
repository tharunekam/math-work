"""Run 16 new deterministic curves per base-17 odd cofactor."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import json
import os
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
RUNTIME = HERE.parent / "runtime-ecm" / "unpacked" / "usr"
os.environ.setdefault("ECM_BINARY", str(RUNTIME / "bin" / "ecm"))
os.environ["LD_LIBRARY_PATH"] = str(RUNTIME / "lib" / "x86_64-linux-gnu") + ":" + os.getenv("LD_LIBRARY_PATH", "")
import independent_ecm as previous

BOUNDS = (350_000, 70_000_000)
SIGMAS = {512: list(range(202_650_001, 202_650_017)), 1024: list(range(202_651_001, 202_651_017))}

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def run(e, sigma):
    n = (17**e + 1) // 2
    rec = previous.curve(n, sigma, BOUNDS)
    assert rec["input_sha256"] == previous.EXPECTED_INPUTS[e]
    assert re.search(rf"\bsigma=0:{sigma}\b", rec["stdout"])
    return {"exponent": e, **rec}

def main():
    start = previous.stamp()
    prior_receipts = [HERE / "independent_ecm.json", HERE.parent / "base17.json"]
    first = json.loads(prior_receipts[0].read_text())
    earlier = json.loads(prior_receipts[1].read_text())
    used = {r["sigma"] for r in first["runs"]}
    for r in earlier["gmp_ecm"]["runs"]:
        args = r["command"]
        if "-sigma" in args:
            used.add(int(args[args.index("-sigma") + 1].split(":")[-1]))
    sigmas = [s for rows in SIGMAS.values() for s in rows]
    assert len(set(sigmas)) == len(sigmas) == 32 and used.isdisjoint(sigmas)
    assert digest(Path(previous.BINARY)) == first["program_sha256"]
    controls = []
    for bounds, stage in [((2000, 20000), 1), ((10, 500), 2)]:
        control = previous.curve(1009*((1 << 127) - 1), 6_500_721, bounds)
        assert [(r["step"], r["factor"]) for r in control["factors"]] == [(stage, "1009")]
        controls.append(control)
    runs = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        jobs = [pool.submit(run, e, SIGMAS[e][j]) for j in range(16) for e in (512, 1024)]
        for job in as_completed(jobs):
            record = job.result()
            runs.append(record)
            print(f'{len(runs)}/32 e={record["exponent"]} sigma={record["sigma"]} factors={record["factors"]}', flush=True)
    runs.sort(key=lambda r: (r["exponent"], r["sigma"]))
    receipt = {
        "targets": earlier["targets"], "formula": "(17^e + 1) / 2", "B1": BOUNDS[0], "B2": BOUNDS[1],
        "curves_per_input": 16, "sigmas": SIGMAS, "prior_work_target_sigmas": sorted(used),
        "audit_inputs_sha256": {path.name: digest(path) for path in prior_receipts},
        "input_sha256": previous.EXPECTED_INPUTS, "program_sha256": digest(Path(previous.BINARY)),
        "shared_driver_sha256": digest(HERE / "independent_ecm.py"), "driver_sha256": digest(Path(__file__)),
        "started": start, "ended": previous.stamp(), "controls": controls, "runs": runs,
        "factors": [{"exponent": r["exponent"], **f} for r in runs for f in r["factors"]],
        "scope": "Finite two-stage ECM coverage. A negative run proves no general factor exclusion.",
    }
    (HERE / "deeper_ecm.json").write_text(json.dumps(receipt, indent=2) + "\n")

if __name__ == "__main__":
    main()

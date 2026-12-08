"""Replay the deterministic two-stage GMP-ECM batch (ECM_BINARY defaults to ecm)."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import time

BINARY = shutil.which(os.environ.get("ECM_BINARY", "ecm"))
if not BINARY:
    raise SystemExit("GMP-ECM executable required; set ECM_BINARY if needed")
HERE = Path(__file__).resolve().parent
BOUNDS = (100_000, 20_000_000)
COUNT = 24
SOURCE_DIGEST = sha256(Path(__file__).read_bytes()).hexdigest()
EXPECTED_INPUTS = {
    512: "41fbbdf95cbf6acfcd04319e3e4b0fa47b8ff9021f24215d0b90395a426b67d1",
    1024: "82ede2fc052c1af74d35084de832b7cce676848032ff9267a10aa3ed905fdfd7",
}


def stamp():
    return datetime.now(timezone.utc).isoformat()


def curve(n, sigma, bounds):
    source = str(n) + "\n"
    args = ["-sigma", str(sigma), "-maxmem", "32", *map(str, bounds)]
    start = stamp()
    tick = time.monotonic()
    proc = subprocess.run([BINARY, *args], input=source, text=True, capture_output=True)
    elapsed = time.monotonic() - tick
    output = proc.stdout
    matches = re.findall(r"^\*+ Factor found in step (\d+): (\d+)$", output, re.M)
    found = [(int(stage), int(factor)) for stage, factor in matches]
    proper = [(stage, factor) for stage, factor in found if 1 < factor < n and n % factor == 0]
    if len(proper) != len(found):
        raise RuntimeError(f"Degenerate curve on sigma {sigma}: {output}")
    if proper:
        if not (proc.returncode & 2):
            raise RuntimeError(f"Unexpected factor exit status: {proc.returncode}")
    elif proc.returncode != 0 or "Step 2 took " not in output or "Step 1 took " not in output:
        raise RuntimeError(f"Incomplete curve: {output} {proc.stderr}")
    return {
        "arguments": args, "sigma": sigma, "input_sha256": sha256(source.encode()).hexdigest(),
        "start": start, "wall_seconds": round(elapsed, 3), "exit_code": proc.returncode,
        "factors": [{"step": stage, "factor": str(factor), "input_mod_factor": n % factor,
                     "factor_mod_6": factor % 6,
                     "minus_one_moduli": [p for p in (5,7,11,31) if factor % p == p-1]}
                    for stage, factor in proper],
        "stdout": output, "stderr": proc.stderr,
    }


def target(e, j):
    n = (17**e + 1) // 2
    sigma = 168_000_007 + e*100 + j
    result = curve(n, sigma, BOUNDS)
    assert result["input_sha256"] == EXPECTED_INPUTS[e]
    return {"exponent": e, **result}


def main():
    starting = stamp()
    controls = []
    for bounds, stage in [((2000, 20000), 1), ((10, 500), 2)]:
        record = curve(1009*((1 << 127)-1), 6_500_721, bounds)
        assert [(r["step"], r["factor"]) for r in record["factors"]] == [(stage, "1009")]
        controls.append(record)
    results = []
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [pool.submit(target, e, j) for j in range(COUNT) for e in (512, 1024)]
        for future in as_completed(futures):
            r = future.result()
            print(f'{len(results)+1}/{len(futures)} e={r["exponent"]} sigma={r["sigma"]} elapsed={r["wall_seconds"]} factors={r["factors"]}', flush=True)
            results.append(r)
    results.sort(key=lambda r: (r["exponent"], r["sigma"]))
    assert len({(r["exponent"], r["sigma"]) for r in results}) == 2*COUNT
    assert all(r["sigma"] != 20261208 for r in results)
    receipt = {
        "session": "sess-20261208-0643-f99c", "input": "(17^e+1)/2 as decimal with trailing newline",
        "program_sha256": sha256(Path(BINARY).read_bytes()).hexdigest(),
        "driver_sha256": SOURCE_DIGEST, "start": starting, "end": stamp(),
        "B1": BOUNDS[0], "B2": BOUNDS[1], "curves_per_input": COUNT,
        "prior_ecm_sigma_in_parent_search_receipt": 20261208, "controls": controls,
        "proper_factors": [r["factors"] for r in results if r["factors"]], "runs": results,
        "scope": "Finite deterministic curve coverage. A negative run on a curve does not exclude a factor.",
    }
    (HERE / "independent_ecm.json").write_text(json.dumps(receipt, indent=2)+"\n")


if __name__ == "__main__":
    main()

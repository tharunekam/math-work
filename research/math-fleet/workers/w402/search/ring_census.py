"""Complete and independently audit all admissible marked-ring cases at order 21."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

from audit_geodesic import inspect_certificate


def validated(folder, length, arc):
    status = folder / "status.json"
    archive = folder / "certificate.json.gz"
    if not status.exists() or not archive.exists():
        return None
    row = json.loads(status.read_bytes())
    if not row["complete"]:
        return None
    raw = gzip.decompress(archive.read_bytes())
    if hashlib.sha256(raw).hexdigest() != row["sha256"]:
        raise ValueError(f"certificate digest at {folder}")
    result = inspect_certificate(json.loads(raw))
    if result["longest"] != length or result["arc"] != arc or result["rows"] != row["rows"]:
        raise ValueError(f"certificate scope at {folder}")
    if result["witnesses"] != row["witnesses"]:
        raise ValueError(f"witness inventory at {folder}")
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--workers", type=int, default=2)
    args = parser.parse_args()
    args.folder.mkdir(parents=True, exist_ok=True)
    search = Path(__file__).with_name("chunked_search.py")
    all_cases = [(n, j) for n in range(5, 22) if n not in (8, 16) for j in range(2, n // 2 + 1)]

    def solve(case):
        n, j = case
        directory = args.folder / f"ring-{n}-{j}"
        directory.mkdir(exist_ok=True)
        # Two pilot searches have their own working directories. Reuse them
        # only after their independent archive and witness inventory agree.
        pilot = args.folder.parent / f"ring-{n}-{j}"
        if pilot.exists():
            receipt = validated(pilot, n, j)
            if receipt is not None:
                return n, j, receipt, str(pilot)
        receipt = validated(directory, n, j)
        while receipt is None:
            while shutil.disk_usage(directory).free < 4 * 1024 * 1024:
                time.sleep(10)
            with (directory / "search.log").open("a") as log:
                run = subprocess.run([sys.executable, str(search), "21", str(directory), "--ring", str(n),
                                      "--arc", str(j), "--minutes", "12"], stdout=log, stderr=subprocess.STDOUT)
            if run.returncode not in (0, 2, -9, 137):
                if shutil.disk_usage(directory).free < 4 * 1024 * 1024:
                    continue
                raise RuntimeError(f"case {n},{j} failed with code {run.returncode}")
            receipt = validated(directory, n, j)
        for part in directory.glob("part-*.jsonl.gz"):
            part.unlink()
        print(f"Verified ring {n}, arc {j}: {receipt['rows']} rows.",flush=True)
        return n, j, receipt, str(directory)

    # Longer seeds leave fewer unnamed vertices. Finish each exact arc separately.
    cases = sorted(all_cases, key=lambda c: (-c[0], c[1]))
    results = []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        for n, j, receipt, path in pool.map(solve, cases):
            results.append({"length":n,"arc":j,"path":path,"rows":receipt["rows"],"sha256":receipt["sha256"]})
            temp = args.folder / "manifest.tmp"
            temp.write_text(json.dumps(sorted(results,key=lambda r:(r["length"],r["arc"])),indent=2)+"\n")
            temp.replace(args.folder / "manifest.json")
    assert len(results) == len(all_cases)
    print(f"All {len(results)} admissible ring cases independently validated.",flush=True)


if __name__ == "__main__":
    main()

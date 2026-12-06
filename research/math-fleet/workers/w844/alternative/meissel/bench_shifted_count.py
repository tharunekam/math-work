"""Time the two Lean reductions against identical, independently counted odd-prime masks."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


def case(width, origin, cutoff):
    cells = bytearray(b"\x01") * width
    for p in range(3, cutoff + 1, 2):
        if any(p % q == 0 for q in range(3, int(p ** 0.5) + 1, 2)):
            continue
        start = (-(2 * origin + 1) * ((p + 1) // 2)) % p
        cells[start::p] = bytes(len(cells[start::p]))
    packed = bytearray((width + 7) // 8)
    for i, bit in enumerate(cells):
        if bit:
            packed[i // 8] |= 1 << (i % 8)
    return "0x" + packed[::-1].hex(), sum(cells)


def main():
    dest = Path(sys.argv[1]).resolve()
    dest.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(Path.cwd()), env.get("LEAN_PATH", "")])
    env["PYTHONIOENCODING"] = "utf-8"
    records = []
    for width in (16384, 65536, 262144):
        samples = [(origin, cut, *case(width, origin, cut))
                   for origin in (0, 603702, 131072031) for cut in (13, 89, 1823)]
        for mode, expr, dep in [("original", "H1P2E.ecnt", "SegmentDonor"),
                                ("shifted", "W844.ShiftedCount.count", "ShiftedCount")]:
            name = f"W844Count{width}{mode}"
            path = Path(name + ".lean")
            lines = [f"import {dep}", "", "/-! Complete population counts of nine actual odd-prime sieve masks. -/", "",
                     "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", "namespace " + name, ""]
            for i, (_, _, word, expected) in enumerate(samples):
                lines += [f"/-- Exact count for the independently generated sieve mask {i}. -/",
                          f"theorem sample{i} : {expr} {word} {width} = {expected} := by decide +kernel",
                          f"#print axioms sample{i}", ""]
            path.write_text("\n".join(lines + ["end " + name, ""]), encoding="utf-8", newline="\n")
            cmd = ["lean", "-j1", "-M", "5200", "-DwarningAsError=true", str(path)]
            start = time.monotonic()
            run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            transcript = run.stdout.decode("utf-8", errors="replace")
            (dest / (name + ".log")).write_bytes(run.stdout)
            complete = all("'" + name + ".sample" + str(i) + "'" in transcript for i in range(len(samples)))
            if "sorryAx" in transcript or "Lean.ofReduceBool" in transcript:
                complete = False
            records.append({"mode": mode, "width": width, "input_count": len(samples),
                            "case_counts": [z for _, _, _, z in samples],
                            "seconds": round(time.monotonic() - start, 3), "command": cmd,
                            "exit": run.returncode, "all_reports_present": complete,
                            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
            print(transcript, records[-1], flush=True)
            (dest / "timing.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")
            if run.returncode or not complete:
                return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

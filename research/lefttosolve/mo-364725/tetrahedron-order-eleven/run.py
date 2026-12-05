"""Replay the nine-vertex triangle-row, tetrahedron-column order-eleven census."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
MIDDLE = BASE.parent / "middle-order-eleven"
GENERATOR_DIGEST = "91220fda8b224c7fed3769f6764cfe289ddb923ebed9d0088ccad4b9396e740b"
AUDITOR_DIGEST = "749d68e97192c98cf5082672d6702bfd8a75f844c9b3dbe83e402e7a4cc67005"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def make_generator(source):
    if digest(source) != GENERATOR_DIGEST:
        raise ValueError("unexpected original generator bytes")
    text = source.decode()
    for old, new in [
        ("const size=4,ground=9,order=11;", "const size=3,ground=9,order=11;"),
        ("canonical([15,23,27])", "canonical([7,11,13])"),
    ]:
        if text.count(old) != 1:
            raise ValueError(old)
        text = text.replace(old, new)
    return text.encode()


def run_part(k, options, generator, auditor, generator_digest):
    child = subprocess.Popen(["node", str(generator), str(k), str(options.modulus)],
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    result = subprocess.run([str(auditor)], stdin=child.stdout, capture_output=True)
    child.stdout.close()
    err = child.stderr.read().decode()
    status = child.wait()
    if status or result.returncode:
        raise RuntimeError((k, status, result.returncode, err, result.stderr.decode()))
    stdout = result.stdout.decode()
    counter = err.splitlines()[-1].split()
    summary = stdout.splitlines()[-3].split()
    hist = list(map(int, stdout.splitlines()[-2].split()[1:]))
    count = int(stdout.splitlines()[-1].split()[1])
    witnesses = [line for line in stdout.splitlines() if line.startswith("exception ")]
    if int(counter[-1]) != int(summary[1]) or count != sum(hist[5:]) or count != len(witnesses):
        raise RuntimeError(("stream count or witness truncation", k))
    packet = {
        "part": k, "modulus": options.modulus, "generator_exit": status, "auditor_exit": result.returncode,
        "source_sha256": {"specialized_generator": generator_digest, "replay_all.cpp": AUDITOR_DIGEST},
        "examined": int(counter[4]), "accepted": int(summary[1]), "histogram": hist,
        "uncapped_exceptions": count, "generator_stderr": err, "auditor_stdout": stdout,
    }
    out = options.output / f"part-{k:02}.json"
    temp = out.with_suffix(".partial")
    temp.write_text(json.dumps(packet, indent=2) + "\n")
    os.replace(temp, out)
    print(f"part {k} families {packet['accepted']} determinants {sum(hist)} exceptions {count}", flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--middle", type=Path, default=MIDDLE)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--modulus", type=int, default=16)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("parts", nargs="*", type=int)
    options = p.parse_args()
    parts = options.parts or list(range(options.modulus))
    if not 1 <= options.workers or len(parts) != len(set(parts)) or not all(0 <= k < options.modulus for k in parts):
        raise ValueError("invalid partitions")
    options.output.mkdir(parents=True, exist_ok=True)
    generator_data = make_generator((options.middle / "middle_forced.cjs").read_bytes())
    auditor_source = options.middle / "replay_all.cpp"
    if digest(auditor_source.read_bytes()) != AUDITOR_DIGEST:
        raise ValueError("unexpected uncapped auditor")
    with tempfile.TemporaryDirectory(dir=options.output) as tmp:
        generator = Path(tmp) / "tetra.cjs"
        generator.write_bytes(generator_data)
        auditor = Path(tmp) / "audit"
        subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(auditor_source), "-o", str(auditor)], check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=options.workers) as ex:
            futures = [ex.submit(run_part, k, options, generator, auditor, digest(generator_data)) for k in parts]
            for future in concurrent.futures.as_completed(futures):
                future.result()


if __name__ == "__main__":
    main()

"""Regenerate and kernel-check all positive witnesses with Lean 4.33.1."""
import argparse
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
FIRST, STEP, COUNT = 563014497569215, 81522374472, 6905
RESIDUE = 20979465583
STREAM_HASH = "e15a0129b85e028ffdad21d983d913acd8ec16223f6a6d570c3c8113cb65bc09"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BATCH = 64


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_witnesses():
    record = json.loads((ROOT.parent / "result.json").read_bytes())
    required = {"first": FIRST, "last": FIRST+(COUNT-1)*STEP,
                "modulus": STEP, "residue": RESIDUE, "represented": COUNT,
                "interval": [2**49, 2**50], "witness_stream_sha256": STREAM_HASH}
    if any(record.get(key) != value for key, value in required.items()):
        raise ValueError("progression metadata mismatch")
    plain = ROOT.parent / "witnesses.txt"
    stream = plain.read_bytes() if plain.exists() else gzip.decompress((ROOT.parent / "witnesses.txt.gz").read_bytes())
    if sha(stream) != STREAM_HASH:
        raise ValueError("witness stream digest mismatch")
    packed = []
    for index, line in enumerate(stream.splitlines()):
        n, a, b, c, d, x, y = map(int, line.split())
        if n != FIRST+index*STEP:
            raise ValueError(f"unexpected progression member at row {index}")
        fields = [(a, 1), (b, 3), (c, 1), (d, 3), (x, 25), (y, 25)]
        if any(v < 0 or v >= 2**bits for v, bits in fields):
            raise ValueError(f"witness field outside encoding at row {index}")
        packed.append(a + b*2 + c*16 + d*32 + x*256 + y*8589934592)
    if len(packed) != COUNT:
        raise ValueError("incomplete witness stream")
    return packed


def generate(rows):
    lines = ["import ProgressionCore", "namespace A308734Progression",
             "set_option maxRecDepth 8192"]
    terms = []
    for index in range(0, len(rows), BATCH):
        chunk = rows[index:index+BATCH]
        name = f"chunk{index}"
        numerals = ", ".join(map(str, chunk))
        lines += [f"private def data{index} : List Nat := [{numerals}]",
                  f"private theorem {name} : Covers {FIRST+index*STEP} {STEP} {len(chunk)} :=",
                  f"  checked_rows data{index} (by decide +kernel)"]
        terms.append(name)
    while len(terms) > 1:
        terms = [f"(join {terms[i]} {terms[i+1]})" if i+1 < len(terms) else terms[i]
                 for i in range(0, len(terms), 2)]
    lines += [f"theorem progression_covered : Covers {FIRST} {STEP} {COUNT} := {terms[0]}",
              "end A308734Progression"]
    return "\n".join(lines)+"\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--receipt", type=Path, help="write the completed check record here")
    args = parser.parse_args()
    lean = shutil.which(args.lean)
    if lean is None:
        raise SystemExit("Lean was not found")
    lean = str(Path(lean).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if LEAN_COMMIT not in version:
        raise SystemExit("Expected the Lean 4.33.1 release at "+LEAN_COMMIT)
    generated = generate(read_witnesses())
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        build = Path(work)
        (build/"ProgressionRows.lean").write_text(generated)
        for name in ["ProgressionCore.lean", "ProgressionResult.lean", "ProgressionAudit.lean"]:
            shutil.copyfile(ROOT/name,build/name)
        commands = []
        for name in ["ProgressionCore", "ProgressionRows", "ProgressionResult", "ProgressionAudit"]:
            cmd = ["-o",name+".olean",name+".lean"] if name != "ProgressionAudit" else [name+".lean"]
            result = subprocess.run([lean]+cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),
                                    text=True,capture_output=True)
            commands.append({"command":"LEAN_PATH=. lean "+" ".join(cmd),
                             "exit_code":result.returncode,"stdout":result.stdout,"stderr":result.stderr})
            print(f"{name}: exit {result.returncode}",flush=True)
            if result.stdout:
                print(result.stdout,end="",flush=True)
            if result.stderr:
                print(result.stderr,end="",flush=True)
            if result.returncode:
                raise SystemExit(result.returncode)
    hashes = {name:sha((ROOT/name).read_bytes()) for name in
              ["ProgressionCore.lean","ProgressionResult.lean","ProgressionAudit.lean",
               "verify_progression.py","../result.json"]}
    receipt = {"scope":"All 6,905 indicated progression members have six Sun witnesses",
               "full_conjecture_proved":False, "checked_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
               "lean_version":version, "formal_conjectures_pin":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
               "uncompressed_stream_sha256":STREAM_HASH, "generated_ProgressionRows_sha256":sha(generated.encode()),
               "input_sha256":hashes,"build_cwd":"fresh temporary directory containing the four modules",
               "commands":commands}
    if args.receipt:
        args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")


if __name__ == "__main__":
    main()

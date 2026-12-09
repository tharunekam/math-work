"""Exercise the monolithic interface and upstream's stock step linter on a merged positive control."""
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
pack = runpy.run_path(str(HERE / "pack-h3.py"))
CONTROL = "Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R3.H1"
UPSTREAM = "8efba0fca298f311c7c560c3aeacd5af8a34b3cd"

def exercise(work, worker, upstream, receipts):
    if subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"],
                               text=True).strip() != UPSTREAM:
        raise ValueError("upstream checkout must match the accepted positive control")
    receipts.mkdir(parents=True, exist_ok=True)
    body, manifest = pack["assemble"](work, worker, [], ["E19RegisteredPalette", "E19PalettePigeonhole"])
    if len(manifest) != 35:
        raise ValueError(f"expected the registered declaration and its 34 transport modules, found {len(manifest)}")
    synthetic = receipts / "E19StandaloneInterface.lean"
    result = pack["write_result"](synthetic, "import Mathlib\n\n" + body
                                  + "\n#print axioms E19RegisteredPalette.classified_H3\n", manifest)
    (receipts / "standalone-manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    fixture = receipts / "accepted-control"
    (fixture / "reductions").mkdir(parents=True)
    # Give the unmodified linter the complete merged prerequisite chain using its ordinary paths.
    ancestors = CONTROL.split(".")
    for i in range(2, len(ancestors)):
        if not re.fullmatch(r"R[1-9]\d?", ancestors[i]):
            continue
        path = Path("reductions") / (".".join(ancestors[:i + 1]) + ".lean")
        shutil.copyfile(upstream / path, fixture / path)
    rel = Path("proofs") / (CONTROL + ".lean")
    source = (upstream / rel).read_text(encoding="utf-8")
    header = re.match(r"(?:^import [^\n]+\n)+", source, re.MULTILINE)
    if not header or not source.startswith("import OMAReductions."):
        raise ValueError("invalid positive control")
    combined = source[:header.end()] + "\n" + body + "\n" + source[header.end():]
    pack["write_result"](fixture / rel, combined, manifest)
    command = [sys.executable, "-I", str(upstream / "tools/lint.py"), rel.as_posix(),
               str(upstream / "data/catalog.json")]
    proc = subprocess.run(command, cwd=fixture, capture_output=True)
    (receipts / "stock-lint.command.json").write_text(json.dumps(command, indent=2) + "\n")
    (receipts / "stock-lint.stdout").write_bytes(proc.stdout)
    (receipts / "stock-lint.stderr").write_bytes(proc.stderr)
    (receipts / "stock-lint.exit").write_text(str(proc.returncode) + "\n")
    print(proc.stdout.decode(), proc.stderr.decode(), flush=True)
    proc.check_returncode()
    verdict = json.loads(proc.stdout)
    if verdict["type"] != "step" or not verdict["ok"] or verdict["theorem"] != "OMA.solution":
        raise ValueError(verdict)
    print("Accepted-control source SHA256:", sha256(combined.encode()).hexdigest())
    print("Interface source bytes:", result["source_bytes"])
    return synthetic

if __name__ == "__main__":
    exercise(*(Path(s).resolve() for s in sys.argv[1:]))

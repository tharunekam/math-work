"""Replay the small core-only arithmetic modules on the official Windows Lean release."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import urllib.request
import zipfile

PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ZIP_SHA256 = "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"
ASSET = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-windows.zip"
BASE = "research/math-fleet/workers/w9061570/research/"
MODULES = {
    "TerminalRank": ("structure/TerminalRank.lean", [
        "leading_block_eleven", "middle_singleton_division", "middle_singleton_divides",
        "terminal_power_gap", "terminal_rank_tail", "terminal_rank_thirtyone",
        "terminal_rank_large_prime", "half_arity_width", "terminal_half_arity_prime_cutoff",
    ]),
    "SingletonGain": ("structure/SingletonGain.lean", [
        "singleton_gain_cutoff", "singleton_gain_tail", "exponent_le_of_singleton_gain",
    ]),
    "PowerfulWindow": ("powerful/PowerfulWindow.lean", [
        "Powerful.decimal_block_interval", "Powerful.square_suffix_interval",
        "Powerful.square_suffix_gap", "Powerful.leading_two_ne", "Powerful.leading_two_gain",
        "Powerful.leading_three_gain", "Powerful.gain_cutoffs",
    ]),
}


def main():
    head = os.environ["GITHUB_SHA"]
    run = Path(os.environ["RUNNER_TEMP"]) / "w9061570-lean"
    run.mkdir()
    result = Path("receipt").resolve()
    result.mkdir()
    (result / "worker-commit.txt").write_text(head + "\n")
    archive = run / "lean.zip"
    hasher = hashlib.sha256()
    with urllib.request.urlopen(ASSET, timeout=180) as response, archive.open("wb") as fd:
        while chunk := response.read(2**20):
            hasher.update(chunk)
            fd.write(chunk)
    if archive.stat().st_size != 842456015 or hasher.hexdigest() != ZIP_SHA256:
        raise ValueError("release asset did not match its published digest and size")
    with zipfile.ZipFile(archive) as zf:
        for info in zf.infolist():
            parts = info.filename.split("/")
            if parts[0] != "lean-4.33.1-windows" or ".." in parts:
                raise ValueError(info.filename)
        zf.extractall(run)
    archive.unlink()
    lean = run / "lean-4.33.1-windows" / "bin" / "lean.exe"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if subprocess.check_output([lean, "--githash"], text=True).strip() != PIN:
        raise ValueError(version)
    (result / "version.txt").write_text(version + "\n" + ZIP_SHA256 + "\n")
    work = run / "sources"
    work.mkdir()
    failed = False
    for module, (relative, declarations) in MODULES.items():
        path = BASE + relative
        source = subprocess.check_output(["git", "show", f"{head}:{path}"])
        oid = subprocess.check_output(["git", "rev-parse", f"{head}:{path}"], text=True).strip()
        if hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest() != oid:
            raise ValueError(path)
        names = ["OeisA67599Research." + name for name in declarations]
        guard = "".join("\n#print axioms " + name + "\n" for name in names).encode()
        (work / (module + ".lean")).write_bytes(source + guard)
        args = [str(lean), "-M2048", "-DautoImplicit=false", "-o", module + ".olean", module + ".lean"]
        proc = subprocess.run(args, cwd=work, capture_output=True, timeout=300)
        raw = (proc.stdout + proc.stderr).decode("utf-8", errors="replace")
        print(raw, end="", flush=True)
        clean = proc.returncode == 0 and not re.search(r"sorryAx|: (warning|error):", raw)
        closure = {}
        for name in names:
            match = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", raw)
            if match:
                axioms = [a.strip() for a in match.group(1).split(",") if a.strip()]
                clean &= set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
            elif f"'{name}' does not depend on any axioms" in raw:
                axioms = []
            else:
                axioms = None
                clean = False
            closure[name] = axioms
        ole = work / (module + ".olean")
        rec = dict(head=head, source=oid, module=module, version=version, command=args,
                   exit=proc.returncode, clean=clean, axioms=closure,
                   olean_sha256=hashlib.sha256(ole.read_bytes()).hexdigest() if ole.exists() else None)
        (result / (module + ".json")).write_text(json.dumps(rec, indent=2) + "\n")
        (result / (module + ".stdout")).write_bytes((proc.stdout + proc.stderr))
        failed |= not clean
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())

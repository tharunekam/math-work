"""Rebuild the Rule 30 finite-cone proof with the official Windows Lean binary."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("RUNNER_TEMP", ".")) / "w51-sharp-stock"
OUT.mkdir(exist_ok=True)
RELEASE = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-windows.zip"
ARCHIVE_SHA = "c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SITES = [0, 8, 22, 17, 28, 20, 22, 23, 30, 26]
RECORDS = []
RECEIPT = OUT / "receipt.json"


def sha(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def save():
    RECEIPT.write_text(json.dumps({"source_commit": os.environ.get("GITHUB_SHA"),
        "compiler_commit": COMPILER, "records": RECORDS}, indent=2)+"\n", encoding="utf-8")


def compiler():
    archive = OUT.parent / "w51-lean-4.33.1.zip"
    urllib.request.urlretrieve(RELEASE, archive)
    if sha(archive) != ARCHIVE_SHA:
        raise RuntimeError("Unexpected Lean release digest")
    base = OUT.parent / "w51-compiler"
    with zipfile.ZipFile(archive) as z:
        for name in z.namelist():
            if "/bin/" in name or ("/lib/" in name and not name.endswith((".a", ".c", ".ilean", ".bc"))):
                z.extract(name, base)
    archive.unlink()
    exe = next(base.glob("*/bin/lean.exe"))
    version = subprocess.check_output([str(exe), "--version"], text=True).strip()
    (OUT / "lean-version.txt").write_text(version+"\n", encoding="utf-8")
    if COMPILER not in version:
        raise RuntimeError(version)
    return str(exe)


def compile_module(exe, name, exports, timeout=900):
    src = OUT / (name+".lean")
    obj = OUT / (name+".olean")
    cmd = [exe, "-j1", "--json", "-o", obj.name, src.name]
    env = dict(os.environ, LEAN_PATH=str(OUT))
    if obj.exists():
        obj.unlink()
    try:
        proc = subprocess.run(cmd, cwd=OUT, env=env, capture_output=True, timeout=timeout)
        rc, stdout, stderr = proc.returncode, proc.stdout, proc.stderr
    except subprocess.TimeoutExpired as error:
        rc, stdout, stderr = 124, error.stdout or b"", error.stderr or b""
    (OUT / (name+".stdout")).write_bytes(stdout)
    (OUT / (name+".stderr")).write_bytes(stderr)
    messages, found, problems = [], {}, []
    import re
    for line in stdout.decode("utf-8", "replace").splitlines():
        try:
            msg = json.loads(line)
        except ValueError:
            problems.append(line)
            continue
        s = msg.get("severity")
        if s in ("error", "warning"):
            problems.append(msg)
        msg_text = str(msg.get("data", ""))
        messages.append(msg_text)
        for decl, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", msg_text):
            found[decl] = [a.strip() for a in axioms.split(",") if a.strip()]
        for decl in re.findall(r"'([^']+)' does not depend on any axioms", msg_text):
            found[decl] = []
    valid_exports = all(x in found and set(found[x]) <= ALLOWED for x in exports)
    ok = rc == 0 and not stderr and not problems and valid_exports and obj.exists() and obj.stat().st_size > 0
    rec = {"module": name, "command": cmd, "source_sha256": sha(src), "exit": rc,
           "stdout_sha256": hashlib.sha256(stdout).hexdigest(), "stderr_sha256": hashlib.sha256(stderr).hexdigest(),
           "axioms": found, "expected_exports": exports, "object_bytes": obj.stat().st_size if obj.exists() else 0,
           "object_sha256": sha(obj) if obj.exists() else None, "accepted": ok}
    RECORDS.append(rec)
    save()
    print(json.dumps(rec), flush=True)
    if not ok:
        for m in (problems or messages):
            print(str(m), flush=True)
    return ok


def pages(p):
    for start in range(1, 2**p, 8):
        yield start, min(8, 2**p-start)


def write_page(p, start, count):
    name = f"W51SharpP{p:02d}W{start:03d}"
    decl = f"page{p:02d}_{start:03d}"
    text = (f"import W51SharpDensity\n\nnamespace W51.SharpDensity\n\n"
            f"set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
            f"theorem {decl} : ∀ j : Fin {count}, "
            f"checkWord (sites {p}) {p} ({start}+j.val) = true := by\n  decide +kernel\n\n"
            f"#print axioms {decl}\n\nend W51.SharpDensity\n")
    (OUT / (name+".lean")).write_text(text, encoding="utf-8")
    return name, decl


def write_period(p, imported):
    name = f"W51SharpPeriod{p:02d}"
    decl = f"period{p:02d}"
    lines = [f"import {module}" for module, _ in imported]
    lines += ["", "namespace W51.SharpDensity", "",
              f"theorem {decl} (w : Nat) (lo : 0 < w) (hi : w < {2**p}) :",
              f"    checkWord (sites {p}) {p} w = true := by"]
    for (start, count), (_, lemma) in zip(pages(p), imported):
        lines += [f"  by_cases upper : w < {start+count}",
                  f"  · have e := {lemma} ⟨w-{start}, by omega⟩",
                  f"    simpa only [show {start}+(w-{start}) = w by omega] using e",
                  f"  have low{start} : {start+count} ≤ w := by omega"]
    lines += ["  omega", "", f"#print axioms {decl}", "", "end W51.SharpDensity", ""]
    (OUT / (name+".lean")).write_text("\n".join(lines), encoding="utf-8")
    return name, decl


def write_joint():
    name = "W51SharpPhysicalClocks"
    lines = [f"import W51SharpPeriod{p:02d}" for p in range(1, 10)]
    lines += ["", "namespace W51.SharpDensity", "",
        "theorem all_short_clocks (h : IsRule30 u) (T : Nat) (i : Int) (p w : Nat)",
        "    (hp : 0 < p) (hp' : p ≤ 9) (hw : 0 < w) (hw' : w < 2^p)",
        "    (clock : ∀ t, t ≤ sites p → w.testBit (t%p) = u (T+t) i) :",
        "    4 ≤ (west (u T) (i-1) (sites p)).count true := by",
        "  apply finite_density_of_check h T i (sites p) p w clock",
        "  have cases : " + " ∨ ".join(f"p = {j}" for j in range(1, 10)) + " := by omega",
        "  rcases cases with " + " | ".join(["rfl"]*9)]
    for p in range(1, 10):
        lines.append(f"  · exact period{p:02d} w hw (by simpa using hw')")
    lines += ["", "#print axioms all_short_clocks", "", "end W51.SharpDensity", ""]
    (OUT / (name+".lean")).write_text("\n".join(lines), encoding="utf-8")
    return name


def main():
    pins = json.loads((HERE / "source-pins.json").read_text(encoding="utf-8"))
    for filename, digest in pins.items():
        if sha(HERE / filename) != digest:
            raise RuntimeError("Source identity mismatch: "+filename)
    for name in ["W51SharpDensity", "W51SharpWitness"]:
        shutil.copyfile(HERE / (name+".lean"), OUT / (name+".lean"))
    exe = compiler()
    lower = compile_module(exe, "W51SharpWitness", ["W51.SharpDensityWitness.lower"])
    if not compile_module(exe, "W51SharpDensity", ["W51.SharpDensity.finite_density_of_check"]):
        return 1
    all_periods = True
    for p in range(1, 10):
        completed = []
        for start, count in pages(p):
            name, decl = write_page(p, start, count)
            if not compile_module(exe, name, ["W51.SharpDensity."+decl]):
                break
            completed.append((name, decl))
        if len(completed) != len(list(pages(p))):
            all_periods = False
            continue
        name, decl = write_period(p, completed)
        all_periods &= compile_module(exe, name, ["W51.SharpDensity."+decl])
    if all_periods:
        all_periods = compile_module(exe, write_joint(), ["W51.SharpDensity.all_short_clocks"])
    return 0 if lower and all_periods else 1


if __name__ == "__main__":
    sys.exit(main())

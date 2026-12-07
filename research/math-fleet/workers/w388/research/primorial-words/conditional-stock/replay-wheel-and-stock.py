import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path.cwd()
import tempfile
OUT = Path(tempfile.mkdtemp(prefix="w388-wheel-stock-"))
print("Build directory:", OUT, flush=True)
GAP = ROOT / "research/math-fleet/workers/w388/research/constructive-primorial-covers/lean/gap-persistence"
GENERAL = GAP / "experimental-general"
STOCK = ROOT / "research/math-fleet/workers/w388/research/primorial-words/conditional-stock"
LEAN = Path(sys.argv[1]).resolve()
ENV = dict(os.environ, LEAN_PATH=os.pathsep.join([str(OUT), os.environ.get("LEAN_PATH", "")]).rstrip(os.pathsep))

files = [
    *(GAP / (name + ".lean") for name in
      ("GapAdjacency", "GapPersistence", "NormalizeGap", "ExtremalGap", "AdjacentFusion", "PhaseDeletion")),
    *(GENERAL / (name + ".lean") for name in
      ("LeastWheelUnit", "SelectMissingRight", "SeamGap", "SeamPhases", "ArbitraryWheel")),
    *(STOCK / (name + ".lean") for name in
      ("ConditionalOccupancy", "ConditionalStockSupport", "OffsetLabels", "FirstHitBounds")),
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git_id(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def main():
    version = subprocess.check_output([str(LEAN), "--version"], text=True).strip()
    if "4.33.1" not in version:
        raise RuntimeError(version)
    records = []
    accepted = set()
    failed = False
    for original in files:
        name = original.stem
        src = OUT / original.name
        shutil.copyfile(original, src)
        text = src.read_text()
        deps = [line.split()[1] for line in text.splitlines() if line.startswith("import ")]
        unavailable = [d for d in deps if not d.startswith("Init.") and d not in accepted]
        record = {"module": name, "git_path":str(original.relative_to(ROOT)),
                  "source_sha256":digest(src), "git_blob":git_id("hash-object",str(src))}
        records.append(record)
        if unavailable:
            record["blocked_on"] = unavailable
            failed = True
            continue
        obj = OUT / (name + ".olean")
        cmd = [str(LEAN), "-j1", "-DElab.async=false", "-DwarningAsError=true",
               "--json", "--root="+str(OUT), "-o", str(obj), str(src)]
        proc = subprocess.run(cmd, cwd=OUT, env=ENV, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = OUT / (name + ".log")
        log.write_bytes(proc.stdout)
        audit = [line for line in proc.stdout.decode(errors="replace").splitlines()
                 if "depends on axioms" in line or "does not depend on any axioms" in line]
        clean = proc.returncode == 0 and bool(audit) and "sorryAx" not in proc.stdout.decode(errors="replace")
        record.update(argv=cmd, exit=proc.returncode, accepted=clean,
                      audits=audit, stdout_sha256=digest(log))
        if obj.exists():
            record["olean_sha256"] = digest(obj)
        print(name, clean, proc.returncode, flush=True)
        if clean:
            accepted.add(name)
        else:
            print(proc.stdout.decode(errors="replace"), flush=True)
            failed = True
    receipt = {"head":git_id("rev-parse","HEAD"),"lean":version,
               "release_archive_sha256":"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
               "records":records,"accepted":len(accepted),"total":len(files)}
    (OUT / "receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return int(failed)

if __name__ == "__main__":
    sys.exit(main())

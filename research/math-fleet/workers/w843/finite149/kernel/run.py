"""Regenerate and verify one pinned 149-cutoff phase with the original kernel checker."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    here = Path(__file__).resolve().parent
    targets = here.parent.parent
    out = Path(sys.argv[1]).resolve()
    contract = sys.argv[2] if len(sys.argv) == 3 else "input.json"
    model = json.loads((here / contract).read_bytes())
    out.mkdir(parents=True, exist_ok=True)
    src = out / "sources"
    subprocess.run(["node", str(here / "export-phase.mjs"), str(src),
                    ",".join(map(str,model["phase"]))], check=True)
    audit = json.loads((src / "audit.json").read_bytes())
    for name, record in model["files"].items():
        raw = (src / (name + ".lean")).read_bytes()
        if sha256(raw).hexdigest() != record["sha256"] or audit[name] != record["decls"]:
            raise ValueError("generated proof or audit differs for " + name)
    if set(model["files"]) != {p.stem for p in src.glob("*.lean")}:
        raise ValueError("unexpected generated module inventory")
    for name, blob in model["original_sources"].items():
        source = targets / "finite-next" / (name + ".lean")
        if git_blob(source.read_bytes()) != blob:
            raise ValueError("original source differs for " + name)
        shutil.copyfile(source, src / source.name)
    checker = targets / "finite-next/check.py"
    if git_blob(checker.read_bytes()) != model["checker_blob"]:
        raise ValueError("original strict checker differs")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if model["kernel"] not in version or "version 4.33.1" not in version:
        raise ValueError("unexpected Lean release")
    (out / "version.txt").write_text(version + "\n")
    subprocess.run([sys.executable, "-I", str(checker), str(src), str(out / "objects"),
                    str(out / "receipts"), str(src / "audit.json")], check=True)
    goal = model["final_theorem"]
    receipts = json.loads((out / "receipts/commands.json").read_bytes())
    if not any(goal in row["axioms"] for row in receipts if row["module"] == model["final"]):
        raise ValueError("missing complete phase theorem")
    success = json.loads((out / "receipts/success.json").read_bytes())
    expected = {"modules": len(audit), "exit": 0, "theorems": sum(map(len,audit.values()))}
    if success != expected:
        raise ValueError("incomplete original ordinary-kernel receipt")
    print(json.dumps({"phase": model["phase"], "theorem": goal, **success}))


if __name__ == "__main__":
    main()

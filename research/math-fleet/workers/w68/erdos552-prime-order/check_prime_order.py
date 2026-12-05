"""Rebuild the prime-order lemmas and record the kernel's exact commands and axioms."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


def main():
    work = Path(os.environ["GITHUB_WORKSPACE"])
    formal = work/"formal"
    source = work/"evidence"/os.environ["PACKET"]
    out = work/"results"
    out.mkdir(exist_ok=True)
    state = {"accepted": False, "worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
             "attempt": os.environ["GITHUB_RUN_ATTEMPT"], "formal": os.environ["FORMAL"],
             "mathlib": os.environ["MATHLIB"], "lean_commit": os.environ["LEAN_COMMIT"],
             "upstream": os.environ["UPSTREAM"], "sources": {}, "commands": [], "axioms": {}}
    def save():
        (out/"checker.json").write_text(json.dumps(state, indent=2)+"\n")
    def command(label, args):
        p = subprocess.run(args, cwd=formal, capture_output=True)
        for name, raw in [("stdout",p.stdout), ("stderr",p.stderr)]:
            (out/f"{label}.{name}").write_bytes(raw)
        state["commands"].append({"label":label,"cwd":str(formal),"argv":args,"exit":p.returncode,
                                  "stdout":f"{label}.stdout","stderr":f"{label}.stderr"})
        save()
        sys.stdout.buffer.write(p.stdout)
        sys.stderr.buffer.write(p.stderr)
        p.check_returncode()
        return p.stdout.decode()
    state["lean_version"] = command("version",["lean","--version"]).strip()
    assert state["lean_commit"] in state["lean_version"]
    modules = json.loads((source/"declarations.json").read_text())
    expected = [key for names in modules.values() for key in names]
    checks = []
    flags = ["lake","env","lean","-DautoImplicit=false","-DwarningAsError=true"]
    lib = formal/".lake/build/lib/lean"
    lib.mkdir(parents=True,exist_ok=True)
    for name, declarations in modules.items():
        text = (source/(name+".lean")).read_bytes()
        if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", text):
            raise ValueError("Unapproved term in "+name)
        (formal/(name+".lean")).write_bytes(text)
        state["sources"][name] = {"git_blob":hashlib.sha1(f"blob {len(text)}\0".encode()+text).hexdigest(),
                                  "sha256":hashlib.sha256(text).hexdigest()}
        flags_out = flags + ["-o",str(lib/(name+".olean")),name+".lean"]
        command(name,flags_out)
        checks.extend("#print axioms "+n for n in declarations)
    review = "\n".join(["import "+m for m in modules]+checks)+"\n"
    (formal/"ReviewPrimeOrder.lean").write_text(review)
    (out/"ReviewPrimeOrder.lean").write_text(review)
    output = command("review",flags+["ReviewPrimeOrder.lean"])
    allowed = {"propext","Classical.choice","Quot.sound"}
    for name in expected:
        match = re.search(re.escape("'"+name+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output)
        if match is None:
            raise ValueError("Missing declaration "+name)
        values = [v.strip() for v in (match.group(1) or "").split(",") if v.strip()]
        if set(values)-allowed:
            raise ValueError("Unexpected axioms for "+name)
        state["axioms"][name] = values
    state["accepted"] = True
    save()


if __name__ == "__main__":
    main()

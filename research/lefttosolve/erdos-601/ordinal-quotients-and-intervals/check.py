"""Compile the transitive local imports of the requested theorem with exact Lean and axiom audits."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path.cwd()
result = root / "result"
stage = root / "stage"
result.mkdir(exist_ok=True)
stage.mkdir(exist_ok=True)
env = dict(os.environ)
exe = Path((result / "lean-exe.txt").read_text().strip())
env["PATH"] = str(exe.parent) + os.pathsep + env["PATH"]
paths = []
if (result / "lean-path.txt").exists():
    paths = [str((root / "formal" / s).resolve()) for s in (result / "lean-path.txt").read_text().strip().split(os.pathsep)]
env["LEAN_PATH"] = os.pathsep.join([str(stage), *paths])
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
state = {}
stack = set()
import_re = re.compile(r"^(?:public\s+)?import\s+(\S+)", re.M)
audit_re = re.compile(r"^#print axioms ([\w.]+)\s*$", re.M)

def lean_source_text(s):
    """Strip nested comments while retaining line numbers, strings and quoted identifiers.

    Adapted from tools/lint.py at upstream 435c875f05b72b1a36e73b46b707a7caa3372a34.
    """
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i] == "\u00ab":
            j = s.find("\u00bb", i + 1)
            if j < 0:
                raise ValueError("unterminated \u00ab...\u00bb identifier")
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                raise ValueError("unterminated string literal")
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            res.append(" ")
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0 or s[i] == "\n":
            res.append(s[i])
        i += 1
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(res)


def checked_sources():
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b")
    texts = {}
    for src in sorted(stage.glob("*.lean")):
        try:
            code = lean_source_text(src.read_text(encoding="utf-8"))
        except ValueError as error:
            raise ValueError(f"{src}: {error}") from error
        match = forbidden.search(code)
        if match:
            line = code.count("\n", 0, match.start()) + 1
            raise ValueError(f"{src}:{line}: forbidden Lean token {match[0]!r}")
        texts[src.stem] = code
    if not texts:
        raise ValueError("the staging directory contains no Lean sources")
    return texts


source_texts = checked_sources()


def compile_module(name):
    if name in state:
        return state[name]["accepted"]
    if name in stack:
        raise ValueError("cyclic module import: " + name)
    stack.add(name)
    src = stage / (name + ".lean")
    data = source_texts[name]
    deps = [i for i in import_re.findall(data) if (stage / (i + ".lean")).is_file()]
    parents = [compile_module(i) for i in deps]
    stack.remove(name)
    row = {"module": name, "source_commit": env["PROOF_SHA"], "source_sha256": digest(src), "local_imports": deps, "accepted": False}
    state[name] = row
    if not all(parents):
        row["blocked_by"] = [n for n in deps if not state[n]["accepted"]]
    else:
        obj = stage / (name + ".olean")
        cmd = [str(exe), "-j1", "-DElab.async=false", "-DwarningAsError=true", "--root=" + str(stage), "-o", obj.name, src.name]
        p = subprocess.run(cmd, cwd=stage, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = p.stdout.decode()
        (result / (name + ".log")).write_bytes(p.stdout)
        audits = {}
        expected = audit_re.findall(data)
        for decl in expected:
            m = re.search("'" + re.escape(decl) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
            if m:
                audits[decl] = [a.strip() for a in m[1].split(",") if a.strip()]
            elif "'" + decl + "' does not depend on any axioms" in log:
                audits[decl] = []
        row.update(command=cmd, exit=p.returncode, audits=audits, expected_audits=expected, stdout_sha256=hashlib.sha256(p.stdout).hexdigest())
        row["accepted"] = (p.returncode == 0 and obj.exists() and obj.read_bytes()[:5] == b"olean" and not re.search(r": (error|warning):",log)
                           and set(audits) == set(expected) and all(set(a) <= {"propext","Classical.choice","Quot.sound"} for a in audits.values()))
        if row["accepted"]:
            row.update(olean_sha256=digest(obj), olean_bytes=obj.stat().st_size)
        else:
            print(log, flush=True)
    (result / (name + ".json")).write_text(json.dumps(row, indent=2, ensure_ascii=False) + "\n")
    print(name, row["accepted"], flush=True)
    return row["accepted"]

passed = [compile_module(name) for name in sys.argv[1:]]
for name in sys.argv[1:]:
    if not state[name].get("expected_audits"):
        passed.append(False)
raise SystemExit(0 if passed and all(passed) else 1)

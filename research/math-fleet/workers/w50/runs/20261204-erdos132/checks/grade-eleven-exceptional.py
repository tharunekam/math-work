"""Compile each exact certificate and retain its complete stock Lean output."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

part = sys.argv[1]
root = Path(__file__).resolve().parents[1]
source_roots = [root / "finite", root / "certificates/eleven-core/exceptional-lean"]
dest = Path("eleven-output").resolve()
dest.mkdir(exist_ok=True)
build = dest / "build"
build.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_PATH=str(build))
seen = {}
version = subprocess.check_output(["lean", "--version"], text=True).strip()
allowed = {"propext", "Classical.choice", "Quot.sound"}

def grade(name):
    if name in seen:
        return seen[name]["exit"] == 0
    src = next((d / (name + ".lean") for d in source_roots if (d / (name + ".lean")).exists()), None)
    if src is None:
        raise RuntimeError("Missing exact module " + name)
    body = src.read_text()
    deps = re.findall(r"^(?:public )?import (\w+)$", body, re.M)
    blocked = [d for d in deps if any((q / (d+".lean")).exists() for q in source_roots) and not grade(d)]
    cmd = ["lean", "-j1", "-o", name+".olean", name+".lean"]
    if blocked:
        output, code = "Blocked by " + ",".join(blocked), 125
    else:
        shutil.copyfile(src, build / (name+".lean"))
        cp = subprocess.run(cmd, cwd=build, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        output, code = cp.stdout, cp.returncode
        for ax in re.findall(r"depends on axioms: \[(.*?)\]", output, re.S):
            if set(re.findall(r"[\w.]+", ax)) - allowed:
                code = 3
        if re.search(r"declaration uses 'sorry'", output):
            code = 4
    (dest / (name + ".log")).write_text(output)
    print(name, code, flush=True)
    if code:
        print(output[-5000:], flush=True)
    seen[name] = {"exit":code, "sha256":hashlib.sha256(src.read_bytes()).hexdigest(), "command":cmd, "path":str(src.relative_to(root))}
    (dest / "receipt.json").write_text(json.dumps({"head":os.getenv("GITHUB_SHA"), "lean":version,"modules":seen},indent=2))
    return code == 0

names = ["ExceptionalRecognition5359","ExceptionalRecognition5364","ExceptionalRecognition5370","ExceptionalRecognition5373","ExceptionalRecognition5401","ExceptionalRecognition5420","ExceptionalRecognition5428","ExceptionalRecognition5445","ExceptionalRecognition5450","ExceptionalRecognition5453","ExceptionalRecognition5469","ExceptionalRecognition5471","ExceptionalRecognition5483"]
targets = []
if part == "gram":
    targets = ["ExceptionalGramPage00","ExceptionalGramPage01","ExceptionalGramPage02","ExceptionalGramPage03","ExceptionalGramPage04","ExceptionalGramPage05","ExceptionalGramPage06","ExceptionalGramPage07","ExceptionalGramPage08","ExceptionalGramPage09","ExceptionalGramPage10","ExceptionalGramPage11","ExceptionalGramPage12","ExceptionalGramPage13","ExceptionalGramPage14","ExceptionalGramPage15"] + ["ExceptionalGramCircle"]
elif part == "embeddings":
    targets = [f.stem for f in sorted(source_roots[1].glob("ExceptionalFits*.lean"))]
    if not targets:
        raise RuntimeError("No embedding certificates")
elif part == "scores":
    targets = ["FieldExceptionalEncoding", "ExceptionalColourScores"]
else:
    targets = names[int(part[-1])::4]
outcomes = [grade(n) for n in targets]
shutil.rmtree(build)
sys.exit(0 if all(outcomes) else 1)

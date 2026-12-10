"""Stage three exact catalog proofs and independently replay the working-branch density theorem."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root = Path.cwd()
research = root / "research"
canonical = root / "checker"
formal = root / "formal"
packet = research / "verification/erdos1052/registered11-a091"
staged = root / "packet"
results = root / "results"
density = "verification/erdos1052/binary-odd-divisor-classes"
proof_dir = "lemmas/registered11-a091"
archive = root / "frozen/verification/erdos1052/session-a091-terminals"
request = json.loads((packet / "request.json").read_bytes())

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

def tracked(repo, relative):
    contents = (repo / relative).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(contents)).encode() + b"\0" + contents).hexdigest()
    assert git(repo, "rev-parse", "HEAD:" + str(relative)) == blob, relative
    return contents, {"path": str(relative), "git_blob": blob, "sha256": hashlib.sha256(contents).hexdigest()}

def prepare():
    assert git(research, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
    assert git(canonical, "rev-parse", "HEAD") == request["base"]
    assert git(formal, "rev-parse", "HEAD") == request["formal"]
    assert git(root / "frozen", "rev-parse", "HEAD") == "5d8b134ac60adce6fd0d13b374115523dffa9f57"
    assert len(request["proofs"]) == 3
    (staged / "proofs").mkdir(parents=True, exist_ok=True)
    inputs = {}
    for name, expected in request["proofs"].items():
        assert re.fullmatch(r"Erdos1052[.A-Za-z0-9_]+\.lean", name), name
        data, receipt = tracked(research, proof_dir + "/" + name)
        assert receipt["sha256"] == expected
        assert not git(canonical, "ls-tree", "HEAD", "--", "proofs/" + name)
        (staged / "proofs" / name).write_bytes(data)
        inputs[name] = receipt
    for path, expected in request["canonical_sources"].items():
        _, receipt = tracked(canonical, path)
        assert receipt["git_blob"] == expected, (path, expected)
        inputs[path] = receipt
    validators = request["validator_blobs"]
    for name in ("check_batch.py", "windows_setup.py"):
        rel = "verification/erdos1052/session-a091-terminals/" + name
        data, info = tracked(root / "frozen", rel)
        assert info["git_blob"] == validators[name], name
        (staged / name).write_bytes(data)
    shutil.copyfile(packet / "request.json", staged / "request.json")
    save(results / "input-bindings.json", {"research": os.environ["GITHUB_SHA"], "base":request["base"], "inputs": inputs})

def run_logged(argv, cwd, folder, label):
    p = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (folder / (label + ".log")).write_bytes(p.stdout)
    save(folder / (label + ".json"), {"command":argv, "exit_code":p.returncode})
    if p.returncode:
        print(p.stdout.decode("utf-8",errors="replace")[-6000:], flush=True)
        raise subprocess.CalledProcessError(p.returncode, argv)
    return p.stdout.decode("utf-8")

def stage_parent(module, out):
    if not re.fullmatch(r"OMAReductions\.R_Erdos1052_[A-Za-z0-9_]+", module):
        raise ValueError(module)
    out.mkdir(parents=True,exist_ok=True)
    run_logged(["lean","--run",str(canonical / "tools/oma_stage.lean"),str(canonical),module,"--git"],formal,out,module+".stage")
    run_logged(["lake","build",module],formal,out,module+".build")

def prebuild_terminals():
    for name in request["proofs"]:
        module = (staged/"proofs"/name).read_text(encoding="utf-8").splitlines()[0].removeprefix("import ").strip()
        try:
            stage_parent(module, results/"terminal-prebuild")
        except subprocess.CalledProcessError:
            # The stock checker makes the final independent decision on each terminal.
            continue

def application():
    out = results / "application"
    out.mkdir(parents=True,exist_ok=True)
    order, rows = [], {}
    def visit(name):
        if name in rows:
            return
        if name == "BinaryOddDivisorClasses":
            rel = "lemmas/" + name + ".lean"
        elif name == "ErdosHalfExponentDensity" or re.fullmatch(r"Density\w+",name):
            rel = density + "/" + name + ".lean"
        else:
            raise ValueError("Unrecognized density import " + name)
        data, info = tracked(research, rel)
        rows[name] = info
        for mod in re.findall(rb"^import ([^\r\n ]+)\s*$",data,re.M):
            mod=mod.decode("utf-8")
            if mod.startswith("OMAReductions."):
                stage_parent(mod,out)
            elif mod != "Init":
                visit(mod)
        dest = formal/(name+".lean")
        if dest.exists():
            raise FileExistsError(dest)
        dest.write_bytes(data)
        order.append(name)
    visit("ErdosHalfExponentDensity")
    save(out/"sources.json",{"research":os.environ["GITHUB_SHA"],"canonical":request["base"],"sources":rows,"order":order})
    for name in order:
        print("Checking working-branch module",name,flush=True)
        run_logged(["lake","env","lean","-j1","-DwarningAsError=true","-o",".lake/build/lib/lean/"+name+".olean",name+".lean"],formal,out,name+".compile")
        run_logged(["lake","env","leanchecker","-v",name],formal,out,name+".replay")
    names=["BinaryCofactorDensity.allowed_half_exponent","BinaryCofactorDensity.realized_half_density_zero"]
    audits="import ErdosHalfExponentDensity\n\n/-! # Named density axiom audit -/\n\n"+"".join("#print axioms "+n+"\n" for n in names)
    (formal/"A091DensityAudit.lean").write_text(audits,encoding="utf-8")
    (out/"Audit.lean").write_text(audits,encoding="utf-8")
    output=run_logged(["lake","env","lean","-j1","-DwarningAsError=true","A091DensityAudit.lean"],formal,out,"named-axioms")
    parsed={}
    for line in output.splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        if not m:
            raise ValueError(line)
        ax=m[2].split(", ") if m[2] else []
        if set(ax)-{"propext","Classical.choice","Quot.sound"}:
            raise ValueError(line)
        parsed[m[1]]=ax
    if set(parsed)!=set(names):
        raise ValueError(parsed)
    save(out/"accepted.json",{"accepted":True,"kind":"working-branch application","canonical":request["base"],"axioms":parsed,"sources":rows})
    print("Density application accepted:",parsed,flush=True)

if __name__=="__main__":
    {"prepare":prepare,"prebuild-terminals":prebuild_terminals,"application":application}[sys.argv[1]]()

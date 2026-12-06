"""Compile the four immutable canonical inputs and the 82-rank interface."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
FORMAL, PUBLIC = ROOT / "formal", ROOT / "canonical"
OUT = FORMAL / ".lake/build/lib/lean"
RESULTS = ROOT / "results/outer-82"
HERE = Path(__file__).resolve().parent
SPEC = json.loads((HERE / "sources.json").read_text())
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def pinned(row):
    data = (PUBLIC / row["path"]).read_bytes()
    if hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() != row["blob"]:
        raise ValueError("upstream file changed: " + row["path"])
    return data


def run(name, args, objects, declarations=()):
    RESULTS.mkdir(exist_ok=True, parents=True)
    start = datetime.now(timezone.utc).isoformat()
    log = RESULTS / (name + ".log")
    with log.open("wb") as stream:
        r = subprocess.run(args, cwd=FORMAL, stdout=stream, stderr=subprocess.STDOUT)
    record = {"module":name, "command":args,"start":start,"finished":datetime.now(timezone.utc).isoformat(),
              "exit":r.returncode, "objects":{str(p.relative_to(OUT)):hashlib.sha256(p.read_bytes()).hexdigest()
                                               for p in objects if p.exists()}}
    content = log.read_text(errors="replace")
    print(content[-4000:], flush=True)
    record["axioms"] = {}
    for symbol in declarations:
        match = re.search(r"'" + re.escape(symbol) + r"' depends on axioms: \[([^\]]*)\]", " ".join(content.split()))
        if match:
            record["axioms"][symbol] = [v.strip() for v in match.group(1).split(",") if v.strip()]
        elif f"'{symbol}' does not depend on any axioms" in content:
            record["axioms"][symbol] = []
    (RESULTS / (name + ".json")).write_text(json.dumps(record,indent=2)+"\n")
    r.check_returncode()
    if len(record["objects"]) != len(objects): raise RuntimeError("missing compiled objects: "+name)
    for symbol in declarations:
        if symbol not in record["axioms"] or set(record["axioms"][symbol])-ALLOWED:
            raise RuntimeError("missing or unexpected axiom report: "+symbol)


def compile_module(name, data, declarations):
    source = FORMAL / (name+".lean")
    source.write_bytes(data)
    obj = OUT / (name+".olean")
    run(name,["lake","env","lean","-j","2","-DautoImplicit=true","-DrelaxedAutoImplicit=true",
              "-o",str(obj),source.name],[obj],declarations)


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "inputs":
        if subprocess.check_output(["git","rev-parse","HEAD"],cwd=PUBLIC,text=True).strip() != SPEC["canonical"]:
            raise RuntimeError("wrong public checkout")
        (FORMAL / "OMAReductions").mkdir(exist_ok=True)
        with (FORMAL / "lakefile.toml").open("a",encoding="utf-8") as cfg:
            cfg.write('\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n'
                      'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n')
        modules=[]
        for row in SPEC["reductions"]:
            name="R_"+Path(row["path"]).stem.replace(".","_")
            (FORMAL/"OMAReductions"/(name+".lean")).write_bytes(pinned(row))
            modules.append(name)
        run("RegisteredParents",["lake","build","OMAReductions."+modules[-1]],
            [OUT/"OMAReductions"/(m+".olean") for m in modules])
        for row in SPEC["leaves"]:
            name=row["module"]
            lines=pinned(row).decode("utf-8").splitlines(keepends=True)
            split=max(i for i,s in enumerate(lines) if s.startswith("import "))+1
            body="".join(lines[split:])
            if body.count("theorem OMA.solution :")!=1 or "_root_." in body:
                raise ValueError("unexpected public export: "+name)
            wrapped="".join(lines[:split])+"\nnamespace "+name+"\n"+body.replace(
                "theorem OMA.solution :","theorem result :",1)+"\nend "+name+"\n#print axioms "+name+".result\n"
            compile_module(name,wrapped.encode(),[name+".result"])
        compile_module("W844ResidualInputBridge",(HERE/"InputBridge.lean").read_bytes(),
                       ["W844AllResidualRanks.of_last_five"])
    elif mode == "join":
        compile_module("W844AllResidualRanks",(HERE/"AllResidualRanks.lean").read_bytes(),
                       ["W844AllResidualRanks.registered","W844AllResidualRanks.conjecture_of_rank_and_trajectories"])
    else:
        raise ValueError("unknown mode")

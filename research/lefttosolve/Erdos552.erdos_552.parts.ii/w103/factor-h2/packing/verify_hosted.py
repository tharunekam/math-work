"""Compile the prescribed-factor dependency, the arithmetic budget, and the spanning-matching packing theorem."""
from hashlib import sha256
import json, os, re, subprocess
from pathlib import Path

here = Path(__file__).resolve().parent
result = Path(os.environ["RESULT"]).resolve()
build = Path(os.environ["BUILD"]).resolve()
build.mkdir(parents=True, exist_ok=False)
(result / "sources").mkdir()
sha = lambda data: sha256(data).hexdigest()
registered = here.parent.parent / "official/proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean"
original = registered.read_bytes()
h1_hash = "85cdd9c1be8d9f0d3ae6a8d46707b74de9517d3de35362007d2fee42abdf5a07"
assert sha(original) == h1_hash
first = b"import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1\n"
last = b"theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := Ramsey552.GraphRegular.scheduled\n"
assert original.startswith(first) and original.endswith(last)
blobs = {
    "FactorEngine": original[len(first):-len(last)],
    "BoundedFactors": (here.parent / "prescribed" / "BoundedFactors.lean").read_bytes(),
    "PackingBudget": (here / "PackingBudget.lean").read_bytes(),
    "FactorPacking": (here / "FactorPacking.lean").read_bytes(),
}
pins = {
    "FactorEngine": "c64a29669fc5997ef6712bf21741e85ffc97d6c706f9b381aafeaffb91c49508",
    "BoundedFactors": "ab318714f95d0938230e9d245abf95ffa32e2ef2efb77ee5d7c3788492fa9875",
    "PackingBudget": "7a5bb91c26ed663dd38e927edae28a46959786ae436f7473ca6ad599b7a8adf0",
    "FactorPacking": "e2cf7e5ff3b6e47d9696329bca9e0a4c30c18ff6fdc34eb5967c8402da073bd4",
}
targets = {
    "FactorEngine": [],
    "BoundedFactors": ["prescribed", "eventual_prescribed", "near_minimum"],
    "PackingBudget": ["iff_capacity", "step", "maximal"],
    "FactorPacking": ["packing", "count"],
}
names = {m: ["Ramsey552."+m+"."+t for t in v] for m,v in targets.items()}
all_names = [n for values in names.values() for n in values]
fresh = ("import FactorPacking\n"+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in all_names)).encode()
blobs["Reimport"] = fresh
pins["Reimport"] = sha(fresh)
names["Reimport"] = all_names
for module,data in blobs.items():
    assert sha(data) == pins[module], module
    assert not re.search(rb"\b(?:sorry|admit|axiom)\b",data), module
    (result/"sources"/(module+".lean")).write_bytes(data)
(result/"sources"/registered.name).write_bytes(original)
project = Path.cwd()
exe = subprocess.check_output(["elan","which","lean"],text=True).strip()
lean = subprocess.check_output([exe,"--version"],text=True).strip()
assert "version 4.33.1" in lean and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip().split(os.pathsep)
env = {**os.environ,"LEAN_PATH":os.pathsep.join([str(build),*(str((project/p).resolve()) for p in paths if p)])}
report = {
    "source_commit":(result/"source-commit.txt").read_text().strip(),
    "mathlib":(result/"mathlib-commit.txt").read_text().strip(),
    "lean":lean, "h1_sha256":h1_hash,"prescribed_dependency_run":47526915970,
    "prescribed_dependency_artifact_sha256":"934f6866a76499969943536105daa116ed60da16858775dbeab8e9329f2e303f",
    "source_sha256":pins,"modules":{},"verdict":"incomplete",
}
assert report["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
for name,data in blobs.items():
    path=build/(name+".lean")
    path.write_bytes(data)
    args=[exe,"-j1"]
    if name!="Reimport":
        args+=["-o",name+".olean"]
    args.append(path.name)
    p=subprocess.run(args,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (result/(name+".log")).write_bytes(p.stdout)
    log=p.stdout.decode(errors="replace")
    axioms={n:sorted(i.strip() for i in a.split(",") if i.strip()) for n,a in
      re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",log)}
    obj=build/(name+".olean")
    passed=(p.returncode==0 and not re.search(r"\bsorryAx\b|: error(?:\(|:)|declaration uses .sorry",log)
        and set(names[name])<=set(axioms)
        and all(set(a)<={"Classical.choice","propext","Quot.sound"} for a in axioms.values())
        and (name=="Reimport" or (obj.is_file() and obj.stat().st_size>0)))
    rec={"argv":["lean",*args[1:]],"exit":p.returncode,"passed":passed,"axioms":axioms,
         "stdout_sha256":sha(p.stdout),"style_warnings":log.count("warning:")}
    if obj.exists():
        rec["object_bytes"]=obj.stat().st_size
    report["modules"][name]=rec
    if not passed:
        report["verdict"]="rejected"
    elif name=="Reimport":
        report["verdict"]="accepted"
    (result/"verification.json").write_text(json.dumps(report,indent=2)+"\n")
    if not passed:
        print(log,flush=True)
        raise SystemExit(1)

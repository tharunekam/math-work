"""Bind thirteen signed certificates to the upstream original source and four-red conclusion."""
import hashlib, json, os, re, shutil, subprocess, time, tarfile
from pathlib import Path
input_root = Path("input").resolve()
formal = Path("formal").resolve()
build = Path("build").resolve()
receipts = Path("receipts").resolve()
build.mkdir(exist_ok=True)
receipts.mkdir(exist_ok=True)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def git_blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
def revision(d):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip()
assert revision(input_root) == os.environ["GITHUB_SHA"]
assert revision(formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert revision(formal / ".lake/packages/mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
for name, blob in {"KernelBridge":"160c74affb663471fcd49024ed41b737ce860d8b","ResidualCases":"036839ef13f34119d631416887f3dfc7f9fb4034","CaseTree":"076515e97807e4096ee64b1d327701cab92ebe57"}.items():
    content = subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", "repos/tharunekam/math-work/git/blobs/"+blob])
    assert git_blob(content)==blob, name
    (build / (name + ".lean")).write_bytes(content)
local = {"HistoricalRUPBase": "research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/HistoricalRUPBase.lean","FiveOriginal178":"research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/combined-2068/case178/chosen-138/FiveOriginal178.lean","Canonical178Assembly":"research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/combined-2068/case178/remaining-five/assembly/Canonical178Assembly.lean"}
for name, file in local.items():
    shutil.copyfile(input_root / file, build / (name + ".lean"))
assert git_blob((build / "HistoricalRUPBase.lean").read_bytes()) == "c3d780dadd3e519a75e987c34a9ccbeddeb8cff2"
assert digest((build / "FiveOriginal178.lean").read_bytes()) == "cf0a7035e993bc8cf00968e9b123f4c9e6261ab3be0a2e09e887366c1432f00c"
assert digest((build / "Canonical178Assembly.lean").read_bytes()) == "cb5b7742323569516eaec4a75a522f8e057e354282ef2fdae0df6b6918c5796f"
lean = subprocess.check_output(["lean","--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in lean
env = dict(os.environ, LEAN_PATH=str(build)+":"+subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=formal,text=True).strip())
results = []
for module in ["FiveOriginal178","KernelBridge","ResidualCases","CaseTree","HistoricalRUPBase","Canonical178Assembly"]:
    start = time.monotonic()
    cmd = ["lean","-j1","-M","5300","-s","65536","-o",module+".olean",module+".lean"]
    p = subprocess.run(cmd, cwd=build, env=env, capture_output=True, text=True)
    log = p.stdout+p.stderr
    (receipts / (module+".log")).write_text(log)
    item = {"module":module,"seconds":time.monotonic()-start,"command":cmd,"stdout_sha256":digest(log.encode()),"source_sha256":digest((build / (module+".lean")).read_bytes()),"exit":p.returncode}
    results.append(item)
    print(module,p.returncode,log[-1600:],flush=True)
    (receipts / "actual-steps.json").write_text(json.dumps({"input":revision(input_root),"lean":lean,"steps":results},indent=2)+"\n")
    if p.returncode or re.search(r"warning:|error:|sorryAx|ofReduceBool",log):
        raise RuntimeError(module)
    item["olean_sha256"] = digest((build / (module+".olean")).read_bytes())
    if module=="Canonical178Assembly":
        for name in ["historical","four_red"]:
            hit=re.search(r"'W117CanonicalAssembly178\."+name+r"' depends on axioms: \[([^\]]*)\]",log)
            assert hit and set(hit.group(1).split(", ")) <= {"propext","Classical.choice","Quot.sound"}, name
(receipts / "actual-steps.json").write_text(json.dumps({"input":revision(input_root),"lean":lean,"conditional":True,"steps":results},indent=2)+"\n")
with tarfile.open(receipts / "actual-sources-and-objects.tar.xz","w:xz") as out:
    for ext in ["*.lean","*.olean"]:
        for p in sorted(build.glob(ext)):
            out.add(p,arcname=p.name)

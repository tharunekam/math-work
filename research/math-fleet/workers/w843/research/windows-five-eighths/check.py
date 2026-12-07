"""Run the immutable full prime-gap candidate with the official native Windows Lean asset."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
results = root / "results"
results.mkdir(exist_ok=True)
provider = root / "provider"
formal = root / "formal"
canonical = root / "canonical"
evidence = root / "evidence"
worker = evidence / "research/math-fleet/workers/w843/research/exponent-pairs"
critical = evidence / "research/math-fleet/workers/w843/research/critical-line"
version = os.environ["GITHUB_SHA"]
pins = {provider:"b6152785cc500eb1cb893d6799883d1f5aaff41b", formal:"9097e2f90e66d2f6244209cb1c07f7120d17ec53", canonical:"61e934b0741523526a9391dd513c9c6f645735f1",
        evidence:version, root/"native-loader":"4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"}
head = lambda where: subprocess.check_output(["git","-C",str(where),"rev-parse","HEAD"],text=True).strip()
for folder, pin in pins.items():
    assert head(folder) == pin, folder
loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
data = loader.read_bytes()
assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest() == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
spec = importlib.util.spec_from_file_location("native_asset",loader)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.TEMP.mkdir(parents=True)
lean = module.toolchain()
lake = lean.parent / "lake.exe"
env = {**os.environ,"PATH":str(lean.parent)+os.pathsep+os.environ["PATH"],"GITHUB_SHA":os.environ["GITHUB_SHA"],"PYTHONUTF8":"1"}
def run(argv,name):
    with (results/(name+".log")).open("wb") as out:
        p=subprocess.run([str(x) for x in argv],cwd=formal,env=env,stdout=out,stderr=subprocess.STDOUT)
    if p.returncode:
        print((results/(name+".log")).read_bytes().decode("utf-8",errors="replace")[-12000:],flush=True)
    p.check_returncode()
actual = subprocess.check_output([str(lean),"--version"],env=env,text=True,encoding="utf-8").strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in actual and "4.33.1" in actual, actual
(results/"version.txt").write_bytes((actual+"\n").encode())
assert sha256((formal/"lake-manifest.json").read_bytes()).hexdigest()=="c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
run([lake,"exe","cache","get"],"cache")
manifest = json.loads((formal/"lake-manifest.json").read_bytes())
for package in manifest["packages"]:
    if package["type"] == "git":
        assert head(formal/".lake/packages"/package["name"]) == package["rev"]
assert head(formal/".lake/packages/mathlib")=="0df444a360eaa60ab8c11dca51a86af692955474"
run([lake,"build","FormalConjectures/ErdosProblems/687.lean"],"import-build")
original = (critical/"check_full.py").read_bytes()
assert sha256(original).hexdigest() == "5c8a52e8cf827bbb84b0eba3c9429e426057e915707d7540e3b7e8db3430dbaa"
old = b'[sys.executable, "-I", str(critical / "build_phases.py")'
new = b'[sys.executable, "-X", "utf8", "-I", str(critical / "build_phases.py")'
assert original.count(old) == 1
driver = results/"windows_driver.py"
driver.write_bytes(original.replace(old,new))
provenance = {"asset":module.ASSET,"kernel":actual,"worker":version,"workflow_head":os.environ["GITHUB_SHA"],
              "original_driver_sha256":sha256(original).hexdigest(),"effective_driver_sha256":sha256(driver.read_bytes()).hexdigest(),
              "driver_changes":["Thirteen provider modules have pinned implementation-preserving source adaptations; the density join restores the original canonical dyadic estimate.","Explicit UTF-8 for the nested generator on Windows."],
              "source_digests":json.loads((critical/"plan.json").read_bytes())["modules"]}
(results/"windows-provenance.json").write_text(json.dumps(provenance,indent=2)+"\n",encoding="utf-8")
# The graph lane's proof has a separately recorded verdict. Its result does not gate the analytic check.
sidecar = Path(__file__).resolve().parent / "sidecar/QuotaBundle.lean"
assert sha256(sidecar.read_bytes()).hexdigest() == "4013c6455185878918e09dccc71e40070a44d6b07643bf88acfab8c434bd31d9"
side_result = results / "sidecar"
side_result.mkdir()
side_obj = side_result / "QuotaBundle.olean"
side_cmd = list(map(str, [lake,"env",lean,"-j1","-DwarningAsError=true","--root="+str(sidecar.parent),"-o",side_obj,sidecar]))
try:
    side_run = subprocess.run(side_cmd,cwd=formal,env=env,capture_output=True,timeout=300)
    out,err = side_run.stdout,side_run.stderr
    report = {"command":side_cmd,"source_sha256":sha256(sidecar.read_bytes()).hexdigest(),"exit":side_run.returncode}
    if side_run.returncode == 0 and not err and side_obj.is_file():
        report["object_sha256"]=sha256(side_obj.read_bytes()).hexdigest()
        try:
            report["axioms"]=module.axioms(out.decode("utf-8"),"W402.QuotaBundle.choose")
        except ValueError as exc:
            report["audit_error"]=str(exc)
except subprocess.TimeoutExpired as exc:
    out,err = exc.stdout or b"",exc.stderr or b""
    report={"command":side_cmd,"timeout_seconds":300,"exit":None}
(side_result/"raw.stdout").write_bytes(out)
(side_result/"raw.stderr").write_bytes(err)
(side_result/"receipt.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
command = [lake,"env",sys.executable,"-X","utf8","-I",driver,provider,worker,results,canonical,critical]
print(actual,"\n",command,flush=True)
process = subprocess.Popen(list(map(str,command)),cwd=formal,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
with (results/"native-candidate.log").open("wb") as log:
    for line in process.stdout:
        log.write(line)
        print(line.decode("utf-8",errors="replace").rstrip(),flush=True)
status = process.wait()
if status: raise SystemExit(status)
verdict=json.loads((results/"kernel.json").read_bytes())
assert verdict["exit"]==0 and verdict["registered_type"]=="OMA.R_Erdos687_erdos_687_parts_iii_R3_H1_R1.H1"

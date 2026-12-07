"""Verify an immutable compact certificate with the canonical memory and time limits."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import time
here=Path(__file__).resolve().parent
loader=Path("loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py")
def head(folder):
    return subprocess.check_output(["git","-C",folder,"rev-parse","HEAD"],text=True).strip()
assert head("current")==os.environ["GITHUB_SHA"]
assert head("loader")=="4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf"
native=runpy.run_path(str(loader))
assert native["blob"](loader.read_bytes())=="8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
build,output=native["BUILD"],native["RESULT"]
build.mkdir(parents=True);output.mkdir()
manifest=json.loads((here/"manifest.json").read_bytes())
geometry=json.loads(subprocess.check_output(["node",str(here/"reproduce.mjs"),str(build)],text=True))
assert geometry["rows"]==2892 and geometry["windows"]==89997
lean=native["toolchain"]()
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert native["KERNEL"] in version and "4.33.1" in version
shutil.copyfile(here/"PortableContinuations.lean",build/"PortableContinuations.lean")
def run(module,names):
    source=build/(module+".lean")
    digest=sha256(source.read_bytes()).hexdigest()
    expected=manifest["source_sha256"] if module=="PortableContinuations" else manifest["modules"][module]
    assert digest==expected and not native["BLOCKED"].search(source.read_text(encoding="utf-8"))
    command=[str(lean),"-DwarningAsError=true","-M4096","-o",module+".olean",source.name]
    start=time.monotonic()
    try:
        result=subprocess.run(command,cwd=build,env=os.environ|{"LEAN_PATH":str(build)},capture_output=True,timeout=1800)
        code=result.returncode;out=result.stdout;err=result.stderr
    except subprocess.TimeoutExpired as failure:
        code=None;out=failure.stdout or b"";err=failure.stderr or b""
    stdout=out.decode("utf-8",errors="replace");stderr=err.decode("utf-8",errors="replace")
    receipt={"commit":head("current"),"run":os.environ["GITHUB_RUN_ID"],"module":module,
        "command":command,"source_sha256":digest,"compiler":version,"stdout":stdout,"stderr":stderr,
        "seconds":round(time.monotonic()-start,3),"exit":code,"timeout_seconds":1800,"finite":geometry}
    (output/(module+".json")).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print("W382_PORTABLE_CONTINUATIONS",json.dumps(receipt),flush=True)
    assert code==0 and not err and not re.search(r"\bsorryAx\b|(?m:^.*\b(?:error|warning):)",stdout)
    for n in names:
        native["axioms"](stdout,"FourTermInterval.Portable23."+n)
    assert (build/(module+".olean")).stat().st_size>0
run("PortableAffineCore",["bank_sound","accepted"])
run("PortableAffine000",["checked000"])
run("PortableAffine120",["checked120"])
run("PortableContinuations",["all_continuations","catalogue_size","opposite_of_member"])

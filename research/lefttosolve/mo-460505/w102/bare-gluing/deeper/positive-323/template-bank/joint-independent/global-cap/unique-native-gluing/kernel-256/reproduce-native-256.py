"""Verify the finite original-coordinate direction 256 exclusion on core Lean 4.33.1."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HASHES = {
  "TranslatedPlaneConflict": "b689f4b667505e66ab63eb7caecb8b60f92f88501c1e528b86f5cb92b6c21ad3",
  "ConditionalIntersectionLines": "c1ef537bb7c3202f5ae5ecd4ad5895d024a7e9b188552af0831604b1c45e52d2",
  "SignedThirdExclusion": "be8cbf32ac8d3c03e0a9a2f8e1cc6dbc7cf7a80fa5abdb405570974b613c024c",
  "Primary1660SignedObstruction": "a09902a49add0851528ec37425e639fdb382a2efa80406fa3e7f21fcbdb40c56",
  "SignedJoinTrace": "614be00a66fd3132c274184cc28c534ad64d341eb51c020878eb16c7cdb837d7"
}
PREBUILT = {
  "TranslatedPlaneConflict": "db85d30d96819aa95a83213bfa3140a47c5e8114647cbdf49199e880b19d9b9a",
  "ConditionalIntersectionLines": "4c615a9fc7931631f5b14d24e435286aa562f64c347632a795c57a7f1adc04a6",
  "SignedThirdExclusion": "f831705a802e640a56fc76de67194087d0f2e753d811f048b7b5c10a2f7d9db6",
  "Primary1660SignedObstruction": "7f4a80fab58e1c33be083f1ddba37a643775ac6ab50c3447f3e6238d3416d503",
  "SignedJoinTrace": "630012e419633128d0461eb47395fba8dbf0df6da1bcc75c8b9b97b5a56a0f3d"
}
GIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DECLARATION = "W102.NativeSigned256.specimen323_not_signed_256_1780"
EXPECTED = "'" + DECLARATION + "' depends on axioms: [propext, Quot.sound]"
digest = lambda data: hashlib.sha256(data).hexdigest()
parser = argparse.ArgumentParser()
parser.add_argument("lean", help="official Lean 4.33.1 executable")
parser.add_argument("dependencies", type=Path, help="W102 short-domain directory")
parser.add_argument("output", type=Path)
parser.add_argument("--checked-oleans",type=Path,help="reuse the five previously kernel-compiled objects of the recorded byte identities")
args = parser.parse_args()
here = Path(__file__).resolve().parent
exe = shutil.which(args.lean) or str(Path(args.lean).resolve())
version = subprocess.check_output([exe,"--version"],text=True).strip()
githash = subprocess.check_output([exe,"--githash"],text=True).strip()
assert "version 4.33.1" in version and githash == GIT
assert not args.output.exists(), "choose a new receipt path"
receipt = {"version":version,"git":githash,"theorem":DECLARATION,"dependencies":HASHES,"commands":[],"files":{}}
with tempfile.TemporaryDirectory(prefix="w102-native-256-") as temp:
    cwd=Path(temp)
    for module,h in HASHES.items():
        b=(args.dependencies/(module+".lean")).read_bytes()
        assert digest(b)==h,module
        (cwd/(module+".lean")).write_bytes(b)
    for name in ["NativeSigned256Trace.lean","split-native-256.py"]:
        b=(here/name).read_bytes()
        receipt["files"][name]=digest(b)
        (cwd/name).write_bytes(b)
    subprocess.run([sys.executable,str(cwd/"split-native-256.py")],check=True,cwd=cwd)
    if args.checked_oleans:
        for module,expected in PREBUILT.items():
            data=(args.checked_oleans/(module+".olean")).read_bytes()
            assert digest(data)==expected,module
            (cwd/(module+".olean")).write_bytes(data)
        receipt["imported_precompiled_dependencies"]=PREBUILT
    modules=[*([] if args.checked_oleans else HASHES.keys()),*["NativeSigned256Part"+str(i) for i in range(15)],"NativeSigned256NoChoice"]
    (cwd/"NativeSigned256Audit.lean").write_text("import NativeSigned256NoChoice\n#print axioms "+DECLARATION+"\n")
    env={**os.environ,"LEAN_PATH":str(cwd),"LEAN_NUM_THREADS":"1","MALLOC_ARENA_MAX":"1","MIMALLOC_PURGE_DELAY":"0"}
    for module in [*modules,"NativeSigned256Audit"]:
        filename=module+".lean"
        data=(cwd/filename).read_bytes()
        if module.startswith("NativeSigned256"):
            import re
            assert not re.search(rb"\b(sorry|admit|sorryAx)\b|^\s*(private\s+)?axiom\s+",data,re.M)
        receipt["files"][filename]=digest(data)
        params=["-DElab.async=false","-j1","-M","850","-R","."]
        if module!="NativeSigned256Audit":params+=["-o",module+".olean"]
        params+=[filename]
        run=subprocess.run([exe,*params],env=env,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        log=run.stdout.decode()
        receipt["commands"].append({"command":["lean",*params],"exit":run.returncode,"stdout":log})
        if run.returncode:print(module,run.returncode,log,file=sys.stderr);raise SystemExit(1)
        if module!="Audit":receipt["files"][module+".olean"]=digest((cwd/(module+".olean")).read_bytes())
        if module in ("NativeSigned256NoChoice","NativeSigned256Audit"):assert log.strip()==EXPECTED,log
        print(module+" checked",flush=True)
receipt["axioms"]=["propext","Quot.sound"]
args.output.write_text(json.dumps(receipt,indent=2)+"\n")

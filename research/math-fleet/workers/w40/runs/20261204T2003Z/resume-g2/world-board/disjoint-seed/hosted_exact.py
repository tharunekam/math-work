"""Prove kernel equality of the 119 sequential seed cutpoints and the 60-piece balanced seed."""
from base64 import b64encode
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent
BOARD = HERE.parent
COMMON = "469d40db1ed31d59649f618d7fe88f20d43f19f80476901027274d9e06cff5df"
BALANCED = "58ba22f86b2be97afc0704573f621696a38e6c8bea82e1825be277a055f0f399"
WHOLE = "9d0a41ee4eb504848ff63cf50b0b8aa0a28774895e6d82eff22ce8b1cc3c6be3"
PINS = {"trie/global-seed-checkpoints.zip":"859b8b320adac13614f79899148b14dc9fedb5f0",
        "retimed-global/seed-replay.json":"1d9e7c0d7af0eb02b4b810a970b3caf0a1455aaa",
        "retimed-global/GlobalInitial.lean":"f6516306cfe47c4d41fb8522a9a5930c21c650b5",
        "retimed-global/GlobalInitial.json":"50f12fa4264e784e38001a89a21c81657ceb1738",
        "disjoint-seed/ExactSeed.lean":"7c1b12c9053e0940415347a3731e4504362e195e"}


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def main():
    stage = Path(sys.argv[1]).resolve()
    lean = str(Path(sys.argv[2]).resolve())
    version = subprocess.check_output([lean,"--version"],text=True).strip()
    if (digest(stage/"Common.olean") != COMMON or digest(stage/"DisjointInitial.olean") != BALANCED
            or digest(stage/"Joined0x1899.olean") != WHOLE):
        raise ValueError("Balanced input differs from the previous green root")
    for name,expected in PINS.items():
        if subprocess.check_output(["git","hash-object",str(BOARD/name)],text=True).strip() != expected:
            raise ValueError("Incorrect sequential proof input "+name)
    pin = json.loads((BOARD/"retimed-global/seed-replay.json").read_text())
    refs = {r["module"]:r for r in pin["modules"]}
    base = json.loads((BOARD/"retimed-global/GlobalInitial.json").read_text())
    refs["GlobalInitial"] = dict(base,module="GlobalInitial",exit_code=base["exit"],target_common_sha256=COMMON)
    if len(refs) != 32 or pin["exact_target_common"] != COMMON:
        raise ValueError("Incorrect original seed reference inventory")
    with ZipFile(BOARD/"trie/global-seed-checkpoints.zip") as z:
        for i in range(15):
            for prefix in ["GlobalSeed","GlobalPrefix"]:
                name = prefix + str(i)
                (stage/(name+".lean")).write_bytes(z.read(name+".lean"))
    shutil.copyfile(BOARD/"retimed-global/GlobalInitial.lean",stage/"GlobalInitial.lean")
    shutil.copyfile(HERE/"ExactSeed.lean",stage/"ExactSeed.lean")
    for name,expected in refs.items():
        if (expected["target_common_sha256"] != COMMON or expected["lean_version"] != version or expected["exit_code"]
                or expected["source_sha256"] != digest(stage/(name+".lean"))):
            raise ValueError("Source, toolchain, or original receipt changed: "+name)
    if digest(stage/"SeedChunks.olean") != refs["SeedChunks"]["olean_sha256"]:
        raise ValueError("Original and balanced supporting facts differ")
    ordered = [prefix + str(i) for i in range(15) for prefix in ["GlobalSeed","GlobalPrefix"]]
    receipts = []
    for name in ordered + ["GlobalInitial","ExactSeed"]:
        command = [lean,"-j1","-DElab.async=false","-s","131072","-o",name+".olean",name+".lean"]
        t = time.monotonic()
        result = subprocess.run(command,cwd=stage,env=dict(os.environ,LEAN_PATH=str(stage)),capture_output=True,text=True)
        row = {"module":name,"command":command,"source_sha256":digest(stage/(name+".lean")),"exit_code":result.returncode,
               "elapsed_seconds":round(time.monotonic()-t,3),"stdout":result.stdout,"stderr":result.stderr}
        if result.returncode == 0:
            row["olean_sha256"] = digest(stage/(name+".olean"))
        receipts.append(row)
        (stage/"exact-seed-terms.json").write_text(json.dumps(receipts,indent=2)+"\n")
        print(name, row["exit_code"], row["elapsed_seconds"], row.get("olean_sha256"), flush=True)
        if result.returncode or result.stderr or "warning:" in result.stdout or "sorryAx" in result.stdout:
            raise ValueError(name + " failed: "+result.stdout[-1000:]+" "+result.stderr[-500:])
        if name in refs and row["olean_sha256"] != refs[name]["olean_sha256"]:
            raise ValueError("Rebuilt original object differs at "+name)
    if not row["stdout"].strip().startswith("'W40DisjointInitial.exact_global_seed' depends on axioms: ["):
        raise ValueError("Missing checked board equality")
    axioms = row["stdout"].strip().split("[",1)[1].rstrip("]").split(", ")
    if not set(axioms) <= {"propext","Classical.choice","Quot.sound"}:
        raise ValueError("Unexpected equality axioms")
    summary = {"revision":os.environ.get("GITHUB_SHA"),"run":os.environ.get("GITHUB_RUN_ID"),"lean":version,
               "old_seed":refs["GlobalInitial"]["olean_sha256"],"new_seed":BALANCED,"whole_board":WHOLE,
               "input_common":COMMON,"old_cutpoints":119,"new_leaf_groups":60,"original_modules_rebuilt":31,
               "worlds":17329,"equality":row,"aggregate_seconds":round(sum(v["elapsed_seconds"] for v in receipts),3),
               "official_single_file":False}
    (stage/"exact-seed-receipt.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("W40_VERIFIED_EXACT_SEED " + json.dumps(summary,separators=(",",":")),flush=True)
    for name in ["DisjointInitial.olean","ExactSeed.olean"]:
        raw = (stage/name).read_bytes()
        print("W40_TERM_BYTES " + json.dumps({"name":name,"sha256":sha256(raw).hexdigest(),"bytes":len(raw),
              "encoding":"base64","payload":b64encode(raw).decode()},separators=(",",":")),flush=True)


if __name__ == "__main__":
    main()

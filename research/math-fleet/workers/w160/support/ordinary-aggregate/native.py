"""Build one independent shard or the final dependency layers with the pinned native kernel."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path.cwd()
SOURCE = ROOT/"bundle/sources"
FORMAL = ROOT/"formal"
RESULT = ROOT/"result"
OBJECT = ROOT/"objects"
PLAN = json.loads((ROOT/"bundle/plan.json").read_bytes())
RUNTIME = json.loads((ROOT/"support/runtime.json").read_bytes())["vars"]
ENV = {**os.environ,**RUNTIME,"LEAN_PATH":str(OBJECT)+os.pathsep+RUNTIME["LEAN_PATH"],"LEAN_NUM_THREADS":"1"}
sha = lambda b: hashlib.sha256(b).hexdigest()
AXIOMS = {"propext","Quot.sound","Classical.choice"}


def compile_one(name, directory, emit=True):
    file = directory/(name+".lean")
    command = ["lean","-j1","--root="+str(directory)]
    if emit:
        output = OBJECT/(name+".olean")
        output.unlink(missing_ok=True)
        command += ["-o",str(output)]
    command.append(str(file))
    if name in PLAN["source_sha256"]:
        assert sha(file.read_bytes()) == PLAN["source_sha256"][name]
    try:
        p = subprocess.run(command, cwd=FORMAL,env=ENV,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,timeout=2100)
        rc, raw = p.returncode, p.stdout
    except subprocess.TimeoutExpired as e:
        rc, raw = 124, e.stdout or b""
    log = RESULT/(name+".log")
    log.write_bytes(raw)
    rec = {"command":command,"exit":rc,"source_sha256":sha(file.read_bytes()),"log_sha256":sha(raw)}
    if rc == 0 and emit:
        rec["object_sha256"] = sha(output.read_bytes())
    (RESULT/(name+".json")).write_text(json.dumps(rec)+"\n")
    if rc or b"sorryAx" in raw or b"declaration uses 'sorry'" in raw or b"error:" in raw:
        print(name,rc,raw[-3500:].decode(errors="replace"),flush=True)
        raise ValueError("compilation failed for "+name)
    return raw


def build_all(modules, directory, imports, parallelism):
    pending = set(modules)
    while pending:
        layer = sorted(n for n in pending if not (set(imports.get(n,[])) & pending))
        assert layer, "cyclic dependency"
        with ThreadPoolExecutor(max_workers=parallelism) as pool:
            work = {pool.submit(compile_one,n,directory):n for n in layer}
            for f in as_completed(work):
                f.result()
        pending.difference_update(layer)


def restore_shards():
    loaded = set()
    for i,group in enumerate(PLAN["groups"]):
        src = ROOT/"downloads"/f"w160-ordinary-{i}"/"output"
        receipt = json.loads((src/"object-digests.json").read_bytes())
        assert set(receipt) == set(group)
        for n, digest in receipt.items():
            path = src/(n+".olean")
            assert n not in loaded and sha(path.read_bytes()) == digest
            path.replace(OBJECT/path.name)
            loaded.add(n)
    return loaded


def main():
    RESULT.mkdir(exist_ok=True)
    OBJECT.mkdir(exist_ok=True)
    version = subprocess.check_output(["lean","--version"],cwd=FORMAL,env=ENV,text=True)
    assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    for x in PLAN["common"]:
        compile_one(x,SOURCE)
    if sys.argv[1] == "shard":
        i = int(sys.argv[2])
        group = PLAN["groups"][i]
        build_all(group,SOURCE,PLAN["imports"],2)
        out = ROOT/"output"
        out.mkdir()
        digests = {}
        for n in group:
            src = OBJECT/(n+".olean")
            digests[n] = sha(src.read_bytes())
            src.replace(out/src.name)
        (out/"object-digests.json").write_text(json.dumps(digests,sort_keys=True)+"\n")
        return
    if sys.argv[1] != "combine":
        raise ValueError("unknown mode")
    done = restore_shards()
    assert not done.intersection(PLAN["later"])
    build_all(PLAN["later"], SOURCE, PLAN["imports"],2)
    atlas = ROOT/"bundle/atlas"
    compile_one("OrdinaryDomain",atlas)
    chunks = sorted(p.stem for p in atlas.glob("OrdinaryBlock*.lean"))
    build_all(chunks,atlas,{},2)
    compile_one("AllOrdinary",atlas)
    name = "W160OrdinaryAtlas.all_ordinary"
    (atlas/"FreshOrdinary.lean").write_text("import AllOrdinary\n#check "+name+"\n#print axioms "+name+"\n")
    raw = compile_one("FreshOrdinary",atlas,False)
    pattern = re.escape("'"+name+"' depends on axioms:")+r"\s*\[([^\]]*)\]"
    match = re.search(pattern,raw.decode())
    assert match and {x.strip() for x in match[1].split(",")} <= AXIOMS
    assert "Good" in raw.decode() and "Fin 991" in raw.decode()
    result = dict(exit=0,axioms=match[1],compiler=version.strip(),
                  theorem=name,native_stdout=raw.decode(),ordinary_ids=PLAN["roots"])
    (RESULT/"aggregate.json").write_text(json.dumps(result,indent=2)+"\n")
    out = ROOT/"output"
    out.mkdir()
    hashes = {}
    for module in [*PLAN["common"], *PLAN["later"], "OrdinaryDomain", *chunks, "AllOrdinary"]:
        obj = OBJECT/(module+".olean")
        hashes[module] = sha(obj.read_bytes())
        shutil.copyfile(obj,out/obj.name)
    (out/"object-digests.json").write_text(json.dumps(hashes,sort_keys=True)+"\n")
    print(json.dumps(result),flush=True)


if __name__ == "__main__":
    main()

import json
import hashlib
from pathlib import Path
import subprocess
import tempfile
import os
import sys
import shutil
import re

base=Path(sys.argv[1]).resolve()
runner=base
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=True)
tasks=["PlanarGram","MixedGram","PatternSoundness","PatternRestriction","ReflectedSparseCore","ReflectedGramCore","ReflectedFiveNumeric","ReflectedSparseSoundness","ReflectedGramSoundness","ReflectedFivePhysical"]
foundation=Path(sys.argv[3]).resolve()
reflection=Path(sys.argv[4]).resolve()
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as loc:
    tmp=Path(loc)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(tmp)]+[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]))
    version=subprocess.check_output(["lean","--version"],encoding="utf-8").strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    receipt={"lean":version,"modules":[]}
    for name in tasks:
        path=(runner if name.startswith("ReflectedFive") else reflection if name.startswith("Reflected") else foundation)/(name+".lean")
        hashes={"PlanarGram":"9b2bdfaaf9df08fbcb1d3db7b0279e24d04c621359a88fc86f0f19c312f48cf9","MixedGram":"ab62ca8e9994443282811556106ede8b8a6b37b421d9a8b49dd5ff90f0686834","PatternSoundness":"4e2adb7737d1a8a0df474051ae51f709969bd06dcfae267028ade80e40e1c1d6","PatternRestriction":"a0ae1f42ba5fc58791e5c37863cc2e45f352590901ded9358c8c54d2f491bf20"}
        hashes.update({"ReflectedGramSoundness":"aeef57da241cdf51aa736e35709ff53a829b93d345283392c19d4c3f9d462e5c","ReflectedSparseCore":"d7d2fb0e34b1c43da0d2f97da4f55da7225e96dd4313935e28ed6c6ac0274932","ReflectedSparseSoundness":"226127f2f20c534f15f003be2ab41bfeb8b5862337570032cbf6b230147e9d76","ReflectedGramCore":"246c2e7ec351edbc96a752f7fb75e84287c70702e1eb23c7ba3fe14915ea1fc4","ReflectedFiveNumeric":"83ab4712fdee013bc2ba37c4da7b88e213f866447d53f133e8280201cbdc22e9","ReflectedFivePhysical":"d1936c2760fc0ca7a3d16eac521cd652179c156898022a485ad6965ab8584cdf"})
        if name in hashes:assert h(path)==hashes[name],(name,h(path),hashes[name])
        shutil.copy2(path,tmp/path.name)
        command=["lean","-j1","-o",name+".olean",path.name]
        proc=subprocess.run(command,cwd=tmp,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        print(proc.stdout,flush=True)
        (out/(name+".log")).write_text(proc.stdout,encoding="utf-8")
        row={"module":name,"command":command,"source_sha256":h(path),"exit":proc.returncode,"log":proc.stdout}
        if proc.returncode==0:row["object_sha256"]=h(tmp/(name+".olean"))
        receipt["modules"].append(row)
        (out/"kernel.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
        proc.check_returncode()
        if re.search(r"\b(sorry|admit|native_decide|unsafe|axiom)\b",path.read_text(encoding="utf-8")):raise ValueError(name)
        for th in re.findall(r"^#print axioms ([\w.]+)",path.read_text(encoding="utf-8"),re.M):
            matches=[line for line in proc.stdout.splitlines() if "'"+th+"'" in line]
            if len(matches)!=1 or "sorryAx" in matches[0]:raise ValueError((name,th,matches))
            if "depends on axioms:" in matches[0]:
                actual=set(re.findall(r"[\w.]+",matches[0].split("[",1)[1].split("]",1)[0]))
                assert actual<={"Classical.choice","propext","Quot.sound"},matches[0]
            else:assert "does not depend on any axioms" in matches[0],matches[0]
